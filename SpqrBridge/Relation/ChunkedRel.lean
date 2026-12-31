/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.CodeParams

/-!
# The relation between `BraidModel` and `SPQR.Chunked`

`ChunkedRel σ st` relates a state `σ` of the abstract ML-KEM Braid machine `BraidModel` over
`codePrims` to a state `st` of `SPQR.Chunked` over `codeParams`:

* the same state of ML-KEM Braid §2.5, with equal epochs and authenticators;
* each byte field of `σ` is the value of the typed field of `st`;
* equal decoders, each well-formed (`DecWF`);
* encoders related by `EncRel`;
* a 32-byte MAC key in the authenticator of `σ`.

`RA s st` holds if the code state `s` refines (`Refines`) a state `σ` with `ChunkedRel σ st`.
`RM` relates the code's messages to those of `SPQR.Chunked`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open ErasureCodePayload.Streaming

/-- The `Braid` states over the code's encoders and decoders. -/
abbrev BState := BraidModel.State encoding.polynomial.PolyEncoder encoding.polynomial.PolyDecoder

/-- The secure-messaging states over the code's parameters. -/
abbrev SMState := SPQR.Chunked.PartyState codeParams BraidModel.Auth

/-- A well-formed code decoder for `K` chunks: it needs `16 K` points, and each of its 16 slots
has strictly increasing abscissae. -/
def DecWF (K : ℕ) (d : encoding.polynomial.PolyDecoder) : Prop :=
  d.pts_needed.val = 16 * K ∧ encoding.polynomial.PolyDecoder.PointsValid d.pts

/-- The code encoder of the encoder state `es`: `codePrims.encode` of the bytes of
`codec.ser es.payload`, followed by `es.nextIndex` calls of `codePrims.nextChunk`. It fixes the
representation of the encoder, `Points` or `Polys`, and the coefficients of its polynomials. -/
noncomputable def canonEnc {M : Type} {K : ℕ} (codec : L2.Codec M K)
    (es : EncoderState M L2.Sym) : encoding.polynomial.PolyEncoder :=
  (fun e => (codePrims.nextChunk e).2)^[es.nextIndex]
    (codePrims.encode (L2.flatten (codec.ser es.payload)))

/-- For `0 < K ≤ 2¹⁶`, whether the encoder `es` has the payload scheme `L2.ecp K codec`, the code
encoder `enc` holds `codec.ser es.payload`, the counter of `enc` is `es.nextIndex mod 2³²`, and
`enc` is `canonEnc codec es`. For `K > 2¹⁵`, `encode_bytes` rejects the `32 · K` payload bytes
and `codePrims.encode` returns a fixed fallback encoder, so `canonEnc codec es` does not depend on
the payload when `es.nextIndex = 0`. Then, of two encoder states with different payloads and
`nextIndex = 0`, at most one is related to its canonical encoder. -/
def EncRel {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16) (codec : L2.Codec M K)
    (enc : encoding.polynomial.PolyEncoder) (es : EncoderState M L2.Sym) : Prop :=
  es.ecp = L2.ecp K hK hKN codec ∧ L2.EncInv (codec.ser es.payload) enc ∧
    enc.idx.val = es.nextIndex % 2 ^ 32 ∧ enc = canonEnc codec es

/-- The authenticator that every `Braid` state holds. -/
def authOf : BState → Auth
  | .keysUnsampled _ a | .keysSampled _ a .. | .headerSent _ a .. | .ct1Received _ a ..
  | .ekSentCt1Received _ a .. | .noHeaderReceived _ a .. | .headerReceived _ a ..
  | .ct1Sampled _ a .. | .ekReceivedCt1Sampled _ a .. | .ct1Acknowledged _ a ..
  | .ct2Sampled _ a .. => a

/-- `σ` and `st` are the same state of ML-KEM Braid §2.5 with equal values, equal well-formed
decoders and encoders related by `EncRel`. -/
-- ANCHOR: SameState
def SameState : BState → SMState → Prop
  | .keysUnsampled e a, .keysUnsampled core => e = core.ep ∧ a = core.authSt
  | .keysSampled e a dk hdr ek enc, .keysSampled core es =>
    e = core.ep ∧ a = core.authSt ∧ dk = core.sk.1 ∧ hdr = core.pk.1.1.1 ∧
      ek = core.pk.1.2.1 ∧ EncRel 3 (by decide) (by decide) hdrCodec enc es
  | .headerSent e a dk d enc, .headerSent core es dec =>
    e = core.ep ∧ a = core.authSt ∧ dk = core.sk.1 ∧ d = dec ∧ DecWF 30 d ∧
      EncRel 36 (by decide) (by decide) ekCodec enc es
  | .ct1Received e a dk ct1 enc, .ct1Received core es =>
    e = core.ep ∧ a = core.authSt ∧ dk = core.sk.1 ∧ ct1 = core.c1.1 ∧
      EncRel 36 (by decide) (by decide) ekCodec enc es
  | .ekSentCt1Received e a dk ct1 d, .ekSentCt1Received core dec =>
    e = core.ep ∧ a = core.authSt ∧ dk = core.sk.1 ∧ ct1 = core.c1.1 ∧ d = dec ∧ DecWF 5 d
  | .noHeaderReceived e a d, .noHeaderReceived core dec =>
    e = core.ep ∧ a = core.authSt ∧ d = dec ∧ DecWF 3 d
  | .headerReceived e a hdr d, .headerReceived core dec =>
    e = core.ep ∧ a = core.authSt ∧ hdr = core.hdr.1 ∧ d = dec ∧ DecWF 36 d
  | .ct1Sampled e a hdr es ct1 enc d, .ct1Sampled core ecs dec =>
    e = core.ep ∧ a = core.authSt ∧ hdr = core.hdr.1 ∧ es = core.encapsSt.1 ∧
      ct1 = core.c1.1 ∧ EncRel 30 (by decide) (by decide) ct1Codec enc ecs ∧ d = dec ∧ DecWF 36 d
  | .ekReceivedCt1Sampled e a es ct1 hdr ek enc, .ekReceivedCt1Sampled core ecs =>
    e = core.ep ∧ a = core.authSt ∧ es = core.encapsSt.1 ∧ ct1 = core.c1.1 ∧
      hdr = core.hdr.1 ∧ ek = core.ek.1 ∧ EncRel 30 (by decide) (by decide) ct1Codec enc ecs
  | .ct1Acknowledged e a hdr es ct1 d, .ct1Acknowledged core dec =>
    e = core.ep ∧ a = core.authSt ∧ hdr = core.hdr.1 ∧ es = core.encapsSt.1 ∧
      ct1 = core.c1.1 ∧ d = dec ∧ DecWF 36 d
  | .ct2Sampled e a enc, .ct2Sampled core es =>
    e = core.ep ∧ a = core.authSt ∧ EncRel 5 (by decide) (by decide) ct2Codec enc es
  | _, _ => False
-- ANCHOR_END: SameState

/-- Related states have the same epoch. -/
theorem SameState.epoch {σ : BState} {st : SMState} (h : SameState σ st) :
    σ.epoch = st.epoch := by
  cases σ <;> cases st <;> simp only [SameState] at h <;>
    simp only [State.epoch, SPQR.Chunked.PartyState.epoch, h.1]

/-- `SameState σ st`, and the MAC key of `σ` has 32 bytes. -/
-- ANCHOR: ChunkedRel
def ChunkedRel (σ : BState) (st : SMState) : Prop :=
  (authOf σ).macKey.length = 32 ∧ SameState σ st
-- ANCHOR_END: ChunkedRel

/-- The code state `s` refines a `BraidModel` state `σ` with `ChunkedRel σ st`. -/
-- ANCHOR: RA
def RA (s : States) (st : SMState) : Prop := ∃ σ, Refines s σ ∧ ChunkedRel σ st
-- ANCHOR_END: RA

/-- A code chunk as a secure-messaging chunk. -/
-- ANCHOR: chunkOfCode
def chunkOfCode (c : encoding.Chunk) : ℕ × L2.Sym := (c.index.val, c.data)
-- ANCHOR_END: chunkOfCode

/-- Whether the payloads have corresponding constructors and equal chunk indices and data, with
`Ct1Ack true` corresponding to `ct1Ack` and `Ct1Ack false` to `none`. -/
-- ANCHOR: PayloadRel
def PayloadRel : MessagePayload → SPQR.Chunked.Payload L2.Sym → Prop
  | .None, .none => True
  | .Ct1Ack false, .none => True
  | .Hdr c, .hdr x => x = chunkOfCode c
  | .Ek c, .ek x => x = chunkOfCode c
  | .EkCt1Ack c, .ekCt1Ack x => x = chunkOfCode c
  | .Ct1Ack true, .ct1Ack => True
  | .Ct1 c, .ct1 x => x = chunkOfCode c
  | .Ct2 c, .ct2 x => x = chunkOfCode c
  | _, _ => False
-- ANCHOR_END: PayloadRel

/-- The relation of messages: equal epochs and corresponding payloads. -/
-- ANCHOR: RM
def RM (m : Message) (m' : SPQR.Chunked.Message L2.Sym) : Prop :=
  m.epoch.val = m'.epoch ∧ PayloadRel m.payload m'.payload
-- ANCHOR_END: RM

end SpqrBridge
