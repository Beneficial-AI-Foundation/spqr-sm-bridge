import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: from `BraidModel` to `SPQR.Chunked` -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Verso.Code.External
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "From `BraidModel` to `SPQR.Chunked`" =>
%%%
tag := "relation"
%%%

This chapter relates `BraidModel` to `SPQR.Chunked` and composes the relation with `Refines`. The
result is a relation `RA` of party states and a relation `RM` of messages. The step theorems
prove that the sends and the receives of the code and of `SPQR.Chunked` agree on related inputs.

::: bridgeRelationsFigure
:::

:::group "bridge_relation"
The relation between the code and `SPQR.Chunked`, and the step theorems.
:::

# The parameters of the code

The parameter record of `SPQR.Chunked` is built from the primitives of the code, so that both
machines compute with the same functions.

:::defTitle "bridge_code_params" "The secure-messaging parameters of the code"
:::

::::definition "bridge_code_params" (parent := "bridge_relation") (lean := "SpqrBridge.codePrims, SpqrBridge.keyGenOf, SpqrBridge.encaps1Of, SpqrBridge.codeKem, SpqrBridge.codeParams, SpqrBridge.codeAuth, SpqrBridge.smScheme") (uses := "bridge_decoder_def")
`codePrims` is a record of primitives that agrees with the extracted code. `codeKem` is the
incremental KEM of the code's ML-KEM-768 models: key generation reads 64 bytes (`keyGenOf`), the
first encapsulation stage reads 32 bytes (`encaps1Of`), and the rest is deterministic.

`codeParams` is the parameter record with fixed-length byte lists for keys, secrets and MACs,
the KEM `codeKem`, and the code's polynomial erasure code and decoder for the four streams, with
$`K = 3, 36, 30, 5` chunks. `codeAuth` is the authenticator of `BraidModel`, and
`smScheme sampleInitKey` is `SPQR.scheme codeParams codeAuth sampleInitKey`. So a send of
`SPQR.Chunked` samples 64 or 32 bytes, as the code does.

:::leanPillCaption "the KEM of the code"
:::

```anchor codeKem (project := ".") (module := SpqrBridge.CodeParams)
noncomputable abbrev codeKem : KEMScheme ProbComp (B 32) PK (B 2400) (B 960 × B 128) :=
  codeDet.toKEM
```

:::leanPillCaption "the parameter record"
:::

```anchor codeParams (project := ".") (module := SpqrBridge.CodeParams)
noncomputable def codeParams : SPQR.Parameters ProbComp where
  K := B 32
  PK := PK
  SK := B 2400
  C := B 960 × B 128
  det := codeDet
  EpochKey := B 32
  Mac := B 32
  Sym := L2.Sym
  kdfOK := kdfOKTotal
  ecpHdr := L2.ecp 3 (by decide) (by decide) hdrCodec
  ecpEk := L2.ecp 36 (by decide) (by decide) ekCodec
  ecpCt1 := L2.ecp 30 (by decide) (by decide) ct1Codec
  ecpCt2 := L2.ecp 5 (by decide) (by decide) ct2Codec
  decHdr := L2.polyStreamDecoder 3 (by decide) hdrCodec
  decEk := L2.polyStreamDecoder 36 (by decide) ekCodec
  decCt1 := L2.polyStreamDecoder 30 (by decide) ct1Codec
  decCt2 := L2.polyStreamDecoder 5 (by decide) ct2Codec
```
::::

# The erasure code of the code

The Rust decoder stores points as they arrive and skips some of them, so its state depends on the
arrival order. `SPQR.Chunked` is generic in its stream decoders and needs only soundness.

:::defTitle "bridge_decoder_def" "The Rust decoder as a stream decoder"
:::

::::definition "bridge_decoder_def" (parent := "bridge_relation") (lean := "SpqrBridge.L2.ec, SpqrBridge.L2.ecp, SpqrBridge.L2.Codec, SpqrBridge.L2.codePoly, SpqrBridge.L2.polyStreamDecoder, SpqrBridge.L2.Inv")
A payload of $`K` chunks of 32 bytes gives 16 *slot polynomials* over
$`\mathrm{GF}(2^{16})`, each of degree less than $`K` (`codePoly`). The chunk with index $`i`
holds the values of the 16 polynomials at the point $`i`. `ecp K cd` is the erasure-coded
payload scheme of one stream, for a codec `cd` between payloads and chunk lists.

`polyStreamDecoder K cd` is the code's `PolyDecoder` as a stream decoder. A failure of
`add_chunk` leaves the state unchanged, and a failure of `decoded_message` gives `none`.
`Inv msg d` holds if the decoder needs $`16K` points, its slots are sorted sets, and every point
of slot $`j` lies on the polynomial of slot $`j` for the payload chunks `msg`.

::: bridgeDecoderFigure
:::

:::leanPillCaption "decoder invariant"
:::

```anchor Inv (project := ".") (module := SpqrBridge.PolyCodec)
def Inv {K : ℕ} (msg : Fin K → Sym) (d : PolyDecoder) : Prop :=
  d.pts_needed.val = 16 * K ∧ PolyDecoder.PointsValid d.pts ∧
    ∀ s < 16, ∀ pt ∈ (d.pts.val[s]!).val, pt.y.toGF216 = (codePoly msg s).eval pt.x.toGF216
```
::::

:::defTitle "bridge_decoder_sound" "The Rust decoder is sound"
:::

::::theorem "bridge_decoder_sound" (parent := "bridge_relation") (lean := "SpqrBridge.L2.polyStreamDecoder_sound") (uses := "bridge_decoder_def")
Let $`0 < K \le 2^{16}`, and let `cd` be a codec. Then `polyStreamDecoder K cd` is sound for
`ecp K cd`.

:::leanPillCaption "soundness of the Rust decoder"
:::

```anchor polyStreamDecoder_sound (project := ".") (module := SpqrBridge.PolyDecoderSound)
theorem polyStreamDecoder_sound {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (cd : Codec M K) :
    (polyStreamDecoder K hKN cd).Sound (ecp K hK hKN cd)
```
::::

:::proof "bridge_decoder_sound"
The empty decoder satisfies `Inv (cd.ser p)`, and `add_chunk` keeps it on honest chunks. A
decoder that decodes holds $`K` points with distinct $`x` in each slot, which fix the polynomial
by Lagrange interpolation. So the decoded value is $`p`. `StreamDecoder.Sound.of_inv` concludes.
:::

:::defTitle "bridge_next_chunk_wrap" "The encoder counter wraps"
:::

::::theorem "bridge_next_chunk_wrap" (parent := "bridge_relation") (lean := "SpqrBridge.next_chunk_wrap") (uses := "bridge_decoder_def")
Let $`K \in \{3, 5, 30, 36\}`. Let the code encoder `enc` hold the chunks of the payload $`p`,
with stored counter $`n \bmod 2^{32}`. Then `next_chunk enc` succeeds, it emits the chunk that
`ecp K cd` assigns to $`p` at index $`n`, the encoder still holds $`p`, and its counter is
$`(n + 1) \bmod 2^{32}`.

:::leanPillCaption "encoder step"
:::

```anchor next_chunk_wrap (project := ".") (module := SpqrBridge.NextChunkWrap)
theorem next_chunk_wrap : ∀ {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (cd : L2.Codec M K) (p : M) (n : ℕ) (enc : encoding.polynomial.PolyEncoder),
    (K = 3 ∨ K = 5 ∨ K = 30 ∨ K = 36) → L2.EncInv (cd.ser p) enc → enc.idx.val = n % 2 ^ 32 →
      ∃ c enc', encoding.polynomial.PolyEncoder.Insts.SpqrEncodingEncoder.next_chunk enc =
          ok (c, enc') ∧
        (c.index.val, c.data) = (L2.ecp K hK hKN cd).encode p n ∧
        L2.EncInv (cd.ser p) enc' ∧ enc'.idx.val = (n + 1) % 2 ^ 32
```
::::

:::proof "bridge_next_chunk_wrap"
`next_chunk` emits the chunk of index $`\mathit{idx} \bmod 2^{16}` and stores
$`(\mathit{idx} + 1) \bmod 2^{32}` (`next_chunk_inv_wrap`). `ecp` uses the same index modulo
$`2^{16}`, so the code's `u32` counter and the natural-number counter of `SPQR.Chunked` emit the
same chunks. No bound on the counter is needed.
:::

# The relations

:::defTitle "bridge_chunked_rel" "Relation `ChunkedRel`"
:::

::::definition "bridge_chunked_rel" (parent := "bridge_relation") (lean := "SpqrBridge.BState, SpqrBridge.SMState, SpqrBridge.DecWF, SpqrBridge.EncRel, SpqrBridge.SameState, SpqrBridge.ChunkedRel") (uses := "bridge_braid_model, bridge_code_params, bridge_decoder_def")
`ChunkedRel σ st` relates a `BraidModel` state $`\sigma` to an `SPQR.Chunked` state `st` over
`codeParams`. It holds if and only if the MAC key of $`\sigma` has 32 bytes and `SameState σ st`:

* $`\sigma` and `st` are the same of the eleven states, with equal epochs and authenticators,
* each byte field of $`\sigma` is the byte list of the typed value in `st`,
* the decoders are equal and well formed (`DecWF K`: $`16K` points needed, sorted slots),
* each encoder of $`\sigma` holds the payload of the encoder of `st`, with the counter modulo
  $`2^{32}` (`EncRel`).

:::leanPillCaption "the relation"
:::

```anchor ChunkedRel (project := ".") (module := SpqrBridge.ChunkedRel)
def ChunkedRel (σ : BState) (st : SMState) : Prop :=
  (authOf σ).macKey.length = 32 ∧ SameState σ st
```

```anchor SameState (project := ".") (module := SpqrBridge.ChunkedRel)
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
```
::::

:::defTitle "bridge_ra" "Relation `RA` of party states"
:::

::::definition "bridge_ra" (parent := "bridge_relation") (lean := "SpqrBridge.RA") (uses := "bridge_refines, bridge_chunked_rel")
`RA s st` holds if a `BraidModel` state lies between the code state `s` and the `SPQR.Chunked`
state `st`:
$$`RA\;s\;\mathit{st} \iff \exists \sigma,\ \mathsf{Refines}\ s\ \sigma \wedge \mathsf{ChunkedRel}\ \sigma\ \mathit{st}.`
Both parties use `RA`.

:::leanPillCaption "the composed relation"
:::

```anchor RA (project := ".") (module := SpqrBridge.ChunkedRel)
def RA (s : States) (st : SMState) : Prop := ∃ σ, Refines s σ ∧ ChunkedRel σ st
```
::::

:::defTitle "bridge_rm" "Relation `RM` of messages"
:::

::::definition "bridge_rm" (parent := "bridge_relation") (lean := "SpqrBridge.chunkOfCode, SpqrBridge.PayloadRel, SpqrBridge.RM") (uses := "bridge_refines")
`RM m m'` holds if the code message `m` and the `SPQR.Chunked` message `m'` have equal epochs and
payloads that correspond by constructor, where a chunk `c` corresponds to `(c.index, c.data)`.
This is `absMsg` followed by the chunk map.

:::leanPillCaption "the message relation"
:::

```anchor RM (project := ".") (module := SpqrBridge.ChunkedRel)
def RM (m : Message) (m' : SPQR.Chunked.Message L2.Sym) : Prop :=
  m.epoch.val = m'.epoch ∧ PayloadRel m.payload m'.payload
```

```anchor chunkOfCode (project := ".") (module := SpqrBridge.ChunkedRel)
def chunkOfCode (c : encoding.Chunk) : ℕ × L2.Sym := (c.index.val, c.data)
```

```anchor PayloadRel (project := ".") (module := SpqrBridge.ChunkedRel)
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
```
::::

# The step theorems

The step theorems relate one query of the code to the same query of `SPQR.Chunked`, on states
that a run of the code reaches ({bpref "bridge_reach"}[]).

:::defTitle "bridge_init_rel" "Initial states are related"
:::

::::theorem "bridge_init_rel" (parent := "bridge_relation") (lean := "SpqrBridge.ra_initA, SpqrBridge.ra_initB") (uses := "bridge_ra, bridge_code_scheme, bridge_refinement_theorems")
For every `k : InitKey`, `RA (initAState k) (SPQR.Chunked.initA codeParams codeAuth k)` and
`RA (initBState k) (SPQR.Chunked.initB codeParams codeAuth k)`.

:::leanPillCaption "the initial states"
:::

```anchor ra_initA (project := ".") (module := SpqrBridge.ChunkedSendAll)
theorem ra_initA (k : InitKey) :
    RA (initAState k) (SPQR.Chunked.initA codeParams codeAuth k)
```

```anchor ra_initB (project := ".") (module := SpqrBridge.ChunkedSendAll)
theorem ra_initB (k : InitKey) :
    RA (initBState k) (SPQR.Chunked.initB codeParams codeAuth k)
```
::::

:::proof "bridge_init_rel"
`init_refines` gives the `BraidModel` states, whose fields are those of the `SPQR.Chunked`
initial states.
:::

:::defTitle "bridge_send_chunked" "The sends are coupled"
:::

::::theorem "bridge_send_chunked" (parent := "bridge_relation") (lean := "SpqrBridge.send_chunked") (uses := "bridge_ra, bridge_rm, bridge_uniform_send, bridge_code_params, bridge_obligations, bridge_send_total, bridge_send_refines_bytes, bridge_next_chunk_wrap, bridge_reach")
Assume `BridgeObligations`. Let `ReachParty s n`, let the epoch of `s` plus one be less than
$`2^{64}`, and let `RA s st`. Then
$$`\mathsf{RelTriple}\ (\mathsf{codeSendA}\ s)\ (\mathsf{smScheme.sendA}\ \mathit{st})\ (\mathsf{SendRel}\ RA\ RM).`
That is, both sends refuse, or both succeed with the same key and epoch, related messages and
related next states.

:::leanPillCaption "send coupling"
:::

```anchor send_chunked (project := ".") (module := SpqrBridge.ChunkedSendAll)
theorem send_chunked (hB : BridgeObligations) (sampleInitKey : ProbComp InitKey) (s : States)
    (n : ℕ) (st : SMState) (hreach : ReachParty s n) (hep : s.epochOf.val + 1 < 2 ^ 64)
    (hRA : RA s st) :
    RelTriple (codeSendA s) ((smScheme sampleInitKey).sendA st) (SendRel RA RM)
```
::::

:::proof "bridge_send_chunked"
Let $`\sigma` be the `BraidModel` state between `s` and `st`. All three read `sendLen s` bytes
(`sendLen_of_refines`, `seedLen_of_chunkedRel`).

* If `sendLen s` is 64 or 32, couple the two samples as the same bytes $`t`. On $`t`, the code
  succeeds (`send_total`) with the `BraidModel` step (`send_refines_bytes`), which agrees with the
  `SPQR.Chunked` step (`keysUnsampled_agree`, `headerReceived_agree`).
* If it is 0, both results are fixed, and `next_chunk_wrap` relates the emitted chunks.
:::

:::defTitle "bridge_receive_chunked" "The receives agree"
:::

::::theorem "bridge_receive_chunked" (parent := "bridge_relation") (lean := "SpqrBridge.receive_chunked") (uses := "bridge_ra, bridge_rm, bridge_obligations, bridge_recv_complete, bridge_decoder_sound, bridge_reach")
Assume `BridgeObligations`. Let `ReachRecv s msg n`, let the epoch of `msg` plus one be less than
$`2^{64}`, and let `RA s st` and `RM msg msg'`. Then
`RecvRel RA (recvStep s msg) (SPQR.recvSCKA codeParams codeAuth st msg')`. That is, if
`SPQR.Chunked` accepts `msg'`, then the code accepts `msg` with the same key and epoch and a
related next state.

:::leanPillCaption "receive agreement"
:::

```anchor receive_chunked (project := ".") (module := SpqrBridge.ChunkedRecvAll)
theorem receive_chunked (hB : BridgeObligations) (s : States) (n : ℕ) (st : SMState)
    (msg : Message) (msg' : SPQR.Chunked.Message L2.Sym) (hreach : ReachRecv s msg n)
    (hep : msg.epoch.val + 1 < 2 ^ 64) (hRA : RA s st) (hRM : RM msg msg') :
    RecvRel RA (recvStep s msg) (SPQR.recvSCKA codeParams codeAuth st msg')
```
::::

:::proof "bridge_receive_chunked"
If `SPQR.Chunked` accepts `msg'`, then `BraidModel` accepts `absMsg msg` with a related state
(`chunked_recv_braid`, one lemma for each arm). By `recv_complete`, the code accepts `msg` with a
refining state and the same key. `codeRecv_key_length` gives the 32-byte key.
:::
