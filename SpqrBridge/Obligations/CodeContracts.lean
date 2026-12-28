/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.CodeParams
import SpqrBridge.Code.GameInvSteps
import SpqrBridge.ErasureCode.PolyDecoderSound
import SpqrBridge.Obligations.CodeBound

/-!
# Contracts between the total definitions and the code

The primitives `codePrims` and the parameters `codeParams` are total: `fit n l` reads a byte list
`l` as `n` bytes, and `pick p` chooses a value that satisfies `p` if there is one. This file
relates them, and the code game, to the extracted code:

* primitives: the lengths on which `fit` is the identity, and the agreement of each total
  primitive with the code;
* game invariant: `CodeGameInv` holds initially, every query keeps it, and it bounds the epochs;
* refinement: every reachable party state refines a `BraidModel` state, the code ignores a message
  of an earlier epoch, and `recv_complete` with a bound on the state epoch implies `recv_complete`
  with a bound on the message epoch;
* decoder: if `K ≤ 2¹⁶` and `L2.Inv (codec.ser p) d`, then `L2.polyStreamDecoder` parses with
  `codec` the optional bytes that the code's `decoded_message d` returns. If also `0 < K`, adding
  any encoded chunk of `p` gives the same state as the code's `add_chunk`.
-/
namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open SCKAScheme

/-! ## Primitives -/

/-- Key generation returns a 2400-byte `dk`, a 64-byte header and a 1152-byte vector. -/
theorem keyGen_lengths (r : Bytes) :
    (codePrims.keyGen r).1.length = 2400 ∧ (codePrims.keyGen r).2.1.length = 64 ∧
      (codePrims.keyGen r).2.2.length = 1152 := by
  exact fipsKeyGen_lengths r

/-- On a 64-byte header, `Encaps1` returns a 2080-byte state, a 960-byte `ct1` and a 32-byte
shared secret. -/
theorem encaps1_lengths (hdr r : Bytes) (h : hdr.length = 64) :
    (codePrims.encaps1 hdr r).1.length = 2080 ∧ (codePrims.encaps1 hdr r).2.1.length = 960 ∧
      (codePrims.encaps1 hdr r).2.2.length = 32 := by
  exact fipsEncaps1_lengths hdr r (by omega)

/-- Where the code's `encaps2` succeeds, `codePrims.encaps2` with any header is its result, of
128 bytes. -/
theorem encaps2_agree (ek es ct2 : alloc.vec.Vec Std.U8) (hdr : Bytes)
    (h : incremental_mlkem768.encaps2 ek es = ok ct2) :
    codePrims.encaps2 es.val hdr ek.val = ct2.val ∧ ct2.length = 128 := by
  exact ⟨codePrims_seededAgrees.encaps2 ek es ct2 hdr h, encaps2_ok_length ek es ct2 h⟩

/-- If `ek.length = 1152` and `es.length = 2080`, then `incremental_mlkem768.encaps2 ek es = ok ct2`
for some `ct2`. -/
theorem encaps2_ok (ek es : alloc.vec.Vec Std.U8) (hek : ek.length = 1152)
    (hes : es.length = 2080) : ∃ ct2, incremental_mlkem768.encaps2 ek es = ok ct2 := by
  exact exists_ok_of_spec (incremental_mlkem768.encaps2_spec ek es hek hes)

/-- Where the code's `decaps` succeeds, `codePrims.decaps` is its result, of 32 bytes. -/
theorem decaps_agree (dk ct1 ct2 ss : alloc.vec.Vec Std.U8)
    (h : incremental_mlkem768.decaps dk ct1 ct2 = ok ss) :
    codePrims.decaps dk.val ct1.val ct2.val = ss.val ∧ ss.length = 32 := by
  exact ⟨codePrims_seededAgrees.decaps dk ct1 ct2 ss h, decaps_ok_length dk ct1 ct2 ss h⟩

/-- On `u64` epochs, the total `KDF_OK` is the code's HKDF call. -/
theorem kdfOK_agree (k : B 32) (ep : Std.U64) :
    (kdfOKTotal k ep.val).1 = crypto.hkdf (List.replicate 32 0#u8) k.1
      (Spqr.V1.Unchunked.SendCt.sckaKeyLabel ++ (core.num.U64.to_be_bytes ep).val) 32 := by
  rw [kdfOKTotal, codePrims_seededAgrees.kdfOk k.1 ep]
  exact fit_of_length (crypto.hkdf_length _ _ _ _)

/-- If `k.length ≤ u32::MAX` and `d.length ≤ u32::MAX`, then `codePrims.mac k d` has 32 bytes. -/
theorem mac_length (k d : Bytes) (hk : k.length ≤ Std.U32.max) (hd : d.length ≤ Std.U32.max) :
    (codePrims.mac k d).length = 32 :=
  mac_length_u32 k d hk hd

/-! ## Game invariant -/

/-- The initial game state of the code satisfies `CodeGameInv`. -/
theorem codeGameInv_init (k : InitKey) :
    CodeGameInv (initGameState (initAState k) (initBState k)) :=
  codeGameInvRaw_init k

/-- Every query of the correctness game keeps `CodeGameInv`. -/
theorem codeGameInv_pres (sampleInitKey : ProbComp InitKey) :
    QueryImpl.PreservesInv (sckaCorrectnessImpl (codeScheme sampleInitKey)) CodeGameInv :=
  codeGameInvRaw_pres sampleInitKey

/-- If `CodeGameInv s`, then both state epochs are at most `s.nA + s.nB + 1`, and the epoch of
every recorded message is at most `s.nA + s.nB`. -/
-- ANCHOR: codeGameInv_epochs
theorem codeGameInv_epochs (s : GameState States States (B 32) Message) (h : CodeGameInv s) :
    s.stA.epochOf.val ≤ s.nA + s.nB + 1 ∧ s.stB.epochOf.val ≤ s.nA + s.nB + 1 ∧
      ∀ n m t, (s.msgA n = some (m, t) ∨ s.msgB n = some (m, t)) →
        m.epoch.val ≤ s.nA + s.nB
-- ANCHOR_END: codeGameInv_epochs
    :=
  codeGameInvRaw_epochs s h

/-! ## Refinement -/

/-- If `ReachParty s n`, then `Refines s σ` for some `σ`. -/
theorem reachParty_refines (s : States) (n : ℕ) (h : ReachParty s n) :
    ∃ σ, Refines s σ := by
  obtain ⟨P, hP⟩ := codeAgrees_exists
  obtain ⟨sA, sB, mA, mB, hr, hs⟩ := h
  suffices hAB : (∃ σ, Refines sA σ) ∧ ∃ σ, Refines sB σ by
    rcases hs with rfl | rfl
    exacts [hAB.1, hAB.2]
  have hsend : ∀ (s : States) (buf : Slice Std.U8) (out : v1.chunked.states.Send),
      codeSend s buf = some out → (∃ σ, Refines s σ) → ∃ σ, Refines out.state σ := by
    rintro s buf out hout ⟨σ, hσ⟩
    obtain ⟨rng', hs'⟩ := codeSend_some hout
    obtain ⟨r, hr', -⟩ :=
      send_refines P hP (constRng buf) (constCrypto buf) s σ hσ () rng' out hs'
    exact ⟨_, hr'⟩
  have hrecv : ∀ (s : States) (msg : Message) (out : v1.chunked.states.Recv),
      codeRecv s msg = some out → (∃ σ, Refines s σ) → ∃ σ, Refines out.state σ := by
    rintro s msg out hout ⟨σ, hσ⟩
    obtain ⟨σ', -, hσ'⟩ := recv_refines P hP s σ hσ msg out (codeRecv_some hout)
    exact ⟨σ', hσ'⟩
  clear hs
  induction hr with
  | init k =>
    exact ⟨⟨_, (init_refines P hP k.1).1 _ (init_a_eq k)⟩,
      ⟨_, (init_refines P hP k.1).2 _ (init_b_eq k)⟩⟩
  | sendA buf out _ _ hout ih => exact ⟨hsend _ buf out hout ih.1, ih.2⟩
  | sendB buf out _ _ hout ih => exact ⟨ih.1, hsend _ buf out hout ih.2⟩
  | recvA m out _ _ hout ih => exact ⟨hrecv _ m out hout ih.1, ih.2⟩
  | recvB m out _ _ hout ih => exact ⟨ih.1, hrecv _ m out hout ih.2⟩

/-- If `msg.epoch < s.epochOf`, then `codeRecv s msg = some { key := none, state := s }`. -/
theorem codeRecv_stale (s : States) (msg : Message) (h : msg.epoch.val < s.epochOf.val) :
    codeRecv s msg = some { key := none, state := s } := by
  simp only [codeRecv, recv_of_lt s msg h]
  rfl

/-- Assume that for every `ReachRecv s msg n` with `s` refining `σ` and `σ.epoch + 1 < 2⁶⁴`,
acceptance by `BraidModel` implies acceptance by the code with a state that refines the new model
state and the corresponding key. Then the same implication holds with `msg.epoch.val + 1 < 2⁶⁴` in
place of the bound on `σ.epoch`. -/
theorem recv_complete_of_state_epoch
    (hok : ∀ (s : States) (n : ℕ) (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder
        encoding.polynomial.PolyDecoder) (msg : Message) (k : Option Key),
      ReachRecv s msg n → Refines s σ → σ.epoch + 1 < 2 ^ 64 →
        BraidModel.receive codePrims σ (absMsg msg) = some (σ', k) →
          ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k)
    (s : States) (n : ℕ) (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (msg : Message) (k : Option Key)
    (hreach : ReachRecv s msg n) (hσ : Refines s σ) (hep : msg.epoch.val + 1 < 2 ^ 64)
    (hm : BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)) :
    ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k := by
  -- A stale message gives the result with no bound, by `codeRecv_stale` and `recv_refines`.
  -- Otherwise `msg.epoch ≥ σ.epoch`, so the message bound gives the state bound.
  rcases Nat.lt_or_ge msg.epoch.val s.epochOf.val with hlt | hge
  · have hstale := codeRecv_stale s msg hlt
    obtain ⟨σ'', h1, h2⟩ := recv_refines codePrims codePrims_seededAgrees.toCodeAgrees s σ hσ
      msg _ (codeRecv_some hstale)
    rw [hm] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, Option.map_none] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨_, hstale, h2, rfl⟩
  · exact hok s n σ σ' msg k hreach hσ (by rw [hσ.epoch]; omega) hm

/-! ## Decoder -/

/-- Let `0 < K ≤ 2¹⁶` and `c = (L2.ecp K hK hKN codec).encode p i`. If `L2.Inv (codec.ser p) d`,
then the code's `add_chunk d (L2.toChunk c.1 c.2)` returns `ok d'` with `d' = addChunk d c` in
`L2.polyStreamDecoder`. -/
theorem polyStreamDecoder_addChunk_code {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (codec : L2.Codec M K) (d : (L2.polyStreamDecoder K hKN codec).D) (p : M) (i : ℕ)
    (hd : L2.Inv (codec.ser p) d) :
    ∃ d', encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.add_chunk d
        (L2.toChunk ((L2.ecp K hK hKN codec).encode p i).1 ((L2.ecp K hK hKN codec).encode p i).2) =
          ok d' ∧
      (L2.polyStreamDecoder K hKN codec).addChunk d ((L2.ecp K hK hKN codec).encode p i) = d' := by
  have hidx : ((L2.ecp K hK hKN codec).encode p i).1 < 2 ^ 16 := by
    simp only [ErasureCodePayload.encode, ErasureCodePayload.counterIndex, L2.ecp, L2.ec]
    exact Nat.mod_lt _ (by norm_num)
  obtain ⟨d', hd'⟩ :=
    L2.add_chunk_ok (codec.ser p) d hd _ hidx ((L2.ecp K hK hKN codec).encode p i).2
  refine ⟨d', hd', ?_⟩
  simp only [L2.polyStreamDecoder, hd']
  rfl

/-- If `K ≤ 2¹⁶` and `L2.Inv (codec.ser p) d`, then the code's `decoded_message d` returns `ok r`
with `decodedPayload d = r.bind fun v => codec.parse (L2.unflatten K v.val)` in
`L2.polyStreamDecoder`. -/
theorem polyStreamDecoder_decoded_code {M : Type} (K : ℕ) (hKN : K ≤ 2 ^ 16)
    (codec : L2.Codec M K) (d : (L2.polyStreamDecoder K hKN codec).D) (p : M)
    (hd : L2.Inv (codec.ser p) d) :
    ∃ r, encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.decoded_message d = ok r ∧
      (L2.polyStreamDecoder K hKN codec).decodedPayload d =
        r.bind fun v => codec.parse (L2.unflatten K v.val) := by
  obtain ⟨r, hr⟩ := L2.decoded_message_ok hKN (codec.ser p) d hd
  refine ⟨r, hr, ?_⟩
  simp only [L2.polyStreamDecoder, hr]
  rcases r with _ | v <;> rfl

end SpqrBridge
