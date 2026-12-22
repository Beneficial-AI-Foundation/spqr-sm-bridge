/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Obligations.CodeContracts
import Spqr.Specs.Braid.StateMachine.StepTotality

/-!
# Proofs of the three fields of `BridgeObligations`

The fields follow from theorems of SparsePostQuantumRatchet-verify:

* `send_ok` (#847): on a state with `ShapeInv` that refines `σ`, `send` with the constant
  generator for a buffer of length `sendLen s` succeeds, and takes the `BraidModel` step with
  that buffer as randomness. It gives `send_total` and `send_refines_bytes`.
* `recv_ok` (#847): on such a state, if `σ.epoch + 1` fits in a `u64` and `BraidModel` accepts
  a message, then `recv` accepts it, with a refining state and the same key. With
  `recv_complete_of_state_epoch`, it gives `recv_complete`.
* `init_a_ok`, `init_b_ok`, `shapeInv_send` and `shapeInv_recv` (#831): `ShapeInv` holds on the
  initial states and every successful step keeps it. So every state of a `CodeReach` run has
  `ShapeInv` (`codeReach_shapeInv`).

The primitive instance is `codePrims`, which satisfies the upstream `SeededAgrees`
(`codePrims_seededAgrees`).
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel

/-! ## The shape invariant on reachable states -/

/-- Let `k : InitKey`. Then `initAState k` and `initBState k` satisfy `ShapeInv`. -/
theorem initState_shapeInv (k : InitKey) : ShapeInv (initAState k) ∧ ShapeInv (initBState k) := by
  obtain ⟨sa, hsa, ha, -⟩ := init_a_ok k.1 k.2
  obtain ⟨sb, hsb, hb, -⟩ := init_b_ok k.1 k.2
  rw [init_a_eq k, Result.ok.injEq] at hsa
  rw [init_b_eq k, Result.ok.injEq] at hsb
  exact ⟨hsa ▸ ha, hsb ▸ hb⟩

/-- Let `CodeReach sA sB mA mB n`. Then `sA` and `sB` satisfy `ShapeInv`. -/
theorem codeReach_shapeInv {sA sB : States} {mA mB : List Message} {n : ℕ}
    (h : CodeReach sA sB mA mB n) : ShapeInv sA ∧ ShapeInv sB := by
  have hsend : ∀ (s : States) (buf : Slice Std.U8) (out : v1.chunked.states.Send),
      codeSend s buf = some out → ShapeInv s → ShapeInv out.state := by
    intro s buf out hout hs
    obtain ⟨r, hr⟩ := codeSend_some hout
    exact shapeInv_send (constRng buf) (constCrypto buf) s hs () r out hr
  have hrecv : ∀ (s : States) (msg : Message) (out : v1.chunked.states.Recv),
      codeRecv s msg = some out → ShapeInv s → ShapeInv out.state :=
    fun s msg out hout hs => shapeInv_recv s hs msg out (codeRecv_some hout)
  induction h with
  | init k => exact initState_shapeInv k
  | sendA buf out _ _ hout ih => exact ⟨hsend _ buf out hout ih.1, ih.2⟩
  | sendB buf out _ _ hout ih => exact ⟨ih.1, hsend _ buf out hout ih.2⟩
  | recvA m out _ _ hout ih => exact ⟨hrecv _ m out hout ih.1, ih.2⟩
  | recvB m out _ _ hout ih => exact ⟨ih.1, hrecv _ m out hout ih.2⟩

/-- Let `ReachParty s n`. Then `ShapeInv s`. -/
theorem reachParty_shapeInv {s : States} {n : ℕ} (h : ReachParty s n) : ShapeInv s := by
  obtain ⟨sA, sB, mA, mB, hr, rfl | rfl⟩ := h
  exacts [(codeReach_shapeInv hr).1, (codeReach_shapeInv hr).2]

/-- Let `ReachRecv s msg n`. Then `ShapeInv s`. -/
theorem reachRecv_shapeInv {s : States} {msg : Message} {n : ℕ} (h : ReachRecv s msg n) :
    ShapeInv s := by
  obtain ⟨sA, sB, mA, mB, hr, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  exacts [(codeReach_shapeInv hr).1, (codeReach_shapeInv hr).2]

/-! ## The three fields -/

/-- Let `s` satisfy `ShapeInv` and refine `σ`, and let `buf` have the length `sendLen s`. Then
`codeSend s buf = some out` for some `out` that matches the `BraidModel` send on `σ` with
randomness `buf`: its state refines the new model state, its message abstracts to the model's
message, and its key maps to the model's key. -/
theorem codeSend_ok (s : States) (σ : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (buf : Slice Std.U8) (hs : ShapeInv s)
    (hσ : Refines s σ) (hbuf : buf.length = sendLen s) :
    ∃ out, codeSend s buf = some out ∧
      Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
      absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
      out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2 := by
  obtain ⟨out, hsend, hrest⟩ := send_ok codePrims codePrims_seededAgrees s σ hs hσ buf hbuf
  exact ⟨out, (codeSend_eq_some_iff s buf out).mpr ⟨(), hsend⟩, hrest⟩

/-- Let `s` be the state of one party in a reachable run with `n` successful sends, with
`s.epochOf + 1 < 2⁶⁴`, and let `buf` have the length `sendLen s`. Then `codeSend s buf` is
defined. This is the field `send_total` of `BridgeObligations`. The proof does not use the
epoch hypothesis. The field carries it. -/
-- ANCHOR: send_total
theorem send_total (s : States) (n : ℕ) (buf : Slice Std.U8) (hreach : ReachParty s n)
    (_hep : s.epochOf.val + 1 < 2 ^ 64) (hbuf : buf.length = sendLen s) :
    ∃ out, codeSend s buf = some out
-- ANCHOR_END: send_total
    := by
  obtain ⟨σ, hσ⟩ := reachParty_refines s n hreach
  obtain ⟨out, hout, -⟩ := codeSend_ok s σ buf (reachParty_shapeInv hreach) hσ hbuf
  exact ⟨out, hout⟩

/-- Let `s` be the state of one party in a reachable run with `n` successful sends, with
`s.epochOf + 1 < 2⁶⁴`. Let `s` refine `σ`, and let `codeSend s buf = some out` for a buffer
`buf` of length `sendLen s`. Then `out` matches the `BraidModel` send on `σ` with randomness
`buf`: its state refines the new model state, its message abstracts to the model's message,
and its key maps to the model's key. This is the field `send_refines_bytes` of
`BridgeObligations`. The proof does not use the epoch hypothesis. The field carries it. -/
-- ANCHOR: send_refines_bytes
theorem send_refines_bytes (s : States) (n : ℕ)
    (σ : BraidModel.State encoding.polynomial.PolyEncoder encoding.polynomial.PolyDecoder)
    (buf : Slice Std.U8) (out : v1.chunked.states.Send) (hreach : ReachParty s n)
    (_hep : s.epochOf.val + 1 < 2 ^ 64) (hbuf : buf.length = sendLen s) (hσ : Refines s σ)
    (hout : codeSend s buf = some out) :
    Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
      absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
      out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2
-- ANCHOR_END: send_refines_bytes
    := by
  obtain ⟨out', hout', hrest⟩ := codeSend_ok s σ buf (reachParty_shapeInv hreach) hσ hbuf
  rw [hout, Option.some.injEq] at hout'
  exact hout' ▸ hrest

/-- Let `s` be the state of one party in a reachable run with `n` successful sends, and `msg` a
message that the other party sent in that run, with `msg.epoch + 1 < 2⁶⁴`. Let `s` refine `σ`,
and let `BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)`. Then
`codeRecv s msg = some out` for some `out` whose state refines `σ'` and whose key maps to `k`.
This is the field `recv_complete` of `BridgeObligations`. The upstream `recv_ok` bounds the
epoch of the state, not the epoch of the message. -/
-- ANCHOR: recv_complete
theorem recv_complete (s : States) (n : ℕ)
    (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder encoding.polynomial.PolyDecoder)
    (msg : Message) (k : Option Key) (hreach : ReachRecv s msg n) (hσ : Refines s σ)
    (hep : msg.epoch.val + 1 < 2 ^ 64)
    (hm : BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)) :
    ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k
-- ANCHOR_END: recv_complete
    := by
  refine recv_complete_of_state_epoch ?_ s n σ σ' msg k hreach hσ hep hm
  intro s n σ σ' msg k hreach hσ hep hm
  obtain ⟨out, hrecv, hrest⟩ := recv_ok codePrims codePrims_seededAgrees.toCodeAgrees s σ msg σ'
    k (reachRecv_shapeInv hreach) hσ (by simpa [U64.size, UScalar.size, U64.numBits] using hep) hm
  refine ⟨out, ?_, hrest⟩
  simp only [codeRecv, hrecv]
  rfl

/-- `BridgeObligations` holds: the extracted code meets `send_total`, `recv_complete` and
`send_refines_bytes`, with no hypothesis beyond those that each field carries. -/
-- ANCHOR: bridgeObligations
theorem bridgeObligations : BridgeObligations
-- ANCHOR_END: bridgeObligations
    :=
  ⟨send_total, recv_complete, send_refines_bytes⟩

end SpqrBridge

#print axioms SpqrBridge.bridgeObligations
