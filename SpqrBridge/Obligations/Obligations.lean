/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Obligations.CodeContracts
import Spqr.Specs.Braid.StateMachine.StepTotality

/-!
# Proof of `BridgeObligations`

## Main results

* `bridgeObligations`: the extracted code meets `BridgeObligations`.

## Proof

The three fields follow from theorems of SparsePostQuantumRatchet-verify, with the primitives
`codePrims`, which satisfy `SeededAgrees` (`codePrims_seededAgrees`):

* `codeReach_shapeInv`: by `init_a_ok`, `init_b_ok`, `shapeInv_send` and `shapeInv_recv`, every
  state of a `CodeReach` run satisfies the shape invariant `ShapeInv`;
* `send_total`, `send_refines_bytes`: by `send_ok`, on a reachable state `s` with
  `s.epochOf.val + 1 < 2⁶⁴`, `send` with a buffer of length `sendLen s` succeeds, and if `s`
  refines `σ`, it takes the `BraidModel` send step;
* `recv_complete`: by `recv_ok` and `recv_complete_of_state_epoch`, if `ReachRecv s msg n`, `s`
  refines `σ`, `msg.epoch.val + 1 < 2⁶⁴` and `BraidModel` accepts `absMsg msg` in `σ`, then `recv`
  accepts `msg` with a state that refines the new model state and the same key.
-/
namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel

/-! ## The shape invariant on reachable states -/

/-- `initAState k` and `initBState k` satisfy `ShapeInv`. -/
theorem initState_shapeInv (k : InitKey) : ShapeInv (initAState k) ∧ ShapeInv (initBState k) := by
  obtain ⟨sa, hsa, ha, -⟩ := init_a_ok k.1 k.2
  obtain ⟨sb, hsb, hb, -⟩ := init_b_ok k.1 k.2
  rw [init_a_eq k, Result.ok.injEq] at hsa
  rw [init_b_eq k, Result.ok.injEq] at hsb
  exact ⟨hsa ▸ ha, hsb ▸ hb⟩

/-- If `CodeReach sA sB mA mB n`, then `sA` and `sB` satisfy `ShapeInv`. -/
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

/-- If `ReachParty s n`, then `ShapeInv s`. -/
theorem reachParty_shapeInv {s : States} {n : ℕ} (h : ReachParty s n) : ShapeInv s := by
  obtain ⟨sA, sB, mA, mB, hr, rfl | rfl⟩ := h
  exacts [(codeReach_shapeInv hr).1, (codeReach_shapeInv hr).2]

/-- If `ReachRecv s msg n`, then `ShapeInv s`. -/
theorem reachRecv_shapeInv {s : States} {msg : Message} {n : ℕ} (h : ReachRecv s msg n) :
    ShapeInv s := by
  obtain ⟨sA, sB, mA, mB, hr, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  exacts [(codeReach_shapeInv hr).1, (codeReach_shapeInv hr).2]

/-! ## The three fields -/

/-- Let `(σ', m, k) = BraidModel.send codePrims σ buf.val`. If `s` satisfies `ShapeInv`,
refines `σ` and `buf.length = sendLen s`, then `codeSend s buf = some out` for some `out`
with `Refines out.state σ'`, `absMsg out.msg = m` and `out.key.map absKey = k`. -/
theorem codeSend_ok (s : States) (σ : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (buf : Slice Std.U8) (hs : ShapeInv s)
    (hσ : Refines s σ) (hbuf : buf.length = sendLen s) :
    ∃ out, codeSend s buf = some out ∧
      Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
      absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
      out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2 := by
  obtain ⟨out, hsend, hrest⟩ := send_ok codePrims codePrims_seededAgrees s σ hs hσ buf hbuf
  exact ⟨out, (codeSend_eq_some_iff s buf out).mpr ⟨(), hsend⟩, hrest⟩

/-- If `ReachParty s n`, `s.epochOf.val + 1 < 2⁶⁴` and `buf` has length `sendLen s`, then
`codeSend s buf = some out` for some `out`. -/
-- ANCHOR: send_total
theorem send_total (s : States) (n : ℕ) (buf : Slice Std.U8) (hreach : ReachParty s n)
    (_hep : s.epochOf.val + 1 < 2 ^ 64) (hbuf : buf.length = sendLen s) :
    ∃ out, codeSend s buf = some out
-- ANCHOR_END: send_total
    := by
  obtain ⟨σ, hσ⟩ := reachParty_refines s n hreach
  obtain ⟨out, hout, -⟩ := codeSend_ok s σ buf (reachParty_shapeInv hreach) hσ hbuf
  exact ⟨out, hout⟩

/-- Let `(σ', m, k) = BraidModel.send codePrims σ buf.val`. If `ReachParty s n`,
`s.epochOf.val + 1 < 2⁶⁴`, `buf.length = sendLen s`, `Refines s σ` and
`codeSend s buf = some out`, then `Refines out.state σ'`, `absMsg out.msg = m` and
`out.key.map absKey = k`. -/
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

/-- If `ReachRecv s msg n`, `s` refines `σ`, `msg.epoch.val + 1 < 2⁶⁴` and
`BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)`, then `codeRecv s msg = some out`
for some `out` whose state refines `σ'` and whose key maps to `k`. -/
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

/-- The extracted code meets `BridgeObligations`. -/
theorem bridgeObligations : BridgeObligations :=
  ⟨send_total, recv_complete, send_refines_bytes⟩

end SpqrBridge

#print axioms SpqrBridge.bridgeObligations
