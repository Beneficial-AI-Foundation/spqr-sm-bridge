/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.EpochBound
import SpqrBridge.Obligations.CodeBound

/-!
# Reachable code states as refinements of `BraidModel` states

* `reachParty_refines`: every reachable party state refines a `BraidModel` state.
* `codeRecv_stale`: the code ignores a message of an earlier epoch.
* `recv_complete_of_state_epoch`: `recv_complete` with a bound on the state epoch implies
  `recv_complete` with a bound on the message epoch.
-/
namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open SCKAScheme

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

end SpqrBridge
