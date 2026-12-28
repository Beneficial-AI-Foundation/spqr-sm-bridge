/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.GameInvSteps
import SpqrBridge.Obligations.Obligations
import SpqrBridge.Relation.ChunkedSendAll
import SpqrBridge.Transfer.BudgetedPotential
import SpqrBridge.Transfer.PotentialTransferSPQR

/-!
# Correctness of the extracted SPQR code

Let:

* `codeScheme sampleInitKey` be the SCKA scheme of the extracted Rust state machine `States`,
  with initial keys sampled by `sampleInitKey` and each `fill_bytes` call answered with uniform
  bytes;
* `G(adv) := correctnessExp (codeScheme sampleInitKey) adv` be its correctness game for an
  adversary `adv`;
* `ε := codeKem.correctnessError ProbCompRuntime.probComp` be the correctness error of the code's
  ML-KEM-768.

The game is the SCKA correctness game of secure-messaging, as in `SPQR.correctness_error_le`.

## Main results

If `adv` makes at most `q` send queries and `q + 2 < 2⁶⁴`, then

* `code_correctness_error_le`: `1 - Pr[G(adv) = true] ≤ q · ε`.

## Proof

`correctness_error_le_of_budgeted_transfer` applies with `S₁ = codeScheme sampleInitKey` and
`S₂ = smScheme sampleInitKey`, the SPQR scheme of secure-messaging over `codeParams`:

* `S₂` meets the premises of the potential method with the invariant `smInv` and the potential
  of `SPQR.correctness_error_le`, by `spqr_potential_ge_one`, `spqr_potential_init` and
  `L2.polyStreamDecoder_sound` for the four decoders;
* `codeBudgetedObligations`: the two schemes meet `BudgetedTransferObligations` with the code
  invariant `CodeGameInv`, the relations `RA` and `RM`, and the budget `2⁶⁴ - 2`. The sends and
  receives follow from `send_chunked` and `receive_chunked` with `bridgeObligations`, and
  `CodeGameInv` gives their reachability and epoch premises (`reachParty_of_codeGameInv`,
  `reachRecv_of_codeGameInv`, `codeGameInv_epochs`).

## References

The code is the Lean extraction of Signal's SparsePostQuantumRatchet at release v1.6.0, in
SparsePostQuantumRatchet-verify at commit `d6464b8`. The correctness game follows Definition 3.1
of:

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open SCKAScheme

/-- The Braid correctness invariant for `ik` on the translated game state, and the SPQR invariant
`SPQR.Ct1AckInv` on `ct1Ack` messages. -/
abbrev smInv (ik : InitKey) (s : GameState SMState SMState (B 32) (SPQR.Chunked.Message L2.Sym)) :
    Prop :=
  Braid.CorrectnessInv codeAuth ik (SPQR.GameState.toBraid s) ∧ SPQR.Ct1AckInv s

/-- If `CodeGameInv s`, then both party states satisfy `ReachParty` with `s.nA + s.nB` sends. -/
theorem reachParty_of_codeGameInv {s : GameState States States (B 32) Message}
    (h : CodeGameInv s) : ReachParty s.stA (s.nA + s.nB) ∧ ReachParty s.stB (s.nA + s.nB) := by
  obtain ⟨mA, mB, hr, -, -⟩ := h
  exact ⟨⟨_, _, mA, mB, hr, Or.inl rfl⟩, ⟨_, _, mA, mB, hr, Or.inr rfl⟩⟩

/-- If `CodeGameInv s`, then every message `ρ` recorded in the transit array of one party satisfies
`ReachRecv` with the state of the other party and `s.nA + s.nB` sends. -/
theorem reachRecv_of_codeGameInv {s : GameState States States (B 32) Message}
    (h : CodeGameInv s) {n tsnd : ℕ} {ρ : Message} :
    (s.msgB n = some (ρ, tsnd) → ReachRecv s.stA ρ (s.nA + s.nB)) ∧
      (s.msgA n = some (ρ, tsnd) → ReachRecv s.stB ρ (s.nA + s.nB)) := by
  obtain ⟨mA, mB, hr, hA, hB⟩ := h
  exact ⟨fun hm => ⟨_, _, mA, mB, hr, .inl ⟨rfl, mem_of_recorded hB hm⟩⟩,
    fun hm => ⟨_, _, mA, mB, hr, .inr ⟨rfl, mem_of_recorded hA hm⟩⟩⟩

/-- `codeScheme sampleInitKey` and `smScheme sampleInitKey` meet `BudgetedTransferObligations`
with the invariants `smInv` and `CodeGameInv`, the relations `RA` and `RM`, and the budget
`2⁶⁴ - 2`. -/
theorem codeBudgetedObligations (sampleInitKey : ProbComp InitKey) :
    BudgetedTransferObligations (codeScheme sampleInitKey) (smScheme sampleInitKey) smInv
      CodeGameInv RA RA RM (2 ^ 64 - 2) where
  init ik hik stA hA stB hB' := by
    simp only [codeScheme, mem_support_pure_iff] at hA hB'
    subst hA hB'
    exact ⟨codeGameInv_init ik, ik, hik, _, (mem_support_pure_iff _ _).mpr rfl, _,
      (mem_support_pure_iff _ _).mpr rfl, ra_initA ik, ra_initB ik⟩
  pres := codeGameInv_pres sampleInitKey
  sendA _ s₁ s₂ _ hinv hbud hrel _ := by
    have he := (codeGameInv_epochs s₁ hinv).1
    exact send_chunked bridgeObligations sampleInitKey s₁.stA _ s₂.stA (reachParty_of_codeGameInv hinv).1
      (by omega) hrel.stA
  sendB _ s₁ s₂ _ hinv hbud hrel _ := by
    have he := (codeGameInv_epochs s₁ hinv).2.1
    exact send_chunked bridgeObligations sampleInitKey s₁.stB _ s₂.stB (reachParty_of_codeGameInv hinv).2
      (by omega) hrel.stB
  recvA _ s₁ s₂ n tsnd ρ₁ ρ₂ _ hinv hbud hrel _ h₁ _ hρ := by
    have he := (codeGameInv_epochs s₁ hinv).2.2 n ρ₁ tsnd (Or.inr h₁)
    exact receive_chunked bridgeObligations s₁.stA _ s₂.stA ρ₁ ρ₂ ((reachRecv_of_codeGameInv hinv).1 h₁)
      (by omega) hrel.stA hρ
  recvB _ s₁ s₂ n tsnd ρ₁ ρ₂ _ hinv hbud hrel _ h₁ _ hρ := by
    have he := (codeGameInv_epochs s₁ hinv).2.2 n ρ₁ tsnd (Or.inl h₁)
    exact receive_chunked bridgeObligations s₁.stB _ s₂.stB ρ₁ ρ₂ ((reachRecv_of_codeGameInv hinv).2 h₁)
      (by omega) hrel.stB hρ

/-- If `adv` makes at most `q` send queries and `q + 2 < 2⁶⁴`, then
`1 - Pr[correctnessExp (codeScheme sampleInitKey) adv = true] ≤ q · ε`, with `ε` the correctness
error of `codeKem`. -/
-- ANCHOR: code_correctness_error_le
theorem code_correctness_error_le (sampleInitKey : ProbComp InitKey)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (codeScheme sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
-- ANCHOR_END: code_correctness_error_le
    := by
  have hHdr := L2.polyStreamDecoder_sound 3 (by decide) (by decide) hdrCodec
  have hEk := L2.polyStreamDecoder_sound 36 (by decide) (by decide) ekCodec
  have hCt1 := L2.polyStreamDecoder_sound 30 (by decide) (by decide) ct1Codec
  have hCt2 := L2.polyStreamDecoder_sound 5 (by decide) (by decide) ct2Codec
  refine correctness_error_le_of_budgeted_transfer (codeScheme sampleInitKey)
    (smScheme sampleInitKey) smInv
    (fun s => Braid.failurePotential (SPQR.GameState.toBraid s)) _
    (spqr_potential_ge_one codeParams) (spqr_potential_init codeParams codeAuth sampleInitKey)
    (SPQR.correctnessImpl_preserves_correctnessInv (P := codeParams) codeAuth
      sampleInitKey hHdr hEk hCt1 hCt2)
    (fun ik t s hs => SPQR.wp_failurePotential_query_le (P := codeParams) codeAuth
      sampleInitKey hHdr hEk hCt1 hCt2 ik t s hs.1 hs.2)
    CodeGameInv RA RA RM (2 ^ 64 - 2) (codeBudgetedObligations sampleInitKey) adv q hq
    (by omega)

#print axioms code_correctness_error_le

end SpqrBridge
