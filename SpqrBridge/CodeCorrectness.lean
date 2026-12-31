/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.GameInvSteps
import SpqrBridge.Obligations.Obligations
import SpqrBridge.Relation.ChunkedRecvAll
import SpqrBridge.Relation.ChunkedSendAll
import SecureMessaging.SCKA.SPQR.Correctness.Transfer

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

`SPQR.correctness_error_le_of_budgeted_transfer` of secure-messaging applies with
`S₁ = codeScheme sampleInitKey` and `smScheme sampleInitKey = SPQR.scheme codeParams codeAuth
sampleInitKey`. It needs soundness of the four stream decoders, from `L2.polyStreamDecoder_sound`,
and `codeBudgetedObligations`: the two schemes meet `BudgetedTransferObligations` with the
relations `RA` and `RM` and the budget `2⁶⁴ - 2`. The sends and receives follow from
`send_chunked` and `receive_chunked` with `bridgeObligations`. Every reachable game state of the
code satisfies `CodeGameInv` (`codeGameInv_of_reachable`), which gives their reachability and
epoch premises (`reachParty_of_codeGameInv`, `reachRecv_of_codeGameInv`, `codeGameInv_epochs`).

## References

The code is the Lean extraction of Signal's SparsePostQuantumRatchet at release v1.6.0, in
SparsePostQuantumRatchet-verify at commit `d9b15d0`. The correctness game follows Definition 3.1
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

/-- Every game state of `codeScheme sampleInitKey` that the correctness game can reach satisfies
`CodeGameInv`. -/
theorem codeGameInv_of_reachable {sampleInitKey : ProbComp InitKey}
    {s : GameState States States (B 32) Message} (hs : Reachable (codeScheme sampleInitKey) s) :
    CodeGameInv s := by
  refine hs.invariant (fun u hu => ?_) (codeGameInv_pres sampleInitKey)
  obtain ⟨ik, -, a, ha, b, hb, rfl⟩ := (mem_support_initDist _).1 hu
  simp only [codeScheme, mem_support_pure_iff] at ha hb
  subst ha hb
  exact codeGameInv_init ik

/-- `codeScheme sampleInitKey` and `smScheme sampleInitKey` meet `BudgetedTransferObligations`
with the relations `RA` and `RM` and the budget `2⁶⁴ - 2`. -/
theorem codeBudgetedObligations (sampleInitKey : ProbComp InitKey) :
    BudgetedTransferObligations (codeScheme sampleInitKey) (smScheme sampleInitKey)
      RA RA RM (2 ^ 64 - 2) where
  init ik hik stA hA stB hB' := by
    simp only [codeScheme, mem_support_pure_iff] at hA hB'
    subst hA hB'
    exact ⟨ik, hik, _, (mem_support_pure_iff _ _).mpr rfl, _,
      (mem_support_pure_iff _ _).mpr rfl, ra_initA ik, ra_initB ik⟩
  sendA s₁ s₂ _ hreach hbud hrel _ := by
    have hinv := codeGameInv_of_reachable hreach
    have he := (codeGameInv_epochs s₁ hinv).1
    exact send_chunked bridgeObligations sampleInitKey s₁.stA _ s₂.stA
      (reachParty_of_codeGameInv hinv).1 (by omega) hrel.stA
  sendB s₁ s₂ _ hreach hbud hrel _ := by
    have hinv := codeGameInv_of_reachable hreach
    have he := (codeGameInv_epochs s₁ hinv).2.1
    exact send_chunked bridgeObligations sampleInitKey s₁.stB _ s₂.stB
      (reachParty_of_codeGameInv hinv).2 (by omega) hrel.stB
  recvA s₁ s₂ n tsnd ρ₁ ρ₂ _ hreach hbud hrel _ h₁ _ hρ := by
    have hinv := codeGameInv_of_reachable hreach
    have he := (codeGameInv_epochs s₁ hinv).2.2 n ρ₁ tsnd (Or.inr h₁)
    exact receive_chunked bridgeObligations s₁.stA _ s₂.stA ρ₁ ρ₂
      ((reachRecv_of_codeGameInv hinv).1 h₁) (by omega) hrel.stA hρ
  recvB s₁ s₂ n tsnd ρ₁ ρ₂ _ hreach hbud hrel _ h₁ _ hρ := by
    have hinv := codeGameInv_of_reachable hreach
    have he := (codeGameInv_epochs s₁ hinv).2.2 n ρ₁ tsnd (Or.inl h₁)
    exact receive_chunked bridgeObligations s₁.stB _ s₂.stB ρ₁ ρ₂
      ((reachRecv_of_codeGameInv hinv).2 h₁) (by omega) hrel.stB hρ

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
    :=
  SPQR.correctness_error_le_of_budgeted_transfer codeParams codeAuth sampleInitKey
    (L2.polyStreamDecoder_sound 3 (by decide) (by decide) hdrCodec)
    (L2.polyStreamDecoder_sound 36 (by decide) (by decide) ekCodec)
    (L2.polyStreamDecoder_sound 30 (by decide) (by decide) ct1Codec)
    (L2.polyStreamDecoder_sound 5 (by decide) (by decide) ct2Codec)
    (codeScheme sampleInitKey) RA RA RM (2 ^ 64 - 2) (codeBudgetedObligations sampleInitKey)
    adv q hq (by omega)

#print axioms code_correctness_error_le

end SpqrBridge
