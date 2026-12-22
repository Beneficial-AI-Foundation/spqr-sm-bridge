/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Obligations.Obligations
import SpqrBridge.Relation.ChunkedSendAll
import SpqrBridge.Transfer.PotentialTransferSPQR

/-!
# The code-level bound

`code_correctness_error_le` bounds the correctness error of the code's scheme:

```text
1 − Pr[correctnessExp (codeScheme sampleInitKey) adv = true] ≤ q · ε
```

Here `adv` makes at most `q` send queries, `q + 2 < 2⁶⁴`, and `ε` is the correctness error of
`codeKem`. The proof applies `correctness_error_le_of_budgeted_transfer` with `S₁` the code's
scheme and `S₂` the secure-messaging SPQR scheme over `codeParams`:

1. `S₂` meets the premises of the potential argument, with the invariant and potential of
   `SPQR.correctness_error_le`, as in `spqr_correctness_error_le_of_transfer`. Its decoders are
   sound by `L2.polyStreamDecoder_sound`.
2. The code-side invariant is `CodeGameInv`, with the send budget 2⁶⁴ − 2. Below the budget, the
   invariant gives the reachability and epoch headroom that `send_chunked` and
   `receive_chunked` need. It also gives that each delivered message was sent in the same run.
3. `send_chunked` and `receive_chunked` take `BridgeObligations`, and `bridgeObligations`
   proves it.
4. Both parties use the relation `RA`, and messages use `RM`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open SCKAScheme

/-- The invariant of `SPQR.correctness_error_le` over `codeParams`. -/
abbrev smInv (ik : InitKey) (s : GameState SMState SMState (B 32) (SPQR.Chunked.Message L2.Sym)) :
    Prop :=
  Braid.CorrectnessInv codeAuth ik (SPQR.GameState.toBraid s) ∧ SPQR.Ct1AckInv s

/-- Let `CodeGameInv s`. Then `ReachParty s.stA (s.nA + s.nB)` and
`ReachParty s.stB (s.nA + s.nB)`. -/
theorem reachParty_of_codeGameInv {s : GameState States States (B 32) Message}
    (h : CodeGameInv s) : ReachParty s.stA (s.nA + s.nB) ∧ ReachParty s.stB (s.nA + s.nB) := by
  obtain ⟨mA, mB, hr, -, -⟩ := h
  exact ⟨⟨_, _, mA, mB, hr, Or.inl rfl⟩, ⟨_, _, mA, mB, hr, Or.inr rfl⟩⟩

/-- Let `CodeGameInv s`. If `s.msgB n = some (ρ, tsnd)`, then `ReachRecv s.stA ρ (s.nA + s.nB)`.
If `s.msgA n = some (ρ, tsnd)`, then `ReachRecv s.stB ρ (s.nA + s.nB)`. -/
theorem reachRecv_of_codeGameInv {s : GameState States States (B 32) Message}
    (h : CodeGameInv s) {n tsnd : ℕ} {ρ : Message} :
    (s.msgB n = some (ρ, tsnd) → ReachRecv s.stA ρ (s.nA + s.nB)) ∧
      (s.msgA n = some (ρ, tsnd) → ReachRecv s.stB ρ (s.nA + s.nB)) := by
  obtain ⟨mA, mB, hr, hA, hB⟩ := h
  exact ⟨fun hm => ⟨_, _, mA, mB, hr, .inl ⟨rfl, mem_of_recorded hB hm⟩⟩,
    fun hm => ⟨_, _, mA, mB, hr, .inr ⟨rfl, mem_of_recorded hA hm⟩⟩⟩

/-- `codeScheme sampleInitKey` and `smScheme sampleInitKey` meet `BudgetedTransferObligations`
with the invariants `smInv` and `CodeGameInv`, the relation `RA` for both parties, the relation
`RM` for messages, and the send budget 2⁶⁴ − 2. -/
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

/-- Let `sampleInitKey` be a sampler of initial keys and `adv` a correctness adversary with at
most `q` send queries, that is `SendQueryBound adv q`, with `q + 2 < 2⁶⁴`. Let `ε` be the
correctness error of `codeKem`. Then

```text
1 − Pr[correctnessExp (codeScheme sampleInitKey) adv = true] ≤ q · ε
```

`codeScheme` answers each `fill_bytes` call with uniform bytes through `unifImpl`. The statement
gives no bound for another generator. -/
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
