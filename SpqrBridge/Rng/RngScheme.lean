/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.CodeCorrectness
import SpqrBridge.Rng.IdealRng
import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# The correctness bound for the extracted `send` with a generator

`rngScheme sampleInitKey i₁ i₂ seed` is `codeScheme sampleInitKey` with `rngSendA i₁ i₂ seed`
as the send of both parties. Each send samples a new generator state from `seed`, independent of
the earlier sends, and runs the extracted `States.send` with the instances `i₁` and `i₂`.

`fill_bytes_bridge g initial n` states that `fillBytes g rng buffers`, for every list of buffers
with at most `n` bytes in total and with `rng` sampled from `initial`, has the distribution of
`uniformFill buffers`. `IdealRng i₁ seed n` implies
`fill_bytes_bridge i₁.rand_core_1RngCoreInst seed n`. `OsRng` meets neither.

## Main results

* `rng_correctness_error_le_of_fill_bytes_bridge`: if
  `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64` and `adv` makes at most `q` send
  queries with `q + 2 < 2⁶⁴`, then
  `1 - Pr[correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv = true]` is at most `q · ε`,
  with `ε` the correctness error of `codeKem`.
* `rng_correctness_error_le`: the same bound if `IdealRng i₁ seed 64`.

## Proof

* `rngScheme_correctnessExp_of_fill_bytes_bridge`: by `send_fill_bridge` for each send and
  `correctnessExp_evalDistEq`, the correctness experiments of `rngScheme` and `codeScheme` have
  the same distribution.
* `rng_correctness_error_le`: by `idealRng_fill_bytes_bridge`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states
open OracleSpec OracleComp ENNReal
open SCKAScheme

section Generic

variable {IK StA StB I Rho Rand : Type} [DecidableEq I]

/-- If `S₁.sendA x =ᵈ S₂.sendA x` for every `x`, then
`(oracleSendA S₁ ()).run st =ᵈ (oracleSendA S₂ ()).run st` for every game state `st`. -/
theorem oracleSendA_run_evalDistEq (S₁ S₂ : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (h : ∀ x, S₁.sendA x =ᵈ S₂.sendA x) (st : GameState StA StB I Rho) :
    (oracleSendA S₁ ()).run st =ᵈ (oracleSendA S₂ ()).run st := by
  simp only [oracleSendA, StateT.run_bind, StateT.run_get, pure_bind]
  refine EvalDistEq.bind ?_ fun _ => EvalDistEq.rfl
  simpa using (h st.stA).map (fun r => (r, st))

/-- The version of `oracleSendA_run_evalDistEq` for `sendB`. -/
theorem oracleSendB_run_evalDistEq (S₁ S₂ : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (h : ∀ x, S₁.sendB x =ᵈ S₂.sendB x) (st : GameState StA StB I Rho) :
    (oracleSendB S₁ ()).run st =ᵈ (oracleSendB S₂ ()).run st := by
  simp only [oracleSendB, StateT.run_bind, StateT.run_get, pure_bind]
  refine EvalDistEq.bind ?_ fun _ => EvalDistEq.rfl
  simpa using (h st.stB).map (fun r => (r, st))

/-- If `fA x =ᵈ S.sendA x` and `fB x =ᵈ S.sendB x` for every `x`, then the correctness oracles of
`{ S with sendA := fA, sendB := fB }` and of `S` agree in distribution on every query and state. -/
theorem correctnessImpl_run_evalDistEq (S : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (fA : StA → ProbComp (Option (Option (ℕ × I) × Rho × ℕ × StA)))
    (fB : StB → ProbComp (Option (Option (ℕ × I) × Rho × ℕ × StB)))
    (hA : ∀ x, fA x =ᵈ S.sendA x) (hB : ∀ x, fB x =ᵈ S.sendB x)
    (t : (sckaCorrectnessSpec Rho).Domain) (st : GameState StA StB I Rho) :
    ((sckaCorrectnessImpl { S with sendA := fA, sendB := fB }) t).run st =ᵈ
      ((sckaCorrectnessImpl S) t).run st := by
  rcases t with (((t | t) | t) | t) | t
  · exact EvalDistEq.rfl
  · exact oracleSendA_run_evalDistEq { S with sendA := fA, sendB := fB } S hA st
  · exact oracleSendB_run_evalDistEq { S with sendA := fA, sendB := fB } S hB st
  · exact EvalDistEq.rfl
  · exact EvalDistEq.rfl

/-- If `fA x =ᵈ S.sendA x` and `fB x =ᵈ S.sendB x` for every `x`, then
`correctnessExp { S with sendA := fA, sendB := fB } adv =ᵈ correctnessExp S adv` for every `adv`. -/
theorem correctnessExp_evalDistEq (S : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (fA : StA → ProbComp (Option (Option (ℕ × I) × Rho × ℕ × StA)))
    (fB : StB → ProbComp (Option (Option (ℕ × I) × Rho × ℕ × StB)))
    (hA : ∀ x, fA x =ᵈ S.sendA x) (hB : ∀ x, fB x =ᵈ S.sendB x)
    (adv : SCKACorrectnessAdversary Rho) :
    correctnessExp { S with sendA := fA, sendB := fB } adv =ᵈ correctnessExp S adv := by
  simp only [correctnessExp]
  refine EvalDistEq.bind_right _ fun ik => EvalDistEq.bind_right _ fun stA =>
    EvalDistEq.bind_right _ fun stB => ?_
  exact EvalDistEq.bind (evalDistEq_simulateQ_run _ _
    (correctnessImpl_run_evalDistEq S fA fB hA hB) adv _) fun _ => EvalDistEq.rfl

end Generic

/-- If `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64`, then the correctness experiments
of `rngScheme sampleInitKey i₁ i₂ initial` and `codeScheme sampleInitKey` with `adv` have the same
distribution. -/
-- ANCHOR: rngScheme_correctnessExp_of_fill_bytes_bridge
theorem rngScheme_correctnessExp_of_fill_bytes_bridge (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R)
    (h : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (adv : SCKACorrectnessAdversary Message) :
    correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv =ᵈ
      correctnessExp (codeScheme sampleInitKey) adv
-- ANCHOR_END: rngScheme_correctnessExp_of_fill_bytes_bridge
    :=
  correctnessExp_evalDistEq (codeScheme sampleInitKey) _ _
    (send_fill_bridge i₁ i₂ initial h) (send_fill_bridge i₁ i₂ initial h) adv

/-- Let `ε` be the correctness error of `codeKem`. Assume:

* `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64`;
* `adv` makes at most `q` send queries, and `q + 2 < 2⁶⁴`.

Then `1 - Pr[correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv = true] ≤ q · ε`. -/
-- ANCHOR: rng_correctness_error_le_of_fill_bytes_bridge
theorem rng_correctness_error_le_of_fill_bytes_bridge (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R)
    (hF : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
-- ANCHOR_END: rng_correctness_error_le_of_fill_bytes_bridge
    := by
  rw [(rngScheme_correctnessExp_of_fill_bytes_bridge sampleInitKey i₁ i₂ initial hF adv).prEvent_eq]
  exact code_correctness_error_le sampleInitKey adv q hq hq64

/-- If `IdealRng i₁ seed 64`, then the correctness experiments of
`rngScheme sampleInitKey i₁ i₂ seed` and `codeScheme sampleInitKey` with `adv` have the same
distribution. -/
-- ANCHOR: rngScheme_correctnessExp
theorem rngScheme_correctnessExp (sampleInitKey : ProbComp InitKey) {R : Type}
    (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (h : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) :
    correctnessExp (rngScheme sampleInitKey i₁ i₂ seed) adv =ᵈ
      correctnessExp (codeScheme sampleInitKey) adv
-- ANCHOR_END: rngScheme_correctnessExp
    :=
  rngScheme_correctnessExp_of_fill_bytes_bridge sampleInitKey i₁ i₂ seed
    (idealRng_fill_bytes_bridge i₁ seed 64 h) adv

/-- Let `ε` be the correctness error of `codeKem`. Assume:

* `IdealRng i₁ seed 64`;
* `adv` makes at most `q` send queries, and `q + 2 < 2⁶⁴`.

Then `1 - Pr[correctnessExp (rngScheme sampleInitKey i₁ i₂ seed) adv = true] ≤ q · ε`. -/
-- ANCHOR: rng_correctness_error_le
theorem rng_correctness_error_le (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (hI : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ seed) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
-- ANCHOR_END: rng_correctness_error_le
    :=
  rng_correctness_error_le_of_fill_bytes_bridge sampleInitKey i₁ i₂ seed
    (idealRng_fill_bytes_bridge i₁ seed 64 hI) adv q hq hq64

#print axioms rng_correctness_error_le_of_fill_bytes_bridge

#print axioms rng_correctness_error_le

end SpqrBridge
