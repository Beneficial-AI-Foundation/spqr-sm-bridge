/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Kem.CodeKemBound
import SpqrBridge.CodeCorrectness
import SpqrBridge.Rng.RealScheme
import SecureMessaging.KEM.MLKEM.Correctness.NoiseModel

/-!
# The correctness bound with the FIPS 203 failure rate

`code_correctness_error_le` and `real_correctness_error_le` bound the correctness error of the
SCKA by `q · ε`, where `ε` is the correctness error of `codeKem`. This file bounds `ε` by the
FIPS 203 Table 1 decapsulation-failure rate of ML-KEM-768, `2^(-164.8)`. The bound has one
premise, `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims`. It is
secure-messaging's comparison of the honest decryption noise with the independent-coefficient
model of FIPS 203.

The chain is:

* `codeKem_correctnessError_le`: `ε` is at most the K-PKE recovery error with `specPrims`;
* `underlyingCorrectnessError_le_fips203` (secure-messaging): under the premise, the K-PKE
  recovery error is at most `fips203DecapsulationFailureBound .MLKEM768`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open SCKAScheme

/-- Let `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims` hold. Then the
correctness error of `codeKem` is at most `δ = fips203DecapsulationFailureBound .MLKEM768`,
that is `2^(-164.8)`. -/
theorem codeKem_correctnessError_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims) :
    codeKem.correctnessError ProbCompRuntime.probComp ≤
      MLKEM.fips203DecapsulationFailureBound .MLKEM768 :=
  codeKem_correctnessError_le.trans
    (MLKEM.underlyingCorrectnessError_le_fips203 _ _ _ MLKEM.Concrete.concreteNTTRingLaws hModel)

/-- Let `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims` hold. Let
`sampleInitKey` be a sampler of initial keys and `adv` a correctness adversary with at most `q`
send queries, that is `SendQueryBound adv q`, with `q + 2 < 2⁶⁴`. Let
`δ = fips203DecapsulationFailureBound .MLKEM768`, that is `2^(-164.8)`. Then

```text
1 − Pr[correctnessExp (codeScheme sampleInitKey) adv = true] ≤ q · δ
```
-/
-- ANCHOR: code_correctness_error_le_fips203
theorem code_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims)
    (sampleInitKey : ProbComp InitKey) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (codeScheme sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768
-- ANCHOR_END: code_correctness_error_le_fips203
    :=
  (code_correctness_error_le sampleInitKey adv q hq hq64).trans
    (mul_le_mul_right (codeKem_correctnessError_le_fips203 hModel) _)

/-- Let `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims` hold. Let `i₁` and
`i₂` be the RNG instances of a generator type `R`, and let `seed` sample its initial state, with
`IdealRng i₁ seed 64`. Let `sampleInitKey` be a sampler of initial keys and `adv` a correctness
adversary with at most `q` send queries, that is `SendQueryBound adv q`, with `q + 2 < 2⁶⁴`. Let
`δ = fips203DecapsulationFailureBound .MLKEM768`, that is `2^(-164.8)`. Then

```text
1 − Pr[correctnessExp (realScheme sampleInitKey i₁ i₂ seed) adv = true] ≤ q · δ
```
-/
-- ANCHOR: real_correctness_error_le_fips203
theorem real_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims)
    (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (hI : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (realScheme sampleInitKey i₁ i₂ seed) adv}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768
-- ANCHOR_END: real_correctness_error_le_fips203
    :=
  (real_correctness_error_le sampleInitKey i₁ i₂ seed hI adv q hq hq64).trans
    (mul_le_mul_right (codeKem_correctnessError_le_fips203 hModel) _)

end SpqrBridge
