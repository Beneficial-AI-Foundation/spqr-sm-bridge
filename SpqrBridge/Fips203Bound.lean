/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Kem.CodeKemBound
import SpqrBridge.Rng.RngScheme
import SecureMessaging.KEM.MLKEM.Correctness.NoiseModel

/-!
# Correctness of the extracted SPQR code with the FIPS 203 failure rate

Let:

* `codeScheme sampleInitKey` be the SCKA scheme of the extracted Rust state machine `States`,
  with initial keys sampled by `sampleInitKey` and each `fill_bytes` call answered with uniform
  bytes;
* `ε := codeKem.correctnessError ProbCompRuntime.probComp` be the correctness error of the code's
  ML-KEM-768;
* `rngScheme sampleInitKey i₁ i₂ initial` be `codeScheme` with each send run as the extracted
  `send` on a new generator state sampled by `initial`, with the instances `i₁` and `i₂`;
* `δ := fips203DecapsulationFailureBound .MLKEM768` be the FIPS 203 decapsulation-failure rate of
  ML-KEM-768, `2^(-164.8)`;
* `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims` be the premise of
  secure-messaging that compares the honest decryption noise with the independent-coefficient model
  of FIPS 203.

## Main results

Under `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims`:

* `codeKem_correctnessError_le_fips203`: `ε ≤ δ`;
* `code_correctness_error_le_fips203`: if `adv` makes at most `q` send queries and
  `q + 2 < 2⁶⁴`, then `1 - Pr[correctnessExp (codeScheme sampleInitKey) adv = true] ≤ q · δ`;
* `rng_correctness_error_le_fips203`: the same bound for `rngScheme sampleInitKey i₁ i₂ initial`,
  if `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64`.

## Proof

* `codeKem_correctnessError_le`: `ε` is at most the K-PKE recovery error with `specPrims`;
* `MLKEM.underlyingCorrectnessError_le_fips203`: under the premise, the K-PKE recovery error is at
  most `δ`;
* `code_correctness_error_le` and `rng_correctness_error_le` give the bounds with `q · ε`.

## References

The rate `δ` is the decapsulation-failure rate of ML-KEM-768 in Table 1 of FIPS 203,
*Module-Lattice-Based Key-Encapsulation Mechanism Standard*, NIST, August 2024.
-/
namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open SCKAScheme

/-- If `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims`, then the correctness
error of `codeKem` is at most `fips203DecapsulationFailureBound .MLKEM768`. -/
theorem codeKem_correctnessError_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims) :
    codeKem.correctnessError ProbCompRuntime.probComp ≤
      MLKEM.fips203DecapsulationFailureBound .MLKEM768 :=
  codeKem_correctnessError_le.trans
    (MLKEM.underlyingCorrectnessError_le_fips203 _ _ _ MLKEM.Concrete.concreteNTTRingLaws hModel)

/-- If `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims`, `adv` makes at most `q`
send queries and `q + 2 < 2⁶⁴`, then
`1 - Pr[correctnessExp (codeScheme sampleInitKey) adv = true] ≤ q · δ`, with
`δ = fips203DecapsulationFailureBound .MLKEM768`. -/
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

/-- Let `i₁` and `i₂` be the generator instances of a type `R` and `initial` a sampler of its
states. Assume:

* `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims`;
* `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64`: for every list of buffers with at most
  64 bytes in total, `fill_bytes` of `i₁` from a state sampled from `initial` fills them with the
  distribution of uniform bytes;
* `adv` makes at most `q` send queries and `q + 2 < 2⁶⁴`.

Then `1 - Pr[correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv = true] ≤ q · δ`, with
`δ = fips203DecapsulationFailureBound .MLKEM768`. -/
-- ANCHOR: rng_correctness_error_le_fips203
theorem rng_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims)
    (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R)
    (hF : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768
-- ANCHOR_END: rng_correctness_error_le_fips203
    :=
  (rng_correctness_error_le sampleInitKey i₁ i₂ initial hF adv q hq hq64).trans
    (mul_le_mul_right (codeKem_correctnessError_le_fips203 hModel) _)

end SpqrBridge
