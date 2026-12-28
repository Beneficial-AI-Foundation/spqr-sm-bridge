/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Obligations.CodeBound
import SpqrBridge.Code.CodeParams
import SpqrBridge.Rng.IdealRng
import SpqrBridge.Kem.SpecPrims
import SecureMessaging.KEM.MLKEM.Correctness.NoiseModel
import LatticeCrypto.MLKEM.Concrete.NTT

/-!
# Challenge for `lake comparator`

The trusted statements of the ten theorems that `comparator.json` lists, proved with `sorry`.
The module imports no module that proves one of them. `lake comparator` checks that the solution
proves the same statements, about the same definitions, with the permitted axioms only.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open SCKAScheme

theorem bridgeObligations : BridgeObligations := sorry

theorem code_correctness_error_le (sampleInitKey : ProbComp InitKey)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (codeScheme sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp := sorry

theorem rng_correctness_error_le (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (hI : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ seed) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp := sorry

theorem rng_correctness_error_le_of_fill_bytes_bridge (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R)
    (hF : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp := sorry

theorem code_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims)
    (sampleInitKey : ProbComp InitKey) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (codeScheme sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768 := sorry

theorem rng_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims)
    (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (hI : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ seed) adv}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768 := sorry

theorem rng_correctness_error_le_fips203_of_fill_bytes_bridge
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims)
    (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R)
    (hF : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768 := sorry

end SpqrBridge

namespace SpqrBridge.L2

open Aeneas Aeneas.Std spqr.encoding.polynomial

theorem polyStreamDecoder_sound {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (codec : Codec M K) :
    (polyStreamDecoder K hKN codec).Sound (ecp K hK hKN codec) := sorry

open spqr.encoding.polynomial.PolyEncoder.Insts.SpqrEncodingEncoder in
theorem encode_bytes_inv {K : ℕ} (hK : K ≤ 2 ^ 15) (msg : Fin K → Sym)
    (hlen : (flatten msg).length ≤ Usize.max) (enc : PolyEncoder)
    (h : encode_bytes (Slice.from (flatten msg) hlen) = .ok (.Ok enc)) :
    enc.idx.val = 0 ∧ EncInv msg enc := sorry

open spqr.encoding.polynomial.PolyEncoder.Insts.SpqrEncodingEncoder in
theorem next_chunk_eq_encode {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (hKadm : K = 1 ∨ K = 3 ∨ K = 5 ∨ K = 30 ∨ K = 34 ∨ K = 36) (codec : Codec M K) (p : M)
    (enc : PolyEncoder) (hinv : EncInv (codec.ser p) enc) (hidx : enc.idx.val < 2 ^ 16)
    (c : spqr.encoding.Chunk) (enc' : PolyEncoder) (h : next_chunk enc = .ok (c, enc')) :
    (c.index.val, c.data) = (ecp K hK hKN codec).encode p enc.idx.val ∧
      enc'.idx.val = enc.idx.val + 1 ∧ EncInv (codec.ser p) enc' := sorry

end SpqrBridge.L2
