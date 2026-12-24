/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Kem.CodeKemAgree
import SpqrBridge.Rng.IdealRng
import SecureMessaging.KEM.MLKEM.Correctness.Reduction

/-!
# The correctness error of the code's KEM is at most the K-PKE recovery error

`codeKem_correctnessError_le` bounds the correctness error of `codeKem` by
`underlyingCorrectnessError` of VCVio's ML-KEM-768 with the primitives `specPrims`. This is the
probability that K-PKE decryption fails to recover the message in an honest run on uniform
seeds `d`, `z` and a uniform message `m`.

Both experiments draw three independent uniform 32-byte strings.

* `codeKem` draws 64 bytes `t` for key generation and 32 bytes `u` for `Encaps1`. The 64 bytes
  split into two uniform halves `a ++ b` (`sampleB_split`), so the experiment is
  `tripleExp (fun a b u => codeOk (fit 64 (a ++ b)) u)` (`codeExp_eq`).
* `seedOf` maps a uniform 32-byte list to a uniform `Seed32` (`seedOf_bijective`), so the K-PKE
  experiment is `tripleExp (fun a b u => specOk (seedOf a) (seedOf b) (seedOf u))`
  (`underlyingExp_eq`).

On every draw, recovery implies that decapsulation succeeds (`codeOk_of_specOk`, from
`decapsDet_of_kpke_decrypt_eq`), since the K-PKE seed `d` of the code is the first half `a`
(`seedD_append`). So a failure of the code's KEM is a failure of K-PKE recovery
(`tripleExp_mono`).
-/

namespace SpqrBridge

open Aeneas Aeneas.Std spqr.v1.chunked.states OracleComp

local notation "R3" => MLKEM.Concrete.concreteNTTRingOps

/-! ## Uniform seeds -/

/-- Let `l` be a list of bytes. Then `seedOf l` is the VCVio byte string of the first 32 bytes
of `l`, padded with zeros. -/
def seedOf (l : List Std.U8) : MLKEM.Seed32 := toBytes (bytesOf 32 l)

/-- Let `v` be a vector of 32 elements of `Fin 256` and `i < 32`. Then byte `i` of
`seedOf (v.map byteOfFin)` is `v[i]`. -/
theorem seedOf_getElem (v : Vector (Fin 256) 32) (i : ℕ) (hi : i < 32) :
    (seedOf (v.toList.map byteOfFin))[i] = UInt8.ofBitVec (BitVec.ofFin v[i]) := by
  simp [seedOf, toBytes, bytesOf, byteOfFin, hi]
  rfl

/-- The map `v ↦ seedOf (v.map byteOfFin)` from `Vector (Fin 256) 32` to `Seed32` is a
bijection. -/
theorem seedOf_bijective :
    Function.Bijective (fun v : Vector (Fin 256) 32 => seedOf (v.toList.map byteOfFin)) := by
  constructor
  · intro v w h
    apply Vector.ext; intro i hi
    have := congrArg (fun s : MLKEM.Seed32 => s[i]) h
    simp only [seedOf_getElem _ i hi] at this
    exact congrArg (fun b : UInt8 => b.toBitVec.toFin) this
  · intro d
    refine ⟨Vector.ofFn fun i => (d[i]).toBitVec.toFin, ?_⟩
    apply Vector.ext; intro i hi
    rw [seedOf_getElem _ i hi]
    simp

/-- Let `g` map a `Seed32` to a computation. Then running `g` on `seedOf a` for `a` drawn by
`sampleB 32` has the same distribution as running `g` on a uniform `Seed32`. -/
theorem sampleB_seedOf_bind {γ : Type} (g : MLKEM.Seed32 → ProbComp γ) :
    (do let a ← sampleB 32; g (seedOf a.1)) =ᵈ (do let d ← $ᵗ MLKEM.Seed32; g d) := by
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective seedOf_bijective).bind_left g
  refine EvalDistEq.trans ?_ h
  simp only [sampleB, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp]
  exact EvalDistEq.rfl

/-- Let `f` map three 32-byte strings to a Boolean. Then `tripleExp f` draws `a`, `b`, `u`
independently with `sampleB 32` and returns `f a b u`. -/
noncomputable def tripleExp (f : B 32 → B 32 → B 32 → Bool) : ProbComp Bool := do
  let a ← sampleB 32
  let b ← sampleB 32
  let u ← sampleB 32
  pure (f a b u)

/-- Let `F` map three `Seed32` values to a Boolean. Then `tripleExp` on `F` composed with
`seedOf` has the same distribution as `F d z m` for independent uniform `d`, `z`, `m`. -/
theorem tripleExp_seedOf (F : MLKEM.Seed32 → MLKEM.Seed32 → MLKEM.Seed32 → Bool) :
    tripleExp (fun a b u => F (seedOf a.1) (seedOf b.1) (seedOf u.1)) =ᵈ
      (do let d ← $ᵗ MLKEM.Seed32; let z ← $ᵗ MLKEM.Seed32; let m ← $ᵗ MLKEM.Seed32
          pure (F d z m)) := by
  rw [tripleExp]
  have h1 := EvalDistEq.bind_right (sampleB 32) fun a =>
    EvalDistEq.bind_right (sampleB 32) fun b =>
      sampleB_seedOf_bind (fun m => pure (F (seedOf a.1) (seedOf b.1) m))
  have h2 := EvalDistEq.bind_right (sampleB 32) fun a =>
    sampleB_seedOf_bind (fun z => do let m ← $ᵗ MLKEM.Seed32; pure (F (seedOf a.1) z m))
  have h3 := sampleB_seedOf_bind
    (fun d => do let z ← $ᵗ MLKEM.Seed32; let m ← $ᵗ MLKEM.Seed32; pure (F d z m))
  exact EvalDistEq.trans h1 (EvalDistEq.trans h2 h3)

/-! ## The two experiments -/

/-- Let `t` be 64 bytes of key-generation coins and `u` 32 bytes of `Encaps1` coins. Then
`codeOk t u` is true if and only if `decapsDet` on the key `keyGenOf t` and the ciphertext of
`Encaps1` and `Encaps2` returns the key of `Encaps1`. -/
noncomputable def codeOk (t : B 64) (u : B 32) : Bool :=
  decide (decapsDet (keyGenOf t).2
      ((encaps1Of (keyGenOf t).1.1.1 u).2.1,
        encaps2Det (encaps1Of (keyGenOf t).1.1.1 u).1 (keyGenOf t).1.1.1 (keyGenOf t).1.1.2) =
    some (encaps1Of (keyGenOf t).1.1.1 u).2.2)

/-- Let `t` be a byte list of length `n`. Then `fit n t = t`. -/
theorem fit_val {n : ℕ} (t : B n) : fit n t.1 = t := Subtype.ext (fit_of_length t.2)

/-- The correctness experiment of `codeKem` draws `t` with `sampleB 64` and `u` with
`sampleB 32`, and returns `codeOk t u`. -/
theorem codeExp_eq_sample : codeKem.correctnessExperiment =
    (do let t ← sampleB 64; let u ← sampleB 32; pure (codeOk t u)) := by
  simp only [KEMScheme.correctnessExperiment, KEMScheme.IncrementalKEMDet.toKEM, codeDet,
    monad_norm, Function.comp_apply, pure_bind]
  rfl

/-- The correctness experiment of `codeKem` has the same distribution as
`tripleExp (fun a b u => codeOk (fit 64 (a ++ b)) u)`. -/
theorem codeExp_eq :
    codeKem.correctnessExperiment =ᵈ tripleExp (fun a b u => codeOk (fit 64 (a.1 ++ b.1)) u) := by
  rw [codeExp_eq_sample]
  have h := sampleB_split 32 64 (by norm_num)
    (fun l => do let u ← sampleB 32; pure (codeOk (fit 64 l) u))
  simp only [fit_val] at h
  exact h

/-- Let `d`, `z` be seeds and `m` a message. Then `specOk d z m` is true if and only if VCVio's
K-PKE decryption with `specPrims` recovers `m` from its encryption under the key of `d`, `z`. -/
noncomputable def specOk (d z m : MLKEM.Seed32) : Bool :=
  decide (MLKEM.KPKE.decrypt R3 enc768 specPrims
      (MLKEM.keygenInternal R3 enc768 specPrims d z).2.dkPKE
      (MLKEM.encapsInternal R3 enc768 specPrims
        (MLKEM.keygenInternal R3 enc768 specPrims d z).1 m).2 = m)

/-- The K-PKE recovery experiment of VCVio with `specPrims` has the same distribution as
`tripleExp (fun a b u => specOk (seedOf a) (seedOf b) (seedOf u))`. -/
theorem underlyingExp_eq :
    MLKEM.underlyingCorrectExp R3 enc768 specPrims =ᵈ
      tripleExp (fun a b u => specOk (seedOf a.1) (seedOf b.1) (seedOf u.1)) := by
  have hu : MLKEM.underlyingCorrectExp R3 enc768 specPrims =
      (do let d ← $ᵗ MLKEM.Seed32; let z ← $ᵗ MLKEM.Seed32; let m ← $ᵗ MLKEM.Seed32
          pure (specOk d z m)) := by simp only [MLKEM.underlyingCorrectExp, specOk]
  rw [hu]
  exact (tripleExp_seedOf specOk).symm

/-! ## The pointwise implication and the bound -/

/-- Let `a`, `b` be 32-byte strings. Then the K-PKE seed `d` of the 64 key-generation bytes
`a ++ b` is `a`. -/
theorem seedD_append (a b : B 32) :
    Fips203.Refinement.seedD (bytesOf 64 (fit 64 (a.1 ++ b.1)).1) = bytesOf 32 a.1 := by
  rw [fit_of_length (by simp [a.2, b.2])]
  funext i
  simp [Fips203.Refinement.seedD, bytesOf, List.getD_eq_getElem?_getD, List.getElem?_append_left,
    a.2, i.isLt]

/-- Let `a`, `b`, `u` be 32-byte strings. If K-PKE recovers `seedOf u` on the seeds `seedOf a`
and `seedOf b`, then `codeOk (fit 64 (a ++ b)) u` holds. -/
theorem codeOk_of_specOk (a b u : B 32)
    (h : specOk (seedOf a.1) (seedOf b.1) (seedOf u.1) = true) :
    codeOk (fit 64 (a.1 ++ b.1)) u = true := by
  rw [codeOk, decide_eq_true_eq]
  refine decapsDet_of_kpke_decrypt_eq _ u (seedOf b.1) ?_
  rw [seedD_append]
  rw [specOk, decide_eq_true_eq] at h
  exact h

/-- Let `f`, `g` map three 32-byte strings to a Boolean, with `g a b u → f a b u` for all
`a`, `b`, `u`. Then `Pr[tripleExp f = false] ≤ Pr[tripleExp g = false]`. -/
theorem tripleExp_mono (f g : B 32 → B 32 → B 32 → Bool)
    (h : ∀ a b u, g a b u = true → f a b u = true) :
    Pr{let x ← tripleExp f}[x = false] ≤ Pr{let x ← tripleExp g}[x = false] := by
  simp only [tripleExp, monad_norm]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => prEvent_bind_mono_of_support _ _ _
    fun b _ => prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
  simp only [Function.comp_apply, prEvent_pure_prop]
  split_ifs with hf hg
  · exact le_rfl
  · rw [Bool.not_eq_false] at hg
    rw [h a b u hg] at hf
    simp at hf
  · exact zero_le
  · exact zero_le

/-- The correctness error of `codeKem` is at most the K-PKE recovery error
`underlyingCorrectnessError` of VCVio's ML-KEM-768 with the primitives `specPrims`. -/
theorem codeKem_correctnessError_le :
    codeKem.correctnessError ProbCompRuntime.probComp ≤
      MLKEM.underlyingCorrectnessError R3 enc768 specPrims := by
  rw [KEMScheme.correctnessError_probComp_eq_prEvent_false, MLKEM.underlyingCorrectnessError,
    EvalDistEq.prEvent_eq codeExp_eq, EvalDistEq.prEvent_eq underlyingExp_eq]
  exact tripleExp_mono _ _ codeOk_of_specOk

end SpqrBridge
