/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.Adapter
import VCVio.EvalDist.EvalDistEq

/-!
# Splitting uniform bytes

`sampleB n` samples `n` uniform bytes.

## Main results

* `sampleB_split`: if `m ≤ n`, then running `g` on `sampleB n` has the distribution of running `g`
  on the concatenation of independent draws of `sampleB m` and `sampleB (n - m)`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states
open OracleSpec OracleComp

/-- If `m ≤ n`, then running `g` on a uniform `List.Vector α n` has the distribution of running
`g` on the concatenation of independent uniform vectors of lengths `m` and `n - m`. -/
theorem uniformVector_split {α γ : Type} [SampleableType α] :
    ∀ (m n : ℕ), m ≤ n → ∀ g : List α → ProbComp γ,
      (do let v ← $ᵗ (List.Vector α n); g v.val) =ᵈ
      (do let a ← $ᵗ (List.Vector α m)
          let b ← $ᵗ (List.Vector α (n - m))
          g (a.val ++ b.val)) := by
  intro m
  induction m with
  | zero =>
    intro n _ g
    have : (fun a : List.Vector α 0 => (do
        let b ← $ᵗ (List.Vector α (n - 0)); g (a.val ++ b.val))) =
        fun _ => (do let v ← $ᵗ (List.Vector α n); g v.val) := by
      funext a
      rw [List.Vector.eq_nil a]
      rfl
    rw [this]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | succ m ih =>
    intro n hn g
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_add_right]
    refine ((SampleableType.evalDistEq_uniformSample_vector_succ n).bind_left _).trans ?_
    refine EvalDistEq.trans ?_
      ((SampleableType.evalDistEq_uniformSample_vector_succ m).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun x => ?_
    exact ih n (by omega) (fun l => g (x :: l))

/-- The element of `List.Vector (Fin 256) n` whose list is `v.toList`. -/
def listVectorOf {n : ℕ} (v : Vector (Fin 256) n) : List.Vector (Fin 256) n :=
  ⟨v.toList, by simp⟩

/-- `listVectorOf` is bijective. -/
theorem listVectorOf_bijective (n : ℕ) : Function.Bijective (listVectorOf (n := n)) := by
  refine ⟨fun a b h => Vector.toList_inj.mp (congrArg Subtype.val h),
    fun w => ⟨⟨w.val.toArray, by simp [w.property]⟩, Subtype.ext (by simp [listVectorOf])⟩⟩

/-- Running `g` on `sampleB n` has the distribution of running `g` on the bytes of a uniform
`List.Vector (Fin 256) n`. -/
theorem sampleB_bind_eq {γ : Type} (n : ℕ) (g : List Std.U8 → ProbComp γ) :
    (do let t ← sampleB n; g t.1) =ᵈ
    (do let v ← $ᵗ (List.Vector (Fin 256) n); g (v.val.map byteOfFin)) := by
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (listVectorOf_bijective n)).bind_left (fun v => g (v.val.map byteOfFin))
  convert h using 1
  simp only [sampleB, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp]
  rfl

/-- If `m ≤ n`, then running `g` on `sampleB n` has the distribution of running `g` on the
concatenation of independent draws of `sampleB m` and `sampleB (n - m)`. -/
theorem sampleB_split {γ : Type} (m n : ℕ) (hmn : m ≤ n) (g : List Std.U8 → ProbComp γ) :
    (do let t ← sampleB n; g t.1) =ᵈ
    (do let a ← sampleB m
        let b ← sampleB (n - m)
        g (a.1 ++ b.1)) := by
  let G : List Std.U8 → ProbComp γ := fun la => do let b ← sampleB (n - m); g (la ++ b.1)
  have hR : (do let a ← sampleB m; G a.1) =ᵈ
      (do let va ← $ᵗ (List.Vector (Fin 256) m)
          let vb ← $ᵗ (List.Vector (Fin 256) (n - m))
          g (va.val.map byteOfFin ++ vb.val.map byteOfFin)) :=
    (sampleB_bind_eq m G).trans
      (EvalDistEq.bind_right _ fun va =>
        sampleB_bind_eq (n - m) (fun lb => g (va.val.map byteOfFin ++ lb)))
  refine (sampleB_bind_eq n g).trans ?_
  refine (uniformVector_split m n hmn (fun l => g (l.map byteOfFin))).trans ?_
  refine EvalDistEq.trans ?_ hR.symm
  simp only [List.map_append]
  exact EvalDistEq.rfl

end SpqrBridge
