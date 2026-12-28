/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.ErasureCode.PolyCodec
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.DecodedMessage.DecodedMessage
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.AddChunk
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.New
import SecureMessaging.ErasureCode.Streaming
import Mathlib.LinearAlgebra.Lagrange
import Spqr.Auxiliary.Aeneas.SpecImpExists

/-!
# Lagrange interpolation in `GF216` for the polynomial erasure code

Facts on Lagrange interpolation over `GF216`, the field `GF(2¹⁶)`. The interpolant
`lagrangeInterpolantSum` of Rust `PolyDecoder` through points with strictly increasing abscissae
is Mathlib's `Lagrange.interpolate`. For `K ≤ 2¹⁶` and `k < K`, the polynomial `codePoly msg j`
of slot `j` takes word `j` of chunk `k` at `k`.
-/

open Aeneas Aeneas.Std Polynomial spqr.encoding.polynomial spqr.encoding.gf

namespace SpqrBridge.L2

theorem pow_card_sub_two_eq_inv (a : GF216) : a ^ (2 ^ 16 - 2) = a⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h1 := FiniteField.pow_card_sub_one_eq_one a ha
    rw [card_GF216] at h1
    refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← pow_succ]
    exact h1

/-! ## The decoder's Lagrange interpolant -/

/-- The abscissa of point `j` of `pts`, in `GF216`. -/
noncomputable def xv (pts : List Pt) (j : ℕ) : GF216 := (pts[j]!).x.toGF216

/-- The ordinate of point `j` of `pts`, in `GF216`. -/
noncomputable def yv (pts : List Pt) (j : ℕ) : GF216 := (pts[j]!).y.toGF216

theorem get_eq_getElem! (pts : List Pt) (j : ℕ) (h : j < pts.length) :
    pts.get ⟨j, h⟩ = pts[j]! := by
  rw [List.get_eq_getElem, getElem!_pos pts j h]

theorem prodLinearFactors_eq (pts : List Pt) (a b : ℕ) (hb : b ≤ pts.length) :
    prodLinearFactors pts a b = ∏ j ∈ Finset.Ico a b, (X - C (xv pts j)) := by
  induction h : b - a generalizing a with
  | zero =>
    rw [prodLinearFactors_eq_one_of_not_lt _ _ _ (by omega)]
    rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
  | succ k ih =>
    rw [prodLinearFactors, dite_eq_left ⟨by omega, by omega⟩,
      Finset.prod_eq_prod_Ico_succ_bot (by omega), ih (a + 1) (by omega),
      get_eq_getElem!, xv]

theorem lagrangeDenomProd_eq (px : GF16) (pts : List Pt) (a : ℕ) :
    lagrangeDenomProd px pts a = ∏ j ∈ Finset.Ico a pts.length,
      (if px.value = (pts[j]!).x.value then 1 else px.toGF216 - xv pts j) := by
  induction h : pts.length - a generalizing a with
  | zero =>
    rw [lagrangeDenomProd_eq_one_of_le _ _ _ (by omega)]
    rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
  | succ k ih =>
    have ha : a < pts.length := by omega
    rw [Finset.prod_eq_prod_Ico_succ_bot ha, ← ih (a + 1) (by omega)]
    by_cases heq : px.value = (pts.get ⟨a, ha⟩).x.value
    · rw [lagrangeDenomProd_skip _ _ _ ha heq]
      rw [get_eq_getElem!] at heq
      rw [ite_eq_left heq, one_mul]
    · rw [lagrangeDenomProd_accum _ _ _ ha heq]
      rw [get_eq_getElem!] at heq
      rw [ite_eq_right heq, get_eq_getElem!, xv]

/-- Points with strictly increasing abscissae have pairwise distinct abscissae in `GF216`. -/
theorem xv_injOn (pts : List Pt) (hs : PolyDecoder.SlotSorted pts) :
    Set.InjOn (xv pts) ↑(Finset.range pts.length) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hval : (pts[i]!).x.value.val = (pts[j]!).x.value.val :=
    natToGF216_inj (by have := (pts[i]!).x.value.hBounds; scalar_tac)
      (by have := (pts[j]!).x.value.hBounds; scalar_tac) hij
  rw [PolyDecoder.SlotSorted, List.pairwise_iff_getElem] at hs
  rw [getElem!_pos pts i hi, getElem!_pos pts j hj] at hval
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hval (Nat.ne_of_lt (hs i j hi hj hlt))
  · exact absurd hval (Nat.ne_of_gt (hs j i hj hi hlt))

theorem range_erase_eq (n i : ℕ) (hi : i < n) :
    (Finset.range n).erase i = Finset.Ico 0 i ∪ Finset.Ico (i + 1) n := by
  ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega

/-- If `pts` has strictly increasing abscissae and `i < |pts|`, then term `i` of the decoder's
interpolant is `yv pts i` times Mathlib's Lagrange basis polynomial `i`. -/
theorem lagrange_term_eq (pts : List Pt) (hs : PolyDecoder.SlotSorted pts) (i : ℕ)
    (hi : i < pts.length) :
    C (lagrangeScaleGF216 (pts.get ⟨i, hi⟩) pts) * lagrangeBasisPoly pts i =
      C (yv pts i) * Lagrange.basis (Finset.range pts.length) (xv pts) i := by
  have hinj := xv_injOn pts hs
  have hmem : i ∈ Finset.range pts.length := Finset.mem_range.mpr hi
  -- the basis polynomial
  have hB : lagrangeBasisPoly pts i =
      ∏ j ∈ (Finset.range pts.length).erase i, (X - C (xv pts j)) := by
    rw [lagrangeBasisPoly, ite_eq_left hi, prodLinearFactors_eq _ _ _ (by omega),
      prodLinearFactors_eq _ _ _ le_rfl, range_erase_eq _ _ hi,
      Finset.prod_union (Finset.disjoint_left.mpr (by
        intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega))]
  -- the denominator
  have hD : lagrangeDenomProd (pts.get ⟨i, hi⟩).x pts 0 =
      ∏ j ∈ (Finset.range pts.length).erase i, (xv pts i - xv pts j) := by
    rw [lagrangeDenomProd_eq, ← Finset.range_eq_Ico, ← Finset.mul_prod_erase _ _ hmem,
      get_eq_getElem!, ite_eq_left rfl, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hne : (pts[i]!).x.value ≠ (pts[j]!).x.value := by
      intro h
      apply hji
      apply hinj (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hj)) (Finset.mem_coe.mpr hmem)
      simp only [xv, GF16.toGF216, h]
    rw [ite_eq_right hne]; rfl
  rw [lagrangeScaleGF216, hD, hB, pow_card_sub_two_eq_inv, Lagrange.basis]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib,
    map_mul, get_eq_getElem!, yv]
  ring

/-- If `pts` has strictly increasing abscissae, then the decoder's interpolant through all points
of `pts` is Mathlib's Lagrange interpolant. -/
theorem lagrangeInterpolantSum_eq_interpolate (pts : List Pt) (hs : PolyDecoder.SlotSorted pts) :
    lagrangeInterpolantSum pts pts.length =
      Lagrange.interpolate (Finset.range pts.length) (xv pts) (yv pts) := by
  rw [lagrangeInterpolantSum_eq_finset_sum _ _ le_rfl, Lagrange.interpolate_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [dite_eq_left hi', lagrange_term_eq pts hs i hi']

/-- If `pts` has strictly increasing abscissae, `deg Q < |pts|` and every point of `pts` lies on
`Q`, then the decoder's interpolant through `pts` is `Q`. -/
theorem lagrangeInterpolantSum_eq_of_on (pts : List Pt) (hs : PolyDecoder.SlotSorted pts)
    (Q : GF216[X]) (hdeg : Q.degree < pts.length)
    (hon : ∀ pt ∈ pts, pt.y.toGF216 = Q.eval pt.x.toGF216) :
    lagrangeInterpolantSum pts pts.length = Q := by
  rw [lagrangeInterpolantSum_eq_interpolate pts hs]
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ (xv_injOn pts hs) (by simpa using hdeg)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [xv, yv, hon _ (by rw [getElem!_pos pts i hi']; exact List.getElem_mem hi')]

theorem nodes_injOn (K : ℕ) (hKN : K ≤ 2 ^ 16) :
    Set.InjOn (fun k : ℕ => k.toGF216) ↑(Finset.range K) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact natToGF216_inj (by omega) (by omega) h

/-- If `K ≤ 2¹⁶` and `k < K`, then the polynomial of slot `j` takes word `j` of chunk `k` at `k`. -/
theorem codePoly_eval_node {K : ℕ} (hKN : K ≤ 2 ^ 16) (msg : Fin K → Sym) (j : ℕ) (k : Fin K) :
    (codePoly msg j).eval k.val.toGF216 = (word (msg k) j).toGF216 := by
  rw [codePoly, Lagrange.eval_interpolate_at_node _ (nodes_injOn K hKN)
    (Finset.mem_range.mpr k.2), wordAt, dite_eq_left k.2]

end SpqrBridge.L2
