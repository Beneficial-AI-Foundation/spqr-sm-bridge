/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.SpecPrims
import Spqr.Crypto.Fips203.NTT.NTT
import Spqr.Crypto.Fips203.NTT.InvNTT
import Spqr.Crypto.Fips203.NTT.BaseCaseMultiply
import LatticeCrypto.MLKEM.Concrete.NTT

/-!
# The NTT arithmetic of spqr-verify is the NTT arithmetic of VCVio

spqr-verify and VCVio both implement FIPS 203 Algorithms 9, 10 and 11 (`NTT`, `NTT⁻¹` and
`MultiplyNTTs`) on `ZMod 3329`. spqr-verify works on functions `Fin 256 → Zq` with
`Function.update`. VCVio works on arrays with `set!`. Both use the twiddle factors
`ζ^BitRev₇(k)`, `ζ = 17`, and scale the inverse by `128⁻¹ = 3303`.

* `toTq_ntt`: `toTq (Fips203.ntt f) = Concrete.ntt (toRq f)`;
* `toRq_invNtt`: `toRq (Fips203.invNtt f) = Concrete.invNTT (toTq f)`;
* `toTq_multiplyNTTs`:
  `toTq (Fips203.multiplyNTTs f g) = Concrete.multiplyNTTs (toTq f) (toTq g)`.

The proofs of the first two are a simulation: an array `a` simulates a function `f`
(`Sim a f`) when `a` has 256 entries and `a[i] = f i`. One butterfly, one block of
butterflies, one layer and the whole transform keep `Sim`. For `MultiplyNTTs`, spqr-verify
takes `γᵢ = ζ^(2·BitRev₇(i)+1)` and VCVio takes `±ζ^BitRev₇(64 + ⌊i/2⌋)`. They agree because
`ζ^128 = -1` (`gammaForPair_eq`).

VCVio's layer functions and its array read are private. The file restates them
(`vNttLayer`, `vInvNttLayer`, `getZ'`, `nInv'`) and proves by `rfl` that VCVio's public
functions are the restated ones.

The proofs use the definitions of spqr-verify's NTT loops and their structural lemmas
(`nttMiddleLoop_snd`, `invNttMiddleLoop_snd`). They do not use its correctness theorems for the
NTT (`ntt_eq_nttSpec`, `invNtt_ntt` and their neighbors), which depend on `native_decide`.
-/

namespace SpqrBridge

open MLKEM MLKEM.Concrete

/-! ## A public copy of VCVio's loop -/

/-- The entry `i` of `a`, and `0` out of range. VCVio's private `getZ`. -/
def getZ' (a : Array Coeff) (i : ℕ) : Coeff := a.getD i 0

/-- One layer of VCVio's forward NTT. A copy of VCVio's private `nttLayer`. -/
def vNttLayer (a : Array Coeff) (len : ℕ) (k : ℕ) : Array Coeff × ℕ := Id.run do
  let mut arr := a
  let mut ki := k
  let numGroups := 256 / (2 * len)
  for s in [0:numGroups] do
    let start := s * 2 * len
    let z := getZ' zetaArray ki
    ki := ki + 1
    for jj in [0:len] do
      let j := start + jj
      let t := z * getZ' arr (j + len)
      let fj := getZ' arr j
      arr := arr.set! (j + len) (fj - t)
      arr := arr.set! j (fj + t)
  return (arr, ki)

/-- VCVio's `loopNTT`, with `vNttLayer` for the private layer function. -/
def vLoopNTT (f : Rq) : Tq :=
  let (a, _) := [128, 64, 32, 16, 8, 4, 2].foldl
    (fun (a, k) len => vNttLayer a len k) (f.toArray, 1)
  ⟨Vector.ofFn fun i => getZ' a i.val⟩

/-- VCVio's `loopNTT` is `vLoopNTT`. -/
theorem loopNTT_eq_vLoopNTT (f : Rq) : loopNTT f = vLoopNTT f := rfl

/-! ## The loop as folds -/

/-- One butterfly at `j` and `j + len` with twiddle `z`. -/
def bfly (arr : Array Coeff) (z : Coeff) (j len : ℕ) : Array Coeff :=
  (arr.setIfInBounds (j + len) (getZ' arr j - z * getZ' arr (j + len))).setIfInBounds j
    (getZ' arr j + z * getZ' arr (j + len))

/-- The butterflies of one block, at `start + jj` for `jj` in `range' t c`. -/
def innerF (arr : Array Coeff) (z : Coeff) (start len t c : ℕ) : Array Coeff :=
  (List.range' t c).foldl (fun arr jj => bfly arr z (start + jj) len) arr

/-- The blocks `s` in `range' b c` of one layer, with the twiddle index. -/
def layerF (a : Array Coeff) (len k b c : ℕ) : Array Coeff × ℕ :=
  (List.range' b c).foldl
    (fun p s => (innerF p.1 (getZ' zetaArray p.2) (s * 2 * len) len 0 len, p.2 + 1)) (a, k)

/-- One layer `vNttLayer a len k` is the fold `layerF` over its `256 / (2·len)` blocks. -/
theorem vNttLayer_eq (a : Array Coeff) (len k : ℕ) :
    vNttLayer a len k = layerF a len k 0 (256 / (2 * len)) := by
  simp [vNttLayer, layerF, innerF, bfly, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size]
  rfl

/-! ## Simulation -/

/-- `a` has 256 entries, and entry `i` is `f i`. -/
def Sim (a : Array Coeff) (f : Fin Fips203.n → Fips203.Zq) : Prop :=
  a.size = 256 ∧ ∀ i : Fin Fips203.n, getZ' a i.val = zqEquiv (f i)

/-- Let `Sim a f` and `i < 256`. Then entry `i` of `a` is `f i`. -/
theorem Sim.getZ {a : Array Coeff} {f : Fin Fips203.n → Fips203.Zq} (h : Sim a f) (i : ℕ)
    (hi : i < 256) : getZ' a i = zqEquiv (f ⟨i, hi⟩) := h.2 ⟨i, hi⟩

/-- Let `Sim a f`, and let `j < j + len < 256`. Then one butterfly at `j` and `j + len` with
twiddle `ζk` keeps the simulation: the array butterfly simulates `Fips203.nttButterfly`. -/
theorem sim_bfly {a : Array Coeff} {f : Fin Fips203.n → Fips203.Zq} (h : Sim a f)
    (ζk : Fips203.Zq) (j len : ℕ) (hj : j < 256) (hjl : j + len < 256) :
    Sim (bfly a (zqEquiv ζk) j len) (Fips203.nttButterfly f ζk ⟨j, hj⟩ ⟨j + len, hjl⟩) := by
  obtain ⟨hs, hv⟩ := h
  refine ⟨by simp [bfly, hs], fun i => ?_⟩
  have e1 := hv ⟨j, hj⟩
  have e2 := hv ⟨j + len, hjl⟩
  simp only [getZ'] at e1 e2 hv
  simp only [bfly, getZ', Fips203.nttButterfly, Function.update, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds, Array.size_setIfInBounds, hs] at e1 e2 ⊢
  by_cases hij : i.val = j
  · have : i = ⟨j, hj⟩ := Fin.ext hij
    subst this
    simp [hj, e1, e2]
  · by_cases hil : i.val = j + len
    · have : i = ⟨j + len, hjl⟩ := Fin.ext hil
      subst this
      have hl : len ≠ 0 := by simp at hij; omega
      simp [hjl, hl, e1, e2]
    · have h1 : i ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
      have h2 : i ≠ ⟨j + len, hjl⟩ := fun h => hil (congrArg Fin.val h)
      simp [Ne.symm hij, Ne.symm hil, h1, h2]
      simpa [Array.getD_eq_getD_getElem?] using hv i

/-- Let `Sim a f`. Then the `c` butterflies of one block, from offset `t`, simulate
`Fips203.nttInnerLoop` from `start + t`. -/
theorem sim_inner (c : ℕ) : ∀ (t : ℕ) (a : Array Coeff) (f : Fin Fips203.n → Fips203.Zq)
    (start len : ℕ) (ζk : Fips203.Zq)
    (h1 : ∀ r, r < c → start + t + r < Fips203.n)
    (h2 : ∀ r, r < c → start + t + r + len < Fips203.n), Sim a f →
    Sim (innerF a (zqEquiv ζk) start len t c)
      (Fips203.nttInnerLoop f ζk (start + t) len c h1 h2) := by
  induction c with
  | zero => intro t a f start len ζk h1 h2 h; simpa [innerF, Fips203.nttInnerLoop] using h
  | succ c ih =>
    intro t a f start len ζk h1 h2 h
    have hj : start + t < 256 := by simpa using h1 0 (by omega)
    have hjl : start + t + len < 256 := by simpa using h2 0 (by omega)
    have hb := sim_bfly h ζk (start + t) len hj hjl
    have := ih (t + 1) _ _ start len ζk
      (fun r hr => by have := h1 (r + 1) (by omega); omega)
      (fun r hr => by have := h2 (r + 1) (by omega); omega) hb
    simp only [innerF, List.range'_succ, List.foldl_cons, Fips203.nttInnerLoop] at this ⊢
    exact this

/-- `ζ^BitRev₇(k)` is the same in both tables. -/
theorem bitRev7Table_val (i : Fin 128) : (Fips203.bitRev7Table i).val = bitRev7 i.val := by
  revert i; decide

/-- `ζ = 17` in both projects. -/
theorem zqEquiv_ζ : zqEquiv Fips203.ζ = zeta := rfl

/-- Let `k < 128`. Then entry `k` of VCVio's `zetaArray` is spqr-verify's `ζ^BitRev₇(k)`. -/
theorem getZ'_zetaArray (k : ℕ) (hk : k < 128) :
    getZ' zetaArray k = zqEquiv (Fips203.zetaTable ⟨k, hk⟩) := by
  simp [getZ', zetaArray, Fips203.zetaTable, bitRev7Table_val, hk, Array.getD_eq_getD_getElem?,
    map_pow, zqEquiv_ζ]

/-- Let `Sim a f`. Then the `c` blocks of one layer, from block `b` and twiddle index `k`,
simulate `Fips203.nttMiddleLoop`, and the twiddle index ends at `k + c`. -/
theorem sim_middle (c : ℕ) : ∀ (b : ℕ) (a : Array Coeff) (f : Fin Fips203.n → Fips203.Zq)
    (len k startOff : ℕ) (_ : startOff = b * 2 * len) (h_pos : 0 < len)
    (h_fit : ∀ i, i < c → startOff + i * (2 * len) + 2 * len ≤ Fips203.n)
    (h_k : ∀ i, i < c → k + i < 128), Sim a f →
    Sim (layerF a len k b c).1 (Fips203.nttMiddleLoop f len startOff k c h_pos h_fit h_k).1 ∧
      (layerF a len k b c).2 = k + c := by
  induction c with
  | zero => intro b a f len k startOff hst h_pos h_fit h_k h; simpa [layerF, Fips203.nttMiddleLoop] using h
  | succ c ih =>
    intro b a f len k startOff hst h_pos h_fit h_k h
    subst hst
    have hk : k < 128 := by simpa using h_k 0 (by omega)
    have hfit := h_fit 0 (by omega)
    have hin := sim_inner len 0 a f (b * 2 * len) len (Fips203.zetaTable ⟨k, hk⟩)
      (fun r hr => by simp at hfit ⊢; omega) (fun r hr => by simp at hfit ⊢; omega) h
    have := ih (b + 1) _ _ len (k + 1) (b * 2 * len + 2 * len) (by ring) h_pos
      (fun i hi => by have := h_fit (i + 1) (by omega); simp only [Fips203.n] at this ⊢; nlinarith)
      (fun i hi => by have := h_k (i + 1) (by omega); omega) hin
    refine ⟨?_, ?_⟩
    · simpa [layerF, List.range'_succ, Fips203.nttMiddleLoop, getZ'_zetaArray k hk] using this.1
    · have h2 := this.2
      simp only [layerF, List.range'_succ, List.foldl_cons] at h2 ⊢
      rw [getZ'_zetaArray k hk, h2]; omega

/-- Let `Sim a f`. Then the layers of lengths `l`, from twiddle index `k`, simulate
`Fips203.nttOuterLoop`. -/
theorem sim_outer (l : List ℕ) : ∀ (a : Array Coeff) (f : Fin Fips203.n → Fips203.Zq) (k : ℕ)
    (h_layers : ∀ x ∈ l, 0 < x ∧ 2 * x ∣ Fips203.n)
    (h_k : k + (l.map (fun x => Fips203.n / (2 * x))).sum ≤ 128), Sim a f →
    Sim (l.foldl (fun (a, k) len => vNttLayer a len k) (a, k)).1
      (Fips203.nttOuterLoop f k l h_layers h_k).1 := by
  induction l with
  | nil => intro a f k _ _ h; simpa [Fips203.nttOuterLoop] using h
  | cons len rest ih =>
    intro a f k h_layers h_k h
    have hmem := h_layers len List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at h_k
    have h_fit : ∀ i, i < Fips203.n / (2 * len) → 0 + i * (2 * len) + 2 * len ≤ Fips203.n := by
      intro i hi
      have h_dvd := Nat.div_mul_cancel hmem.2
      have : (i + 1) * (2 * len) ≤ Fips203.n := by
        rw [← h_dvd]; exact Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have h_kb : ∀ i, i < Fips203.n / (2 * len) → k + i < 128 := by
      intro i hi; omega
    have hm := sim_middle (Fips203.n / (2 * len)) 0 a f len k 0 (by simp) hmem.1 h_fit h_kb h
    have hsnd := Fips203.nttMiddleLoop_snd f len 0 k (Fips203.n / (2 * len)) hmem.1 h_fit h_kb
    have hstate : vNttLayer a len k =
        ((layerF a len k 0 (256 / (2 * len))).1,
          (Fips203.nttMiddleLoop f len 0 k (Fips203.n / (2 * len)) hmem.1 h_fit h_kb).2) := by
      rw [vNttLayer_eq, hsnd, ← hm.2]
    simp only [List.foldl_cons, Fips203.nttOuterLoop]
    rw [hstate]
    exact ih _ _ _ _ _ hm.1

/-- The coefficient array of `toRq f` simulates `f`. -/
theorem sim_toRq (f : Fin Fips203.n → Fips203.Zq) : Sim (toRq f).toArray f := by
  refine ⟨by simp [toRq, ringDegree], fun i => ?_⟩
  have hi : i.val < ringDegree := by simp [ringDegree]
  simp [toRq, getZ', Array.getD_eq_getD_getElem?, hi]

/-- spqr-verify's NTT and VCVio's NTT give the same polynomial. -/
theorem toTq_ntt (f : Fin Fips203.n → Fips203.Zq) :
    toTq (Fips203.ntt f) = MLKEM.Concrete.ntt (toRq f) := by
  have h0 := sim_toRq f
  have hs := sim_outer Fips203.nttLens (toRq f).toArray f 1
    (by simp [Fips203.nttLens, Fips203.n]) (by simp [Fips203.nttLens, Fips203.n]) h0
  change toTq (Fips203.ntt f) = loopNTT (toRq f)
  rw [loopNTT_eq_vLoopNTT]
  unfold vLoopNTT
  rw [show ([128, 64, 32, 16, 8, 4, 2] : List ℕ) = Fips203.nttLens from rfl]
  revert hs
  generalize List.foldl (fun (a, k) len => vNttLayer a len k) ((toRq f).toArray, 1)
    Fips203.nttLens = F
  rcases F with ⟨a, k⟩
  intro hs
  simp only [toTq, toRq]
  refine congrArg (fun v => (⟨v⟩ : Tq)) (Vector.ext ?_)
  intro i hi
  simp only [Vector.getElem_ofFn]
  exact (hs.getZ i hi).symm

/-! ## The inverse NTT -/

/-- `128⁻¹ = 3303` in `ZMod 3329`. A copy of VCVio's private `nInv`. -/
def nInv' : Coeff := 3303

/-- One layer of VCVio's inverse NTT. A copy of VCVio's private `invNttLayer`. -/
def vInvNttLayer (a : Array Coeff) (len : ℕ) (k : ℕ) : Array Coeff × ℕ := Id.run do
  let mut arr := a
  let mut ki := k
  let numGroups := 256 / (2 * len)
  for s in [0:numGroups] do
    let start := s * 2 * len
    let z := getZ' zetaArray ki
    ki := ki - 1
    for jj in [0:len] do
      let j := start + jj
      let t := getZ' arr j
      let u := getZ' arr (j + len)
      arr := arr.set! j (t + u)
      arr := arr.set! (j + len) (z * (u - t))
  return (arr, ki)

/-- VCVio's `loopInvNTT`, with the copies of its private functions. -/
def vLoopInvNTT (fHat : Tq) : Rq :=
  let (a, _) := [2, 4, 8, 16, 32, 64, 128].foldl
    (fun (a, k) len => vInvNttLayer a len k) (fHat.toArray, 127)
  Vector.ofFn fun i => nInv' * getZ' a i.val

/-- VCVio's `loopInvNTT` is `vLoopInvNTT`. -/
theorem loopInvNTT_eq_vLoopInvNTT (fHat : Tq) : loopInvNTT fHat = vLoopInvNTT fHat := rfl

/-- One inverse butterfly at `j` and `j + len` with twiddle `z`. -/
def ibfly (arr : Array Coeff) (z : Coeff) (j len : ℕ) : Array Coeff :=
  (arr.setIfInBounds j (getZ' arr j + getZ' arr (j + len))).setIfInBounds (j + len)
    (z * (getZ' arr (j + len) - getZ' arr j))

/-- The inverse butterflies of one block, at `start + jj` for `jj` in `range' t c`. -/
def innerI (arr : Array Coeff) (z : Coeff) (start len t c : ℕ) : Array Coeff :=
  (List.range' t c).foldl (fun arr jj => ibfly arr z (start + jj) len) arr

/-- The blocks `s` in `range' b c` of one inverse layer, with the twiddle index. -/
def layerI (a : Array Coeff) (len k b c : ℕ) : Array Coeff × ℕ :=
  (List.range' b c).foldl
    (fun p s => (innerI p.1 (getZ' zetaArray p.2) (s * 2 * len) len 0 len, p.2 - 1)) (a, k)

/-- One inverse layer `vInvNttLayer a len k` is the fold `layerI` over its `256 / (2·len)`
blocks. -/
theorem vInvNttLayer_eq (a : Array Coeff) (len k : ℕ) :
    vInvNttLayer a len k = layerI a len k 0 (256 / (2 * len)) := by
  simp [vInvNttLayer, layerI, innerI, ibfly, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size]
  rfl

/-- Let `Sim a f`, and let `j < j + len < 256`. Then one inverse butterfly at `j` and `j + len`
with twiddle `ζk` simulates `Fips203.invNttButterfly`. -/
theorem sim_ibfly {a : Array Coeff} {f : Fin Fips203.n → Fips203.Zq} (h : Sim a f)
    (ζk : Fips203.Zq) (j len : ℕ) (hj : j < 256) (hjl : j + len < 256) :
    Sim (ibfly a (zqEquiv ζk) j len)
      (Fips203.invNttButterfly f ζk ⟨j, hj⟩ ⟨j + len, hjl⟩) := by
  obtain ⟨hs, hv⟩ := h
  refine ⟨by simp [ibfly, hs], fun i => ?_⟩
  have e1 := hv ⟨j, hj⟩
  have e2 := hv ⟨j + len, hjl⟩
  simp only [getZ'] at e1 e2 hv
  simp only [ibfly, getZ', Fips203.invNttButterfly, Function.update, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds, Array.size_setIfInBounds, hs] at e1 e2 ⊢
  by_cases hil : i.val = j + len
  · have : i = ⟨j + len, hjl⟩ := Fin.ext hil
    subst this
    simp [hjl, e1, e2]
  · by_cases hij : i.val = j
    · have : i = ⟨j, hj⟩ := Fin.ext hij
      subst this
      have hl : len ≠ 0 := by simp at hil; omega
      simp [hj, hl, e1, e2]
    · have h1 : i ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
      have h2 : i ≠ ⟨j + len, hjl⟩ := fun h => hil (congrArg Fin.val h)
      simp [Ne.symm hij, Ne.symm hil, h1, h2]
      simpa [Array.getD_eq_getD_getElem?] using hv i

/-- Let `Sim a f`. Then the `c` inverse butterflies of one block, from offset `t`, simulate
`Fips203.invNttInnerLoop` from `start + t`. -/
theorem sim_iinner (c : ℕ) : ∀ (t : ℕ) (a : Array Coeff) (f : Fin Fips203.n → Fips203.Zq)
    (start len : ℕ) (ζk : Fips203.Zq)
    (h1 : ∀ r, r < c → start + t + r < Fips203.n)
    (h2 : ∀ r, r < c → start + t + r + len < Fips203.n), Sim a f →
    Sim (innerI a (zqEquiv ζk) start len t c)
      (Fips203.invNttInnerLoop f ζk (start + t) len c h1 h2) := by
  induction c with
  | zero => intro t a f start len ζk h1 h2 h; simpa [innerI, Fips203.invNttInnerLoop] using h
  | succ c ih =>
    intro t a f start len ζk h1 h2 h
    have hj : start + t < 256 := by simpa using h1 0 (by omega)
    have hjl : start + t + len < 256 := by simpa using h2 0 (by omega)
    have hb := sim_ibfly h ζk (start + t) len hj hjl
    have := ih (t + 1) _ _ start len ζk
      (fun r hr => by have := h1 (r + 1) (by omega); omega)
      (fun r hr => by have := h2 (r + 1) (by omega); omega) hb
    simp only [innerI, List.range'_succ, List.foldl_cons, Fips203.invNttInnerLoop] at this ⊢
    exact this

/-- Let `Sim a f`. Then the `c` blocks of one inverse layer, from block `b` and twiddle index
`k`, simulate `Fips203.invNttMiddleLoop`, and the twiddle index ends at `k - c`. -/
theorem sim_imiddle (c : ℕ) : ∀ (b : ℕ) (a : Array Coeff) (f : Fin Fips203.n → Fips203.Zq)
    (len k startOff : ℕ) (_ : startOff = b * 2 * len) (h_pos : 0 < len)
    (h_fit : ∀ i, i < c → startOff + i * (2 * len) + 2 * len ≤ Fips203.n)
    (h_k : ∀ i, i < c → k - i < 128) (h_nb : c ≤ k + 1), Sim a f →
    Sim (layerI a len k b c).1
        (Fips203.invNttMiddleLoop f len startOff k c h_pos h_fit h_k h_nb).1 ∧
      (layerI a len k b c).2 = k - c := by
  induction c with
  | zero =>
    intro b a f len k startOff _ h_pos h_fit h_k h_nb h
    simpa [layerI, Fips203.invNttMiddleLoop] using h
  | succ c ih =>
    intro b a f len k startOff hst h_pos h_fit h_k h_nb h
    subst hst
    have hk : k < 128 := by simpa using h_k 0 (by omega)
    have hfit := h_fit 0 (by omega)
    have hin := sim_iinner len 0 a f (b * 2 * len) len (Fips203.zetaTable ⟨k, hk⟩)
      (fun r hr => by simp at hfit ⊢; omega) (fun r hr => by simp at hfit ⊢; omega) h
    have := ih (b + 1) _ _ len (k - 1) (b * 2 * len + 2 * len) (by ring) h_pos
      (fun i hi => by have := h_fit (i + 1) (by omega); simp only [Fips203.n] at this ⊢; nlinarith)
      (fun i hi => by have := h_k (i + 1) (by omega); omega) (by omega) hin
    refine ⟨?_, ?_⟩
    · simpa [layerI, List.range'_succ, Fips203.invNttMiddleLoop, getZ'_zetaArray k hk]
        using this.1
    · have h2 := this.2
      simp only [layerI, List.range'_succ, List.foldl_cons] at h2 ⊢
      rw [getZ'_zetaArray k hk, h2]; omega

/-- Let `Sim a f`. Then the inverse layers of lengths `l`, from twiddle index `k`, simulate
`Fips203.invNttOuterLoop`. -/
theorem sim_iouter (l : List ℕ) : ∀ (a : Array Coeff) (f : Fin Fips203.n → Fips203.Zq) (k : ℕ)
    (h_layers : ∀ x ∈ l, 0 < x ∧ 2 * x ∣ Fips203.n)
    (h_k : k + 1 ≥ (l.map (fun x => Fips203.n / (2 * x))).sum) (h_k128 : k < 128), Sim a f →
    Sim (l.foldl (fun (a, k) len => vInvNttLayer a len k) (a, k)).1
      (Fips203.invNttOuterLoop f k l h_layers h_k h_k128).1 := by
  induction l with
  | nil => intro a f k _ _ _ h; simpa [Fips203.invNttOuterLoop] using h
  | cons len rest ih =>
    intro a f k h_layers h_k h_k128 h
    have hmem := h_layers len List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at h_k
    have h_fit : ∀ i, i < Fips203.n / (2 * len) → 0 + i * (2 * len) + 2 * len ≤ Fips203.n := by
      intro i hi
      have h_dvd := Nat.div_mul_cancel hmem.2
      have : (i + 1) * (2 * len) ≤ Fips203.n := by
        rw [← h_dvd]; exact Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have h_kb : ∀ i, i < Fips203.n / (2 * len) → k - i < 128 := by
      intro i hi; omega
    have h_nb : Fips203.n / (2 * len) ≤ k + 1 := by omega
    have hm := sim_imiddle (Fips203.n / (2 * len)) 0 a f len k 0 (by simp) hmem.1 h_fit h_kb
      h_nb h
    have hsnd := Fips203.invNttMiddleLoop_snd f len 0 k (Fips203.n / (2 * len)) hmem.1 h_fit
      h_kb h_nb
    have hstate : vInvNttLayer a len k =
        ((layerI a len k 0 (256 / (2 * len))).1,
          (Fips203.invNttMiddleLoop f len 0 k (Fips203.n / (2 * len)) hmem.1 h_fit h_kb
            h_nb).2) := by
      rw [vInvNttLayer_eq, hsnd, ← hm.2]
    simp only [List.foldl_cons, Fips203.invNttOuterLoop]
    rw [hstate]
    exact ih _ _ _ _ _ _ hm.1

/-- The coefficient array of the polynomial kernel is the array of the vector. -/
theorem kernel_toArray (v : Rq) : coeffRing.kernel.toArray v = v.toArray := rfl

/-- `toTq f` and `toRq f` have the same coefficient array. -/
theorem toTq_toArray (f : Fin Fips203.n → Fips203.Zq) : (toTq f).toArray = (toRq f).toArray := by
  simp only [toTq, LatticeCrypto.TransformPoly.toArray]
  exact kernel_toArray _

/-- spqr-verify's inverse NTT and VCVio's inverse NTT give the same polynomial. -/
theorem toRq_invNtt (f : Fin Fips203.n → Fips203.Zq) :
    toRq (Fips203.invNtt f) = MLKEM.Concrete.invNTT (toTq f) := by
  have h0 : Sim (toTq f).toArray f := by rw [toTq_toArray]; exact sim_toRq f
  have hs := sim_iouter Fips203.invNttLens (toTq f).toArray f 127
    (by simp [Fips203.invNttLens, Fips203.n]) (by simp [Fips203.invNttLens, Fips203.n])
    (by omega) h0
  change toRq (Fips203.invNtt f) = loopInvNTT (toTq f)
  rw [loopInvNTT_eq_vLoopInvNTT]
  unfold vLoopInvNTT
  rw [show ([2, 4, 8, 16, 32, 64, 128] : List ℕ) = Fips203.invNttLens from rfl]
  revert hs
  generalize List.foldl (fun (a, k) len => vInvNttLayer a len k) ((toTq f).toArray, 127)
    Fips203.invNttLens = F
  rcases F with ⟨a, k⟩
  intro hs
  simp only [toRq]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, Fips203.invNtt, Fips203.invNttScale, map_mul]
  rw [hs.getZ i hi]
  rfl

/-! ## `MultiplyNTTs` -/

/-- VCVio's `multiplyNTTs`, with `getZ'` for the private `getZ`. -/
def vMultiplyNTTs (fHat gHat : Tq) : Tq :=
  let fa := fHat.toArray
  let ga := gHat.toArray
  ⟨Vector.ofFn fun idx =>
    let pos := idx.val
    let group := pos / 4
    let z := getZ' zetaArray (64 + group)
    let gamma := if (pos / 2) % 2 == 0 then z else -z
    let base := (pos / 2) * 2
    let a0 := getZ' fa base
    let a1 := getZ' fa (base + 1)
    let b0 := getZ' ga base
    let b1 := getZ' ga (base + 1)
    let c := baseCaseMultiply a0 a1 b0 b1 gamma
    if pos % 2 == 0 then c.1 else c.2⟩

/-- VCVio's `multiplyNTTs` is `vMultiplyNTTs`. -/
theorem multiplyNTTs_eq_vMultiplyNTTs (fHat gHat : Tq) :
    MLKEM.Concrete.multiplyNTTs fHat gHat = vMultiplyNTTs fHat gHat := rfl

/-- `2 · BitRev₇(i) + 1` is `BitRev₇(64 + ⌊i/2⌋)` for even `i`, and that plus 128 for odd `i`. -/
theorem two_bitRev7_add_one (i : Fin 128) :
    2 * (Fips203.bitRev7Table i).val + 1 =
      if i.val % 2 = 0 then bitRev7 (64 + i.val / 2) else bitRev7 (64 + i.val / 2) + 128 := by
  revert i; decide

/-- The twiddle `γᵢ` of spqr-verify is the signed table entry of VCVio. -/
theorem gammaForPair_eq (m : ℕ) (hm : m < 128) :
    zqEquiv (Fips203.gammaForPair ⟨m, hm⟩) =
      if m % 2 = 0 then getZ' zetaArray (64 + m / 2) else -getZ' zetaArray (64 + m / 2) := by
  have hk : 64 + m / 2 < 128 := by omega
  rw [getZ'_zetaArray _ hk]
  have h := two_bitRev7_add_one ⟨m, hm⟩
  simp only [Fips203.gammaForPair, Fips203.zetaTable, map_pow, zqEquiv_ζ, bitRev7Table_val] at h ⊢
  split_ifs at h ⊢ with hpar
  · rw [h]
  · have h128 : zeta ^ 128 = -1 := by
      rw [← zqEquiv_ζ, ← map_pow, Fips203.ζ_pow_128, map_neg, map_one]
    rw [h, pow_add, h128, mul_neg_one]

/-- spqr-verify's `MultiplyNTTs` and VCVio's `multiplyNTTs` give the same polynomial. -/
theorem toTq_multiplyNTTs (f g : Fin Fips203.n → Fips203.Zq) :
    toTq (Fips203.multiplyNTTs f g) = MLKEM.Concrete.multiplyNTTs (toTq f) (toTq g) := by
  rw [multiplyNTTs_eq_vMultiplyNTTs]
  unfold vMultiplyNTTs
  rw [toTq_toArray, toTq_toArray]
  have hf := sim_toRq f
  have hg := sim_toRq g
  simp only [toTq, toRq]
  refine congrArg (fun v => (⟨v⟩ : Tq)) (Vector.ext ?_)
  intro i hi
  have hi' : i < 256 := hi
  have hm : i / 2 < 128 := by omega
  have ha0 := hf.getZ (i / 2 * 2) (by omega)
  have ha1 := hf.getZ (i / 2 * 2 + 1) (by omega)
  have hb0 := hg.getZ (i / 2 * 2) (by omega)
  have hb1 := hg.getZ (i / 2 * 2 + 1) (by omega)
  have hγ := gammaForPair_eq (i / 2) hm
  have h4 : i / 4 = i / 2 / 2 := by omega
  simp only [Vector.getElem_ofFn, h4] at ⊢
  simp only [toRq, Vector.toArray_ofFn] at ha0 ha1 hb0 hb1
  simp only [Fips203.multiplyNTTs, Fips203.baseCaseMultiply, MLKEM.Concrete.baseCaseMultiply,
    beq_iff_eq, ← hγ]
  have e0 : 2 * (i / 2) = i / 2 * 2 := by ring
  simp only [Fin.cast_mk, e0]
  split_ifs <;> simp [map_add, map_mul, ha0, ha1, hb0, hb1]

end SpqrBridge
