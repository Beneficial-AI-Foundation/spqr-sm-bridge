/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.ErasureCode.Interpolation
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.DecodedMessage.DecodedMessage
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.AddChunk
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.New
import SecureMessaging.ErasureCode.Streaming
import Mathlib.LinearAlgebra.Lagrange
import Spqr.Auxiliary.Aeneas.SpecImpExists

/-!
# `PolyDecoder` is a sound stream decoder

`polyStreamDecoder K hKN codec` is Rust `PolyDecoder` of `src/encoding/polynomial.rs` as a
secure-messaging `StreamDecoder` for payloads of `K` chunks, with initial state
`PolyDecoder::new(32 · K)`. A decoder state `d` is honest for `msg` if `Inv msg d` holds: `d`
holds only points of `msg`.

## Main results

* `polyStreamDecoder_sound`: if `0 < K ≤ 2¹⁶`, then for every payload `p` and every nonempty list
  of counters, the decoder that receives the chunks of `p` at those counters decodes to `none` or
  `some p`.

## Proof

* `inv_empty`: the empty decoder is honest for every payload.
* `add_chunk_inv`: adding the chunk of `msg` at an index below `2¹⁶` keeps the decoder honest.
* `decoded_unflatten`: from an honest state, the bytes that `decoded_message` returns are the
  payload, since `decodedValue_eq` interpolates each word on the polynomial of its slot.
* `StreamDecoder.Sound.of_inv` turns these steps into soundness, with the invariant
  `Inv (codec.ser p)`.
-/

open Aeneas Aeneas.Std Polynomial spqr.encoding.polynomial spqr.encoding.gf

namespace SpqrBridge.L2

/-- If `K ≤ 2¹⁶`, then the empty decoder is honest for `codec.ser p` for every payload `p`. -/
theorem inv_empty {M : Type} (K : ℕ) (hKN : K ≤ 2 ^ 16) (codec : Codec M K) (p : M) :
    Inv (codec.ser p) (polyStreamDecoder K hKN codec).empty := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [polyStreamDecoder, emptyDecoder, UScalar.ofNatCore_val_eq]
  · apply PolyDecoder.PointsValid_of_forall_nil
    intro s hs
    simp only [polyStreamDecoder, emptyDecoder, Array.make_val, List.mem_replicate] at hs
    rw [hs.2]; rfl
  · intro s hs pt hpt
    simp only [polyStreamDecoder, emptyDecoder, Array.make_val] at hpt
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_replicate] at hpt
    cases hpt

/-! ## The bytes that `decoded_message` returns from an honest state -/

open spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder

theorem lookupY_some (l : List Pt) (x : ℕ) (y : GF16) (h : lookupY l x = some y) :
    ∃ pt ∈ l, pt.x.value.val = x ∧ pt.y = y := by
  induction l with
  | nil => simp [lookupY] at h
  | cons p rest ih =>
    simp only [lookupY] at h
    split at h
    · obtain ⟨pt, hpt, h1, h2⟩ := ih h
      exact ⟨pt, List.mem_cons_of_mem _ hpt, h1, h2⟩
    · split at h
      · simp only [Option.some.injEq] at h
        exact ⟨p, List.mem_cons_self, by omega, h⟩
      · cases h

theorem codePoly_degree_lt {K : ℕ} (hKN : K ≤ 2 ^ 16) (msg : Fin K → Sym) (j : ℕ) :
    (codePoly msg j).degree < K := by
  have := Lagrange.degree_interpolate_lt (r := fun k : ℕ => (wordAt msg k j).toGF216)
    (nodes_injOn K hKN)
  simpa [codePoly] using this

/-- If `K ≤ 2¹⁶`, `d` is honest for `msg` and every slot of `d` has the points it needs, then for
`k < 16 · K` the value `decodedValue` at `k` is word `k % 16` of chunk `k / 16`. -/
theorem decodedValue_eq {K : ℕ} (hKN : K ≤ 2 ^ 16) (msg : Fin K → Sym) (d : PolyDecoder)
    (hinv : Inv msg d) (hfull : ¬someIncomplete d.pts d.pts_needed 0 16) (k : ℕ)
    (hk : k < 16 * K) :
    decodedValue d.pts d.pts_needed k =
      (word (msg ⟨k / 16, by omega⟩) (k % 16)).toGF216 := by
  obtain ⟨hneed, hvalid, hon⟩ := hinv
  have hs16 : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hx : k / 16 % 2 ^ 16 = k / 16 := Nat.mod_eq_of_lt (by omega)
  have h0 : 16 * K % 16 = 0 := by omega
  have h1 : 16 * K / 16 = K := by omega
  have hnode := codePoly_eval_node hKN msg (k % 16) ⟨k / 16, by omega⟩
  simp only at hnode
  have hslot : ∀ pt ∈ (d.pts.val[k % 16]'(by simp; omega)).val,
      pt.y.toGF216 = (codePoly msg (k % 16)).eval pt.x.toGF216 := by
    intro pt hpt
    apply hon _ hs16
    rwa [getElem!_pos _ _ (by simp; omega)]
  unfold decodedValue
  simp only [hx]
  split
  · rename_i y hy
    obtain ⟨pt, hpt, hptx, hpty⟩ := lookupY_some _ _ _ hy
    rw [← hpty, hslot pt hpt, GF16.toGF216, hptx, hnode]
  · have hnp : necessaryPoints d.pts_needed (k % 16) = K := by
      simp only [necessaryPoints, hneed, h0, h1, Nat.not_lt_zero, ite_false, add_zero]
    rw [hnp]
    set l := (d.pts.val[k % 16]'(by simp; omega)).val with hl
    have hlen : K ≤ l.length := by
      by_contra hlt
      apply hfull
      refine ⟨k % 16, hs16, Nat.zero_le _, hs16, ?_⟩
      simp only [hneed, h0, h1, Nat.not_lt_zero, ite_false, add_zero, alloc.vec.Vec.length]
      exact Nat.lt_of_not_le hlt
    have hsorted : PolyDecoder.SlotSorted (l.take K) :=
      List.Pairwise.sublist (List.take_sublist _ _) (hvalid.slot (k % 16) hs16)
    have htake_len : (l.take K).length = K := by simp; omega
    have heq := lagrangeInterpolantSum_eq_of_on (l.take K) hsorted (codePoly msg (k % 16))
      (by rw [htake_len]; exact codePoly_degree_lt hKN msg _)
      (fun pt hpt => hslot pt (List.mem_of_mem_take hpt))
    rw [htake_len] at heq
    rw [heq, hnode]

/-- If `K ≤ 2¹⁶`, `d` is honest for `msg` and `decoded_message d` returns bytes `v`, then
`unflatten K v = msg`. -/
theorem decoded_unflatten {K : ℕ} (hKN : K ≤ 2 ^ 16) (msg : Fin K → Sym) (d : PolyDecoder)
    (hinv : Inv msg d) (v : alloc.vec.Vec U8) (hd : decoded_message d = .ok (some v)) :
    unflatten K v.val = msg := by
  have hmax := usize_max_ge
  have hspec := WP.post_of_ok (decoded_message_spec d hinv.2.1 (by rw [hinv.1]; omega)) hd
  simp only at hspec
  obtain ⟨_, hfull, hlen, hbytes⟩ := hspec
  rw [hinv.1] at hlen
  simp only [alloc.vec.Vec.length] at hlen
  funext c
  apply Aeneas.Std.Array.ext
  simp only [unflatten, Array.make_val]
  apply List.ext_getElem (by simp)
  intro b hb1 hb2
  simp only [List.length_ofFn] at hb1
  rw [List.getElem_ofFn, ← getElem!_pos (msg c).val b hb2]
  simp only
  -- the word index of byte `32 c + b`
  have hc := c.2
  set k := 16 * c.val + b / 2 with hk
  have hk0 : 2 * k < v.val.length := by omega
  have hk1 : 2 * k + 1 < v.val.length := by omega
  have hw := hbytes k (v.val[2 * k]!) (v.val[2 * k + 1]!)
    (by rw [getElem!_pos v.val _ hk0]; exact List.getElem?_eq_getElem hk0)
    (by rw [getElem!_pos v.val _ hk1]; exact List.getElem?_eq_getElem hk1)
  rw [zero_add, decodedValue_eq hKN msg d hinv hfull k (by omega)] at hw
  have hkc : (⟨k / 16, by omega⟩ : Fin K) = c := Fin.ext (by simp only; omega)
  have hkm : k % 16 = b / 2 := by omega
  rw [hkc, hkm] at hw
  have hb := (v.val[2 * k]!).hBounds
  have hb' := (v.val[2 * k + 1]!).hBounds
  have hm1 := ((msg c).val[2 * (b / 2)]!).hBounds
  have hm2 := ((msg c).val[2 * (b / 2) + 1]!).hBounds
  simp only [UScalarTy.numBits] at hb hb' hm1 hm2
  have hw' := natToGF216_inj (by omega) (by simp only [word]; omega) hw
  simp only [word] at hw'
  have hd1 : (v.val[2 * k]!).val = ((msg c).val[2 * (b / 2)]!).val := by omega
  have hd2 : (v.val[2 * k + 1]!).val = ((msg c).val[2 * (b / 2) + 1]!).val := by omega
  rcases Nat.even_or_odd b with ⟨r, hr⟩ | ⟨r, hr⟩
  · have e1 : 32 * c.val + b = 2 * k := by omega
    have e2 : 2 * (b / 2) = b := by omega
    rw [e1]
    rw [e2] at hd1
    exact UScalar.eq_of_val_eq hd1
  · have e1 : 32 * c.val + b = 2 * k + 1 := by omega
    have e2 : 2 * (b / 2) + 1 = b := by omega
    rw [e1]
    rw [e2] at hd2
    exact UScalar.eq_of_val_eq hd2

/-! ## `add_chunk` of a chunk of the payload keeps the state honest -/

/-- A slot with strictly increasing 16-bit abscissae has at most `2¹⁶` points. -/
theorem slotSorted_length_le (l : List Pt) (hs : PolyDecoder.SlotSorted l) :
    l.length ≤ 2 ^ 16 := by
  let f : Pt → Fin (2 ^ 16) := fun p =>
    ⟨p.x.value.val, by have := p.x.value.hBounds; simp only [UScalarTy.numBits] at this; omega⟩
  have hnd : (l.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hs.imp (fun {a b} h e => ?_)
    have := congrArg Fin.val e
    simp only [f] at this
    omega
  have := hnd.length_le_card
  simpa using this

theorem mem_of_isSortedPushResult {old new_ : List Pt} {p x : Pt}
    (h : IsSortedPushResult old new_ p) (hx : x ∈ new_) : x ∈ old ∨ x = p := by
  obtain ⟨j, _, h | ⟨_, h⟩⟩ := h <;> subst h <;>
    simp only [List.mem_append, List.mem_singleton] at hx <;>
    rcases hx with (hx | hx) | hx
  · exact Or.inl (List.mem_of_mem_take hx)
  · exact Or.inr hx
  · exact Or.inl (List.mem_of_mem_drop hx)
  · exact Or.inl (List.mem_of_mem_take hx)
  · exact Or.inr hx
  · exact Or.inl (List.mem_of_mem_drop hx)

theorem ite_imp_or {c : Prop} [Decidable c] {A B : Prop} (h : if c then A else B) : A ∨ B := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact Or.inl h
  · rw [ite_eq_right hc] at h; exact Or.inr h

theorem toChunk_index_val (n : ℕ) (hn : n < 2 ^ 16) (data : Sym) :
    (toChunk n data).index.val = n := by
  simp only [toChunk, UScalar.val]
  exact Nat.mod_eq_of_lt hn

/-- If `d` is honest for `msg`, `n < 2¹⁶` and `add_chunk` of the chunk `(n, codeChunk msg n)`
returns `d'`, then `d'` is honest for `msg`. -/
theorem add_chunk_inv {K : ℕ} (msg : Fin K → Sym) (d : PolyDecoder) (hinv : Inv msg d)
    (n : ℕ) (hn : n < 2 ^ 16) (d' : PolyDecoder)
    (h : add_chunk d (toChunk n (codeChunk msg n)) = .ok d') : Inv msg d' := by
  have hmax := usize_max_ge
  obtain ⟨hneed, hvalid, hon⟩ := hinv
  have hidx := toChunk_index_val n hn (codeChunk msg n)
  have hcap : ∀ k, k < 16 → (d.pts[k]!).length + 17 ≤ Usize.max := by
    intro k hk
    have := slotSorted_length_le _ (hvalid.slot! k hk)
    simp only [Array.getElem!_Nat_eq, alloc.vec.Vec.length]
    omega
  have hover : (toChunk n (codeChunk msg n)).index * 16 + 16 ≤ Usize.max := by
    rw [hidx]; omega
  have hspec := WP.post_of_ok (add_chunk_spec d _ hover hcap) h
  have hvalid' := WP.post_of_ok (add_chunk_spec_valid d _ hover hcap hvalid) h
  obtain ⟨hneed', _, selfs, h0, h16, hstep⟩ := hspec
  refine ⟨by rw [hneed', hneed], hvalid', ?_⟩
  -- every intermediate state stores only points on the slot polynomials
  have hall : ∀ m, m ≤ 16 → ∀ s < 16, ∀ pt ∈ ((selfs m).pts.val[s]!).val,
      pt.y.toGF216 = (codePoly msg s).eval pt.x.toGF216 := by
    intro m
    induction m with
    | zero => intro _; rw [h0]; exact hon
    | succ m ih =>
      intro hm s hs pt hpt
      obtain ⟨_, _, _, hpidx, p, hpx, hpy, hpush⟩ := hstep m (by omega)
      simp only [hidx] at hpidx hpx hpush
      have hpoly : (n * 16 + m) % 16 = m := by omega
      simp only [hpoly] at hpush
      -- the pushed point lies on the polynomial of slot `m`
      have hp : p.y.toGF216 = (codePoly msg m).eval p.x.toGF216 := by
        have hw := word_chunkOfWords (codeWord msg n) m (by omega) (gfToNat_lt _)
        simp only [word, toChunk, codeChunk, Array.getElem!_Nat_eq] at hpy hw
        rw [GF16.toGF216, GF16.toGF216, hpy, hpx, hpidx, show m * 2 = 2 * m by ring]
        rw [show (chunkOfWords (codeWord msg n)).val[2 * m]!.val * 256 +
            (chunkOfWords (codeWord msg n)).val[2 * m + 1]!.val = codeWord msg n m by omega]
        exact toGF216_gfToNat _
      rcases ite_imp_or hpush with ⟨hother, hres⟩ | hpush
      · by_cases hsm : s = m
        · subst hsm
          rcases mem_of_isSortedPushResult hres hpt with hold | rfl
          · exact ih (by omega) s hs pt hold
          · exact hp
        · have := hother s hsm
          rw [Array.getElem!_Nat_eq] at this
          rw [this] at hpt
          exact ih (by omega) s hs pt hpt
      · rw [hpush] at hpt
        exact ih (by omega) s hs pt hpt
  rw [← h16]
  exact hall 16 le_rfl

/-- If `d` is honest for `msg` and `n < 2¹⁶`, then `add_chunk` of any chunk with index `n`
succeeds. -/
theorem add_chunk_ok {K : ℕ} (msg : Fin K → Sym) (d : PolyDecoder) (hinv : Inv msg d)
    (n : ℕ) (hn : n < 2 ^ 16) (data : Sym) :
    ∃ d', add_chunk d (toChunk n data) = .ok d' := by
  have hmax := usize_max_ge
  have hcap : ∀ k, k < 16 → (d.pts[k]!).length + 17 ≤ Usize.max := by
    intro k hk
    have := slotSorted_length_le _ (hinv.2.1.slot! k hk)
    simp only [Array.getElem!_Nat_eq, alloc.vec.Vec.length]
    omega
  obtain ⟨d', hd', -⟩ := WP.spec_imp_exists
    (add_chunk_spec d (toChunk n data) (by rw [toChunk_index_val n hn]; omega) hcap)
  exact ⟨d', hd'⟩

/-- If `K ≤ 2¹⁶` and `d` is honest for `msg`, then `decoded_message d` succeeds. -/
theorem decoded_message_ok {K : ℕ} (hKN : K ≤ 2 ^ 16) (msg : Fin K → Sym) (d : PolyDecoder)
    (hinv : Inv msg d) : ∃ r, decoded_message d = .ok r := by
  have hmax := usize_max_ge
  obtain ⟨r, hr, -⟩ := WP.spec_imp_exists
    (decoded_message_spec d hinv.2.1 (by rw [hinv.1]; omega))
  exact ⟨r, hr⟩

/-! ## Soundness -/

/-- If `K ≤ 2¹⁶` and `d` is honest for `codec.ser p`, then `polyStreamDecoder` decodes `d` to
`none` or `some p`. -/
theorem decodedPayload_honest {M : Type} (K : ℕ) (hKN : K ≤ 2 ^ 16) (codec : Codec M K)
    (d : PolyDecoder) (p : M) (hd : Inv (codec.ser p) d) :
    (polyStreamDecoder K hKN codec).decodedPayload d = none ∨
      (polyStreamDecoder K hKN codec).decodedPayload d = some p := by
  simp only [polyStreamDecoder]
  rcases hm : (decoded_message d).match with v | _ | _
  · rcases v with _ | v
    · exact Or.inl rfl
    · right
      show codec.parse (unflatten K v.val) = some p
      rw [decoded_unflatten hKN (codec.ser p) d hd v (Result.match.isOk.mp hm), codec.parse_ser]
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- If `0 < K ≤ 2¹⁶`, then `polyStreamDecoder K hKN codec` is sound for `ecp K hK hKN codec`: after
it receives the chunks of a payload `p` at a nonempty list of counters, it decodes to `none` or
`some p`. -/
-- ANCHOR: polyStreamDecoder_sound
theorem polyStreamDecoder_sound {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (codec : Codec M K) :
    (polyStreamDecoder K hKN codec).Sound (ecp K hK hKN codec)
-- ANCHOR_END: polyStreamDecoder_sound
    := by
  refine ErasureCodePayload.Streaming.StreamDecoder.Sound.of_inv (fun p d => Inv (codec.ser p) d)
    (inv_empty K hKN codec) fun d p i hd => ?_
  have hinv : Inv (codec.ser p)
      ((polyStreamDecoder K hKN codec).addChunk d ((ecp K hK hKN codec).encode p i)) := by
    simp only [polyStreamDecoder, ErasureCodePayload.encode, ErasureCodePayload.counterIndex,
      ecp, ec]
    rcases hm : (add_chunk d (toChunk (i % 2 ^ 16) (codeChunk (codec.ser p) (i % 2 ^ 16)))).match
      with d' | _ | _
    · exact add_chunk_inv (codec.ser p) d hd (i % 2 ^ 16) (Nat.mod_lt _ (by norm_num)) d'
        (Result.match.isOk.mp hm)
    · exact hd
    · exact hd
  exact ⟨hinv, decodedPayload_honest K hKN codec _ p hinv⟩

end SpqrBridge.L2

#print axioms SpqrBridge.L2.polyStreamDecoder_sound
