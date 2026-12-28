/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.Adapter
import SpqrBridge.Code.CodePrims
import Spqr.Specs.IncrementalMlkem768.EkMatchesHeader
import Spqr.Auxiliary.Aeneas.Slice
import Spqr.Specs.IncrementalMlkem768.Encaps2

/-!
# Facts about `codePrims`

* Output lengths: `fipsKeyGen` and `codePrims.keyGen` give the lengths of the code, and so do
  `fipsEncaps1` on headers of at least 64 bytes and `codePrims.encaps1` on 64-byte headers. A
  successful `encaps2` gives 128 bytes and a successful `decaps` 32 bytes. The MAC has 32 bytes
  when the key and the data each have at most `u32::MAX` bytes. The MAC length rests on the HMAC
  axiom `hmac_sha256_tag32_spec`.
* `codePrims.ekMatches` accepts a generated key.
* Agreement with the code: `encaps2` succeeds on a 1152-byte key and a 2080-byte state, and
  where the code's `encaps2` or `decaps` succeeds, `codePrims` returns its result.
* List facts: cutting a list of `32 K` elements into `K` blocks of 32 and joining them back.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel

/-- The secret key, header and vector of `fipsKeyGen r` have 2400, 64 and 1152 bytes. -/
theorem fipsKeyGen_lengths (r : Bytes) :
    (fipsKeyGen r).1.length = 2400 ∧ (fipsKeyGen r).2.1.length = 64 ∧
      (fipsKeyGen r).2.2.length = 1152 := by
  simp only [fipsKeyGen, Fips203.Refinement.keyPairList_length,
    Fips203.Refinement.toU8List_length, and_self]

/-- If `hdr` has at least 64 bytes, then the encapsulation state, `ct1` and shared secret of
`fipsEncaps1 hdr r` have 2080, 960 and 32 bytes. -/
theorem fipsEncaps1_lengths (hdr r : Bytes) (h : 64 ≤ hdr.length) :
    (fipsEncaps1 hdr r).1.length = 2080 ∧ (fipsEncaps1 hdr r).2.1.length = 960 ∧
      (fipsEncaps1 hdr r).2.2.length = 32 := by
  simp only [fipsEncaps1, h, _root_.dite_true, Fips203.Refinement.toU8List_length,
    Fips203.Refinement.ct1List_length]
  exact ⟨rfl, trivial, trivial⟩

/-- Key generation returns a 2400-byte `dk`, a 64-byte header and a 1152-byte vector. -/
theorem keyGen_lengths (r : Bytes) :
    (codePrims.keyGen r).1.length = 2400 ∧ (codePrims.keyGen r).2.1.length = 64 ∧
      (codePrims.keyGen r).2.2.length = 1152 := by
  exact fipsKeyGen_lengths r

/-- On a 64-byte header, `Encaps1` returns a 2080-byte state, a 960-byte `ct1` and a 32-byte
shared secret. -/
theorem encaps1_lengths (hdr r : Bytes) (h : hdr.length = 64) :
    (codePrims.encaps1 hdr r).1.length = 2080 ∧ (codePrims.encaps1 hdr r).2.1.length = 960 ∧
      (codePrims.encaps1 hdr r).2.2.length = 32 := by
  exact fipsEncaps1_lengths hdr r (by omega)

/-- `codePrims.ekMatches` accepts the header `pk1Bytes seed` and vector `pk2Bytes seed` of the key
generated from `seed`. -/
theorem codePrims_ekMatches_generated (seed : Fin 64 → UInt8) :
    codePrims.ekMatches (Fips203.Refinement.toU8List (Fips203.Refinement.pk1Bytes seed))
      (Fips203.Refinement.toU8List (Fips203.Refinement.pk2Bytes seed)) = true := by
  let ek : alloc.vec.Vec Std.U8 :=
    alloc.vec.Vec.from (Fips203.Refinement.toU8List (Fips203.Refinement.pk2Bytes seed))
      (by simp only [Fips203.Refinement.toU8List_length]; scalar_tac)
  let hdr : alloc.vec.Vec Std.U8 :=
    alloc.vec.Vec.from (Fips203.Refinement.toU8List (Fips203.Refinement.pk1Bytes seed))
      (by simp only [Fips203.Refinement.toU8List_length]; scalar_tac)
  have hs := incremental_mlkem768.ek_matches_header_generated seed ek hdr
    (alloc.vec.Vec.from_val _ _) (alloc.vec.Vec.from_val _ _)
  obtain ⟨b, hb⟩ := exists_ok_of_spec hs
  have hb' := WP.post_of_ok hs hb
  have := codePrims_seededAgrees.ekMatches ek hdr b hb
  rw [hb', alloc.vec.Vec.from_val, alloc.vec.Vec.from_val] at this
  exact this

/-- Cutting a list of `32 K` elements into `K` blocks of 32 and joining them gives the list. -/
theorem flatten_ofFn_blocks {α : Type} (K : ℕ) (l : List α) (h : l.length = 32 * K) :
    (List.ofFn fun i : Fin K => (l.drop (32 * i.val)).take 32).flatten = l := by
  induction K generalizing l with
  | zero => simp_all only [Nat.mul_zero, List.length_eq_zero_iff, List.ofFn_zero,
      List.flatten_nil]
  | succ K ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    have hd : (List.ofFn fun i : Fin K => (l.drop (32 * (i.val + 1))).take 32) =
        List.ofFn fun i : Fin K => ((l.drop 32).drop (32 * i.val)).take 32 := by
      congr 1; funext i; rw [List.drop_drop]; congr 2; ring
    simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero, Fin.val_succ]
    rw [hd, ih (l.drop 32) (by rw [List.length_drop, h]; ring_nf; omega), List.take_append_drop]

/-- A successful `encaps2` returns 128 bytes. -/
theorem encaps2_ok_length (ek es ct2 : alloc.vec.Vec Std.U8)
    (h : incremental_mlkem768.encaps2 ek es = ok ct2) : ct2.length = 128 := by
  simp only [incremental_mlkem768.encaps2, lift, bind_ok, Result.bind_eq_ok] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, c, -, hv⟩ := h
  rw [alloc.vec.Vec.length, Slice.to_vec_U8_ok_val hv, Array.val_to_slice,
    Aeneas.Std.Array.length_eq]
  rfl

/-- A successful `decaps` returns 32 bytes. -/
theorem decaps_ok_length (dk ct1 ct2 ss : alloc.vec.Vec Std.U8)
    (h : incremental_mlkem768.decaps dk ct1 ct2 = ok ss) : ss.length = 32 := by
  simp only [incremental_mlkem768.decaps, lift, bind_ok, Result.bind_eq_ok] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, c, -, hv⟩ := h
  rw [alloc.vec.Vec.length, Slice.to_vec_U8_ok_val hv, Array.val_to_slice,
    Aeneas.Std.Array.length_eq]
  rfl

/-- On a key and data of at most `u32::MAX` bytes, the MAC has 32 bytes. -/
theorem mac_length_u32 (k d : Bytes) (hk : k.length ≤ Std.U32.max) (hd : d.length ≤ Std.U32.max) :
    (codePrims.mac k d).length = 32 := by
  have hu : Std.U32.max ≤ Std.Usize.max := by scalar_tac
  let ks : Slice Std.U8 := Slice.from k (le_trans hk hu)
  let ds : Slice Std.U8 := Slice.from d (le_trans hd hu)
  have hs := libcrux_hmac.hmac_sha256_tag32_spec ks ds
    (by simp only [ks, Slice.length, Slice.from_val]; exact hk)
    (by simp only [ds, Slice.length, Slice.from_val]; exact hd)
  obtain ⟨t, ht⟩ := exists_ok_of_spec hs
  have := codePrims_seededAgrees.mac ks ds t ht
  simp only [ks, ds, Slice.from_val] at this
  have hl := WP.post_of_ok hs ht
  rw [this]
  exact hl

/-! ## Agreement with the code -/

/-- Where the code's `encaps2` succeeds, `codePrims.encaps2` with any header is its result, of
128 bytes. -/
theorem encaps2_agree (ek es ct2 : alloc.vec.Vec Std.U8) (hdr : Bytes)
    (h : incremental_mlkem768.encaps2 ek es = ok ct2) :
    codePrims.encaps2 es.val hdr ek.val = ct2.val ∧ ct2.length = 128 := by
  exact ⟨codePrims_seededAgrees.encaps2 ek es ct2 hdr h, encaps2_ok_length ek es ct2 h⟩

/-- If `ek.length = 1152` and `es.length = 2080`, then `incremental_mlkem768.encaps2 ek es = ok ct2`
for some `ct2`. -/
theorem encaps2_ok (ek es : alloc.vec.Vec Std.U8) (hek : ek.length = 1152)
    (hes : es.length = 2080) : ∃ ct2, incremental_mlkem768.encaps2 ek es = ok ct2 := by
  exact exists_ok_of_spec (incremental_mlkem768.encaps2_spec ek es hek hes)

/-- Where the code's `decaps` succeeds, `codePrims.decaps` is its result, of 32 bytes. -/
theorem decaps_agree (dk ct1 ct2 ss : alloc.vec.Vec Std.U8)
    (h : incremental_mlkem768.decaps dk ct1 ct2 = ok ss) :
    codePrims.decaps dk.val ct1.val ct2.val = ss.val ∧ ss.length = 32 := by
  exact ⟨codePrims_seededAgrees.decaps dk ct1 ct2 ss h, decaps_ok_length dk ct1 ct2 ss h⟩

end SpqrBridge
