/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.DecodedMessage.DecodedMessage
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.AddChunk
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.New
import Spqr.Specs.Encoding.Polynomial.PolyEncoder.EncodeBytes
import Spqr.Specs.Encoding.Polynomial.PolyEncoder.NextChunk
import Spqr.Math.Poly.Coeff.Basic
import SecureMessaging.ErasureCode.Streaming
import Mathlib.LinearAlgebra.Lagrange
import Spqr.Auxiliary.Aeneas.SpecImpExists

/-!
# The polynomial erasure code as secure-messaging objects

The polynomial erasure code of Rust `src/encoding/polynomial.rs` as secure-messaging objects: the
chunk type `Sym`, the slot polynomials `codePoly`, the erasure code `ec`, the erasure-code payload
scheme `ecp`, Rust `PolyDecoder` as the stream decoder `polyStreamDecoder` with its invariant
`Inv`, and the invariant `EncInv` of Rust `PolyEncoder`.

`GF216` is the field `GF(2¹⁶)`. `Nat.toGF216 n` reads the bits of `n` as a polynomial over
`GF(2)` and maps it to `GF216`.
-/

open Aeneas Aeneas.Std Polynomial spqr.encoding.polynomial spqr.encoding.gf

namespace SpqrBridge.L2

/-- `Nat.toGF216` is injective on `[0, 2¹⁶)`. -/
theorem natToGF216_inj {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (h : a.toGF216 = b.toGF216) : a = b := by
  open spqr.math.gf in
  unfold Nat.toGF216 at h
  by_contra hab
  set d := natToBinaryPoly a - natToBinaryPoly b with hd
  have hne : d ≠ 0 := fun h0 => hab (natToBinaryPoly_inj (sub_eq_zero.mp h0))
  have hcoeff_zero : ∀ m, 16 ≤ m → d.coeff m = 0 := by
    intro m hm
    have hpow : 2 ^ 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [hd, Polynomial.coeff_sub, natToBinaryPoly_coeff, natToBinaryPoly_coeff,
      Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
    simp
  have hnd : d.natDegree < 16 := by
    by_contra h_not
    push Not at h_not
    exact (Polynomial.leadingCoeff_ne_zero.mpr hne) (hcoeff_zero _ h_not)
  have hprime : Prime polyGF2 :=
    (UniqueFactorizationMonoid.irreducible_iff_prime).mp polyGF2_irreducible
  have hprime_ideal : (Ideal.span {polyGF2}).IsPrime :=
    (Ideal.span_singleton_prime polyGF2_monic.ne_zero).mpr hprime
  have hne_bot : Ideal.span ({polyGF2} : Set BinaryPoly) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact polyGF2_monic.ne_zero
  have hmax : (Ideal.span {polyGF2}).IsMaximal :=
    Ideal.IsPrime.isMaximal hprime_ideal hne_bot
  have hle : Ideal.span {polyGF2} ≤ RingHom.ker BinaryPoly.toGF216 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (RingHom.mem_ker.mpr BinaryPoly.toGF216_polyGF2))
  have hker_eq : RingHom.ker BinaryPoly.toGF216 = Ideal.span {polyGF2} := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq.symm
    · exact absurd (hmax.out.2 _ hlt) (RingHom.ker_ne_top BinaryPoly.toGF216)
  have hmem : polyGF2 ∣ d := by
    rw [← Ideal.mem_span_singleton, ← hker_eq, RingHom.mem_ker, hd, map_sub, h, sub_self]
  have := Polynomial.natDegree_le_of_dvd hmem hne
  rw [polyGF2_natDegree] at this
  omega

noncomputable instance : Fintype GF216 := Fintype.ofFinite _

theorem card_GF216 : Fintype.card GF216 = 2 ^ 16 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 16 (by norm_num)

/-- `Nat.toGF216` is a bijection from `Fin 2¹⁶` onto `GF216`. -/
theorem natToGF216_bij : Function.Bijective (fun n : Fin (2 ^ 16) => n.val.toGF216) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => Fin.ext (natToGF216_inj a.2 b.2 h), by simp [card_GF216]⟩

/-- The number below `2¹⁶` whose image under `Nat.toGF216` is `g`. -/
noncomputable def gfToNat (g : GF216) : ℕ := ((Function.surjInv natToGF216_bij.2) g).val

theorem gfToNat_lt (g : GF216) : gfToNat g < 2 ^ 16 := ((Function.surjInv natToGF216_bij.2) g).2

theorem toGF216_gfToNat (g : GF216) : (gfToNat g).toGF216 = g :=
  Function.surjInv_eq natToGF216_bij.2 g

/-! ## The codeword and the erasure code

A payload of `K` chunks has `32 · K` bytes. A chunk holds 16 words of 16 bits, word `j` for slot
`j`. If `K ≤ 2¹⁶`, the polynomial of slot `j` takes word `j` of chunk `k` at `x = k` for every
`k < K`. -/

/-- A chunk payload: 32 bytes. -/
abbrev Sym := Std.Array U8 32#usize

/-- Word `j` of a chunk: bytes `2j` and `2j + 1` read big-endian as a natural number. -/
def word (c : Sym) (j : ℕ) : ℕ := 256 * (c.val[2 * j]!).val + (c.val[2 * j + 1]!).val

/-- Word `j` of chunk `k` of the payload, or `0` past the last chunk. -/
def wordAt {K : ℕ} (msg : Fin K → Sym) (k j : ℕ) : ℕ :=
  if h : k < K then word (msg ⟨k, h⟩) j else 0

/-- The polynomial of slot `j`: Mathlib's Lagrange interpolation over `GF216` with nodes
`k.toGF216` and values `(word (msg k) j).toGF216` for `k < K`. -/
noncomputable def codePoly {K : ℕ} (msg : Fin K → Sym) (j : ℕ) : GF216[X] :=
  Lagrange.interpolate (Finset.range K) (fun k : ℕ => k.toGF216)
    (fun k => (wordAt msg k j).toGF216)

/-- The byte with value `n % 256`. -/
def byteOf (n : ℕ) : U8 := ⟨BitVec.ofNat 8 n⟩

theorem byteOf_val (n : ℕ) : (byteOf n).val = n % 256 := by
  simp [byteOf, UScalar.val]

/-- The chunk whose word `j` is `w j % 2¹⁶` for every `j < 16`. -/
def chunkOfWords (w : ℕ → ℕ) : Sym :=
  Array.make 32#usize (List.ofFn (fun b : Fin 32 =>
      if b.val % 2 = 0 then byteOf (w (b.val / 2) / 256) else byteOf (w (b.val / 2))))

theorem word_chunkOfWords (w : ℕ → ℕ) (j : ℕ) (hj : j < 16) (hw : w j < 2 ^ 16) :
    word (chunkOfWords w) j = w j := by
  simp only [word, chunkOfWords, Array.make_val]
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_ofFn]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), byteOf_val, byteOf_val]
  have h1 : (2 * j) / 2 = j := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2]
  omega

/-- The 16-bit word of the value at `idx` of the polynomial of slot `j`. -/
noncomputable def codeWord {K : ℕ} (msg : Fin K → Sym) (idx : ℕ) (j : ℕ) : ℕ :=
  gfToNat ((codePoly msg j).eval idx.toGF216)

/-- The chunk at index `idx`: word `j` is the value at `idx` of the polynomial of slot `j`. -/
noncomputable def codeChunk {K : ℕ} (msg : Fin K → Sym) (idx : ℕ) : Sym :=
  chunkOfWords (codeWord msg idx)

/-- The erasure code for `0 < K ≤ 2¹⁶`, with `K` chunks per payload and `2¹⁶` chunk indices.
Chunk `i` is `codeChunk msg i`, and `decode` is the constant `none`. -/
noncomputable def ec (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16) : ErasureCode Sym where
  N := 2 ^ 16
  N_pos := by norm_num
  nchunk := K
  nchunk_pos := hK
  nchunk_le_N := hKN
  encode msg i := codeChunk msg i.val
  decode _ := none

/-- A serialization of payloads of type `M` as `K` chunks of 32 bytes, with a parser that
inverts it. -/
structure Codec (M : Type) (K : ℕ) where
  /-- The serialized payload, as `K` chunks of 32 bytes. -/
  ser : M → Fin K → Sym
  /-- Parse `K` chunks of 32 bytes. -/
  parse : (Fin K → Sym) → Option M
  parse_ser : ∀ p, parse (ser p) = some p

/-- For `0 < K ≤ 2¹⁶`, the erasure-code payload scheme of `ec K` with the serialization and
parsing of `codec`. -/
noncomputable def ecp {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16) (codec : Codec M K) :
    ErasureCodePayload M Sym where
  ec := ec K hK hKN
  serialize := codec.ser
  parse := codec.parse
  parse_serialize := codec.parse_ser

/-! ## `PolyDecoder` as a stream decoder -/

open spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder in
/-- The Rust `Chunk` with index `n % 2¹⁶` and payload `data`. -/
def toChunk (n : ℕ) (data : Sym) : spqr.encoding.Chunk := ⟨⟨BitVec.ofNat 16 n⟩, data⟩

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- For `16 · K ≤ Usize.max`, the empty decoder for `32 · K` bytes: it needs `16 · K` points and
has 16 empty slots. -/
def emptyDecoder (K : ℕ) (hK : 16 * K ≤ Usize.max) : PolyDecoder :=
  { pts_needed := UScalar.ofNatCore (16 * K) (by have := hK; have := Nat.two_pow_pos System.Platform.numBits; simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at *; omega)
    pts := Array.make 16#usize (List.replicate 16 default)
    is_complete := false }

open spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder in
/-- If `32 · K ≤ Usize.max`, then `PolyDecoder::new(32 · K)` returns `emptyDecoder K`. -/
theorem new_eq_emptyDecoder (K : ℕ) (hK : 16 * K ≤ Usize.max) (h32 : 32 * K ≤ Usize.max) :
    new (UScalar.ofNatCore (32 * K) (by
        have := Nat.two_pow_pos System.Platform.numBits
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at *; omega)) =
      .ok (.Ok (emptyDecoder K hK)) := by
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists (new_spec (UScalar.ofNatCore (32 * K) (by
        have := Nat.two_pow_pos System.Platform.numBits
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at *; omega)))
  rw [hr]
  simp only [UScalar.ofNatCore_val_eq] at hp
  rw [ite_eq_left (by omega)] at hp
  rcases r with pd | e
  · obtain ⟨h1, h2, h3⟩ := hp
    congr 2
    obtain ⟨pn, pts, ic⟩ := pd
    simp only at h1 h2 h3
    simp only [emptyDecoder, h3, PolyDecoder.mk.injEq, and_true]
    refine ⟨?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      rw [h1]; simp only [UScalar.ofNatCore_val_eq]; simp [UScalar.val]; omega
    · apply Aeneas.Std.Array.ext
      rw [h2, Array.make_val]
  · exact hp.elim

/-- Cut `32 · K` bytes into `K` chunks of 32 bytes. -/
def unflatten (K : ℕ) (v : List U8) : Fin K → Sym :=
  fun c => Array.make 32#usize (List.ofFn (fun b : Fin 32 => v[32 * c.val + b.val]!))

/-- The decoder `d` holds only points of `msg`: it needs `16 · K` points, each slot has strictly
increasing abscissae, and every point of slot `s < 16` lies on the polynomial of slot `s`. -/
-- ANCHOR: Inv
def Inv {K : ℕ} (msg : Fin K → Sym) (d : PolyDecoder) : Prop :=
  d.pts_needed.val = 16 * K ∧ PolyDecoder.PointsValid d.pts ∧
    ∀ s < 16, ∀ pt ∈ (d.pts.val[s]!).val, pt.y.toGF216 = (codePoly msg s).eval pt.x.toGF216
-- ANCHOR_END: Inv

open spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder in
/-- For `K ≤ 2¹⁶`, `PolyDecoder` as a `StreamDecoder` for payloads of `K` chunks. A failing
`add_chunk` leaves the state unchanged, and `decodedPayload` parses the bytes of `decoded_message`
with `codec`, or gives `none`. -/
noncomputable def polyStreamDecoder {M : Type} (K : ℕ) (hKN : K ≤ 2 ^ 16)
    (codec : Codec M K) : ErasureCodePayload.Streaming.StreamDecoder M Sym where
  D := PolyDecoder
  empty := emptyDecoder K (by have := usize_max_ge; omega)
  addChunk d c := match (add_chunk d (toChunk c.1 c.2)).match with
    | .ok d' => d'
    | _ => d
  decodedPayload d := match (decoded_message d).match with
    | .ok (some v) => codec.parse (unflatten K v.val)
    | _ => none

/-! ## The encoder invariant -/

/-- The `32 · K` bytes of a payload of `K` chunks. -/
def flatten {K : ℕ} (msg : Fin K → Sym) : List U8 :=
  List.ofFn (fun t : Fin (32 * K) => (msg ⟨t.val / 32, by omega⟩).val[t.val % 32]!)

theorem flatten_length {K : ℕ} (msg : Fin K → Sym) : (flatten msg).length = 32 * K := by
  simp [flatten]

/-- Whether the encoder `enc` holds `msg`: either every slot `j < 16` stores word `j` of each of
the `K` chunks in order, or every slot `j < 16` stores `codePoly msg j` with fewer than
`Usize.max` coefficients. -/
def EncInv {K : ℕ} (msg : Fin K → Sym) (enc : PolyEncoder) : Prop :=
  (∃ pts, enc.s = .Points pts ∧ ∀ j, j < 16 → (pts[j]!).value.length = K ∧
      ∀ k, k < K → ((pts[j]!).value[k]!).toGF216 = (wordAt msg k j).toGF216) ∨
  (∃ polys, enc.s = .Polys polys ∧ ∀ j, j < 16 → (polys[j]!).toGF216Poly = codePoly msg j ∧
      (polys[j]!).coefficients.length + 1 ≤ Usize.max)

end SpqrBridge.L2
