/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.NttAgree
import Spqr.Crypto.Fips203.PKE.RoundTrip
import SecureMessaging.KEM.MLKEM.Correctness.NoiseIdentity
import SecureMessaging.KEM.MLKEM.Correctness.ConcreteEncoding

/-!
# K-PKE of spqr-verify and of VCVio agree on the honest run

secure-messaging bounds the probability that VCVio's K-PKE decryption, in the honest run on
seeds `d`, `z` and message `m`, does not return `m` (`underlyingCorrectnessError`). This file
shows that with `specPrims` and `concreteNTTRingOps`, a success of that run is a success of
spqr-verify's K-PKE (FIPS 203 Algorithms 13 to 15) on the same seeds:

* `kpkeDecrypt_of_decrypt_eq`: if VCVio's decryption returns `m`, then
  `kpkeDecrypt (kpkeKeyGen d).dk (kpkeEncrypt (kpkeKeyGen d).ek m r).ct = m`, with `r` the
  coins of VCVio's run;
* `honestCoins_eq`: `r = encRandomness(m, H(ek))`, the coins of spqr-verify's `mlkemEncaps`.

The comparison is on polynomials, not on bytes. Each project removes the serialization of
its own ciphertext and decryption key with its own round-trip lemmas:
secure-messaging's `kpkeDecryptRepresentative_eq` and spqr-verify's `kpkeDecrypt_kpkeKeyGen`.
Both give the polynomial `w = v' − NTT⁻¹(ŝᵀ ∘ NTT(u'))` with `u'` and `v'` the
decompressed `u` and `v`. The file shows that the two `w` agree
(`kpkeDecryptRepresentative_eq_honestW`): the sampled `s`, `e`, `Â`, `y`, `e₁`, `e₂`
agree because `specPrims` is built from spqr-verify's functions, the NTT arithmetic agrees by
`NttAgree`, and `Compress_d`, `Decompress_d` and `ByteDecode₁` agree coefficient by
coefficient. Then `Compress₁(w) = ByteDecode₁(m)` on the VCVio side gives
`recoverMsg w = m` on the spqr-verify side (`recoverMsg_of_compress1`).

The two ciphertext and key encoders are never compared. The message encoder `ByteEncode₁`
is not compared either: secure-messaging's law `byteDecode1_byteEncode1_compress1` moves
the success to `Compress₁(w) = ByteDecode₁(m)`.

VCVio's `bytesToBits` and `bitOf` are private. The file restates them (`vBytesToBits`,
`vBitOf`) and proves by `rfl` that `byteDecode1Msg` uses the restated ones.
-/

namespace SpqrBridge

open MLKEM MLKEM.Concrete LatticeCrypto

local notation "P" => Fin Fips203.n → Fips203.Zq
local notation "K3" => Fin Fips203.mlkem768.k
local notation "std" => Fips203.stdPrimitives
local notation "p3" => Fips203.mlkem768

/-! ## Representation maps -/

/-- `ofBytes` undoes `toBytes`. -/
theorem ofBytes_toBytes {k : ℕ} (f : Fin k → UInt8) : ofBytes (toBytes f) = f := by
  funext i; simp [ofBytes, toBytes]

/-- Coefficient `i` of `toRq f` is `f i`. -/
theorem toRq_getElem (f : P) (i : ℕ) (hi : i < ringDegree) :
    (toRq f : Vector Coeff ringDegree)[i] = zqEquiv (f (Fin.cast ringDegree_eq ⟨i, hi⟩)) := by
  unfold toRq; exact Vector.getElem_ofFn _

/-- `toRq` maps the pointwise sum to the sum of `Rq`. -/
theorem toRq_add (f g : P) : toRq (fun i => f i + g i) = toRq f + toRq g := by
  show (_ : Vector Coeff ringDegree) =
    Vector.zipWith (· + ·) (toRq f : Vector Coeff ringDegree) (toRq g)
  apply Vector.ext; intro i hi
  exact (toRq_getElem _ i hi).trans ((map_add zqEquiv _ _).trans
    ((congrArg₂ (· + ·) (toRq_getElem f i hi).symm (toRq_getElem g i hi).symm).trans
      (Vector.getElem_zipWith (f := fun x y : Coeff => x + y)
        (as := (toRq f : Vector Coeff ringDegree))
        (bs := (toRq g : Vector Coeff ringDegree)) hi).symm))

/-- `toRq` maps the pointwise difference to the difference of `Rq`. -/
theorem toRq_sub (f g : P) : toRq (fun i => f i - g i) = toRq f - toRq g := by
  show (_ : Vector Coeff ringDegree) =
    Vector.zipWith (· - ·) (toRq f : Vector Coeff ringDegree) (toRq g)
  apply Vector.ext; intro i hi
  exact (toRq_getElem _ i hi).trans ((map_sub zqEquiv _ _).trans
    ((congrArg₂ (· - ·) (toRq_getElem f i hi).symm (toRq_getElem g i hi).symm).trans
      (Vector.getElem_zipWith (f := fun x y : Coeff => x - y)
        (as := (toRq f : Vector Coeff ringDegree))
        (bs := (toRq g : Vector Coeff ringDegree)) hi).symm))

/-- `toTq` maps the pointwise sum to the sum of `Tq`. -/
theorem toTq_add (f g : P) : toTq (fun i => f i + g i) = toTq f + toTq g :=
  congrArg (fun v => (⟨v⟩ : Tq)) (toRq_add f g)

/-! ## Vectors and matrices -/

/-- Both projects take `k = 3` for ML-KEM-768. -/
theorem k_eq : p768.k = Fips203.mlkem768.k := rfl

/-- A spqr-verify vector of coefficient-domain polynomials as a VCVio vector. -/
def toRqVec (v : K3 → P) : RqVec p768.k := Vector.ofFn fun i => toRq (v (Fin.cast k_eq i))

/-- A spqr-verify vector of NTT-domain polynomials as a VCVio vector. -/
def toTqVec (v : K3 → P) : TqVec p768.k := Vector.ofFn fun i => toTq (v (Fin.cast k_eq i))

/-- A spqr-verify NTT-domain matrix as a VCVio matrix, row `i` first. -/
def toTqMat (A : K3 → K3 → P) : TqMatrix p768.k p768.k :=
  Vector.ofFn fun i => Vector.ofFn fun j => toTq (A (Fin.cast k_eq i) (Fin.cast k_eq j))

/-- VCVio's `NTT` of a vector is spqr-verify's, coordinate by coordinate. -/
theorem nttVec_toRqVec (v : K3 → P) :
    concreteNTTRingOps.nttVec (toRqVec v) = toTqVec (Fips203.nttVec v) := by
  apply Vector.ext; intro i hi
  simp [toRqVec, toTqVec, TransformOps.hatVec, Fips203.nttVec, toTq_ntt]; rfl

/-- VCVio's `NTT⁻¹` of a vector is spqr-verify's, coordinate by coordinate. -/
theorem invNTTVec_toTqVec (v : K3 → P) :
    concreteNTTRingOps.invNTTVec (toTqVec v) = toRqVec (Fips203.invNttVec v) := by
  apply Vector.ext; intro i hi
  simp [toRqVec, toTqVec, TransformOps.unhatVec, Fips203.invNttVec, toRq_invNtt]; rfl

/-- VCVio's transform-domain dot product `âᵀ ∘ b̂` is `∑ⱼ MultiplyNTTs(âⱼ, b̂ⱼ)`. -/
theorem dot_toTqVec (a b : K3 → P) :
    concreteNTTRingOps.dot (toTqVec a) (toTqVec b) =
      toTq (fun idx => ∑ j : K3, Fips203.multiplyNTTs (a j) (b j) idx) := by
  simp only [TransformOps.dot, toTqVec]
  rw [← Vector.foldl_toList]
  simp only [Vector.toList_zipWith, Vector.toList_ofFn]
  simp only [show p768.k = 3 from rfl, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.foldl_cons, List.foldl_nil]
  have hs : (fun idx => ∑ j : K3, Fips203.multiplyNTTs (a j) (b j) idx) = fun idx =>
      (Fips203.multiplyNTTs (a (0 : Fin 3)) (b (0 : Fin 3)) idx +
        Fips203.multiplyNTTs (a (1 : Fin 3)) (b (1 : Fin 3)) idx) +
        Fips203.multiplyNTTs (a (2 : Fin 3)) (b (2 : Fin 3)) idx :=
    funext fun idx => Fin.sum_univ_three (fun j : Fin 3 => Fips203.multiplyNTTs (a j) (b j) idx)
  rw [hs, toTq_add, toTq_add, toTq_multiplyNTTs, toTq_multiplyNTTs, toTq_multiplyNTTs, zero_add]
  rfl

/-- VCVio's `Â ∘ v̂` is spqr-verify's `nttMatVecMul`. -/
theorem matVecMul_toTqMat (A : K3 → K3 → P) (v : K3 → P) :
    concreteNTTRingOps.matVecMul (toTqMat A) (toTqVec v) =
      toTqVec (Fips203.nttMatVecMul A v) := by
  apply Vector.ext; intro i hi
  simp only [TransformOps.matVecMul, Vector.getElem_map, toTqMat, Vector.getElem_ofFn]
  refine (dot_toTqVec (A (Fin.cast k_eq ⟨i, hi⟩)) v).trans ?_
  simp only [toTqVec, Vector.getElem_ofFn]; rfl

/-- VCVio's `Âᵀ ∘ v̂` is `(∑ᵢ MultiplyNTTs(Âᵢⱼ, v̂ᵢ))ⱼ`. -/
theorem matTransposeVecMul_toTqMat (A : K3 → K3 → P) (v : K3 → P) :
    concreteNTTRingOps.matTransposeVecMul (toTqMat A) (toTqVec v) =
      toTqVec (fun j idx => ∑ i : K3, Fips203.multiplyNTTs (A i j) (v i) idx) := by
  apply Vector.ext; intro j hj
  simp only [TransformOps.matTransposeVecMul, Vector.getElem_map]
  have hrow : (TransformOps.transpose (toTqMat A))[j] =
      toTqVec (fun i => A i (Fin.cast k_eq ⟨j, hj⟩)) := by
    apply Vector.ext; intro i hi
    simp only [TransformOps.transpose, toTqMat, toTqVec, Vector.getElem_ofFn, Vector.get_ofFn]
  refine (congrArg (fun r => concreteNTTRingOps.dot r (toTqVec v)) hrow).trans ?_
  refine (dot_toTqVec _ v).trans ?_
  simp only [toTqVec, Vector.getElem_ofFn]

/-- `toTqVec` maps spqr-verify's `nttVecAdd` to the sum of `TqVec`. -/
theorem toTqVec_add (a b : K3 → P) :
    toTqVec a + toTqVec b = toTqVec (Fips203.nttVecAdd a b) := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_add, toTqVec, Vector.getElem_ofFn]
  exact (toTq_add _ _).symm

/-! ## The keys of the two models -/

/-- The secret `s` of VCVio's key generation is spqr-verify's `genSecret`. -/
theorem kpkeSecret_eq (d : Seed32) :
    kpkeSecret specPrims d =
      toRqVec (Fips203.genSecret std (Fips203.sigma std (ofBytes d) p3) p3) := by
  apply Vector.ext; intro i hi
  simp [kpkeSecret, Primitives.sampleVecEta1, specPrims, toRqVec, Fips203.genSecret,
    ofBytes_toBytes]
  rfl

/-- The error `e` of VCVio's key generation is spqr-verify's `genError`. -/
theorem kpkeKeygenError_eq (d : Seed32) :
    kpkeKeygenError specPrims d =
      toRqVec (Fips203.genError std (Fips203.sigma std (ofBytes d) p3) p3) := by
  apply Vector.ext; intro i hi
  simp [kpkeKeygenError, Primitives.sampleVecEta1, specPrims, toRqVec, Fips203.genError,
    ofBytes_toBytes]
  rfl

/-- The matrix `Â` of VCVio's key generation is spqr-verify's `genMatrixA`. -/
theorem kpkeMatrix_eq (d : Seed32) :
    kpkeMatrix specPrims d =
      toTqMat (Fips203.genMatrixA std (Fips203.rho std (ofBytes d) p3) p3) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  simp [kpkeMatrix, Primitives.publicMatrix, specPrims, toTqMat, Fips203.genMatrixA,
    ofBytes_toBytes]
  rfl

/-- The secret `y` of encryption with coins `c` is spqr-verify's `genEncSecret`. -/
theorem sampleVecEta1_eq (c : Seed32) :
    specPrims.sampleVecEta1 c 0 = toRqVec (Fips203.genEncSecret std (ofBytes c) p3) := by
  apply Vector.ext; intro i hi
  simp [Primitives.sampleVecEta1, specPrims, toRqVec, Fips203.genEncSecret]
  rfl

/-- The error `e₁` of encryption with coins `c` is spqr-verify's `genEncError1`. -/
theorem sampleVecEta2_eq (c : Seed32) :
    specPrims.sampleVecEta2 c p768.k = toRqVec (Fips203.genEncError1 std (ofBytes c) p3) := by
  apply Vector.ext; intro i hi
  simp [Primitives.sampleVecEta2, specPrims, toRqVec, Fips203.genEncError1]
  rfl

/-- The error `e₂` of encryption with coins `c` is spqr-verify's `genEncError2`. -/
theorem prfEta2_eq (c : Seed32) :
    specPrims.prfEta2 c (2 * p768.k) = toRq (Fips203.genEncError2 std (ofBytes c) p3) := rfl

/-! ## Compression -/

/-- `zqEquiv` keeps the representative in `[0, q)`. -/
theorem zqEquiv_val (x : Fips203.Zq) : (zqEquiv x).val = x.val := rfl

/-- VCVio's `Compress_d` is spqr-verify's `compress d`. -/
theorem compress_zqEquiv (d : ℕ) (x : Fips203.Zq) :
    compress d (zqEquiv x) = ((Fips203.compress d x : ℕ) : Coeff) := by
  simp only [compress, Fips203.compress, zqEquiv_val, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mul_comm x.val]
  rfl

/-- Let `y < q`. Then VCVio's `Decompress_d(y)` is spqr-verify's `decompress d y`. -/
theorem decompress_natCast (d : ℕ) (y : ℕ) (hy : y < 3329) :
    decompress d (y : Coeff) = zqEquiv (Fips203.decompress d y) := by
  have hv : (y : Coeff).val = y := ZMod.val_cast_of_lt hy
  simp only [decompress, Fips203.decompress, hv, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm y]
  rfl

/-- Let `2ᵈ < q`. Then VCVio's `Decompress_d(Compress_d(f))` is spqr-verify's. -/
theorem decompressPoly_compressPoly_toRq (d : ℕ) (hd : 2 ^ d < 3329) (f : P) :
    decompressPoly d (compressPoly d (toRq f)) =
      toRq (Fips203.decompressPoly d (Fips203.compressPoly d f)) := by
  show (_ : Vector Coeff ringDegree) = _
  apply Vector.ext; intro i hi
  refine (Vector.getElem_map (decompress d) (xs := (compressPoly d (toRq f) :
    Vector Coeff ringDegree)) hi).trans ?_
  refine (congrArg (decompress d) (Vector.getElem_map (compress d)
    (xs := (toRq f : Vector Coeff ringDegree)) hi)).trans ?_
  refine (congrArg (fun x => decompress d (compress d x)) (toRq_getElem f i hi)).trans ?_
  refine (congrArg (decompress d) (compress_zqEquiv d _)).trans ?_
  refine (decompress_natCast d _
    (lt_trans (Fips203.compress_lt_two_pow d _) hd)).trans ?_
  exact (toRq_getElem (Fips203.decompressPoly d (Fips203.compressPoly d f)) i hi).symm

/-- Let `2ᵈ < q`. Then VCVio's `Decompress_d(Compress_d(u))` of a vector is spqr-verify's. -/
theorem decompressVec_compressVec_toRqVec (d : ℕ) (hd : 2 ^ d < 3329) (u : K3 → P) :
    decompressVec d (compressVec d (toRqVec u)) =
      toRqVec (fun i => Fips203.decompressPoly d (Fips203.compressPoly d (u i))) := by
  apply Vector.ext; intro i hi
  simp only [decompressVec, compressVec, Vector.getElem_map, toRqVec, Vector.getElem_ofFn]
  exact decompressPoly_compressPoly_toRq d hd _

/-! ## The message codec -/

/-- Bit `j` of a byte. A copy of VCVio's private `bitOf`. -/
def vBitOf (b : UInt8) (j : ℕ) : ℕ := ((b >>> j.toUInt8) &&& 1).toNat

/-- The bits of a byte string, least significant first. A copy of VCVio's private
`bytesToBits`. -/
def vBytesToBits (bytes : ByteArray) : Array ℕ :=
  Array.ofFn fun idx : Fin (bytes.size * 8) =>
    have hbyte : idx.val / 8 < bytes.size := by
      have : idx.val < 8 * bytes.size := by omega
      exact Nat.div_lt_of_lt_mul this
    vBitOf (bytes[idx.val / 8]'hbyte) (idx.val % 8)

/-- VCVio's `ByteDecode₁` of a message, with `vBytesToBits` for the private `bytesToBits`. -/
theorem byteDecode1Msg_eq (msg : Message) :
    byteDecode1Msg msg =
      Vector.ofFn fun idx => (((vBytesToBits (ByteArray.mk msg.toArray)).getD idx.val 0 : ℕ) :
        Coeff) := rfl

/-- Let `j < 8`. Then bit `j` of `b` is `⌊b / 2ʲ⌋ mod 2`. -/
theorem vBitOf_eq (b : UInt8) (j : ℕ) (hj : j < 8) : vBitOf b j = (b.toNat >>> j) &&& 1 := by
  have h : (j.toUInt8).toNat % 8 = j := by
    simp [Nat.toUInt8]; omega
  simp only [vBitOf, UInt8.toNat_and, UInt8.toNat_shiftRight, h]
  rfl

/-- Bit `i` of a byte string is bit `i mod 8` of byte `⌊i / 8⌋`. -/
theorem vBytesToBits_getD (b : ByteArray) (i : ℕ) (hi : i < b.size * 8) :
    (vBytesToBits b).getD i 0 =
      vBitOf (b[i / 8]'(Nat.div_lt_of_lt_mul (by omega))) (i % 8) := by
  simp [vBytesToBits, Array.getD_eq_getD_getElem?, hi]

/-- Coefficient `i` of VCVio's `ByteDecode₁(m)` is spqr-verify's `msgBit m i`. -/
theorem byteDecode1Msg_getElem (msg : Message) (i : ℕ) (hi : i < ringDegree) :
    (byteDecode1Msg msg : Vector Coeff ringDegree)[i] =
      ((Fips203.msgBit (ofBytes msg) (Fin.cast ringDegree_eq ⟨i, hi⟩) : ℕ) : Coeff) := by
  have hi' : i < (ByteArray.mk msg.toArray).size * 8 := by
    show i < msg.toArray.size * 8; simp only [Vector.size_toArray]; exact hi
  rw [byteDecode1Msg_eq]
  refine (Vector.getElem_ofFn (n := ringDegree) (i := i) hi).trans ?_
  simp only
  rw [vBytesToBits_getD _ _ hi', vBitOf_eq _ _ (Nat.mod_lt _ (by norm_num))]
  rfl

/-- VCVio's `μ = Decompress₁(ByteDecode₁(m))` is spqr-verify's `decompressMsg m`. -/
theorem decompress1_byteDecode1 (msg : Message) :
    decompressPoly 1 (byteDecode1Msg msg) = toRq (Fips203.decompressMsg (ofBytes msg)) := by
  show (_ : Vector Coeff ringDegree) = _
  apply Vector.ext; intro i hi
  refine (Vector.getElem_map (decompress 1) (xs := (byteDecode1Msg msg :
    Vector Coeff ringDegree)) hi).trans ?_
  refine (congrArg (decompress 1) (byteDecode1Msg_getElem msg i hi)).trans ?_
  refine (decompress_natCast 1 _
    (lt_trans (Fips203.msgBit_lt_two _ _) (by norm_num))).trans ?_
  exact (toRq_getElem (Fips203.decompressMsg (ofBytes msg)) i hi).symm

/-- If `Compress₁` of `w` is the decoded message, spqr-verify's `recoverMsg` returns it. -/
theorem recoverMsg_of_compress1 (w : P) (msg : Message)
    (h : compressPoly 1 (toRq w) = byteDecode1Msg msg) :
    Fips203.recoverMsg w = ofBytes msg := by
  refine Fips203.recoverMsg_of_compress_eq w (ofBytes msg) fun idx => ?_
  have hi : idx.val < ringDegree := idx.isLt
  have hc := congrArg (fun v : Rq => (v : Vector Coeff ringDegree)[idx.val]) h
  have hl : (compressPoly 1 (toRq w) : Vector Coeff ringDegree)[idx.val] =
      ((Fips203.compress 1 (w idx) : ℕ) : Coeff) :=
    (Vector.getElem_map (compress 1) (xs := (toRq w : Vector Coeff ringDegree)) hi).trans
      ((congrArg (compress 1) (toRq_getElem w idx.val hi)).trans (compress_zqEquiv 1 _))
  rw [hl, byteDecode1Msg_getElem msg idx.val hi] at hc
  have h1 := congrArg ZMod.val hc
  rwa [ZMod.val_cast_of_lt (lt_trans (Fips203.compress_lt_two_pow 1 _) (by decide)),
    ZMod.val_cast_of_lt (lt_trans (Fips203.msgBit_lt_two _ _) (by decide))] at h1

/-! ## The honest run -/

/-- `toRq_invNtt`, stated with the `NTT⁻¹` of `concreteNTTRingOps`. -/
theorem ring_invNTT_toTq (f : P) :
    concreteNTTRingOps.invNTT (toTq f) = toRq (Fips203.invNtt f) := (toRq_invNtt f).symm

/-- `decompress1_byteDecode1`, stated with the fields of `enc768`. -/
theorem enc768_decompress1_byteDecode1 (msg : Message) :
    enc768.decompress1 (enc768.byteDecode1 msg) = toRq (Fips203.decompressMsg (ofBytes msg)) :=
  decompress1_byteDecode1 msg

/-- `toRqVec` maps the pointwise sum to the sum of `RqVec`. -/
theorem toRqVec_add (a b : K3 → P) :
    toRqVec a + toRqVec b = toRqVec (fun i idx => a i idx + b i idx) := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_add, toRqVec, Vector.getElem_ofFn]
  exact (toRq_add _ _).symm

/-- The coins `r` of VCVio's honest run for `d` and `m`, as spqr-verify bytes. -/
noncomputable abbrev honestCoins (d : Seed32) (m : Message) : Fin 32 → UInt8 :=
  ofBytes (kpkeCoins concreteNTTRingOps specPrims d m)

/-- The `u` of VCVio's honest run, before compression, is spqr-verify's `honestU`. -/
theorem kpkeU_eq (d : Seed32) (m : Message) :
    kpkeU concreteNTTRingOps specPrims d m =
      toRqVec (Fips203.honestU std (ofBytes d) (honestCoins d m) p3) := by
  simp only [kpkeU, kpkeMatrix_eq, kpkeEncryptionSecret, kpkeEncryptionError1, sampleVecEta1_eq,
    sampleVecEta2_eq, nttVec_toRqVec, matTransposeVecMul_toTqMat, invNTTVec_toTqVec,
    toRqVec_add]
  rfl

/-- The `v` of VCVio's honest run, before compression, is spqr-verify's `honestV`. -/
theorem kpkeV_eq (d : Seed32) (m : Message) :
    kpkeV concreteNTTRingOps specPrims d m =
      toRq (Fips203.honestV std (ofBytes d) (ofBytes m) (honestCoins d m) p3) := by
  simp only [kpkeV, kpkeMatrix_eq, kpkeSecret_eq, kpkeKeygenError_eq, kpkeEncryptionSecret,
    kpkeEncryptionError2, sampleVecEta1_eq, prfEta2_eq, nttVec_toRqVec, matVecMul_toTqMat,
    toTqVec_add, dot_toTqVec, ring_invNTT_toTq, enc768_decompress1_byteDecode1, ← toRq_add]
  rfl

/-- The polynomial `w` of VCVio's decryption in the honest run is spqr-verify's `honestW`. -/
theorem kpkeDecryptRepresentative_eq_honestW (d z : Seed32) (m : Message) :
    kpkeDecryptRepresentative concreteNTTRingOps enc768 specPrims d z m =
      toRq (Fips203.honestW std (ofBytes d) (ofBytes m) (honestCoins d m) p3) := by
  rw [kpkeDecryptRepresentative_eq concreteNTTRingOps specPrims
    (fips203EncodingLaws .MLKEM768).laws d z m, kpkeU_eq, kpkeV_eq]
  have hdv := decompressPoly_compressPoly_toRq 4 (by norm_num)
    (Fips203.honestV std (ofBytes d) (ofBytes m) (honestCoins d m) p3)
  have hdu := decompressVec_compressVec_toRqVec 10 (by norm_num)
    (Fips203.honestU std (ofBytes d) (honestCoins d m) p3)
  change decompressPoly 4 (compressPoly 4 _) - concreteNTTRingOps.invNTT
    (concreteNTTRingOps.dot (concreteNTTRingOps.nttVec (kpkeSecret specPrims d))
      (concreteNTTRingOps.nttVec (decompressVec 10 (compressVec 10 _)))) = _
  rw [hdv, hdu, kpkeSecret_eq, nttVec_toRqVec, nttVec_toRqVec, dot_toTqVec, ring_invNTT_toTq,
    ← toRq_sub]
  rfl

/-- Let `d`, `z` and `m` be the seeds and the message of the honest run. If VCVio's K-PKE
decryption with `specPrims` returns `m`, then spqr-verify's `kpkeDecrypt` on its own key and
ciphertext for `d`, `m` and the same coins returns `m`. -/
theorem kpkeDecrypt_of_decrypt_eq (d z : Seed32) (m : Message)
    (h : KPKE.decrypt concreteNTTRingOps enc768 specPrims
      (keygenInternal concreteNTTRingOps enc768 specPrims d z).2.dkPKE
      (encapsInternal concreteNTTRingOps enc768 specPrims
        (keygenInternal concreteNTTRingOps enc768 specPrims d z).1 m).2 = m) :
    Fips203.kpkeDecrypt p3 (Fips203.kpkeKeyGen std (ofBytes d) p3).dk
      (Fips203.kpkeEncrypt std p3 (Fips203.kpkeKeyGen std (ofBytes d) p3).ek (ofBytes m)
        (honestCoins d m)).ct = ofBytes m := by
  rw [Fips203.kpkeDecrypt_kpkeKeyGen]
  refine recoverMsg_of_compress1 _ m ?_
  have hlaw := (fips203EncodingLaws .MLKEM768).laws.byteDecode1_byteEncode1_compress1
    (kpkeDecryptRepresentative concreteNTTRingOps enc768 specPrims d z m)
  change enc768.byteDecode1 (KPKE.decrypt concreteNTTRingOps enc768 specPrims
      (keygenInternal concreteNTTRingOps enc768 specPrims d z).2.dkPKE
      (encapsInternal concreteNTTRingOps enc768 specPrims
        (keygenInternal concreteNTTRingOps enc768 specPrims d z).1 m).2) = _ at hlaw
  rw [h, kpkeDecryptRepresentative_eq_honestW] at hlaw
  exact hlaw.symm

/-- `ofTq` undoes `toTq`. -/
theorem ofTq_toTq (f : P) : ofTq (toTq f) = f := by
  funext i
  exact (congrArg zqEquiv.symm (toRq_getElem f i.val i.isLt)).trans
    (zqEquiv.symm_apply_apply _)

/-- The `t̂ = Â ∘ ŝ + ê` of VCVio's key generation is spqr-verify's `computeTHat`. -/
theorem tHat_eq (d : Seed32) :
    concreteNTTRingOps.matVecMul (kpkeMatrix specPrims d)
        (concreteNTTRingOps.nttVec (kpkeSecret specPrims d)) +
      concreteNTTRingOps.nttVec (kpkeKeygenError specPrims d) =
    toTqVec (Fips203.computeTHat (Fips203.genMatrixA std (Fips203.rho std (ofBytes d) p3) p3)
      (Fips203.nttVec (Fips203.genSecret std (Fips203.sigma std (ofBytes d) p3) p3))
      (Fips203.nttVec (Fips203.genError std (Fips203.sigma std (ofBytes d) p3) p3))) := by
  rw [kpkeMatrix_eq, kpkeSecret_eq, kpkeKeygenError_eq, nttVec_toRqVec, nttVec_toRqVec,
    matVecMul_toTqMat, toTqVec_add]
  rfl

/-- `ofTq` undoes `toTqVec`, coordinate by coordinate. -/
theorem ofTq_toTqVec (v : K3 → P) : (fun i : K3 => ofTq (toTqVec v)[i]) = v := by
  funext i
  simp only [toTqVec, Fin.getElem_fin, Vector.getElem_ofFn]
  exact ofTq_toTq _

/-- Let `d` and `m` be the seed and the message of the honest run, and `ek` spqr-verify's
encryption key for `d`. Then the coins of VCVio's run are `r = encRandomness(m, H(ek))`, the
coins of spqr-verify's `mlkemEncaps`. -/
theorem honestCoins_eq (d : Seed32) (m : Message) :
    honestCoins d m = Fips203.encRandomness std (ofBytes m)
      (Fips203.hashEk std (Fips203.kpkeKeyGen std (ofBytes d) p3).ek) := by
  have hk : (KPKE.keygenFromSeed concreteNTTRingOps enc768 specPrims d).1 =
      { tHatEncoded := enc768.byteEncode12Vec
          (concreteNTTRingOps.matVecMul (kpkeMatrix specPrims d)
            (concreteNTTRingOps.nttVec (kpkeSecret specPrims d)) +
          concreteNTTRingOps.nttVec (kpkeKeygenError specPrims d))
        rho := toBytes (Fips203.rho std (ofBytes d) p3) } := rfl
  show ofBytes (specPrims.gEncaps m (specHEk
    (KPKE.keygenFromSeed concreteNTTRingOps enc768 specPrims d).1.tHatEncoded
    (KPKE.keygenFromSeed concreteNTTRingOps enc768 specPrims d).1.rho)).2 = _
  rw [hk]
  show ofBytes (toBytes (Fips203.encRandomness std (ofBytes m) (ofBytes (specHEk _ _)))) = _
  rw [ofBytes_toBytes]
  refine congrArg (Fips203.encRandomness std (ofBytes m)) ?_
  simp only [specHEk, enc768.byteDecode12Vec_byteEncode12Vec, tHat_eq, ofBytes_toBytes,
    ofTq_toTqVec]
  rfl

end SpqrBridge
