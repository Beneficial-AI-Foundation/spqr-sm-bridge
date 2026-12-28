/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.CodePrimsFacts
import SpqrBridge.ErasureCode.PolyCodec
import SecureMessaging.SCKA.SPQR.Construction

/-!
# Secure-messaging parameters from the code's primitives

`codeParams` is the `SPQR.Parameters ProbComp` record of the code: the incremental KEM `codeDet`
built from `codePrims`, the HKDF epoch keys, and four streams of 32-byte chunks with the decoders
`L2.polyStreamDecoder`. `codeAuth` is the code's ratcheted authenticator, and `smScheme` is the
SPQR scheme over both. Byte strings from `codePrims` are read with `fit n`, and coins are sampled
with `sampleB`: 64 bytes for key generation and 32 bytes for `Encaps1`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open ErasureCodePayload.Streaming

/-! ## Codecs: payloads as chunks of 32 bytes -/

/-- Chunk `i` of a `32 K`-byte string: its bytes `32 i` to `32 i + 31`. -/
def chunkOf (K : ℕ) (b : B (32 * K)) (i : Fin K) : L2.Sym :=
  Aeneas.Std.Array.make 32#usize (fit 32 ((b.1.drop (32 * i.val)).take 32)).1
    (fit 32 ((b.1.drop (32 * i.val)).take 32)).2

/-- The `32 K` bytes of `K` chunks, in order. -/
def bytesOfChunks (K : ℕ) (c : Fin K → L2.Sym) : B (32 * K) :=
  ⟨(List.ofFn fun i => (c i).val).flatten, by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def]
    ring⟩

/-- `bytesOfChunks` inverts `chunkOf`. -/
theorem bytesOfChunks_chunkOf (K : ℕ) (b : B (32 * K)) : bytesOfChunks K (chunkOf K b) = b := by
  apply Subtype.ext
  have hc : ∀ i : Fin K, (chunkOf K b i).val = (b.1.drop (32 * i.val)).take 32 := by
    intro i
    simp only [chunkOf, Aeneas.Std.Array.make_val]
    apply fit_of_length
    simp only [List.length_take, List.length_drop, b.2]
    have := i.isLt
    omega
  simp only [bytesOfChunks, hc]
  exact flatten_ofFn_blocks K b.1 b.2

/-- A payload type with an injection into `32 K` bytes and its partial inverse. -/
structure ByteForm (M : Type) (K : ℕ) where
  /-- The serialized payload. -/
  toBytes : M → B (32 * K)
  /-- Parse the serialized payload. -/
  ofBytes : B (32 * K) → Option M
  /-- Parsing inverts serialization. -/
  ofBytes_toBytes : ∀ p, ofBytes (toBytes p) = some p

/-- The codec of a payload type with a byte form. -/
def codecOf {M : Type} {K : ℕ} (f : ByteForm M K) : L2.Codec M K where
  ser p := chunkOf K (f.toBytes p)
  parse c := f.ofBytes (bytesOfChunks K c)
  parse_ser p := by rw [bytesOfChunks_chunkOf, f.ofBytes_toBytes]

/-- The identity byte form on `32 · K` bytes. -/
def bytesForm (K : ℕ) : ByteForm (B (32 * K)) K := ⟨id, some, fun _ => rfl⟩

/-- For `a + b = 32 · K`, the byte form of a pair of byte strings of `a` and `b` bytes as their
concatenation. -/
def pairForm (a b K : ℕ) (h : a + b = 32 * K) : ByteForm (B a × B b) K where
  toBytes p := ⟨p.1.1 ++ p.2.1, by simp only [List.length_append, p.1.2, p.2.2, h]⟩
  ofBytes x := some (fit a (x.1.take a), fit b (x.1.drop a))
  ofBytes_toBytes p := by
    obtain ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩ := p
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor <;> apply Subtype.ext
    · rw [fit_of_length (by simp [h1])]; simp [← h1]
    · rw [fit_of_length (by simp [h1, h2])]; simp [← h1]

/-- The header stream: `hdr ‖ mac`, 96 bytes in 3 chunks. -/
def hdrCodec : L2.Codec (B 64 × B 32) 3 := codecOf (pairForm 64 32 3 rfl)
/-- The `ek` stream: 1152 bytes in 36 chunks. -/
def ekCodec : L2.Codec (B (32 * 36)) 36 := codecOf (bytesForm 36)
/-- The `ct1` stream: 960 bytes in 30 chunks. -/
def ct1Codec : L2.Codec (B (32 * 30)) 30 := codecOf (bytesForm 30)
/-- The `ct2` stream: `ct2 ‖ mac`, 160 bytes in 5 chunks. -/
def ct2Codec : L2.Codec (B 128 × B 32) 5 := codecOf (pairForm 128 32 5 rfl)

/-! ## The KEM -/

/-- A public key: a header and a vector that `ek_matches_header` accepts. -/
abbrev PK : Type := {p : B 64 × B 1152 // codePrims.ekMatches p.1.1 p.2.1 = true}

/-- For all randomness `r`, the header and vector of `codePrims.keyGen r`, read as 64 and 1152
bytes, satisfy `codePrims.ekMatches`. -/
theorem keyGen_valid (r : Bytes) :
    codePrims.ekMatches (fit 64 (codePrims.keyGen r).2.1).1
      (fit 1152 (codePrims.keyGen r).2.2).1 = true := by
  have h := fipsKeyGen_lengths r
  rw [show codePrims.keyGen r = fipsKeyGen r from rfl, fit_of_length h.2.1,
    fit_of_length h.2.2]
  simp only [fipsKeyGen]
  exact codePrims_ekMatches_generated (bytesOf 64 r)

/-- Key generation from coins `t`: the header, vector and secret key of `codePrims.keyGen t.1`,
read as 64, 1152 and 2400 bytes. -/
noncomputable def keyGenOf (t : B 64) : PK × B 2400 :=
  (⟨(fit 64 (codePrims.keyGen t.1).2.1, fit 1152 (codePrims.keyGen t.1).2.2), keyGen_valid t.1⟩,
    fit 2400 (codePrims.keyGen t.1).1)

/-- The first encapsulation stage on header `h` with coins `t`: the state, `ct1` and shared secret
of `codePrims.encaps1 h.1 t.1`, read as 2080, 960 and 32 bytes. -/
noncomputable def encaps1Of (h : B 64) (t : B 32) : B 2080 × B 960 × B 32 :=
  let o := codePrims.encaps1 h.1 t.1
  (fit 2080 o.1, fit 960 o.2.1, fit 32 o.2.2)

/-- The second encapsulation stage: `ct2` from `codePrims.encaps2`, read as 128 bytes. -/
noncomputable def encaps2Det (st : B 2080) (h : B 64) (v : B 1152) : B 128 :=
  fit 128 (codePrims.encaps2 st.1 h.1 v.1)

/-- Decapsulation: the shared secret from `codePrims.decaps`, read as 32 bytes. -/
noncomputable def decapsDet (sk : B 2400) (c : B 960 × B 128) : Option (B 32) :=
  some (fit 32 (codePrims.decaps sk.1 c.1.1 c.2.1))

/-- `encaps1Fn h` samples `t` with `sampleB 32` and returns `encaps1Of h t`. -/
noncomputable def encaps1Fn (h : B 64) : ProbComp (B 2080 × B 960 × B 32) :=
  encaps1Of h <$> sampleB 32

/-- The code's incremental ML-KEM-768 with explicit coins: 64 bytes for key generation and 32
bytes for `Encaps1`. -/
noncomputable def codeDet : KEMScheme.IncrementalKEMDet ProbComp (B 32) PK (B 2400) (B 960 × B 128)
    where
  PKheader := B 64
  PKvector := B 1152
  C₁ := B 960
  C₂ := B 128
  St := B 2080
  KeygenRand := B 64
  Encaps1Rand := B 32
  validPK h v := codePrims.ekMatches h.1 v.1
  splitPK := Equiv.refl _
  splitC := Equiv.refl _
  keygenDet := keyGenOf
  encaps1Det := encaps1Of
  encaps2Det := encaps2Det
  decapsDet := decapsDet
  sampleKeygen := sampleB 64
  sampleEncaps1 := sampleB 32

/-- The KEM of `codeDet`: it samples the coins and runs the algorithms on them. -/
-- ANCHOR: codeKem
noncomputable abbrev codeKem : KEMScheme ProbComp (B 32) PK (B 2400) (B 960 × B 128) :=
  codeDet.toKEM
-- ANCHOR_END: codeKem

/-- The incremental structure of `codeKem`. -/
noncomputable abbrev codeInc : codeKem.IncrementalStructure := codeDet.toIncremental

/-! ## The parameter record -/

/-- The epoch key at epoch `n` from the shared secret `k`: `codePrims.kdfOk k.1 n`, read as 32
bytes. -/
noncomputable def kdfOKTotal (k : B 32) (n : ℕ) : B 32 := fit 32 (codePrims.kdfOk k.1 n)

/-- The secure-messaging parameters of the code. -/
-- ANCHOR: codeParams
noncomputable def codeParams : SPQR.Parameters ProbComp where
  K := B 32
  PK := PK
  SK := B 2400
  C := B 960 × B 128
  det := codeDet
  EpochKey := B 32
  Mac := B 32
  Sym := L2.Sym
  kdfOK := kdfOKTotal
  ecpHdr := L2.ecp 3 (by decide) (by decide) hdrCodec
  ecpEk := L2.ecp 36 (by decide) (by decide) ekCodec
  ecpCt1 := L2.ecp 30 (by decide) (by decide) ct1Codec
  ecpCt2 := L2.ecp 5 (by decide) (by decide) ct2Codec
  decHdr := L2.polyStreamDecoder 3 (by decide) hdrCodec
  decEk := L2.polyStreamDecoder 36 (by decide) ekCodec
  decCt1 := L2.polyStreamDecoder 30 (by decide) ct1Codec
  decCt2 := L2.polyStreamDecoder 5 (by decide) ct2Codec
-- ANCHOR_END: codeParams

instance : DecidableEq codeParams.K := inferInstanceAs (DecidableEq (B 32))
instance : DecidableEq codeParams.EpochKey := inferInstanceAs (DecidableEq (B 32))
instance : DecidableEq codeParams.Sym := inferInstanceAs (DecidableEq L2.Sym)

/-! ## The authenticator -/

/-- The code's ratcheted authenticator `BraidModel.Auth`, with MACs read as 32 bytes. Verification
compares with the recomputed MAC. -/
noncomputable def codeAuth :
    RatchetedAuthenticator InitKey (B 32) Auth (B 64) (B 960 × B 128) (B 32) where
  init ik ep := Auth.init codePrims ep ik.1.val
  update a ep k := Auth.update codePrims a ep k.1
  macHeader a ep h := fit 32 (Auth.macHdr codePrims a ep h.1)
  verifyHeader a ep h t := decide (t = fit 32 (Auth.macHdr codePrims a ep h.1))
  macCiphertext a ep c := fit 32 (Auth.macCt codePrims a ep (c.1.1 ++ c.2.1))
  verifyCiphertext a ep c t := decide (t = fit 32 (Auth.macCt codePrims a ep (c.1.1 ++ c.2.1)))
  verifyHeader_correct _ _ _ := by simp only [decide_true]
  verifyCiphertext_correct _ _ _ := by simp only [decide_true]

/-- The secure-messaging SPQR scheme over the code's parameters. -/
noncomputable def smScheme (sampleInitKey : ProbComp InitKey) :=
  SPQR.scheme codeParams codeAuth sampleInitKey

end SpqrBridge
