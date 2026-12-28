/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import Spqr.Crypto.Fips203.KEM.Encaps
import Spqr.Crypto.Fips203.PKE.KeyGen
import Spqr.Crypto.Fips203.Sampling.SampleNTT
import Spqr.Crypto.Fips203.Sampling.SamplePolyCBD
import LatticeCrypto.MLKEM.Primitives
import LatticeCrypto.MLKEM.Concrete.Encoding

/-!
# The primitives of spqr-verify as a VCVio primitive record

`specPrims : MLKEM.Primitives p768 enc768` is the VCVio primitive record of ML-KEM-768 built from
the FIPS 203 models of spqr-verify on the hash instance `Fips203.stdPrimitives`, which the
extracted code calls.

The two projects represent the same data in different types:

* bytes: VCVio uses `Vector UInt8 k`, spqr-verify uses `Fin k → UInt8` (`ofBytes`, `toBytes`);
* coefficients: VCVio uses `MLKEM.Coeff`, spqr-verify uses `Fips203.Zq`, both `ZMod 3329`
  (`zqEquiv`);
* polynomials: VCVio uses `MLKEM.Rq` and `MLKEM.Tq`, spqr-verify uses `Fin 256 → Zq` (`toRq`,
  `toTq`, `ofTq`).
-/

namespace SpqrBridge

open MLKEM

/-! ## Representation maps -/

/-- The bytes of a VCVio byte string, as a function. -/
def ofBytes {k : ℕ} (b : Bytes k) : Fin k → UInt8 := fun i => b[i]

/-- A function on `Fin k`, as a VCVio byte string. -/
def toBytes {k : ℕ} (f : Fin k → UInt8) : Bytes k := Vector.ofFn f

/-- VCVio's `ringDegree` is spqr-verify's `n`. -/
theorem ringDegree_eq : ringDegree = Fips203.n := rfl

/-- The identity ring isomorphism from `Fips203.Zq` to `Coeff`, both `ZMod 3329`. -/
def zqEquiv : Fips203.Zq ≃+* Coeff := RingEquiv.refl (ZMod 3329)

/-- A spqr-verify polynomial as a VCVio coefficient-domain polynomial. -/
def toRq (f : Fin Fips203.n → Fips203.Zq) : Rq :=
  (Vector.ofFn fun i : Fin ringDegree => zqEquiv (f (Fin.cast ringDegree_eq i)) :
    Vector Coeff ringDegree)

/-- A spqr-verify NTT-domain polynomial as a VCVio transform-domain polynomial. -/
def toTq (f : Fin Fips203.n → Fips203.Zq) : Tq := ⟨toRq f⟩

/-- The coefficients of a VCVio transform-domain polynomial, as a spqr-verify polynomial. -/
def ofTq (f : Tq) : Fin Fips203.n → Fips203.Zq :=
  fun i => zqEquiv.symm ((f.coeffs : Vector Coeff ringDegree)[Fin.cast ringDegree_eq.symm i])

/-! ## The record -/

/-- The parameter record of ML-KEM-768 in VCVio. -/
abbrev p768 : Params := ParameterSet.params .MLKEM768

/-- The concrete byte encoding of secure-messaging for ML-KEM-768. -/
abbrev enc768 : Encoding p768 := Concrete.concreteEncoding p768

/-- `H(ek)` on the encoded `t̂` and `ρ`: decode `t̂`, encode it with spqr-verify's `encodeEk`,
and apply spqr-verify's `H`. -/
noncomputable def specHEk (tHatEnc : enc768.EncodedTHat) (rho : Seed32) : PublicKeyHash :=
  let tHat := enc768.byteDecode12Vec tHatEnc
  toBytes (Fips203.stdPrimitives.H (List.ofFn
    (Fips203.encodeEk (p := Fips203.mlkem768) (fun i => ofTq tHat[i]) (ofBytes rho))))

/-- The VCVio primitive record of ML-KEM-768 with the FIPS 203 functions of spqr-verify on
`Fips203.stdPrimitives`:

* `gKeygen d = (ρ, σ)` with `G(d ‖ 3)` (`Fips203.rho`, `Fips203.sigma`);
* `sampleNTT ρ j i = SampleNTT(ρ ‖ j ‖ i)`;
* `prfEta1 σ N` and `prfEta2 σ N` are `SamplePolyCBD_η(PRF_η(σ, N))` with `η = 2`;
* `gEncaps m h = (K, r)` with `G(m ‖ h)` (`Fips203.sharedKey`, `Fips203.encRandomness`);
* `hEncapsulationKey` is `specHEk`;
* `jReject` is the constant zero string. -/
noncomputable def specPrims : Primitives p768 enc768 where
  gKeygen d :=
    (toBytes (Fips203.rho Fips203.stdPrimitives (ofBytes d) Fips203.mlkem768),
      toBytes (Fips203.sigma Fips203.stdPrimitives (ofBytes d) Fips203.mlkem768))
  sampleNTT rho j i :=
    toTq (Fips203.sampleNTT Fips203.stdPrimitives
      (Fips203.xofSeed (ofBytes rho) (UInt8.ofNat j.val) (UInt8.ofNat i.val)))
  prfEta1 sigma N :=
    toRq (Fips203.samplePolyCBD
      (Fips203.stdPrimitives.PRF (ofBytes sigma) (UInt8.ofNat N) Fips203.mlkem768.η₁)
      Fips203.mlkem768.η₁)
  prfEta2 sigma N :=
    toRq (Fips203.samplePolyCBD
      (Fips203.stdPrimitives.PRF (ofBytes sigma) (UInt8.ofNat N) Fips203.mlkem768.η₂)
      Fips203.mlkem768.η₂)
  gEncaps m h :=
    (toBytes (Fips203.sharedKey Fips203.stdPrimitives (ofBytes m) (ofBytes h)),
      toBytes (Fips203.encRandomness Fips203.stdPrimitives (ofBytes m) (ofBytes h)))
  hEncapsulationKey := specHEk
  jReject _ _ _ := toBytes fun _ => 0

end SpqrBridge
