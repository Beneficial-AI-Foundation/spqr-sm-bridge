/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Kem.KpkeAgree
import SpqrBridge.Code.CodeParams
import SpqrBridge.Obligations.CodeContracts
import Spqr.Crypto.Fips203.Refinement.LibcruxDecaps
import Spqr.Specs.IncrementalMlkem768.Encaps2
import Spqr.Specs.IncrementalMlkem768.Decaps

/-!
# K-PKE recovery makes the code's decapsulation succeed

`codeKem` draws 64 bytes `t` for key generation and 32 bytes `u` for `Encaps1`. On these
coins, `decapsDet_of_kpke_decrypt_eq` proves: if VCVio's K-PKE decryption with `specPrims`
recovers the message in the honest run on `d = seedD t` and `m = u`, then `decapsDet` on the
generated key and the two ciphertext halves returns the key of `Encaps1`.

The proof has three parts.

* `KpkeAgree` moves the recovery to spqr-verify's `kpkeDecrypt` with the coins `honestR`.
* `mlkem_roundTrip_of_recover` and `ssBytes_roundTrip_of_recover` are spqr-verify's
  `mlkem_roundTrip` and `ssBytes_roundTrip` with this recovery as the premise. The upstream
  versions take a bound on the K-PKE noise, and use it only to derive the recovery.
* `codePrims.encaps2` and `codePrims.decaps` are values of the code where the code succeeds.
  `codePrims_encaps2_stateOut` and `codePrims_decaps_arrays` resolve them with the spec
  theorems `encaps2_spec` and `decaps_spec` of spqr-verify, as its `decaps_encaps_roundTrip`
  does for the code's own `generate` and `encaps1`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel Fips203 Fips203.Refinement

/-! ## The round trip with the recovery as premise -/

/-- Let `d`, `z` and `m` be 32-byte strings, and let K-PKE decryption recover `m` from the
ciphertext of `m` with the coins `honestR d m` on the key of `d`. Then
`mlkemDecaps(dk, mlkemEncaps(ek, m).ct) = mlkemEncaps(ek, m).ss` for
`(ek, dk) = mlkemKeyGen d z`.

This is spqr-verify's `mlkem_roundTrip` with the recovery of `m` as the premise, in place of
the noise bound from which `mlkem_roundTrip` derives it. -/
theorem mlkem_roundTrip_of_recover (d z m : Fin 32 → UInt8)
    (h_m : kpkeDecrypt mlkem768 (kpkeKeyGen stdPrimitives d mlkem768).dk
      (kpkeEncrypt stdPrimitives mlkem768 (kpkeKeyGen stdPrimitives d mlkem768).ek m
        (honestR stdPrimitives d m mlkem768)).ct = m) :
    mlkemDecaps stdPrimitives mlkem768 (mlkemKeyGen stdPrimitives d z mlkem768).dk
        (mlkemEncaps stdPrimitives mlkem768 (mlkemKeyGen stdPrimitives d z mlkem768).ek m).ct =
      (mlkemEncaps stdPrimitives mlkem768 (mlkemKeyGen stdPrimitives d z mlkem768).ek m).ss := by
  have h_m' : kpkeDecrypt mlkem768 (decodeDkPke (mlkemKeyGen stdPrimitives d z mlkem768).dk)
      (mlkemEncaps stdPrimitives mlkem768 (mlkemKeyGen stdPrimitives d z mlkem768).ek m).ct =
      m := by
    rw [decodeDkPke_mlkemKeyGen, mlkemEncaps_mlkemKeyGen_ct]; exact h_m
  rw [mlkemEncaps_mlkemKeyGen_ss, mlkemDecaps_of_reencrypt_eq, h_m', decodeDkH_mlkemKeyGen,
    mlkemKeyGen_ek]
  rw [h_m', decodeDkEk_mlkemKeyGen, decodeDkH_mlkemKeyGen, mlkemKeyGen_ek]
  exact mlkemEncaps_ct stdPrimitives mlkem768 (kpkeKeyGen stdPrimitives d mlkem768).ek m

/-- Let `seed` be a 64-byte seed, `m` a 32-byte message, and let K-PKE decryption recover `m`
as in `mlkem_roundTrip_of_recover` for `d = seedD seed`. Then decapsulation of the two
ciphertext halves of `m` with the libcrux key of `seed` returns the shared secret of
`mlkemEncaps(ek, m)`.

This is spqr-verify's `ssBytes_roundTrip` with the recovery of `m` as the premise. -/
theorem ssBytes_roundTrip_of_recover (seed : Fin 64 → UInt8)
    (h : 64 ≤ (toU8List (pk1Bytes seed)).length) (m : Fin 32 → UInt8)
    (h_m : kpkeDecrypt mlkem768 (kpkeKeyGen stdPrimitives (seedD seed) mlkem768).dk
      (kpkeEncrypt stdPrimitives mlkem768 (kpkeKeyGen stdPrimitives (seedD seed) mlkem768).ek m
        (honestR stdPrimitives (seedD seed) m mlkem768)).ct = m) :
    ssBytes (keyPairArray seed) (ct1Array (toU8List (pk1Bytes seed)) h m)
        (ct2Array (stateArray (stateOut (toU8List (pk1Bytes seed)) h m))
          (pk2Array (pk2Bytes seed))) =
      (mlkemEncaps stdPrimitives mlkem768 (ekBytes seed) m).ss := by
  rw [ssBytes, dkOfArray_keyPairArray, ctOfParts_ct1Array_ct2Array seed h m]
  exact mlkem_roundTrip_of_recover (seedD seed) (seedZ seed) m h_m

/-! ## The code's `encaps2` and `decaps` -/

/-- Let `hdr` have at least 64 bytes, and let `ek` be a 1152-byte vector. Then
`codePrims.encaps2` on the round-1 state of `hdr` and `m`, any header and `ek` is the second
ciphertext half `ct2List` of that state and `ek`. The code's workaround for libcrux issue 1275
leaves such a state unchanged. -/
theorem codePrims_encaps2_stateOut (hdr : List Std.U8) (h : 64 ≤ hdr.length)
    (m : Fin 32 → UInt8) (hd : Bytes) (ek : Fin 1152 → UInt8) :
    codePrims.encaps2 (toU8List (stateOut hdr h m)) hd (toU8List ek) =
      ct2List (stateArray (stateOut hdr h m)) (pk2Array ek) := by
  have hmax := L2.usize_max_ge
  have hek : (toU8List ek).length = 1152 := toU8List_length ek
  have hes : (toU8List (stateOut hdr h m)).length = 2080 := toU8List_length _
  let ekv : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from (toU8List ek) (by omega)
  let esv : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from (toU8List (stateOut hdr h m)) (by omega)
  obtain ⟨ct2, hct2⟩ := encaps2_ok ekv esv
    (by simp [ekv, alloc.vec.Vec.length, alloc.vec.Vec.from_val, hek])
    (by simp [esv, alloc.vec.Vec.length, alloc.vec.Vec.from_val, hes])
  obtain ⟨⟨stBytes, h_eff, st, pk, h_st, h_pk, h_ct2⟩, -⟩ :=
    WP.post_of_ok (incremental_mlkem768.encaps2_spec ekv esv
      (by simp [ekv, alloc.vec.Vec.length, alloc.vec.Vec.from_val, hek])
      (by simp [esv, alloc.vec.Vec.length, alloc.vec.Vec.from_val, hes])) hct2
  rw [Spqr.IncrementalMlkem768.encaps2EffectiveState_stateOut hdr h m esv
    (alloc.vec.Vec.from_val ..), ok.injEq] at h_eff
  have e_st : st = stateArray (stateOut hdr h m) := by
    apply Aeneas.Std.Array.ext
    rw [h_st, ← h_eff, stateArray, Array.make_val, alloc.vec.Vec.from_val]
  have e_pk : pk = pk2Array ek := by
    apply Aeneas.Std.Array.ext
    rw [h_pk, pk2Array, Array.make_val, alloc.vec.Vec.from_val]
  have hag := (encaps2_agree ekv esv ct2 hd hct2).1
  simp only [ekv, esv, alloc.vec.Vec.from_val] at hag
  rw [hag, h_ct2, e_st, e_pk]

/-- `codePrims.decaps` on the bytes of three arrays of 2400, 960 and 128 bytes is `ssList`, the
shared secret of FIPS 203 Algorithm 18 on them. -/
theorem codePrims_decaps_arrays (dk : Array Std.U8 2400#usize) (c1 : Array Std.U8 960#usize)
    (c2 : Array Std.U8 128#usize) :
    codePrims.decaps dk.val c1.val c2.val = ssList dk c1 c2 := by
  have hmax := L2.usize_max_ge
  have h1 : dk.val.length = 2400 := dk.property
  have h2 : c1.val.length = 960 := c1.property
  have h3 : c2.val.length = 128 := c2.property
  let dkv : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from dk.val (by omega)
  let c1v : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from c1.val (by omega)
  let c2v : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from c2.val (by omega)
  obtain ⟨ss, hss, ⟨dk', c1', c2', e1, e2, e3, hval⟩, -⟩ :=
    WP.spec_imp_exists (incremental_mlkem768.decaps_spec dkv c1v c2v
      (by simp [dkv, alloc.vec.Vec.length, alloc.vec.Vec.from_val, h1])
      (by simp [c1v, alloc.vec.Vec.length, alloc.vec.Vec.from_val, h2])
      (by simp [c2v, alloc.vec.Vec.length, alloc.vec.Vec.from_val, h3]))
  have hag := (decaps_agree dkv c1v c2v ss hss).1
  simp only [dkv, c1v, c2v, alloc.vec.Vec.from_val] at hag e1 e2 e3
  rw [hag, hval, Aeneas.Std.Array.ext _ _ e1, Aeneas.Std.Array.ext _ _ e2,
    Aeneas.Std.Array.ext _ _ e3]

/-! ## The code's KEM -/

/-- Let `t` and `u` be the coins of key generation and of `Encaps1` in `codeKem`, and let
`seed` and `m` be `t` and `u` as byte functions. Let spqr-verify's K-PKE decryption recover
`m` on the key of `seedD seed` with the coins `honestR`. Then decapsulation of the
ciphertext of `codeKem` returns the key of `Encaps1`. -/
theorem decapsDet_of_recover (t : B 64) (u : B 32)
    (h_m : kpkeDecrypt mlkem768
      (kpkeKeyGen stdPrimitives (seedD (bytesOf 64 t.1)) mlkem768).dk
      (kpkeEncrypt stdPrimitives mlkem768
        (kpkeKeyGen stdPrimitives (seedD (bytesOf 64 t.1)) mlkem768).ek (bytesOf 32 u.1)
        (honestR stdPrimitives (seedD (bytesOf 64 t.1)) (bytesOf 32 u.1) mlkem768)).ct =
      bytesOf 32 u.1) :
    decapsDet (keyGenOf t).2
        ((encaps1Of (keyGenOf t).1.1.1 u).2.1,
          encaps2Det (encaps1Of (keyGenOf t).1.1.1 u).1 (keyGenOf t).1.1.1 (keyGenOf t).1.1.2) =
      some (encaps1Of (keyGenOf t).1.1.1 u).2.2 := by
  set seed := bytesOf 64 t.1
  set m := bytesOf 32 u.1
  have hp : 64 ≤ (toU8List (pk1Bytes seed)).length := (toU8List_length _).symm.le
  have hkg : codePrims.keyGen t.1 =
      (keyPairList seed, toU8List (pk1Bytes seed), toU8List (pk2Bytes seed)) := rfl
  have hsk : (keyGenOf t).2.1 = keyPairList seed := by
    show (fit 2400 (codePrims.keyGen t.1).1).1 = _
    rw [hkg]; dsimp only; rw [fit_of_length (keyPairList_length seed)]
  have hh : (keyGenOf t).1.1.1.1 = toU8List (pk1Bytes seed) := by
    show (fit 64 (codePrims.keyGen t.1).2.1).1 = _
    rw [hkg]; exact fit_of_length (toU8List_length _)
  have hv : (keyGenOf t).1.1.2.1 = toU8List (pk2Bytes seed) := by
    show (fit 1152 (codePrims.keyGen t.1).2.2).1 = _
    rw [hkg]; dsimp only; rw [fit_of_length (toU8List_length _)]
  have he1 : codePrims.encaps1 (keyGenOf t).1.1.1.1 u.1 =
      (toU8List (stateOut _ hp m), ct1List _ hp m, toU8List (ssOut _ hp m)) := by
    rw [hh, show codePrims.encaps1 = fipsEncaps1 from rfl, fipsEncaps1, dite_eq_left hp]
  have hst : (encaps1Of (keyGenOf t).1.1.1 u).1.1 = toU8List (stateOut _ hp m) := by
    simp only [encaps1Of, he1]; exact fit_of_length (toU8List_length _)
  have hc1 : (encaps1Of (keyGenOf t).1.1.1 u).2.1.1 = ct1List _ hp m := by
    simp only [encaps1Of, he1]; exact fit_of_length (ct1List_length _ _ _)
  have hk : (encaps1Of (keyGenOf t).1.1.1 u).2.2.1 = toU8List (ssOut _ hp m) := by
    simp only [encaps1Of, he1]; exact fit_of_length (toU8List_length _)
  have hc2 : (encaps2Det (encaps1Of (keyGenOf t).1.1.1 u).1 (keyGenOf t).1.1.1
      (keyGenOf t).1.1.2).1 =
        ct2List (stateArray (stateOut _ hp m)) (pk2Array (pk2Bytes seed)) := by
    simp only [encaps2Det, hst, hv, codePrims_encaps2_stateOut]
    exact fit_of_length (ct2List_length _ _)
  have hss : codePrims.decaps (keyGenOf t).2.1 (encaps1Of (keyGenOf t).1.1.1 u).2.1.1
      (encaps2Det (encaps1Of (keyGenOf t).1.1.1 u).1 (keyGenOf t).1.1.1
        (keyGenOf t).1.1.2).1 = (encaps1Of (keyGenOf t).1.1.1 u).2.2.1 := by
    rw [hsk, hc1, hc2, hk, ← keyPairArray_val,
      show ct1List _ hp m = (ct1Array _ hp m).val from (Array.make_val ..).symm,
      show ct2List (stateArray (stateOut _ hp m)) (pk2Array (pk2Bytes seed)) =
        (ct2Array (stateArray (stateOut _ hp m)) (pk2Array (pk2Bytes seed))).val from
        (Array.make_val ..).symm,
      codePrims_decaps_arrays, ssList, ssBytes_roundTrip_of_recover seed hp m h_m,
      ssOut_pk1Bytes]
  simp only [decapsDet, Option.some.injEq]
  exact Subtype.ext ((fit_of_length (by rw [hss]; exact (encaps1Of _ u).2.2.2)).trans hss)

/-- Let `t` and `u` be the coins of key generation and of `Encaps1` in `codeKem`, and let
`d = seedD t` and `m = u`, as VCVio seeds. Let VCVio's K-PKE decryption with `specPrims`
return `m` in the honest run on `d`, `z` and `m`. Then decapsulation of the ciphertext of
`codeKem` returns the key of `Encaps1`. -/
theorem decapsDet_of_kpke_decrypt_eq (t : B 64) (u : B 32) (z : MLKEM.Seed32)
    (h : MLKEM.KPKE.decrypt MLKEM.Concrete.concreteNTTRingOps enc768 specPrims
      (MLKEM.keygenInternal MLKEM.Concrete.concreteNTTRingOps enc768 specPrims
        (toBytes (seedD (bytesOf 64 t.1))) z).2.dkPKE
      (MLKEM.encapsInternal MLKEM.Concrete.concreteNTTRingOps enc768 specPrims
        (MLKEM.keygenInternal MLKEM.Concrete.concreteNTTRingOps enc768 specPrims
          (toBytes (seedD (bytesOf 64 t.1))) z).1 (toBytes (bytesOf 32 u.1))).2 =
      toBytes (bytesOf 32 u.1)) :
    decapsDet (keyGenOf t).2
        ((encaps1Of (keyGenOf t).1.1.1 u).2.1,
          encaps2Det (encaps1Of (keyGenOf t).1.1.1 u).1 (keyGenOf t).1.1.1 (keyGenOf t).1.1.2) =
      some (encaps1Of (keyGenOf t).1.1.1 u).2.2 := by
  refine decapsDet_of_recover t u ?_
  have hd := kpkeDecrypt_of_decrypt_eq _ z _ h
  rw [honestCoins_eq, ofBytes_toBytes, ofBytes_toBytes] at hd
  exact hd

end SpqrBridge
