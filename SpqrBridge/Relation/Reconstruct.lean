/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Relation.ChunkedRel

/-!
# Reconstructing the code state from the model state

`reconstruct st` is a code state in the same state of ML-KEM Braid §2.5 as the `SPQR.Chunked`
state `st`, with each field built from the field of `st` that `RA` relates it to. Each encoder is
`canonEnc` of the model's encoder state. `reconstruct` is noncomputable, and it reduces the epoch
mod 2⁶⁴ and replaces a byte list longer than `Usize.max` by the empty vector, so
`reconstruct st` is related to `st` only if some code state is.

## Main results

* `eq_reconstruct_of_RA`: if `RA s st`, then `s = reconstruct st`.

So the model state determines the related code state. This says nothing about the guard of a
corruption query of the security game, which depends on the game state.

## Proof

`Refines` and `SameState` fix each field of `s` through its value: the epoch through `.val`, the
authenticator through `absAuth`, the byte vectors through `.val`, the decoders by equality. The
last conjunct of `EncRel` fixes each encoder as `canonEnc`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open ErasureCodePayload.Streaming

/-- The `U64` with value `n mod 2⁶⁴`. -/
def u64Of (n : ℕ) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

/-- If `x.val = n`, then `x = u64Of n`. -/
theorem eq_u64Of {x : Std.U64} {n : ℕ} (h : x.val = n) : x = u64Of n := by
  subst h
  refine (UScalar.eq_equiv _ _).2 ?_
  simp only [u64Of, UScalar.val]
  exact (Nat.mod_eq_of_lt x.bv.isLt).symm

/-- The vector of the bytes `l`, or the empty vector if `l` has more than `Usize.max` bytes. -/
def vecOf (l : List Std.U8) : alloc.vec.Vec Std.U8 :=
  if h : l.length ≤ Usize.max then alloc.vec.Vec.from l h
  else alloc.vec.Vec.from [] (by simp only [List.length_nil, zero_le])

/-- If `v.val = l`, then `v = vecOf l`. -/
theorem eq_vecOf {v : alloc.vec.Vec Std.U8} {l : List Std.U8} (h : v.val = l) : v = vecOf l := by
  subst h
  simp only [vecOf, alloc.vec.Vec.property, ↓reduceDIte, alloc.vec.Vec.val_from]

/-- The code authenticator of the model authenticator `a`. -/
def authOfAbs (a : Auth) : authenticator.Authenticator := ⟨vecOf a.rootKey, vecOf a.macKey⟩

/-- If `absAuth x = a`, then `x = authOfAbs a`. -/
theorem eq_authOfAbs {x : authenticator.Authenticator} {a : Auth} (h : absAuth x = a) :
    x = authOfAbs a := by
  subst h
  obtain ⟨r, m⟩ := x
  simp only [absAuth, authOfAbs, ← eq_vecOf rfl]

/-- A code state in the same state of ML-KEM Braid §2.5 as the `SPQR.Chunked` state `st`. It is
the code state related to `st` if one exists (`eq_reconstruct_of_RA`). -/
-- ANCHOR: reconstruct
noncomputable def reconstruct : SMState → States
  | .keysUnsampled core => .KeysUnsampled ⟨⟨u64Of core.ep, authOfAbs core.authSt⟩⟩
  | .keysSampled core es =>
      .KeysSampled ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.pk.1.2.1,
        vecOf core.sk.1⟩, canonEnc hdrCodec es⟩
  | .headerSent core es dec =>
      .HeaderSent ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.sk.1⟩,
        canonEnc ekCodec es, dec⟩
  | .ct1Received core es =>
      .Ct1Received ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.sk.1, vecOf core.c1.1⟩,
        canonEnc ekCodec es⟩
  | .ekSentCt1Received core dec =>
      .EkSentCt1Received ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.sk.1,
        vecOf core.c1.1⟩, dec⟩
  | .noHeaderReceived core dec =>
      .NoHeaderReceived ⟨⟨u64Of core.ep, authOfAbs core.authSt⟩, dec⟩
  | .headerReceived core dec =>
      .HeaderReceived ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.hdr.1⟩, dec⟩
  | .ct1Sampled core ecs dec =>
      .Ct1Sampled ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.hdr.1,
        vecOf core.encapsSt.1, vecOf core.c1.1⟩, canonEnc ct1Codec ecs, dec⟩
  | .ekReceivedCt1Sampled core ecs =>
      .EkReceivedCt1Sampled ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.encapsSt.1,
        vecOf core.ek.1, vecOf core.c1.1⟩, canonEnc ct1Codec ecs⟩
  | .ct1Acknowledged core dec =>
      .Ct1Acknowledged ⟨⟨u64Of core.ep, authOfAbs core.authSt, vecOf core.hdr.1,
        vecOf core.encapsSt.1, vecOf core.c1.1⟩, dec⟩
  | .ct2Sampled core es =>
      .Ct2Sampled ⟨⟨u64Of core.ep, authOfAbs core.authSt⟩, canonEnc ct2Codec es⟩
-- ANCHOR_END: reconstruct

/-- If `RA s st`, then `s = reconstruct st`. -/
-- ANCHOR: eq_reconstruct_of_RA
theorem eq_reconstruct_of_RA {s : States} {st : SMState} (h : RA s st) :
    s = reconstruct st := by
-- ANCHOR_END: eq_reconstruct_of_RA
  obtain ⟨σ, hσ, -, hst⟩ := h
  rcases σ <;> rcases st <;> simp only [SameState] at hst <;> rcases s with
      ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ |
      ⟨⟨⟨⟩⟩⟩ | ⟨⟨⟨⟩⟩⟩ <;>
    simp only [Refines] at hσ
  all_goals
    try simp only [EncRel] at hst
    casesm* _ ∧ _
    subst_vars
    simp only [reconstruct]
    congr
  all_goals
    first
    | exact eq_u64Of ‹_›
    | exact eq_authOfAbs ‹_›
    | exact eq_vecOf ‹_›

end SpqrBridge
