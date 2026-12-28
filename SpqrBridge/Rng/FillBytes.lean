/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.Adapter

/-!
# Filling a list of buffers

`fillBytes g rng buffers` fills each buffer with `fill_bytes` of the generator `g`, from the state
`rng`, and passes the state that each call returns to the next call. `uniformFill buffers`
fills each buffer with uniform bytes. `totalBytes buffers` is the number of bytes in `buffers`.
-/

-- The definitions follow bridging-examples, `BridgingExamples/ByteMask/Oracle/Helpers.lean` and
-- `Common/Oracle/Buffers.lean` at commit `9aef1d5`. bridging-examples names `uniformFill`
-- `Crypto.fillBytes`, because there it applies the `Crypto.fill_bytes` of the example's model to
-- each buffer. secure-messaging has no model of `fill_bytes`: its send draws its coins with
-- `sampleKeygen` and `sampleEncaps1`. So this repository defines the uniform fill from `unifImpl`.

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr

/-- The number of bytes in a list of buffers. -/
-- ANCHOR: totalBytes
def totalBytes (buffers : List (Slice Std.U8)) : ℕ :=
  (buffers.map (fun b => b.length)).sum
-- ANCHOR_END: totalBytes

@[simp] theorem totalBytes_nil : totalBytes [] = 0 := rfl

@[simp] theorem totalBytes_cons (b : Slice Std.U8) (bs : List (Slice Std.U8)) :
    totalBytes (b :: bs) = b.length + totalBytes bs := by
  simp [totalBytes]

/-- Fill each buffer with `fill_bytes` of `g`, and pass the state that each call returns to the
next call. -/
-- ANCHOR: fillBytes
def fillBytes {R : Type} (g : rand_core_1.RngCore R) :
    R → List (Slice Std.U8) → Result (List (Slice Std.U8))
  | _, [] => ok []
  | rng, buffer :: buffers => do
    let (rng1, bytes) ← g.fill_bytes rng buffer
    let filled ← fillBytes g rng1 buffers
    ok (bytes :: filled)
-- ANCHOR_END: fillBytes

/-- Fill each buffer `b` with `b.length` uniform bytes. -/
-- ANCHOR: uniformFill
def uniformFill : List (Slice Std.U8) → ProbComp (List (Slice Std.U8))
  | [] => pure []
  | buffer :: buffers => do
    let bytes ← unifImpl buffer
    let filled ← uniformFill buffers
    pure (bytes :: filled)
-- ANCHOR_END: uniformFill

/-- `ok x = pure x` in `Result`. -/
theorem ok_eq_pure {α : Type} (x : α) : (ok x : Result α) = pure x := rfl

/-- `Std.bind x f = x >>= f` in `Result`. -/
theorem std_bind_eq_bind {α β : Type} (x : Result α) (f : α → Result β) :
    Std.bind x f = x >>= f := rfl

/-- `fillBytes g rng [b] = (fun p => [p.2]) <$> g.fill_bytes rng b`. -/
theorem fillBytes_singleton {R : Type} (g : rand_core_1.RngCore R) (rng : R)
    (b : Slice Std.U8) :
    fillBytes g rng [b] = (fun p => [p.2]) <$> g.fill_bytes rng b := by
  simp only [fillBytes, ok_eq_pure, std_bind_eq_bind, pure_bind, map_eq_bind_pure_comp]
  rfl

/-- `uniformFill [b] = (fun x => [x]) <$> unifImpl b`. -/
theorem uniformFill_singleton (b : Slice Std.U8) :
    uniformFill [b] = (fun x => [x]) <$> unifImpl b := by
  simp [uniformFill, map_eq_bind_pure_comp]

end SpqrBridge
