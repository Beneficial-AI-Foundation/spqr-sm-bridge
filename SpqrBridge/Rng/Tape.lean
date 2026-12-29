/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Rng.UniformSend
import SpqrBridge.Code.SampleBytes

/-!
# A generator that meets `fill_bytes_bridge`

The state of `tapeCore` is a tape of bytes. A call of `fill_bytes` reads the next bytes of the
tape. `tapeSeed n` samples a uniform tape of `n` bytes.

## Main results

* `fill_bytes_bridge_tape`: `tapeCore` meets `fill_bytes_bridge tapeCore (tapeSeed n) n`. So
  `fill_bytes_bridge` is satisfiable.

## Proof

* `fillBytes_tapeCore`: by induction on the list of buffers. `sampleB_split` splits the tape into
  a uniform prefix for the first buffer and an independent uniform rest.
-/

-- The proof follows bridging-examples, `fillBytes_tapeFill` in `Common/Oracle/Tape.lean` at commit
-- `ccf8de0`.

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr
open OracleSpec OracleComp

/-- The slice with contents `tape.take s.length`. -/
def tapePrefix (s : Slice Std.U8) (tape : List Std.U8) : Slice Std.U8 :=
  Slice.from (tape.take s.length) (le_trans (List.length_take_le _ _) s.property)

/-- The RNG core that reads a tape: `fill_bytes tape s` returns the rest `tape.drop s.length` and
`tapePrefix s tape` if `s.length ≤ tape.length`, and panics otherwise. `next_u32` and `next_u64`
always panic. -/
def tapeCore : rand_core_1.RngCore (List Std.U8) where
  next_u32 _ := fail .panic
  next_u64 _ := fail .panic
  fill_bytes tape s :=
    if s.length ≤ tape.length then ok (tape.drop s.length, tapePrefix s tape) else fail .panic

/-- A uniform tape of `n` bytes. -/
def tapeSeed (n : ℕ) : ProbComp (List Std.U8) := (fun t => t.1) <$> sampleB n

/-- On a tape that starts with the bytes `a`, `tapeCore` fills the buffer `b` with `a` and keeps
the rest of the tape. -/
theorem tapeCore_fill_bytes_append (b : Slice Std.U8) (a : B b.length) (rest : List Std.U8) :
    tapeCore.fill_bytes (a.1 ++ rest) b = ok (rest, sliceOf a b.property) := by
  have hle : b.length ≤ (a.1 ++ rest).length := by simp [a.2]
  have hprefix : tapePrefix b (a.1 ++ rest) = sliceOf a b.property := by
    refine (Slice.eq_iff _ _).mpr ?_
    rw [tapePrefix, Slice.from_val, sliceOf_val]
    exact List.take_left' a.2
  simp only [tapeCore, hle, ↓reduceIte, List.drop_left' a.2, hprefix]

/-- If `totalBytes buffers ≤ n`, then `fillBytes tapeCore` on a uniform tape of `n` bytes has the
distribution of `uniformFill buffers`. -/
theorem fillBytes_tapeCore (buffers : List (Slice Std.U8)) :
    ∀ n, totalBytes buffers ≤ n →
      (do
        let t ← sampleB n
        pure (fillBytes tapeCore t.1 buffers))
      =ᵈ
      (do
        let filled ← uniformFill buffers
        pure (ok filled)) := by
  induction buffers with
  | nil =>
    intro n _
    simp only [fillBytes, uniformFill, pure_bind]
    exact EvalDistEq.bind_const _ _
  | cons b bs ih =>
    intro n hn
    rw [totalBytes_cons] at hn
    refine (sampleB_split b.length n (by omega)
      (fun tape => pure (fillBytes tapeCore tape (b :: bs)))).trans ?_
    simp only [fillBytes, tapeCore_fill_bytes_append, bind_ok, uniformFill, unifImpl, bind_assoc,
      pure_bind]
    refine EvalDistEq.bind_right _ fun a => ?_
    have h := (ih (n - b.length) (by omega)).map
      (fun r => Std.bind r fun filled => ok (sliceOf a b.property :: filled))
    simp only [map_bind, map_pure, bind_ok] at h
    exact h

/-- `fill_bytes_bridge tapeCore (tapeSeed n) n` holds for every `n`. -/
-- ANCHOR: fill_bytes_bridge_tape
theorem fill_bytes_bridge_tape (n : ℕ) : fill_bytes_bridge tapeCore (tapeSeed n) n
-- ANCHOR_END: fill_bytes_bridge_tape
    := by
  intro buffers hn
  simpa only [tapeSeed, bind_map_left] using fillBytes_tapeCore buffers n hn

end SpqrBridge
