/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Rng.SendProgram
import SpqrBridge.Rng.UniformSend
import SpqrBridge.Code.SampleBytes
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.EvalDist.EvalDistEq

/-!
# The assumption on the generator

Let `i : rand_1.rng.Rng R` be a generator and `seed : ProbComp R` a distribution on its states.
`IdealRng i seed n` states: for every oracle program `p` whose queries ask for at most `n` bytes
in total, running `p` with the `fill_bytes` of `i` from one state sampled from `seed` gives the
distribution of running `p` with uniform answers.

`IdealRng` is an idealization. Remark, not proved in Lean: if `n ≥ 1` and the support of `seed`
has fewer than `256ⁿ` elements, then no `i` meets `IdealRng i seed n`. So `OsRng`, whose state
type has one value, does not meet it. `rngScheme` samples a new state for each send, independent
of the earlier sends.

## Main results

* `idealRng_fill_bytes_bridge`: `IdealRng i seed n` implies
  `fill_bytes_bridge i.rand_core_1RngCoreInst seed n`;
* `send_bridge`: if `IdealRng i₁ seed 64`, then `rngSendA i₁ i₂ seed s`, which samples a state
  from `seed` and runs the extracted `States.send` on it, has the distribution of `codeSendA s`;
* `idealRng_tape`: the generator `tapeRng`, which reads a tape sampled by `sampleB n`, meets
  `IdealRng tapeRng (tapeSeed n) n`, so `IdealRng` is satisfiable;
* `fill_bytes_bridge_tape`: `tapeCore` meets `fill_bytes_bridge tapeCore (tapeSeed n) n`.

## Proof

* `idealRng_fill_bytes_bridge`: apply `IdealRng` to `queryBuffers bs`, the program that queries
  the buffers of `bs` in order. `byteBound_queryBuffers` bounds its bytes,
  `runProg_queryBuffers` runs it with the generator, and `simulateQ_queryBuffers` with uniform
  answers.
* `send_bridge`: `send_fill_bridge` with `idealRng_fill_bytes_bridge`.
-/

-- `IdealRng` is ported from bridging-examples, `BridgingExamples/ByteMask/Bridge.lean` at commit
-- `a95e0a6`.

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states
open OracleSpec OracleComp

/-- Whether, on every path of `p`, the sum of `s.length` over the queries `s` is at most `n`. -/
-- ANCHOR: ByteBound
def ByteBound {α : Type} (p : OracleComp fillSpec α) (n : ℕ) : Prop :=
  p.IsQueryBound n (fun s b => s.length ≤ b) (fun s b => b - s.length)
-- ANCHOR_END: ByteBound

/-- Whether, for every `p` with `ByteBound p n`, `runProg i p` from a state sampled from `seed`,
with the final state dropped, has the distribution of `simulateQ unifImpl p`. -/
-- ANCHOR: IdealRng
def IdealRng {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R) (n : ℕ) : Prop :=
  ∀ {α : Type} (p : OracleComp fillSpec (Result α)), ByteBound p n →
    (do let rng ← seed
        pure (Prod.fst <$> runProg i p rng)) =ᵈ
    simulateQ unifImpl p
-- ANCHOR_END: IdealRng

/-- For every state `s`, `ByteBound (sendResult s) 64`. -/
theorem sendResult_byteBound (s : States) : ByteBound (sendResult s) 64 := by
  cases s <;> simp [ByteBound, sendResult, sendProg, sendBuf, buf64_length, buf32_length]

/-- For every state `s`,
`simulateQ unifImpl (sendResult s) = Prod.snd <$> simulateQ unifImpl (sendProg s)`. -/
theorem simulateQ_sendResult (s : States) :
    simulateQ unifImpl (sendResult s) = (·.2) <$> simulateQ unifImpl (sendProg s) := by
  simp [sendResult, map_eq_bind_pure_comp]

/-! ## A generator that meets the assumption -/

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

/-- The generator with core `tapeCore`. -/
def tapeRng : rand_1.rng.Rng (List Std.U8) := ⟨tapeCore⟩

/-- A uniform tape of `n` bytes. -/
def tapeSeed (n : ℕ) : ProbComp (List Std.U8) := (fun t => t.1) <$> sampleB n

/-- If `s.length ≤ tape.length`, then the query `s` followed by `k`, run with
`fillImpl tapeRng` from `tape`, is `k (tapePrefix s tape)` run from `tape.drop s.length`. -/
theorem run_tape_query_bind {β : Type} (s : Slice Std.U8) (k : Slice Std.U8 → OracleComp fillSpec β)
    (tape : List Std.U8) (h : s.length ≤ tape.length) :
    (simulateQ (fillImpl tapeRng) ((liftM (fillSpec.query s) : OracleComp fillSpec _) >>= k)).run
        tape =
      (simulateQ (fillImpl tapeRng) (k (tapePrefix s tape))).run (tape.drop s.length) := by
  have hq : (fillImpl tapeRng s).run tape = ok (tapePrefix s tape, tape.drop s.length) := by
    simp only [fillImpl, tapeRng, tapeCore, StateT.run, h, ↓reduceIte]
    exact bind_ok _ _
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hq]
  exact bind_ok _ _

/-- If `ByteBound p n`, then running `p` with `fillImpl tapeRng` on a tape drawn by `sampleB n` and
discarding the remaining tape has the distribution of `ok <$> simulateQ unifImpl p`. -/
theorem tape_sim {β : Type} (p : OracleComp fillSpec β) :
    ∀ n, ByteBound p n →
      (do let t ← sampleB n
          pure (Prod.fst <$> (simulateQ (fillImpl tapeRng) p).run t.1)) =ᵈ
      (ok <$> simulateQ unifImpl p) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro n _
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind s k ih =>
    intro n hb
    rw [ByteBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨hs, hk⟩ := hb
    have e : ∀ t : B n,
        Prod.fst <$> (simulateQ (fillImpl tapeRng)
            ((liftM (fillSpec.query s) : OracleComp fillSpec _) >>= k)).run t.1 =
          Prod.fst <$> (simulateQ (fillImpl tapeRng) (k (tapePrefix s t.1))).run
            (t.1.drop s.length) := fun t =>
      congrArg _ (run_tape_query_bind s k t.1 (by rw [t.2]; exact hs))
    simp only [e]
    refine (sampleB_split s.length n hs (fun l => pure (Prod.fst <$>
      (simulateQ (fillImpl tapeRng) (k (tapePrefix s l))).run (l.drop s.length)))).trans ?_
    have e2 : ∀ (a : B s.length) (b : List Std.U8),
        tapePrefix s (a.1 ++ b) = sliceOf a s.property ∧ (a.1 ++ b).drop s.length = b := by
      intro a b
      refine ⟨(Slice.eq_iff _ _).mpr ?_, List.drop_left' a.2⟩
      rw [tapePrefix, Slice.from_val, sliceOf_val]
      exact List.take_left' a.2
    simp only [e2, simulateQ_bind, simulateQ_spec_query, unifImpl, bind_assoc, pure_bind,
      map_bind]
    exact EvalDistEq.bind_right _ fun a => ih _ _ (hk _)

/-- `Prod.fst <$> runProg i p rng = (Prod.fst <$> (simulateQ (fillImpl i) p).run rng) >>= id`. -/
theorem fst_runProg {R α : Type} (i : rand_1.rng.Rng R) (p : OracleComp fillSpec (Result α))
    (rng : R) :
    Prod.fst <$> runProg i p rng = (Prod.fst <$> (simulateQ (fillImpl i) p).run rng) >>= id := by
  have hok : ∀ {γ : Type} (x : γ), ok x = pure x := fun _ => rfl
  have hbind : ∀ {γ δ : Type} (x : Result γ) (f : γ → Result δ),
      Std.bind x f = x >>= f := fun _ _ => rfl
  simp only [runProg, hok, hbind, map_bind, bind_map_left, map_pure, bind_pure, uncurry, id]

/-! ## The link to `fill_bytes_bridge` -/

/-- The oracle program that queries the buffers of `bs` in order and returns the answers. -/
def queryBuffers : List (Slice Std.U8) → OracleComp fillSpec (List (Slice Std.U8))
  | [] => pure []
  | b :: bs => do
    let x ← (liftM (fillSpec.query b) : OracleComp fillSpec _)
    let xs ← queryBuffers bs
    pure (x :: xs)

/-- If `totalBytes bs ≤ n`, then `ByteBound (ok <$> queryBuffers bs) n`. -/
theorem byteBound_queryBuffers (bs : List (Slice Std.U8)) :
    ∀ n, totalBytes bs ≤ n → ByteBound (ok <$> queryBuffers bs) n := by
  induction bs with
  | nil => intro n _; simp [ByteBound, queryBuffers]
  | cons b bs ih =>
    intro n hn
    rw [totalBytes_cons] at hn
    have hk := ih (n - b.length) (by omega)
    simp only [ByteBound, isQueryBound_map_iff] at hk ⊢
    rw [queryBuffers, isQueryBound_query_bind_iff]
    refine ⟨by omega, fun x => ?_⟩
    have e : (queryBuffers bs >>= fun xs => pure (x :: xs)) =
        (fun xs => x :: xs) <$> queryBuffers bs := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [e, isQueryBound_map_iff]
    exact hk

/-- `simulateQ unifImpl (queryBuffers bs) = uniformFill bs`. -/
theorem simulateQ_queryBuffers (bs : List (Slice Std.U8)) :
    simulateQ unifImpl (queryBuffers bs) = uniformFill bs := by
  induction bs with
  | nil => simp [queryBuffers, uniformFill]
  | cons b bs ih => simp [queryBuffers, uniformFill, ih]

/-- Running `queryBuffers bs` with `fillImpl i` from `rng`, with the final state dropped, is
`fillBytes i.rand_core_1RngCoreInst rng bs`. -/
theorem run_queryBuffers {R : Type} (i : rand_1.rng.Rng R) (bs : List (Slice Std.U8)) :
    ∀ rng : R, Prod.fst <$> (simulateQ (fillImpl i) (queryBuffers bs)).run rng =
      fillBytes i.rand_core_1RngCoreInst rng bs := by
  induction bs with
  | nil => intro rng; simp [queryBuffers, fillBytes, ok_eq_pure]
  | cons b bs ih =>
    intro rng
    have hq : (fillImpl i b).run rng =
        (fun p => (p.2, p.1)) <$> i.rand_core_1RngCoreInst.fill_bytes rng b := by
      simp only [fillImpl, StateT.run, ok_eq_pure, std_bind_eq_bind, map_eq_bind_pure_comp]
      rfl
    simp only [queryBuffers, fillBytes, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind, hq, StateT.run_pure, ok_eq_pure, std_bind_eq_bind, map_bind,
      bind_map_left]
    congr 1
    funext ⟨rng1, bytes⟩
    show _ = (do let filled ← fillBytes i.rand_core_1RngCoreInst rng1 bs; pure (bytes :: filled))
    rw [← ih rng1]
    simp only [map_pure, bind_map_left]

/-- `Prod.fst <$> runProg i (ok <$> queryBuffers bs) rng` is
`fillBytes i.rand_core_1RngCoreInst rng bs`. -/
theorem runProg_queryBuffers {R : Type} (i : rand_1.rng.Rng R) (bs : List (Slice Std.U8))
    (rng : R) :
    Prod.fst <$> runProg i (ok <$> queryBuffers bs) rng =
      fillBytes i.rand_core_1RngCoreInst rng bs := by
  rw [fst_runProg, simulateQ_map, StateT.run_map, ← run_queryBuffers i bs rng]
  simp only [Functor.map_map, ok_eq_pure, bind_map_left, id, bind_pure_comp]

/-- If `IdealRng i seed n`, then `fill_bytes_bridge i.rand_core_1RngCoreInst seed n`. -/
-- ANCHOR: idealRng_fill_bytes_bridge
theorem idealRng_fill_bytes_bridge {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R)
    (n : ℕ) (h : IdealRng i seed n) : fill_bytes_bridge i.rand_core_1RngCoreInst seed n
-- ANCHOR_END: idealRng_fill_bytes_bridge
    := by
  intro bs hbs
  have hp := h (ok <$> queryBuffers bs) (byteBound_queryBuffers bs n hbs)
  rw [simulateQ_map, simulateQ_queryBuffers] at hp
  simp only [runProg_queryBuffers] at hp
  simpa [map_eq_bind_pure_comp] using hp

/-- If `IdealRng i₁ seed 64`, then `rngSendA i₁ i₂ seed s =ᵈ codeSendA s` for every state `s`. -/
-- ANCHOR: send_bridge
theorem send_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (seed : ProbComp R) (h : IdealRng i₁ seed 64) (s : States) :
    rngSendA i₁ i₂ seed s =ᵈ codeSendA s
-- ANCHOR_END: send_bridge
    :=
  send_fill_bridge i₁ i₂ seed (idealRng_fill_bytes_bridge i₁ seed 64 h) s

/-- `IdealRng tapeRng (tapeSeed n) n` holds for every `n`. -/
-- ANCHOR: idealRng_tape
theorem idealRng_tape (n : ℕ) : IdealRng tapeRng (tapeSeed n) n
-- ANCHOR_END: idealRng_tape
    := by
  intro α p hp
  have h := (tape_sim p n hp).map (fun r => r >>= id)
  simp only [tapeSeed, fst_runProg, bind_map_left]
  simpa [map_bind] using h

/-- `fill_bytes_bridge tapeCore (tapeSeed n) n` holds for every `n`. -/
-- ANCHOR: fill_bytes_bridge_tape
theorem fill_bytes_bridge_tape (n : ℕ) : fill_bytes_bridge tapeCore (tapeSeed n) n
-- ANCHOR_END: fill_bytes_bridge_tape
    :=
  idealRng_fill_bytes_bridge tapeRng (tapeSeed n) n (idealRng_tape n)

end SpqrBridge
