/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Rng.IdealRng

/-!
# `fill_bytes_bridge` implies `IdealRng`

`IdealRng i seed n` asks for uniform answers to every oracle program within the budget `n`, also
to a program that chooses its next buffer from earlier answers. `fill_bytes_bridge g seed n` asks
for uniform answers to every fixed list of buffers within the budget `n`. This file proves that the
second premise implies the first. With `idealRng_fill_bytes_bridge`, the two premises are
equivalent for the same budget.

## Main results

* `fill_bytes_bridge_idealRng`: `fill_bytes_bridge i.rand_core_1RngCoreInst seed n` implies
  `IdealRng i seed n`;
* `idealRng_iff_fill_bytes_bridge`: the two premises are equivalent.

## Proof

`IdealRun i seed q` states that `q`, run with the generator from a state sampled from `seed`, has
the distribution of `q` with uniform answers. The premise does not say that the generator state
after the first answer has the distribution `seed`, with or without that answer as a condition. So
the induction keeps the start state and moves each answered query into a fixed prefix of buffers.

* `idealRun_pair`: by induction on `q`, if `ByteBound q m` and `totalBytes ps + m ≤ n`, then the
  program that queries the buffers `ps` and then runs `q` satisfies `IdealRun`.
* In the case `pure`, the program is a map of `queryBuffers ps`, and `fill_bytes_bridge` applies.
* In the case of a query `b`, the induction hypothesis holds for the prefix `ps ++ [b]` and every
  fixed continuation `k x`. `idealRun_select` gives the continuation `k` on the last answer. The
  generator is deterministic, so each state picks one fixed continuation. The proof splits each
  event along the countable answers to the prefix (`prEvent_split`).
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr
open OracleSpec OracleComp

/-- `U8` is countable, through its value in `ℕ`. -/
instance : Countable Std.U8 :=
  Function.Injective.countable (f := fun x : Std.U8 => x.val) fun x y h =>
    (UScalar.eq_equiv x y).mpr h

/-- `Slice U8` is countable, through its list of bytes. -/
instance : Countable (Slice Std.U8) :=
  Function.Injective.countable (f := fun s : Slice Std.U8 => s.val) fun x y h =>
    (Slice.eq_iff x y).mpr h

/-- If `∀ a, x = ok a → f a = g a`, then `x >>= f = x >>= g`. -/
theorem result_bind_congr_ok {α β : Type} (x : Result α) (f g : α → Result β)
    (h : ∀ a, x = ok a → f a = g a) : x >>= f = x >>= g := by
  cases x with
  | ret a => simpa only [bind_tc_ok] using h a rfl
  | vis e k =>
    show Std.bind (Result.vis e k) f = Std.bind (Result.vis e k) g
    simp only [bind_vis]
    cases e with
    | fail err => congr 1; funext o; exact PEmpty.elim o
  | div => show Std.bind Result.div f = Std.bind Result.div g; simp

/-- If `x >>= f = ok v`, then `x = ok a` and `f a = ok v` for some `a`. -/
theorem result_bind_eq_ok {α β : Type} (x : Result α) (f : α → Result β) (v : β)
    (h : x >>= f = ok v) : ∃ a, x = ok a ∧ f a = ok v := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k =>
    exfalso; change Std.bind (Result.vis e k) f = ok v at h; simp only [bind_vis] at h
    exact vis_not_ok h
  | div => exfalso; change Std.bind Result.div f = ok v at h; simp at h

/-- `f <$> ok a = ok (f a)` in `Result`. -/
theorem result_map_ok {α β : Type} (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := by
  rw [ok_eq_pure, map_pure]; rfl

/-- The value of an `ok` result, or `none`. -/
noncomputable def optR {L : Type} (r : Result L) : Option L := by
  classical exact if hr : ∃ l, r = ok l then some hr.choose else none

/-- `optR (ok l) = some l`. -/
theorem optR_ok {L : Type} (l : L) : optR (ok l) = some l := by
  classical
  have hr : ∃ l', (ok l : Result L) = ok l' := ⟨l, rfl⟩
  unfold optR
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact congrArg some (Result.ok_injective hr.choose_spec).symm

section Real

variable {R : Type} (i : rand_1.rng.Rng R)

/-- Run `q` with `fillImpl i` from `rng` and keep the final state. -/
def runRng {β : Type} (q : OracleComp fillSpec β) (rng : R) : Result (β × R) :=
  (simulateQ (fillImpl i) q).run rng

/-- Run `q` with `fillImpl i` from `rng` and drop the final state. -/
def realRun {β : Type} (q : OracleComp fillSpec β) (rng : R) : Result β :=
  Prod.fst <$> runRng i q rng

/-- Whether `q`, run with `fillImpl i` from a state sampled from `seed`, has the distribution of
`ok` on `q` with uniform answers. -/
def IdealRun (seed : ProbComp R) {β : Type} (q : OracleComp fillSpec β) : Prop :=
  (do let rng ← seed; pure (realRun i q rng)) =ᵈ (ok <$> simulateQ unifImpl q)

/-- `realRun i (f <$> q) rng = f <$> realRun i q rng`. -/
theorem realRun_map {β γ : Type} (f : β → γ) (q : OracleComp fillSpec β) (rng : R) :
    realRun i (f <$> q) rng = f <$> realRun i q rng := by
  simp only [realRun, runRng, simulateQ_map, StateT.run_map, Functor.map_map]

/-- If `IdealRun i seed q`, then `IdealRun i seed (f <$> q)`. -/
theorem idealRun_map (seed : ProbComp R) {β γ : Type} (f : β → γ) (q : OracleComp fillSpec β)
    (h : IdealRun i seed q) : IdealRun i seed (f <$> q) := by
  have hm := h.map (fun r => f <$> r)
  simp only [IdealRun, realRun_map, simulateQ_map]
  simpa [map_bind, Functor.map_map, ok_eq_pure] using hm

/-- The program that runs `pre` and then `K l` on its answer `l` runs `pre` with the state, then
`K l` from the state that `pre` returns. -/
theorem realRun_pair {L β : Type} (pre : OracleComp fillSpec L) (K : L → OracleComp fillSpec β)
    (rng : R) :
    realRun i (do let l ← pre; let r ← K l; pure (l, r)) rng =
      runRng i pre rng >>= fun p => (fun r => (p.1, r)) <$> realRun i (K p.1) p.2 := by
  simp only [realRun, runRng, simulateQ_bind, StateT.run_bind, map_bind, Functor.map_map,
    bind_pure_comp, simulateQ_map, StateT.run_map]

end Real

/-- An event splits along a function with a countable range. -/
theorem prEvent_split {Ω K : Type} [Countable K] (ρ : ProbComp Ω) (A : Ω → K) (E : Ω → Prop) :
    prEvent (E <$> ρ) = ∑' a, prEvent ((fun ω => A ω = a ∧ E ω) <$> ρ) := by
  let : MeasurableSpace Ω := ⊤
  simp only [prEvent_eq_evalDist_of_discrete]
  rw [← MeasureTheory.measure_iUnion]
  · congr 1; ext ω; simp
  · intro a b hab
    exact Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.1.symm.trans h2.1)
  · exact fun _ => MeasurableSpace.measurableSet_top

/-- Events that agree outside a null event have the same probability. -/
theorem prEvent_congr_off_null {Ω : Type} (ρ : ProbComp Ω) (P Q B : Ω → Prop)
    (hB : prEvent (B <$> ρ) = 0) (h : ∀ ω, ¬ B ω → (P ω ↔ Q ω)) :
    prEvent (P <$> ρ) = prEvent (Q <$> ρ) := by
  let : MeasurableSpace Ω := ⊤
  rw [prEvent_eq_evalDist_of_discrete] at hB
  refine prEvent_congr_ae ρ P Q measurable_from_top measurable_from_top ?_
  filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hB] with ω hω
  exact h ω hω

/-- The map of a draw followed by `pure`. -/
theorem map_bind_pure {Ω γ δ : Type} (ρ : ProbComp Ω) (f : Ω → γ) (E : γ → δ) :
    E <$> (do let ω ← ρ; pure (f ω)) = (fun ω => E (f ω)) <$> ρ := by
  rw [bind_pure_comp, Functor.map_map]

/-- An event of a pair run with uniform answers, split along the first component. -/
theorem prEvent_ideal_pair {L β : Type} [Countable L] (pre : OracleComp fillSpec L)
    (K : L → OracleComp fillSpec β) (F : L × β → Prop) :
    prEvent (F <$> simulateQ unifImpl (do let l ← pre; let r ← K l; pure (l, r))) =
      ∑' l, prEvent ((fun x => x = l) <$> simulateQ unifImpl pre) *
        prEvent ((fun r => F (l, r)) <$> simulateQ unifImpl (K l)) := by
  simp only [simulateQ_bind, simulateQ_pure]
  rw [prEvent_bind_eq_tsum_of_countable]
  refine tsum_congr fun l => ?_
  congr 1
  rw [bind_pure_comp, Functor.map_map]

section Diag

variable {R : Type} (i : rand_1.rng.Rng R)

/-- If, for every fixed `x`, the program that runs `pre` and then `K x` satisfies `IdealRun`, then
so does the program that runs `pre` and then `K (sel l)` on the answer `l` of `pre`. -/
theorem idealRun_select (seed : ProbComp R) {L X β : Type} [Countable L]
    (pre : OracleComp fillSpec L) (K : X → OracleComp fillSpec β) (sel : L → X) (x₀ : X)
    (h : ∀ x, IdealRun i seed (do let l ← pre; let r ← K x; pure (l, r))) :
    IdealRun i seed (do let l ← pre; let r ← K (sel l); pure (l, r)) := by
  classical
  let A : R → Option L := fun rng => optR (realRun i pre rng)
  let selO : Option L → X := fun a => a.elim x₀ sel
  let Q : X → OracleComp fillSpec (L × β) := fun x => do let l ← pre; let r ← K x; pure (l, r)
  have hA : ∀ rng p, runRng i pre rng = ok p → A rng = some p.1 := by
    intro rng p hp
    simp only [A, realRun, hp, result_map_ok, optR_ok]
  have hF1 : ∀ rng, realRun i (do let l ← pre; let r ← K (sel l); pure (l, r)) rng =
      realRun i (Q (selO (A rng))) rng := by
    intro rng
    simp only [Q, realRun_pair]
    refine result_bind_congr_ok _ _ _ fun p hp => ?_
    simp [hA rng p hp, selO]
  have hF2 : ∀ x rng l r, realRun i (Q x) rng = ok (l, r) → A rng = some l := by
    intro x rng l r hz
    simp only [Q, realRun_pair] at hz
    obtain ⟨p, hp, h2⟩ := result_bind_eq_ok _ _ _ hz
    rw [map_eq_bind_pure_comp] at h2
    obtain ⟨r', _, h3⟩ := result_bind_eq_ok _ _ _ h2
    have h4 := Result.ok_injective h3
    simp only [Prod.mk.injEq] at h4
    rw [hA rng p hp, h4.1]
  have hnull : ∀ x, prEvent ((fun ω => ¬∃ v, realRun i (Q x) ω = ok v) <$> seed) = 0 := by
    intro x
    rw [← map_bind_pure seed (fun ω => realRun i (Q x) ω) (fun z => ¬∃ v, z = ok v), h x,
      Functor.map_map]
    exact prEvent_eq_zero_of_forall_not _ _ fun p hp => hp ⟨p, rfl⟩
  refine EvalDistEq.of_forall_prEvent_eq fun E => ?_
  have step : ∀ a, prEvent ((fun ω => A ω = a ∧ E (realRun i (Q (selO (A ω))) ω)) <$> seed) =
      ∑' l, prEvent ((fun x => x = l) <$> simulateQ unifImpl pre) *
        (if a = some l then prEvent ((fun r => E (ok (l, r))) <$> simulateQ unifImpl (K (sel l)))
          else 0) := by
    intro a
    let E' : Result (L × β) → Prop := fun z => (∃ l r, z = ok (l, r) ∧ some l = a) ∧ E z
    calc prEvent ((fun ω => A ω = a ∧ E (realRun i (Q (selO (A ω))) ω)) <$> seed)
        = prEvent ((fun ω => A ω = a ∧ E (realRun i (Q (selO a)) ω)) <$> seed) :=
          prEvent_congr _ _ _ fun ω => by by_cases hω : A ω = a <;> simp [hω]
      _ = prEvent ((fun ω => E' (realRun i (Q (selO a)) ω)) <$> seed) := by
          refine prEvent_congr_off_null seed _ _ _ (hnull (selO a)) fun ω hω => ?_
          obtain ⟨⟨l, r⟩, hv⟩ := not_not.mp hω
          have hAl := hF2 _ ω l r hv
          simp only [E', hv]
          constructor
          · rintro ⟨ha, hE⟩; exact ⟨⟨l, r, rfl, hAl ▸ ha⟩, hE⟩
          · rintro ⟨⟨l', r', heq, hs⟩, hE⟩
            have := Result.ok_injective heq
            simp only [Prod.mk.injEq] at this
            exact ⟨hAl.trans (this.1 ▸ hs), hE⟩
      _ = prEvent (E' <$> (ok <$> simulateQ unifImpl (Q (selO a)))) := by
          rw [← map_bind_pure seed (fun ω => realRun i (Q (selO a)) ω) E']
          exact h (selO a) E'
      _ = _ := by
          rw [Functor.map_map, prEvent_ideal_pair]
          refine tsum_congr fun l => ?_
          by_cases ha : a = some l
          · subst ha
            rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
            congr 1
            exact prEvent_congr _ _ _ fun r => by simp [E']
          · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), mul_zero]
            refine mul_eq_zero_of_right _ (prEvent_eq_zero_of_forall_not _ _ fun r hr => ?_)
            obtain ⟨⟨l', r', heq, hs⟩, _⟩ := hr
            have := Result.ok_injective heq
            simp only [Prod.mk.injEq] at this
            exact ha (this.1 ▸ hs).symm
  rw [map_bind_pure, Functor.map_map]
  rw [show (fun ω => E (realRun i (do let l ← pre; let r ← K (sel l); pure (l, r)) ω)) =
      fun ω => E (realRun i (Q (selO (A ω))) ω) from funext fun ω => by rw [hF1]]
  rw [prEvent_split seed A, prEvent_ideal_pair]
  simp only [step]
  rw [tsum_comm]
  refine tsum_congr fun l => ?_
  simp only [mul_ite, mul_zero]
  rw [tsum_ite_eq]

end Diag

/-- `totalBytes (ps ++ qs) = totalBytes ps + totalBytes qs`. -/
@[simp] theorem totalBytes_append (ps qs : List (Slice Std.U8)) :
    totalBytes (ps ++ qs) = totalBytes ps + totalBytes qs := by
  simp [totalBytes]

/-- `queryBuffers (ps ++ [b])` queries `ps`, then `b`, and appends the answer of `b`. -/
theorem queryBuffers_append_singleton (ps : List (Slice Std.U8)) (b : Slice Std.U8) :
    queryBuffers (ps ++ [b]) = (do
      let l ← queryBuffers ps
      let x ← (liftM (fillSpec.query b) : OracleComp fillSpec _)
      pure (l ++ [x])) := by
  induction ps with
  | nil => simp [queryBuffers]
  | cons a ps ih => simp [queryBuffers, ih]

section Main

variable {R : Type} (i : rand_1.rng.Rng R)

/-- If `fill_bytes_bridge i.rand_core_1RngCoreInst seed n` and `totalBytes ps ≤ n`, then
`IdealRun i seed (queryBuffers ps)`. -/
theorem idealRun_queryBuffers (seed : ProbComp R) (n : ℕ)
    (hF : fill_bytes_bridge i.rand_core_1RngCoreInst seed n) (ps : List (Slice Std.U8))
    (hps : totalBytes ps ≤ n) : IdealRun i seed (queryBuffers ps) := by
  have h := hF ps hps
  simp only [IdealRun, realRun, runRng, run_queryBuffers, simulateQ_queryBuffers]
  simpa [bind_pure_comp] using h

/-- If `fill_bytes_bridge i.rand_core_1RngCoreInst seed n`, `ByteBound q m` and
`totalBytes ps + m ≤ n`, then the program that queries `ps` and then runs `q` satisfies
`IdealRun i seed`. -/
theorem idealRun_pair (seed : ProbComp R) (n : ℕ)
    (hF : fill_bytes_bridge i.rand_core_1RngCoreInst seed n) {β : Type}
    (q : OracleComp fillSpec β) :
    ∀ m, ByteBound q m → ∀ ps, totalBytes ps + m ≤ n →
      IdealRun i seed (do let l ← queryBuffers ps; let r ← q; pure (l, r)) := by
  induction q using OracleComp.inductionOn with
  | pure x =>
    intro m _ ps hps
    have e : (do let l ← queryBuffers ps; let r ← (pure x : OracleComp fillSpec β); pure (l, r)) =
        (fun l => (l, x)) <$> queryBuffers ps := by
      simp [bind_pure_comp]
    rw [e]
    exact idealRun_map i seed _ _ (idealRun_queryBuffers i seed n hF ps (by omega))
  | query_bind b k ih =>
    intro m hb ps hps
    rw [ByteBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨hs, hk⟩ := hb
    have hQ : ∀ x, IdealRun i seed
        (do let l ← queryBuffers (ps ++ [b]); let r ← k x; pure (l, r)) := fun x =>
      ih x (m - b.length) (hk x) (ps ++ [b]) (by simp only [Slice.length] at hs ⊢; simp; omega)
    have hD := idealRun_select i seed (queryBuffers (ps ++ [b])) k (fun l => l.getLastD noBuf)
      noBuf hQ
    have hM := idealRun_map i seed (fun p => (p.1.dropLast, p.2)) _ hD
    have e : (do let l ← queryBuffers ps
                 let r ← (liftM (fillSpec.query b) : OracleComp fillSpec _) >>= k
                 pure (l, r)) =
        (fun p => (p.1.dropLast, p.2)) <$>
          (do let l ← queryBuffers (ps ++ [b]); let r ← k (l.getLastD noBuf); pure (l, r)) := by
      simp [queryBuffers_append_singleton, map_bind]
    rw [e]
    exact hM

end Main

/-- If `fill_bytes_bridge i.rand_core_1RngCoreInst seed n`, then `IdealRng i seed n`. -/
-- ANCHOR: fill_bytes_bridge_idealRng
theorem fill_bytes_bridge_idealRng {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R)
    (n : ℕ) (h : fill_bytes_bridge i.rand_core_1RngCoreInst seed n) : IdealRng i seed n
-- ANCHOR_END: fill_bytes_bridge_idealRng
    := by
  intro α p hp
  have hg := idealRun_map i seed Prod.snd _ (idealRun_pair i seed n h p n hp [] (by simp))
  have e : Prod.snd <$> (do let l ← queryBuffers []; let r ← p; pure (l, r)) = p := by
    simp [queryBuffers]
  rw [e] at hg
  have hm := hg.map (fun r => r >>= id)
  simp only [fst_runProg]
  simpa [IdealRun, realRun, runRng, map_bind, bind_tc_ok] using hm

/-- `IdealRng i seed n` holds if and only if `fill_bytes_bridge i.rand_core_1RngCoreInst seed n`. -/
-- ANCHOR: idealRng_iff_fill_bytes_bridge
theorem idealRng_iff_fill_bytes_bridge {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R)
    (n : ℕ) : IdealRng i seed n ↔ fill_bytes_bridge i.rand_core_1RngCoreInst seed n
-- ANCHOR_END: idealRng_iff_fill_bytes_bridge
    :=
  ⟨idealRng_fill_bytes_bridge i seed n, fill_bytes_bridge_idealRng i seed n⟩

end SpqrBridge
