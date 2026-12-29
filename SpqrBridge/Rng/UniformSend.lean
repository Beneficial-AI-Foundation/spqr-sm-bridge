/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Rng.FillBytes
import VCVio.EvalDist.EvalDistEq

/-!
# The assumption on `fill_bytes` and the uniform send

Let `g : rand_core_1.RngCore R` be a generator and `initial : ProbComp R` a distribution on its
states. `fill_bytes_bridge g initial n` states: for every list of buffers with at most `n` bytes
in total, `fillBytes g rng buffers` with `rng` sampled from `initial` has the distribution of
`uniformFill buffers`.

`rngSendA i₁ i₂ initial s` samples a state from `initial` and runs the extracted `States.send` on
`s`. `rngScheme` is `codeScheme` with `rngSendA` as the send of both parties.

## Main results

* `send_fill_bridge`: if `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64`, then
  `rngSendA i₁ i₂ initial s` has the distribution of `codeSendA s`.

## Proof

* `fst_send_eq`: by `send_eq_fill`, the result of `States.send` is `sendRest` on the buffer of
  `sendFill`.
* `sendFill_bridge`: by `fill_bytes_bridge_singleton` on `buf64` or `buf32`, the buffer of
  `sendFill` has the distribution of `sampleBuf s`.
* `codeSendA_eq` writes `codeSendA s` as `sendStep s` on `sampleBuf s`.
-/

-- `fill_bytes_bridge` follows bridging-examples, `BridgingExamples/ByteMask/Oracle/Bridge.lean` at
-- commit `9aef1d5`.

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states
open OracleSpec OracleComp

/-- Whether, for every list `buffers` with `totalBytes buffers ≤ n`, `fillBytes g rng buffers`
with `rng` sampled from `initial` has the distribution of `uniformFill buffers`. -/
-- ANCHOR: fill_bytes_bridge
def fill_bytes_bridge {R : Type} (g : rand_core_1.RngCore R) (initial : ProbComp R) (n : ℕ) :
    Prop :=
  ∀ buffers, totalBytes buffers ≤ n →
    (do
      let rng ← initial
      pure (fillBytes g rng buffers))
    =ᵈ
    (do
      let filled ← uniformFill buffers
      pure (ok filled))
-- ANCHOR_END: fill_bytes_bridge

/-- If `fill_bytes_bridge g initial n` and `b.length ≤ n`, then the buffer that
`g.fill_bytes rng b` returns, with `rng` sampled from `initial`, has the distribution of
`unifImpl b`. -/
theorem fill_bytes_bridge_singleton {R : Type} (g : rand_core_1.RngCore R)
    (initial : ProbComp R) (n : ℕ) (h : fill_bytes_bridge g initial n) (b : Slice Std.U8)
    (hb : b.length ≤ n) :
    (do
      let rng ← initial
      pure (Prod.snd <$> g.fill_bytes rng b))
    =ᵈ
    (do
      let bytes ← unifImpl b
      pure (ok bytes)) := by
  have hp := (h [b] (by simpa using hb)).map (fun r => (fun xs => xs.headD noBuf) <$> r)
  simpa [fillBytes_singleton, uniformFill_singleton, map_bind, Functor.map_map, ok_eq_pure]
    using hp

/-- Sample `rng` from `initial`, run `States.send i₁ i₂ s rng`, drop the final state, and return
`stepOf` of the result. -/
-- ANCHOR: rngSendA
noncomputable def rngSendA {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (initial : ProbComp R) (s : States) :
    ProbComp (Option (Option (ℕ × B 32) × Message × ℕ × States)) := do
  let rng ← initial
  pure (stepOf (Prod.fst <$> States.send i₁ i₂ s rng))
-- ANCHOR_END: rngSendA

/-- `codeScheme sampleInitKey` with `rngSendA i₁ i₂ initial` as the send of both parties. -/
-- ANCHOR: rngScheme
noncomputable def rngScheme (sampleInitKey : ProbComp InitKey) {R : Type}
    (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R) :
    SCKAScheme ProbComp InitKey States States (B 32) Message (Slice Std.U8) :=
  { codeScheme sampleInitKey with
    sendA := rngSendA i₁ i₂ initial
    sendB := rngSendA i₁ i₂ initial }
-- ANCHOR_END: rngScheme

/-- `Prod.fst <$> States.send i₁ i₂ s rng = (Prod.fst <$> sendFill i₁ s rng) >>= sendRest s`. -/
theorem fst_send_eq {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (rng : R) :
    Prod.fst <$> States.send i₁ i₂ s rng = (Prod.fst <$> sendFill i₁ s rng) >>= sendRest s := by
  rw [send_eq_fill]
  simp only [ok_eq_pure, std_bind_eq_bind, map_bind, bind_map_left, map_pure, bind_pure]

/-- If `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64`, then the buffer of
`sendFill i₁ s rng`, with `rng` sampled from `initial`, has the distribution of `sampleBuf s`. -/
theorem sendFill_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (initial : ProbComp R)
    (h : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64) (s : States) :
    (do
      let rng ← initial
      pure (Prod.fst <$> sendFill i₁ s rng))
    =ᵈ
    (do
      let b ← sampleBuf s
      pure (ok b)) := by
  have hfill : ∀ (b : Slice Std.U8) (rng : R),
      (do let p ← i₁.rand_core_1RngCoreInst.fill_bytes rng b; ok (p.2, p.1)) =
        (fun p => (p.2, p.1)) <$> i₁.rand_core_1RngCoreInst.fill_bytes rng b := by
    intro b rng
    simp only [ok_eq_pure, std_bind_eq_bind, map_eq_bind_pure_comp, Function.comp_def]
  cases s with
  | KeysUnsampled st =>
    simp only [sendFill, hfill, Functor.map_map, sampleBuf, sendBuf, simulateQ_spec_query]
    exact fill_bytes_bridge_singleton _ initial 64 h buf64 (by simp [buf64_length])
  | HeaderReceived st =>
    simp only [sendFill, hfill, Functor.map_map, sampleBuf, sendBuf, simulateQ_spec_query]
    exact fill_bytes_bridge_singleton _ initial 64 h buf32 (by simp [buf32_length])
  | _ =>
    simp only [sendFill, sampleBuf, sendBuf, simulateQ_pure, pure_bind, ok_eq_pure, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _

/-- If `fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64`, then
`rngSendA i₁ i₂ initial s =ᵈ codeSendA s` for every state `s`. -/
-- ANCHOR: send_fill_bridge
theorem send_fill_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (initial : ProbComp R) (h : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (s : States) :
    rngSendA i₁ i₂ initial s =ᵈ codeSendA s
-- ANCHOR_END: send_fill_bridge
    := by
  have hp := (sendFill_bridge i₁ initial h s).map (fun r => stepOf (r >>= sendRest s))
  rw [codeSendA_eq]
  simpa [rngSendA, fst_send_eq, sendStep, map_bind, ok_eq_pure] using hp

end SpqrBridge
