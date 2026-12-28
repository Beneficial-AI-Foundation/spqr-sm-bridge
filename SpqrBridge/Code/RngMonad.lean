/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.SendFacts

/-!
# The send program is the extracted code

`sendProg s` is a send on `s` as an oracle program over `fill_bytes`. Let `R` be the type of an RNG
`rng` with the instances `i₁ : rand_1.rng.Rng R` and `i₂ : rand_core_1.CryptoRng R`. Below, the
query is `sendBuf s` run with `fillImpl i₁` from `rng`.

## Main results

* `send_eq_prog`: `States.send i₁ i₂ s rng = runProg i₁ (sendResult s) rng`;
* `send_eq_rest`: `States.send` is the query followed by `sendRest` on its buffer;
* `sample_ok_of_send_ok`: if `States.send` returns `ok`, the query returns `ok`;
* `send_ok_of_codeSend`: if the query returns `ok (buf, rng')` and `codeSend s buf = some out`,
  then `States.send` returns `ok (.Ok out, rng')`.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states
open OracleSpec OracleComp

/-- `sendResult s` runs `sendProg s` and returns the second component of its value. -/
noncomputable def sendResult (s : States) :
    OracleComp fillSpec (Result (core.result.Result v1.chunked.states.Send spqr.Error)) := do
  let p ← sendProg s
  return p.2

/-- `runProg` on the program that queries `b` and returns `f` of the answer calls `fill_bytes` of
`i` on `b`, then applies `f` to the buffer and pairs a successful value with the new RNG state. A
failure of either step is returned. -/
theorem runProg_query {R α : Type} (i : rand_1.rng.Rng R) (b : Slice Std.U8)
    (f : Slice Std.U8 → Result α) (rng : R) :
    runProg i (do
        let x ← (liftM (fillSpec.query b) : OracleComp fillSpec _)
        return f x) rng =
      Std.bind (i.rand_core_1RngCoreInst.fill_bytes rng b) fun p =>
        Std.bind (f p.2) fun a => ok (a, p.1) := by
  simp only [runProg, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
  show Std.bind (Std.bind (Std.bind (i.rand_core_1RngCoreInst.fill_bytes rng b)
      fun p => ok (p.2, p.1)) fun q => ok (f q.1, q.2)) (fun q => Std.bind q.1 fun a => ok (a, q.2)) = _
  simp only [Std.bind_assoc, bind_ok]

/-- `runProg i (pure r) rng = Std.bind r (fun a => ok (a, rng))`. -/
theorem runProg_pure {R α : Type} (i : rand_1.rng.Rng R) (r : Result α) (rng : R) :
    runProg i (pure r) rng = Std.bind r fun a => ok (a, rng) := by
  simp only [runProg, simulateQ_pure, StateT.run_pure, pure_tc_eq, bind_ok]
  rfl

/-- For an RNG `rng` of any type with instances `i₁` and `i₂`, the extracted send is the send
program: `States.send i₁ i₂ s rng = runProg i₁ (sendResult s) rng`. -/
-- ANCHOR: send_eq_prog
theorem send_eq_prog {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (rng : R) :
    States.send i₁ i₂ s rng = runProg i₁ (sendResult s) rng
-- ANCHOR_END: send_eq_prog
    := by
  cases s with
  | KeysUnsampled st =>
    simp only [sendResult, sendProg, sendBuf, bind_assoc, pure_bind, runProg_query, sendRest,
      States.send, v1.chunked.send_ek.KeysUnsampled.send_hdr_chunk,
      v1.unchunked.send_ek.KeysUnsampled.send_header, incremental_mlkem768.generate, lift,
      Array.to_slice_mut, constRng, constCore, buf64, Std.bind_assoc, bind_ok, uncurry_eq,
      v1.chunked.send_ek.KeysUnsampled.epoch]
  | HeaderReceived st =>
    simp only [sendResult, sendProg, sendBuf, bind_assoc, pure_bind, runProg_query, sendRest,
      States.send, v1.chunked.send_ct.HeaderReceived.send_ct1_chunk,
      v1.unchunked.send_ct.HeaderReceived.send_ct1, incremental_mlkem768.encaps1, lift,
      Array.to_slice_mut, constRng, constCore, buf32, Std.bind_assoc, bind_ok, uncurry_eq,
      alloc.vec.Vec.deref_mut, v1.chunked.send_ct.HeaderReceived.epoch]
  | _ =>
    simp only [sendResult, sendProg, sendBuf, pure_bind, runProg_pure, sendRest, States.send,
      Std.bind_assoc, uncurry_bind, bind_ok]

/-- `States.send i₁ i₂ s rng` runs `sendBuf s` with `fillImpl i₁` from `rng`, then runs
`sendRest s` on the resulting buffer. It propagates either failure and pairs a successful result
with the updated generator state. -/
theorem send_eq_rest {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (rng : R) :
    States.send i₁ i₂ s rng =
      Std.bind ((simulateQ (fillImpl i₁) (sendBuf s)).run rng) fun p =>
        Std.bind (sendRest s p.1) fun a => ok (a, p.2) := by
  rw [send_eq_prog]
  simp only [sendResult, sendProg, runProg, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure]
  show Std.bind (Std.bind ((simulateQ (fillImpl i₁) (sendBuf s)).run rng)
      fun q => ok (sendRest s q.1, q.2)) (fun q => Std.bind q.1 fun a => ok (a, q.2)) = _
  simp only [Std.bind_assoc, bind_ok]

/-- If `States.send i₁ i₂ s rng = ok x`, then `sendBuf s` run with `fillImpl i₁` from `rng`
returns `ok (buf, rng')` for some `buf` and `rng'`. -/
theorem sample_ok_of_send_ok {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (rng : R)
    (x : core.result.Result v1.chunked.states.Send spqr.Error × R)
    (h : States.send i₁ i₂ s rng = ok x) :
    ∃ buf rng', (simulateQ (fillImpl i₁) (sendBuf s)).run rng = ok (buf, rng') := by
  rw [send_eq_rest] at h
  generalize (simulateQ (fillImpl i₁) (sendBuf s)).run rng = y at h
  cases y with
  | ret p => exact ⟨p.1, p.2, rfl⟩
  | vis i k => exact absurd h (by simp only [bind_vis]; exact vis_not_ok)
  | div => exact absurd h (by simp only [bind_div]; exact div_not_ok)

/-- If `sendBuf s` run with `fillImpl i₁` from `rng` returns `ok (buf, rng')` and
`codeSend s buf = some out`, then `States.send i₁ i₂ s rng = ok (.Ok out, rng')`. -/
theorem send_ok_of_codeSend {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (rng rng' : R) (buf : Slice Std.U8) (out : v1.chunked.states.Send)
    (hs : (simulateQ (fillImpl i₁) (sendBuf s)).run rng = ok (buf, rng'))
    (h : codeSend s buf = some out) :
    States.send i₁ i₂ s rng = ok (.Ok out, rng') := by
  obtain ⟨r, hr⟩ := (codeSend_eq_some_iff s buf out).mp h
  rw [send_eq_rest, hs, bind_ok]
  simp only [sendRest, hr, bind_ok]

end SpqrBridge
