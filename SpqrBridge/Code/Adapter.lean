/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import Spqr.Specs.Braid.StateMachine.ConstRng
import Spqr.Specs.Braid.StateMachine.ShapeInvariant
import SecureMessaging.SCKA.Defs

/-!
# The code's chunked `States` machine as an SCKA scheme

`codeScheme` presents the extracted `spqr::v1::chunked::states::States` machine as a
secure-messaging `SCKAScheme`:

* the initial key is an `InitKey`, a byte slice on which `States::init_a` and `States::init_b`
  succeed;
* a send is the program `sendProg` over a `fill_bytes` oracle, which the game answers with uniform
  bytes;
* an Aeneas failure, a Rust `Err` and a key that is not 32 bytes long all give `none`;
* `send` and `recv` report the message epoch minus 1, the epoch that `lib.rs` passes to
  `chain.send_key` and `chain.recv_key`.

`codeSend_eq_some_iff` restates `codeSend s buf = some out` on the extracted `States.send`, run
with the generator whose `fill_bytes` returns `buf`. `CodeReach` is the reachability predicate on
the code states of both parties and the messages they sent.
-/

namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states

/-- If `x` meets the spec `x ⦃ v => P v ⦄`, then `x = ok a` for some `a`. -/
theorem exists_ok_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ v => P v ⦄) :
    ∃ a, x = ok a := by
  cases x with
  | ret r => exact ⟨r, rfl⟩
  | vis i k => exact absurd h (by simp only [WP.spec_vis, not_false_eq_true])
  | div => exact absurd h (by simp only [WP.spec_div, not_false_eq_true])

/-! ## Initial key -/

/-- An initial key: a byte slice `k` with `k.length + 32 ≤ usize::MAX`, the domain on which
`States.init_a k` and `States.init_b k` succeed. -/
-- ANCHOR: InitKey
def InitKey : Type := {k : Slice Std.U8 // k.length + 32 ≤ Std.Usize.max}
-- ANCHOR_END: InitKey

/-- The value `a` of a result `r = ok a`. -/
noncomputable def okOf {α : Type} (r : Result α) (h : ∃ a, r = ok a) : α := Classical.choose h

/-- If `h : ∃ a, r = ok a`, then `r = ok (okOf r h)`. -/
theorem okOf_eq {α : Type} (r : Result α) (h : ∃ a, r = ok a) : r = ok (okOf r h) :=
  Classical.choose_spec h

/-- The state that `States.init_a` returns on the initial key `k`. -/
noncomputable def initAState (k : InitKey) : States :=
  okOf _ (by obtain ⟨s, hs, -⟩ := init_a_ok k.1 k.2; exact ⟨s, hs⟩)

/-- The state that `States.init_b` returns on the initial key `k`. -/
noncomputable def initBState (k : InitKey) : States :=
  okOf _ (by obtain ⟨s, hs, -⟩ := init_b_ok k.1 k.2; exact ⟨s, hs⟩)

theorem init_a_eq (k : InitKey) : States.init_a k.1 = ok (initAState k) := okOf_eq _ _

theorem init_b_eq (k : InitKey) : States.init_b k.1 = ok (initBState k) := okOf_eq _ _

/-! ## Byte strings of fixed length -/

/-- Byte lists of length `n`. -/
abbrev B (n : ℕ) : Type := {b : List Std.U8 // b.length = n}

/-- The byte with value `x`. -/
def byteOfFin (x : Fin 256) : Std.U8 := ⟨BitVec.ofFin x⟩

/-- Sample `n` uniform bytes. -/
def sampleB (n : ℕ) : ProbComp (B n) := do
  let v ← $ᵗ (Vector (Fin 256) n)
  return ⟨v.toList.map byteOfFin, by simp⟩

/-- For `n ≤ usize::MAX`, the slice with the contents of the `n`-byte string `t`. -/
def sliceOf {n : ℕ} (t : B n) (h : n ≤ Std.Usize.max) : Slice Std.U8 :=
  Slice.from t.1 (by rw [t.2]; exact h)

theorem sliceOf_val {n : ℕ} (t : B n) (h : n ≤ Std.Usize.max) : (sliceOf t h).val = t.1 :=
  Slice.from_val _ _

theorem sliceOf_length {n : ℕ} (t : B n) (h : n ≤ Std.Usize.max) : (sliceOf t h).length = n := by
  simp only [Slice.length, sliceOf_val]; exact t.2

/-! ## The RNG as an oracle

The oracle `fillSpec` stands for `fill_bytes`. `fillImpl` answers it with an RNG of the code, and
`unifImpl` with uniform bytes. -/

/-- The oracle of `fill_bytes`, from a buffer to the filled buffer. -/
-- ANCHOR: fillSpec
abbrev fillSpec : OracleSpec (Slice Std.U8) := Slice Std.U8 →ₒ Slice Std.U8
-- ANCHOR_END: fillSpec

/-- Answer a query `s` with the buffer that `fill_bytes` of the RNG `i` returns on `s`, and update
the RNG state. -/
def fillImpl {R : Type} (i : rand_1.rng.Rng R) : QueryImpl fillSpec (StateT R Result) where
  toFun s rng := do
      let (rng1, s1) ← i.rand_core_1RngCoreInst.fill_bytes rng s
      ok (s1, rng1)

/-- Answer a query `s` with `s.length` uniform bytes. -/
-- ANCHOR: unifImpl
def unifImpl : QueryImpl fillSpec ProbComp where
  toFun s := do
    let t ← sampleB s.length
    return sliceOf t s.property
-- ANCHOR_END: unifImpl

/-! ## One send as a program over the oracle

`constRng buf` is the generator whose `fill_bytes` returns `buf`, `sendRest s buf` is the result
of `send` on `s` with this generator, and `sendLen s` is the number of bytes that `send` on `s`
asks `fill_bytes` for. -/

/-- The 64 zero bytes that `generate` passes to `fill_bytes`. -/
def buf64 : Slice Std.U8 := (Array.repeat 64#usize 0#u8).to_slice

/-- The 32 zero bytes that `encaps1` passes to `fill_bytes`. -/
def buf32 : Slice Std.U8 := (Array.repeat 32#usize 0#u8).to_slice

/-- The empty slice. -/
def noBuf : Slice Std.U8 := Slice.from [] (Nat.zero_le _)

/-- The `fill_bytes` call of `send` on `s`: the query `buf64` in `KeysUnsampled`, the query `buf32`
in `HeaderReceived`, and `noBuf` in the other states. -/
-- ANCHOR: sendBuf
def sendBuf : States → OracleComp fillSpec (Slice Std.U8)
  | .KeysUnsampled _ => liftM (fillSpec.query buf64)
  | .HeaderReceived _ => liftM (fillSpec.query buf32)
  | _ => pure noBuf
-- ANCHOR_END: sendBuf

/-- A send on `s` as an oracle program: run `sendBuf s` and return its buffer `b` with
`sendRest s b`. -/
-- ANCHOR: sendProg
noncomputable def sendProg (s : States) :
    OracleComp fillSpec
      (Slice Std.U8 × Result (core.result.Result v1.chunked.states.Send spqr.Error)) := do
  let b ← sendBuf s
  return (b, sendRest s b)
-- ANCHOR_END: sendProg

/-- Run `p` with `fillImpl i` from the RNG state `rng`. Return a failure of `fill_bytes` or of the
result of `p`, and otherwise the value of `p` with the final RNG state. -/
-- ANCHOR: runProg
def runProg {R α : Type} (i : rand_1.rng.Rng R) (p : OracleComp fillSpec (Result α)) (rng : R) :
    Result (α × R) := do
  let (r, rng1) ← (simulateQ (fillImpl i) p).run rng
  let a ← r
  ok (a, rng1)
-- ANCHOR_END: runProg

/-! ## One step of the code -/

/-- The output of a successful send result, or `none` on an Aeneas failure or a Rust `Err`. -/
noncomputable def outOf (r : Result (core.result.Result v1.chunked.states.Send spqr.Error)) :
    Option v1.chunked.states.Send :=
  match r.match with
  | .ok (.Ok out) => some out
  | _ => none

/-- The output of the extracted `send` on `s` when `fill_bytes` returns `buf`, or `none` on an
Aeneas failure or a Rust `Err`. -/
noncomputable def codeSend (s : States) (buf : Slice Std.U8) : Option v1.chunked.states.Send :=
  outOf (sendRest s buf)

/-- `codeSend s buf = some out` exactly when the extracted `send` on `s`, run with the constant
generator whose `fill_bytes` returns `buf`, succeeds with output `out`. -/
theorem codeSend_eq_some_iff (s : States) (buf : Slice Std.U8) (out : v1.chunked.states.Send) :
    codeSend s buf = some out ↔
      ∃ r, States.send (constRng buf) (constCrypto buf) s () = ok (.Ok out, r) := by
  unfold codeSend sendRest outOf
  generalize States.send (constRng buf) (constCrypto buf) s () = x
  cases x with
  | ret v =>
    obtain ⟨o, r⟩ := v
    cases o with
    | Ok o =>
      simp only [bind_ok, Result.match.ok, Option.some.injEq, Result.ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq, and_true, exists_const]
    | Err e =>
      simp only [bind_ok, Result.match.ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq,
        false_and, exists_false]
  | vis i k =>
    simp only [bind_vis, Result.match.vis, reduceCtorEq, false_iff, not_exists]
    exact fun _ h => vis_not_ok h
  | div =>
    simp only [bind_div, Result.match.div, reduceCtorEq, false_iff, not_exists]
    exact fun _ h => div_not_ok h

/-- The output of the extracted `recv` on `s` and `msg`, or `none` on an Aeneas failure or a
Rust `Err`. -/
noncomputable def codeRecv (s : States) (msg : Message) : Option v1.chunked.states.Recv :=
  match (States.recv s msg).match with
  | .ok (.Ok out) => some out
  | _ => none

/-- The epoch and 32-byte key of an optional epoch secret: `some none` for an absent secret, and
`none` for a secret that does not have 32 bytes. -/
def keyOf : Option EpochSecret → Option (Option (ℕ × B 32))
  | none => some none
  | some es =>
    if h : es.secret.val.length = 32 then some (some (es.epoch.val, ⟨es.secret.val, h⟩))
    else none

/-- The SCKA output of a send result: the key, the message, the message epoch minus 1 and the next
state, or `none` if `outOf` or `keyOf` gives `none`. -/
noncomputable def stepOf (r : Result (core.result.Result v1.chunked.states.Send spqr.Error)) :
    Option (Option (ℕ × B 32) × Message × ℕ × States) := do
  let out ← outOf r
  let k ← keyOf out.key
  return (k, out.msg, out.msg.epoch.val - 1, out.state)

/-- The SCKA output of `send` on `s` when `fill_bytes` returns `buf`. -/
noncomputable def sendStep (s : States) (buf : Slice Std.U8) :
    Option (Option (ℕ × B 32) × Message × ℕ × States) :=
  stepOf (sendRest s buf)

/-- The SCKA output of `recv` on `s` and `msg`: the key, the message epoch minus 1 and the next
state, or `none` if `codeRecv` or `keyOf` gives `none`. -/
-- ANCHOR: recvStep
noncomputable def recvStep (s : States) (msg : Message) : Option (Option (ℕ × B 32) × ℕ × States) := do
  let out ← codeRecv s msg
  let k ← keyOf out.key
  return (k, msg.epoch.val - 1, out.state)
-- ANCHOR_END: recvStep

/-- The SCKA send on `s`: `stepOf` of the send result of `sendProg s`, with uniform `fill_bytes`
answers. -/
-- ANCHOR: codeSendA
noncomputable def codeSendA (s : States) :
    ProbComp (Option (Option (ℕ × B 32) × Message × ℕ × States)) := do
  let p ← simulateQ unifImpl (sendProg s)
  return stepOf p.2
-- ANCHOR_END: codeSendA

/-- The SCKA send `codeSendA s` that also returns its `fill_bytes` buffer as the disclosed
randomness. -/
noncomputable def codeSendRleak (s : States) :
    ProbComp (Option (Option (ℕ × B 32) × Message × ℕ × States × Slice Std.U8)) := do
  let p ← simulateQ unifImpl (sendProg s)
  return (stepOf p.2).map fun (k, m, e, s') => (k, m, e, s', p.1)

/-- The buffer of `sendBuf s` with uniform `fill_bytes` answers. -/
def sampleBuf (s : States) : ProbComp (Slice Std.U8) := simulateQ unifImpl (sendBuf s)

/-- `codeSendA s` samples `b` with `sampleBuf s` and returns `sendStep s b`. -/
theorem codeSendA_eq (s : States) :
    codeSendA s = (do let b ← sampleBuf s; pure (sendStep s b)) := by
  simp only [codeSendA, sendProg, sampleBuf, sendStep, simulateQ_bind, simulateQ_pure,
    bind_assoc, pure_bind]

/-- If `b.length = n`, then `unifImpl b` samples `t` with `sampleB n` and returns `sliceOf t`. -/
theorem unifImpl_of_length (b : Slice Std.U8) (n : ℕ) (h : b.length = n) :
    unifImpl b = (do let t ← sampleB n; pure (sliceOf t (h ▸ b.property))) := by
  subst h
  rfl

theorem buf64_length : buf64.length = 64 := by
  simp only [buf64, Slice.length, Array.val_to_slice, Aeneas.Std.Array.length_eq]; rfl

theorem buf32_length : buf32.length = 32 := by
  simp only [buf32, Slice.length, Array.val_to_slice, Aeneas.Std.Array.length_eq]; rfl

/-- `sampleBuf (.KeysUnsampled st)` samples `t` with `sampleB 64` and returns `sliceOf t`. -/
theorem sampleBuf_keysUnsampled (st : v1.chunked.send_ek.KeysUnsampled) :
    sampleBuf (.KeysUnsampled st) =
      (do let t ← sampleB 64; pure (sliceOf t (by scalar_tac))) := by
  simp only [sampleBuf, sendBuf, simulateQ_spec_query]
  exact unifImpl_of_length buf64 64 buf64_length

/-- `sampleBuf (.HeaderReceived st)` samples `t` with `sampleB 32` and returns `sliceOf t`. -/
theorem sampleBuf_headerReceived (st : v1.chunked.send_ct.HeaderReceived) :
    sampleBuf (.HeaderReceived st) =
      (do let t ← sampleB 32; pure (sliceOf t (by scalar_tac))) := by
  simp only [sampleBuf, sendBuf, simulateQ_spec_query]
  exact unifImpl_of_length buf32 32 buf32_length

/-- If `sendLen s = 64`, then `sampleBuf s` samples `t` with `sampleB 64` and returns
`sliceOf t`. -/
theorem sampleBuf_of_sendLen_64 (s : States) (h : sendLen s = 64) :
    sampleBuf s = (do let t ← sampleB 64; pure (sliceOf t (by scalar_tac))) := by
  cases s with
  | KeysUnsampled st => exact sampleBuf_keysUnsampled st
  | _ => simp [sendLen] at h

/-- If `sendLen s = 32`, then `sampleBuf s` samples `t` with `sampleB 32` and returns
`sliceOf t`. -/
theorem sampleBuf_of_sendLen_32 (s : States) (h : sendLen s = 32) :
    sampleBuf s = (do let t ← sampleB 32; pure (sliceOf t (by scalar_tac))) := by
  cases s with
  | HeaderReceived st => exact sampleBuf_headerReceived st
  | _ => simp [sendLen] at h

/-- If `sendLen s = 0`, then `sampleBuf s = pure noBuf`. -/
theorem sampleBuf_of_sendLen_zero (s : States) (h : sendLen s = 0) : sampleBuf s = pure noBuf := by
  cases s <;> first | (simp only [sendLen] at h; omega) | simp only [sampleBuf, sendBuf, simulateQ_pure]

/-- Every buffer in the support of `sampleBuf s` has length `sendLen s`. -/
theorem sampleBuf_length (s : States) (b : Slice Std.U8) (h : b ∈ support (sampleBuf s)) :
    b.length = sendLen s := by
  cases s with
  | KeysUnsampled st =>
    rw [sampleBuf_keysUnsampled, mem_support_bind_iff] at h
    obtain ⟨t, -, ht⟩ := h
    rw [mem_support_pure_iff] at ht
    rw [ht]; exact sliceOf_length t _
  | HeaderReceived st =>
    rw [sampleBuf_headerReceived, mem_support_bind_iff] at h
    obtain ⟨t, -, ht⟩ := h
    rw [mem_support_pure_iff] at ht
    rw [ht]; exact sliceOf_length t _
  | _ =>
    rw [sampleBuf_of_sendLen_zero _ rfl, mem_support_pure_iff] at h
    rw [h]; rfl

/-! ## The scheme -/

/-- The code's chunked `States` machine as an SCKA scheme, with initial keys from `sampleInitKey`
and uniform answers to `fill_bytes`. -/
-- ANCHOR: codeScheme
noncomputable def codeScheme (sampleInitKey : ProbComp InitKey) :
    SCKAScheme ProbComp InitKey States States (B 32) Message (Slice Std.U8) where
  initKeyGen := sampleInitKey
  initA k := pure (initAState k)
  initB k := pure (initBState k)
  sendA := codeSendA
  sendArleak := codeSendRleak
  recvA := recvStep
  sendB := codeSendA
  sendBrleak := codeSendRleak
  recvB := recvStep
-- ANCHOR_END: codeScheme

/-- Whether A and B can reach states `sA` and `sB` after `n` successful sends, with message
histories `mA` and `mB`, from a common initial key and by successfully receiving only messages sent
by the other party. A party in state `s` sends with a buffer of length `sendLen s`. -/
-- ANCHOR: CodeReach
inductive CodeReach : States → States → List Message → List Message → ℕ → Prop
  | init (k : InitKey) : CodeReach (initAState k) (initBState k) [] [] 0
  | sendA {sA sB mA mB n} (buf : Slice Std.U8) (out : v1.chunked.states.Send) :
      CodeReach sA sB mA mB n → buf.length = sendLen sA → codeSend sA buf = some out →
      CodeReach out.state sB (mA ++ [out.msg]) mB (n + 1)
  | sendB {sA sB mA mB n} (buf : Slice Std.U8) (out : v1.chunked.states.Send) :
      CodeReach sA sB mA mB n → buf.length = sendLen sB → codeSend sB buf = some out →
      CodeReach sA out.state mA (mB ++ [out.msg]) (n + 1)
  | recvA {sA sB mA mB n} (m : Message) (out : v1.chunked.states.Recv) :
      CodeReach sA sB mA mB n → m ∈ mB → codeRecv sA m = some out →
      CodeReach out.state sB mA mB n
  | recvB {sA sB mA mB n} (m : Message) (out : v1.chunked.states.Recv) :
      CodeReach sA sB mA mB n → m ∈ mA → codeRecv sB m = some out →
      CodeReach sA out.state mA mB n
-- ANCHOR_END: CodeReach

end SpqrBridge
