import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge.RealScheme

/-! # Blueprint chapter: randomness -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Verso.Code.External
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "Randomness" =>
%%%
tag := "randomness"
%%%

SparsePostQuantumRatchet-verify has no probabilities: a theorem about `States.send` holds for
every RNG state. secure-messaging bounds a probability: each send of `SPQR.Chunked` samples its
coins. A bound for the code needs a distribution on the bytes that the code reads.

The bridge models the RNG as an *oracle*: a send calls `fill_bytes`, and the game answers each
call with uniform bytes. Only `send` reads random bytes. `recv` is a function. This chapter
builds the probabilistic send of the code in three layers, and it states the assumption that
connects the oracle to a real generator.

::: bridgeSendLayersFigure
:::

:::group "bridge_randomness"
The randomness of a send, from the extracted code to a probabilistic computation.
:::

# Layer 2: the send as an oracle program

:::defTitle "bridge_send_program" "The send as an oracle program"
:::

::::definition "bridge_send_program" (parent := "bridge_randomness") (lean := "SpqrBridge.fillSpec, SpqrBridge.sendLen, SpqrBridge.sendBuf, SpqrBridge.sendRest, SpqrBridge.sendProg, SpqrBridge.runProg") (uses := "bridge_code_machine")
`fillSpec` is the oracle specification of `fill_bytes`: a query is a slice of bytes, and the
answer is a slice of bytes. `sendLen s` is the number of bytes that a send from `s` reads:

* 64 in `KeysUnsampled` (key generation),
* 32 in `HeaderReceived` (the first encapsulation stage),
* 0 in every other state.

`sendBuf s` queries `fill_bytes` once with a buffer of `sendLen s` bytes, or not at all if
`sendLen s = 0`. `sendRest s b` is the extracted `send`, run with an RNG whose `fill_bytes`
returns `b`. `sendProg s` runs `sendBuf s`, and for its answer `b` it returns `b` and
`sendRest s b`. `runProg i p rng` runs an oracle program `p` with the `fill_bytes` of a real RNG
`i`, from the state `rng`.

:::leanPillCaption "bytes read by a send"
:::

```anchor sendLen (project := ".") (module := SpqrBridge.Adapter)
def sendLen : States → ℕ
  | .KeysUnsampled _ => 64
  | .HeaderReceived _ => 32
  | _ => 0
```

:::leanPillCaption "the calls of fill_bytes"
:::

```anchor sendBuf (project := ".") (module := SpqrBridge.Adapter)
def sendBuf : States → OracleComp fillSpec (Slice Std.U8)
  | .KeysUnsampled _ => liftM (fillSpec.query buf64)
  | .HeaderReceived _ => liftM (fillSpec.query buf32)
  | _ => pure noBuf
```

:::leanPillCaption "the send program"
:::

```anchor sendProg (project := ".") (module := SpqrBridge.Adapter)
noncomputable def sendProg (s : States) :
    OracleComp fillSpec
      (Slice Std.U8 × Result (core.result.Result v1.chunked.states.Send spqr.Error)) := do
  let b ← sendBuf s
  return (b, sendRest s b)
```
::::

In `sendProg`, only the calls to `fill_bytes` are written by hand. The rest is the extracted
code. The next theorem proves that the hand-written calls are those of the extracted `send`.

:::defTitle "bridge_send_eq_prog" "The program is the extracted send"
:::

::::theorem "bridge_send_eq_prog" (parent := "bridge_randomness") (lean := "SpqrBridge.send_eq_prog") (uses := "bridge_send_program")
For every RNG type `R` with instances `i₁` and `i₂`, every state `s` and every `rng : R`,
`States.send i₁ i₂ s rng = runProg i₁ (sendResult s) rng`, where `sendResult s` is the second
component of `sendProg s`.

:::leanPillCaption "send equals its oracle program"
:::

```anchor send_eq_prog (project := ".") (module := SpqrBridge.RngMonad)
theorem send_eq_prog {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (rng : R) :
    States.send i₁ i₂ s rng = runProg i₁ (sendResult s) rng
```
::::

:::proof "bridge_send_eq_prog"
By cases on the state. In `KeysUnsampled` and `HeaderReceived`, the extracted `send` calls
`fill_bytes` once, with a buffer of 64 or 32 zero bytes, and then runs a function of the answer.
In the other states it does not call `fill_bytes`. The proof unfolds the extracted code to this
shape, and the result holds for an RNG of any type.
:::

# Layer 3: uniform answers

:::defTitle "bridge_uniform_send" "The send of the code with uniform bytes"
:::

::::definition "bridge_uniform_send" (parent := "bridge_randomness") (lean := "SpqrBridge.unifImpl, SpqrBridge.sampleB, SpqrBridge.codeSendA, SpqrBridge.codeSendRleak, SpqrBridge.sampleBuf") (uses := "bridge_send_program")
`unifImpl` answers a query $`s` with $`|s|` uniform bytes (`sampleB`). The answer does not depend
on the content of $`s`. `codeSendA s` runs `sendProg s` with `unifImpl`, and it returns
`stepOf` of the result: the key, the message, the epoch and the next state if the send succeeds,
and `none` if it fails. `codeSendRleak s` also returns the buffer, which is the randomness that a
send leaks.

Equivalently, `codeSendA s` samples a buffer $`b` and returns the deterministic `sendStep s b`.
Only the sample is random.

:::leanPillCaption "uniform answers to fill_bytes"
:::

```anchor unifImpl (project := ".") (module := SpqrBridge.Adapter)
def unifImpl : QueryImpl fillSpec ProbComp := fun s => do
  let t ← sampleB s.length
  return sliceOf t s.property
```

:::leanPillCaption "the probabilistic send of the code"
:::

```anchor codeSendA (project := ".") (module := SpqrBridge.Adapter)
noncomputable def codeSendA (s : States) :
    ProbComp (Option (Option (ℕ × B 32) × Message × ℕ × States)) := do
  let p ← simulateQ unifImpl (sendProg s)
  return stepOf p.2
```
::::

:::defTitle "bridge_code_scheme" "The code as an SCKA scheme"
:::

::::definition "bridge_code_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.InitKey, SpqrBridge.initAState, SpqrBridge.initBState, SpqrBridge.codeScheme") (uses := "bridge_uniform_send, sm_correctness_game")
`InitKey` is the type of initial keys `k` with $`|k| + 32 \le` `Usize.max`. `init_a` and
`init_b` succeed on `k` if and only if `k` has this bound. `initAState k` and `initBState k`
are their results.

`codeScheme sampleInitKey` is the SCKA scheme with initial keys from `sampleInitKey`, initial
states `initAState k` and `initBState k`, the send `codeSendA` for both parties, and the receive
`recvStep`. A panic, a divergence or a Rust `Err` of the code is a refused call (`none`). A
refused send leaves the game state unchanged. A refused receive of a recorded message sets the
flag `correct` to false, so it counts as a correctness failure.

:::leanPillCaption "the code as an SCKA scheme"
:::

```anchor codeScheme (project := ".") (module := SpqrBridge.Adapter)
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
```

```anchor InitKey (project := ".") (module := SpqrBridge.Adapter)
def InitKey : Type := {k : Slice Std.U8 // k.length + 32 ≤ Std.Usize.max}
```
::::

# A real generator

`codeScheme` answers `fill_bytes` with `unifImpl`. A real RNG is a value of a type `R` with a
`fill_bytes` function. The next definition states, in Lean, when such a generator behaves like
`unifImpl`.

:::defTitle "bridge_ideal_rng" "Ideal generator"
:::

::::definition "bridge_ideal_rng" (parent := "bridge_randomness") (lean := "SpqrBridge.ByteBound, SpqrBridge.IdealRng") (uses := "bridge_uniform_send")
`ByteBound p n` holds if, on every path of the oracle program `p`, the queries ask for at most
$`n` bytes in total.

Let `i` be an RNG of type `R`, let `seed` be a distribution on `R`, and let $`n` be a natural
number. `IdealRng i seed n` holds if, for every program `p` with `ByteBound p n`, running `p`
with `i` from a state that `seed` samples has the same distribution as running `p` with
`unifImpl`.

The state is sampled once and passes through all the queries of `p`. So the statement is about
the joint distribution of the answers. A failure of `fill_bytes` within the budget is an
observable result, and `unifImpl` never fails.

:::leanPillCaption "bounded byte budget"
:::

```anchor ByteBound (project := ".") (module := SpqrBridge.IdealRng)
def ByteBound {α : Type} (p : OracleComp fillSpec α) (n : ℕ) : Prop :=
  p.IsQueryBound n (fun s b => s.length ≤ b) (fun s b => b - s.length)
```

:::leanPillCaption "ideal generator"
:::

```anchor IdealRng (project := ".") (module := SpqrBridge.IdealRng)
def IdealRng {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R) (n : ℕ) : Prop :=
  ∀ {α : Type} (p : OracleComp fillSpec (Result α)), ByteBound p n →
    (do let rng ← seed
        pure (Prod.fst <$> runProg i p rng)) =ᵈ
    simulateQ unifImpl p
```
::::

:::defTitle "bridge_ideal_rng_tape" "A uniform tape is an ideal generator"
:::

::::theorem "bridge_ideal_rng_tape" (parent := "bridge_randomness") (lean := "SpqrBridge.idealRng_tape, SpqrBridge.tapeRng, SpqrBridge.tapeSeed") (uses := "bridge_ideal_rng")
For every $`n`, `IdealRng tapeRng (tapeSeed n) n`. Here `tapeSeed n` samples a list of $`n`
uniform bytes, and `tapeRng` answers each call of `fill_bytes` with the next bytes of the list.
So `IdealRng` is not empty.

:::leanPillCaption "uniform tape"
:::

```anchor idealRng_tape (project := ".") (module := SpqrBridge.IdealRng)
theorem idealRng_tape (n : ℕ) : IdealRng tapeRng (tapeSeed n) n
```
::::

:::proof "bridge_ideal_rng_tape"
By induction on the program (`tape_sim`). A query for $`m` bytes takes the first $`m` bytes of
the tape and passes the rest on (`run_tape_query_bind`). A uniform list of $`n` bytes is a
uniform list of $`m` bytes followed by an independent uniform list of $`n - m` bytes
(`sampleB_split`). So the answer has the distribution of `unifImpl`, and the rest of the tape is
uniform for the remaining program.
:::

If $`n \ge 1` and `seed` has fewer than $`256^n` values, then no generator meets
`IdealRng i seed n`. A program that asks for $`n` bytes has $`256^n` results under `unifImpl`,
and fewer from `seed`. This remark is not proved in Lean.

:::defTitle "bridge_send_bridge" "One extracted send from an ideal generator"
:::

::::theorem "bridge_send_bridge" (parent := "bridge_randomness") (lean := "SpqrBridge.realSendA, SpqrBridge.send_bridge") (uses := "bridge_ideal_rng, bridge_send_eq_prog, bridge_uniform_send")
`realSendA i₁ i₂ seed s` samples a state `rng` from `seed`, runs the extracted
`States.send i₁ i₂ s rng`, drops the final state, and returns `stepOf` of the result.

Let `IdealRng i₁ seed 64`. Then, for every state `s`, `realSendA i₁ i₂ seed s` and `codeSendA s`
have the same distribution.

:::leanPillCaption "extracted send under an ideal generator"
:::

```anchor send_bridge (project := ".") (module := SpqrBridge.IdealRng)
theorem send_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (seed : ProbComp R) (h : IdealRng i₁ seed 64) (s : States) :
    realSendA i₁ i₂ seed s =ᵈ codeSendA s
```
::::

:::proof "bridge_send_bridge"
By {uses "bridge_send_eq_prog"}[], `States.send` is `runProg` of the oracle program
`sendResult s`. That program asks for at most 64 bytes (`sendResult_byteBound`). So
`IdealRng i₁ seed 64` applies to it, and its distribution is that of the program under
`unifImpl`, which is `codeSendA s`.
:::

:::defTitle "bridge_real_scheme" "The scheme with a real generator"
:::

::::definition "bridge_real_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.realScheme") (uses := "bridge_code_scheme, bridge_send_bridge")
`realScheme sampleInitKey i₁ i₂ seed` is `codeScheme sampleInitKey` with the send
`realSendA i₁ i₂ seed` for both parties. Each send samples a new generator state from `seed`
and drops the final state. No state passes from one send to the next. The leaking sends are
those of `codeScheme`.

:::leanPillCaption "the scheme with a real generator"
:::

```anchor realScheme (project := ".") (module := SpqrBridge.RealScheme)
noncomputable def realScheme (sampleInitKey : ProbComp InitKey) {R : Type}
    (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R) :
    SCKAScheme ProbComp InitKey States States (B 32) Message (Slice Std.U8) :=
  { codeScheme sampleInitKey with
    sendA := realSendA i₁ i₂ seed
    sendB := realSendA i₁ i₂ seed }
```
::::

:::defTitle "bridge_real_scheme_exp" "The two games have the same distribution"
:::

::::theorem "bridge_real_scheme_exp" (parent := "bridge_randomness") (lean := "SpqrBridge.realScheme_correctnessExp, SpqrBridge.correctnessExp_evalDistEq") (uses := "bridge_real_scheme, bridge_send_bridge, sm_correctness_game")
Let `IdealRng i₁ seed 64`. Then, for every correctness adversary `adv`,
`correctnessExp (realScheme sampleInitKey i₁ i₂ seed) adv` and
`correctnessExp (codeScheme sampleInitKey) adv` have the same distribution.

:::leanPillCaption "equal game distributions"
:::

```anchor realScheme_correctnessExp (project := ".") (module := SpqrBridge.RealScheme)
theorem realScheme_correctnessExp (sampleInitKey : ProbComp InitKey) {R : Type}
    (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (h : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) :
    correctnessExp (realScheme sampleInitKey i₁ i₂ seed) adv =ᵈ
      correctnessExp (codeScheme sampleInitKey) adv
```
::::

:::proof "bridge_real_scheme_exp"
The two schemes differ only in their sends, and by {uses "bridge_send_bridge"}[] the sends have
the same distribution from every state. `correctnessExp_evalDistEq` lifts this equality of the
send oracles to the whole experiment.
:::

# What stays outside Lean

* `realScheme` samples a new generator state for each send. This choice is part of the scheme.
  It is not a theorem. A tape of 64 bytes cannot answer two sends of 64 bytes, so the result does
  not cover one generator over a whole run.
* libsignal passes `rand::rngs::OsRng`, which calls `getrandom`. `IdealRng` is an exact equality
  of distributions, and no theorem connects it to the kernel source. A new `OsRng` handle does
  not reset the kernel source.
* `send_total` ({bpref "bridge_send_total"}[]) rules out a refused send on a reachable state,
  for a buffer of length `sendLen s`. It does not say that `fill_bytes` succeeds.
* The coupling of the sends ignores the leaked randomness. A security proof needs the joint
  distribution of the leak, the message, the key and the next state.

The chapter {ref "design-notes"}[Design notes] compares this model of the RNG with three other
models.
