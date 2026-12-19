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

The extracted `send` is deterministic in its RNG state, but the bound of secure-messaging is about
a probabilistic `send`. SpqrBridge treats `fill_bytes` as an *oracle*: the game answers each call
with uniform bytes. This chapter builds the probabilistic send of the code in layers, and states
the assumption `IdealRng` that connects the oracle to a real generator.

::: bridgeSendLayersFigure
:::

:::group "bridge_randomness"
The randomness of a send, from the extracted code to a probabilistic computation.
:::

# Layer 2: the send as an oracle program

:::defTitle "bridge_send_program" "The send as an oracle program"
:::

::::definition "bridge_send_program" (parent := "bridge_randomness") (lean := "SpqrBridge.fillSpec, spqr.v1.chunked.states.sendLen, SpqrBridge.sendBuf, spqr.v1.chunked.states.sendRest, SpqrBridge.sendProg, SpqrBridge.runProg") (uses := "bridge_code_machine")
`fillSpec` is the oracle specification of `fill_bytes`: a query is a slice of bytes, and the
answer is a slice of bytes. `sendLen s` is the number of bytes that a send from `s` reads:

* 64 in `KeysUnsampled` (key generation),
* 32 in `HeaderReceived` (the first encapsulation stage),
* 0 in every other state.

`sendBuf s` queries `fill_bytes` once for `sendLen s` bytes, or not at all if `sendLen s = 0`.
`sendRest s b` is the extracted `send` with a generator whose `fill_bytes` returns `b`.
`sendProg s` runs `sendBuf s` and, on the answer `b`, returns `b` and `sendRest s b`.
`runProg i p rng` runs an oracle program `p` with the `fill_bytes` of an RNG `i` from the state
`rng`.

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

Only `sendBuf` is written by hand. The next theorem proves that it makes the calls of the
extracted `send`.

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
`fill_bytes` once, with 64 or 32 bytes, and then runs a function of the answer. In the other
states it does not call `fill_bytes`.
:::

# Layer 3: uniform answers

:::defTitle "bridge_uniform_send" "The send of the code with uniform bytes"
:::

::::definition "bridge_uniform_send" (parent := "bridge_randomness") (lean := "SpqrBridge.unifImpl, SpqrBridge.sampleB, SpqrBridge.codeSendA, SpqrBridge.codeSendRleak, SpqrBridge.sampleBuf") (uses := "bridge_send_program")
`unifImpl` answers a query $`s` with $`|s|` uniform bytes (`sampleB`). `codeSendA s` runs
`sendProg s` with `unifImpl` and returns the key, the message, the epoch and the next state, or
`none` if the send fails. `codeSendRleak s` also returns the buffer, which is the leaked
randomness. Equivalently, `codeSendA s` samples a buffer $`b` and returns the deterministic
`sendStep s b`.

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

::::definition "bridge_code_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.InitKey, SpqrBridge.initAState, SpqrBridge.initBState, SpqrBridge.codeScheme") (uses := "bridge_uniform_send")
`InitKey` is the type of initial keys `k` with $`|k| + 32 \le` `Usize.max`, the keys on which
`init_a` and `init_b` succeed. `codeScheme sampleInitKey` is the SCKA scheme with initial keys
from `sampleInitKey`, initial states `initAState k` and `initBState k`, the send `codeSendA` and
the receive `recvStep` for both parties.

A panic, a divergence or a Rust `Err` is a refused call (`none`). A refused send leaves the game
state unchanged. A refused receive of a recorded message sets the flag `correct` to false.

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

A real RNG is a type `R` with a `fill_bytes` function. The next definition states when such a
generator behaves like `unifImpl`.

:::defTitle "bridge_ideal_rng" "Ideal generator"
:::

::::definition "bridge_ideal_rng" (parent := "bridge_randomness") (lean := "SpqrBridge.ByteBound, SpqrBridge.IdealRng") (uses := "bridge_uniform_send")
`ByteBound p n` holds if, on every path of the oracle program `p`, the queries ask for at most
$`n` bytes in total.

Let `i` be an RNG of type `R`, let `seed` be a distribution on `R`, and let $`n` be a natural
number. `IdealRng i seed n` holds if, for every program `p` with `ByteBound p n`, running `p`
with `i` from a state that `seed` samples has the same distribution as running `p` with
`unifImpl`.

The state is sampled once and passes through all the queries of `p`, so `IdealRng` is about the
joint distribution of the answers. A failure of `fill_bytes` within the budget is an observable
result, and `unifImpl` never fails.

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
For every $`n`, `IdealRng tapeRng (tapeSeed n) n`, where `tapeSeed n` samples $`n` uniform bytes
and `tapeRng` answers each call of `fill_bytes` with the next bytes. So `IdealRng` is
satisfiable.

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

*Remark* (not proved in Lean). If $`n \ge 1` and `seed` has fewer than $`256^n` values, no
generator meets `IdealRng i seed n`.

:::defTitle "bridge_send_bridge" "One extracted send from an ideal generator"
:::

::::theorem "bridge_send_bridge" (parent := "bridge_randomness") (lean := "SpqrBridge.realSendA, SpqrBridge.send_bridge") (uses := "bridge_ideal_rng, bridge_send_eq_prog, bridge_uniform_send")
`realSendA i₁ i₂ seed s` samples `rng` from `seed`, runs `States.send i₁ i₂ s rng` and drops the
final RNG state. Let `IdealRng i₁ seed 64`. Then, for every state `s`, `realSendA i₁ i₂ seed s`
and `codeSendA s` have the same distribution.

:::leanPillCaption "extracted send under an ideal generator"
:::

```anchor send_bridge (project := ".") (module := SpqrBridge.IdealRng)
theorem send_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (seed : ProbComp R) (h : IdealRng i₁ seed 64) (s : States) :
    realSendA i₁ i₂ seed s =ᵈ codeSendA s
```
::::

:::proof "bridge_send_bridge"
By {uses "bridge_send_eq_prog"}[], `States.send` is `runProg` of `sendResult s`, which asks for
at most 64 bytes (`sendResult_byteBound`). Apply `IdealRng i₁ seed 64`.
:::

:::defTitle "bridge_real_scheme" "The scheme with a real generator"
:::

::::definition "bridge_real_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.realScheme") (uses := "bridge_code_scheme, bridge_send_bridge")
`realScheme sampleInitKey i₁ i₂ seed` is `codeScheme sampleInitKey` with the send
`realSendA i₁ i₂ seed` for both parties. No RNG state passes from one send to the next. The
leaking sends are those of `codeScheme`.

:::leanPillCaption "the scheme with a real generator"
:::

```anchor realScheme (project := ".") (module := SpqrBridge.IdealRng)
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

::::theorem "bridge_real_scheme_exp" (parent := "bridge_randomness") (lean := "SpqrBridge.realScheme_correctnessExp, SpqrBridge.correctnessExp_evalDistEq") (uses := "bridge_real_scheme, bridge_send_bridge")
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
The schemes differ only in their sends, which have the same distribution by
{uses "bridge_send_bridge"}[]. `correctnessExp_evalDistEq` lifts this to the experiment.
:::

# What stays outside Lean

* `realScheme` samples a new generator state for each send. This is a choice in the scheme, not a
  theorem. One generator over a whole run is not covered.
* libsignal passes `rand::rngs::OsRng`, which calls `getrandom`. No theorem connects `IdealRng` to
  the kernel source.
* `send_total` ({bpref "bridge_send_total"}[]) excludes a refused send on a reachable state for a
  buffer of length `sendLen s`. It does not say that `fill_bytes` succeeds.
* The coupling of the sends ignores the leaked randomness. A security proof needs its joint
  distribution with the message, the key and the next state.

The appendix {ref "design-notes"}[Design notes] compares this model of the RNG with three others.
