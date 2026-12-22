import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge.Rng.RealScheme
import SpqrBridge.Fips203Bound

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

SpqrBridge treats `fill_bytes` as an *oracle*: the game answers each call with uniform bytes.

::: bridgeSendLayersFigure
:::

:::group "bridge_randomness"
The randomness of a send, from the extracted code to a probabilistic computation.
:::

# Layer 2: the send as an oracle program

:::defTitle "bridge_send_program" "The send as an oracle program"
:::

::::definition "bridge_send_program" (parent := "bridge_randomness") (lean := "SpqrBridge.fillSpec, spqr.v1.chunked.states.sendLen, SpqrBridge.sendBuf, spqr.v1.chunked.states.sendRest, SpqrBridge.sendProg, SpqrBridge.runProg") (uses := "bridge_code_machine")
$`\mathsf{fillSpec}` is the oracle specification of `fill_bytes`: a query is a slice of bytes, and the
answer is a slice of bytes. $`\mathsf{sendLen}\ s` is the number of bytes that a send from $`s` requests from `fill_bytes`:

* 64 in `KeysUnsampled` (key generation),
* 32 in `HeaderReceived` (the first encapsulation stage),
* 0 in every other state.

$`\mathsf{sendBuf}\ s` queries `fill_bytes` once for $`\mathsf{sendLen}\ s` bytes, or not at all if $`\mathsf{sendLen}\ s = 0`.
$`\mathsf{sendRest}\ s\ b` is the extracted `send` with a generator whose `fill_bytes` returns $`b`.
$`\mathsf{sendProg}\ s` runs $`\mathsf{sendBuf}\ s` and, on the answer $`b`, returns $`b` and $`\mathsf{sendRest}\ s\ b`.
$`\mathsf{runProg}\ i\ p\ \mathit{rng}` runs an oracle program $`p` with the `fill_bytes` of an RNG $`i` from the state
$`\mathit{rng}`.

:::leanPillCaption "the calls of fill_bytes"
:::

```anchor sendBuf (project := ".") (module := SpqrBridge.Code.Adapter)
def sendBuf : States → OracleComp fillSpec (Slice Std.U8)
  | .KeysUnsampled _ => liftM (fillSpec.query buf64)
  | .HeaderReceived _ => liftM (fillSpec.query buf32)
  | _ => pure noBuf
```

:::leanPillCaption "the send program"
:::

```anchor sendProg (project := ".") (module := SpqrBridge.Code.Adapter)
noncomputable def sendProg (s : States) :
    OracleComp fillSpec
      (Slice Std.U8 × Result (core.result.Result v1.chunked.states.Send spqr.Error)) := do
  let b ← sendBuf s
  return (b, sendRest s b)
```
::::

The next theorem proves that {bpref "bridge_send_program"}[$`\mathsf{sendBuf}`] makes the calls of the extracted `send`.

:::defTitle "bridge_send_eq_prog" "The program is the extracted send"
:::

::::theorem "bridge_send_eq_prog" (parent := "bridge_randomness") (lean := "SpqrBridge.send_eq_prog") (uses := "bridge_send_program")
Let $`R` be an RNG type with instances $`i_1` and $`i_2`, let $`s` be a state, and let $`\mathit{rng} : R`. Then
$`\mathsf{States.send}\ i_1\ i_2\ s\ \mathit{rng} = \mathsf{runProg}\ i_1\ (\mathsf{sendResult}\ s)\ \mathit{rng}`, where $`\mathsf{sendResult}\ s` is the second
component of $`\mathsf{sendProg}\ s`.
::::

# Layer 3: uniform answers

:::defTitle "bridge_uniform_send" "The send of the code with uniform bytes"
:::

::::definition "bridge_uniform_send" (parent := "bridge_randomness") (lean := "SpqrBridge.unifImpl, SpqrBridge.sampleB, SpqrBridge.codeSendA, SpqrBridge.codeSendRleak, SpqrBridge.sampleBuf") (uses := "bridge_send_program")
$`\mathsf{unifImpl}` answers a query $`s` with $`|s|` uniform bytes ($`\mathsf{sampleB}`). $`\mathsf{codeSendA}\ s` runs
$`\mathsf{sendProg}\ s` with $`\mathsf{unifImpl}` and returns the key, the message, the send epoch (the epoch of the
message minus one) and the next state, or
`none` if the send fails. $`\mathsf{codeSendRleak}\ s` also returns the buffer, which is the leaked
randomness. Equivalently, $`\mathsf{codeSendA}\ s` samples a buffer $`b` and returns the deterministic
$`\mathsf{sendStep}\ s\ b`.

:::leanPillCaption "uniform answers to fill_bytes"
:::

```anchor unifImpl (project := ".") (module := SpqrBridge.Code.Adapter)
def unifImpl : QueryImpl fillSpec ProbComp := fun s => do
  let t ← sampleB s.length
  return sliceOf t s.property
```

:::leanPillCaption "the probabilistic send of the code"
:::

```anchor codeSendA (project := ".") (module := SpqrBridge.Code.Adapter)
noncomputable def codeSendA (s : States) :
    ProbComp (Option (Option (ℕ × B 32) × Message × ℕ × States)) := do
  let p ← simulateQ unifImpl (sendProg s)
  return stepOf p.2
```
::::

:::defTitle "bridge_code_scheme" "The code as an SCKA scheme"
:::

::::definition "bridge_code_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.InitKey, SpqrBridge.initAState, SpqrBridge.initBState, SpqrBridge.codeScheme") (uses := "bridge_uniform_send")
$`\mathsf{InitKey}` is the type of initial keys $`k` with $`|k| + 32 \le` `Usize.max`, the keys on which
`init_a` and `init_b` succeed. $`\mathsf{codeScheme}\ \mathsf{sampleInitKey}` is the SCKA scheme with initial keys
from $`\mathsf{sampleInitKey}`, initial states $`\mathsf{initAState}\ k` and $`\mathsf{initBState}\ k`, the send {bpref "bridge_uniform_send"}[$`\mathsf{codeSendA}`] and
the receive [$`\mathsf{recvStep}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/a11cb6b3f7b89e2289a5143c7376e75a8c8e48b0/SpqrBridge/Adapter.lean#L261) for both parties.

A panic, a divergence or a Rust `Err` is a refused call (`none`). A refused send leaves the game
state unchanged. A refused receive of a recorded message sets the flag $`\mathsf{correct}` to false.

:::leanPillCaption "the code as an SCKA scheme"
:::

```anchor codeScheme (project := ".") (module := SpqrBridge.Code.Adapter)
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

```anchor InitKey (project := ".") (module := SpqrBridge.Code.Adapter)
def InitKey : Type := {k : Slice Std.U8 // k.length + 32 ≤ Std.Usize.max}
```
::::

# A real generator

A real RNG is a type $`R` with a `fill_bytes` function. The next definition states when such a
generator behaves like {bpref "bridge_uniform_send"}[$`\mathsf{unifImpl}`].

:::defTitle "bridge_ideal_rng" "Ideal generator"
:::

::::definition "bridge_ideal_rng" (parent := "bridge_randomness") (lean := "SpqrBridge.ByteBound, SpqrBridge.IdealRng, SpqrBridge.idealRng_tape, SpqrBridge.tapeRng, SpqrBridge.tapeSeed") (uses := "bridge_uniform_send")
$`\mathsf{ByteBound}\ p\ n` holds if, on every path of the oracle program $`p`, the queries ask for at most
$`n` bytes in total.

Let $`i` be an RNG of type $`R`, let $`\mathit{seed}` be a distribution on $`R`, and let $`n` be a natural
number. $`\mathsf{IdealRng}\ i\ \mathit{seed}\ n` holds if, for every program $`p` with $`\mathsf{ByteBound}\ p\ n`, running $`p`
with $`i` from a state that $`\mathit{seed}` samples has the same distribution as running $`p` with
$`\mathsf{unifImpl}`.

$`\mathit{seed}` samples the state once, and the state passes through all the queries of $`p`. Therefore, $`\mathsf{IdealRng}` is about the
joint distribution of the answers. A failure of `fill_bytes` within the budget is an observable
result, and $`\mathsf{unifImpl}` never fails.

The assumption is satisfiable. Let $`n` be a natural number. Then
$`\mathsf{IdealRng}\ \mathsf{tapeRng}\ (\mathsf{tapeSeed}\ n)\ n` holds (`idealRng_tape`), where $`\mathsf{tapeSeed}\ n` samples $`n`
uniform bytes and $`\mathsf{tapeRng}` answers each call of `fill_bytes` with the next bytes of that tape.

:::leanPillCaption "bounded byte budget"
:::

```anchor ByteBound (project := ".") (module := SpqrBridge.Rng.IdealRng)
def ByteBound {α : Type} (p : OracleComp fillSpec α) (n : ℕ) : Prop :=
  p.IsQueryBound n (fun s b => s.length ≤ b) (fun s b => b - s.length)
```

:::leanPillCaption "ideal generator"
:::

```anchor IdealRng (project := ".") (module := SpqrBridge.Rng.IdealRng)
def IdealRng {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R) (n : ℕ) : Prop :=
  ∀ {α : Type} (p : OracleComp fillSpec (Result α)), ByteBound p n →
    (do let rng ← seed
        pure (Prod.fst <$> runProg i p rng)) =ᵈ
    simulateQ unifImpl p
```
::::

*Remark* (not proved in Lean). If $`n \ge 1` and $`\mathit{seed}` has fewer than $`256^n` values, no
generator meets $`\mathsf{IdealRng}\ i\ \mathit{seed}\ n`.

:::defTitle "bridge_send_bridge" "One extracted send from an ideal generator"
:::

::::theorem "bridge_send_bridge" (parent := "bridge_randomness") (lean := "SpqrBridge.realSendA, SpqrBridge.send_bridge") (uses := "bridge_ideal_rng, bridge_send_eq_prog, bridge_uniform_send")
$`\mathsf{realSendA}\ i_1\ i_2\ \mathit{seed}\ s` samples $`\mathit{rng}` from $`\mathit{seed}`, runs $`\mathsf{States.send}\ i_1\ i_2\ s\ \mathit{rng}` and drops the
final RNG state. Let $`\mathsf{IdealRng}\ i_1\ \mathit{seed}\ 64`. Then, for every state $`s`, $`\mathsf{realSendA}\ i_1\ i_2\ \mathit{seed}\ s`
and $`\mathsf{codeSendA}\ s` have the same distribution.

:::leanPillCaption "extracted send under an ideal generator"
:::

```anchor send_bridge (project := ".") (module := SpqrBridge.Rng.IdealRng)
theorem send_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (seed : ProbComp R) (h : IdealRng i₁ seed 64) (s : States) :
    realSendA i₁ i₂ seed s =ᵈ codeSendA s
```
::::

:::defTitle "bridge_real_scheme" "The scheme with a real generator"
:::

::::definition "bridge_real_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.realScheme") (uses := "bridge_code_scheme, bridge_send_bridge")
$`\mathsf{realScheme}\ \mathsf{sampleInitKey}\ i_1\ i_2\ \mathit{seed}` is $`\mathsf{codeScheme}\ \mathsf{sampleInitKey}` with the send
$`\mathsf{realSendA}\ i_1\ i_2\ \mathit{seed}` for both parties. No RNG state passes from one send to the next. The
leaking sends are those of {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`].

:::leanPillCaption "the scheme with a real generator"
:::

```anchor realScheme (project := ".") (module := SpqrBridge.Rng.IdealRng)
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
Let $`\mathsf{IdealRng}\ i_1\ \mathit{seed}\ 64`. Then, for every correctness adversary $`\adv`,
$`\mathsf{correctnessExp}\ (\mathsf{realScheme}\ \mathsf{sampleInitKey}\ i_1\ i_2\ \mathit{seed})\ \adv` and
$`\mathsf{correctnessExp}\ (\mathsf{codeScheme}\ \mathsf{sampleInitKey})\ \adv` have the same distribution.

:::leanPillCaption "equal game distributions"
:::

```anchor realScheme_correctnessExp (project := ".") (module := SpqrBridge.Rng.RealScheme)
theorem realScheme_correctnessExp (sampleInitKey : ProbComp InitKey) {R : Type}
    (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (h : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) :
    correctnessExp (realScheme sampleInitKey i₁ i₂ seed) adv =ᵈ
      correctnessExp (codeScheme sampleInitKey) adv
```
::::

:::defTitle "bridge_real_correctness" "Correctness with a real generator"
:::

::::theorem "bridge_real_correctness" (parent := "bridge_randomness") (lean := "SpqrBridge.real_correctness_error_le, SpqrBridge.real_correctness_error_le_fips203") (uses := "bridge_code_correctness, bridge_fips203_correctness, bridge_real_scheme, bridge_real_scheme_exp, bridge_ideal_rng")
Let $`\mathsf{sampleInitKey}`, $`\adv` and $`q` be as in {bpref "bridge_code_correctness"}[]. Let $`i_1` and
$`i_2` be RNG instances on a type $`R`, and let $`\mathit{seed}` be a distribution on $`R` with
$`\mathsf{IdealRng}\ i_1\ \mathit{seed}\ 64`. Then, for $`\mathsf{realScheme}\ \mathsf{sampleInitKey}\ i_1\ i_2\ \mathit{seed}`,
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{realScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon.`
If $`\mathsf{CoefficientFailureBound}(\textsf{ML-KEM-768}, \mathsf{concreteNTTRingOps}, \mathsf{specPrims})` also holds, the bound is
$`q \cdot 2^{-164.8}`, as in {bpref "bridge_fips203_correctness"}[].

:::leanPillCaption "Correctness error bound with a real generator"
:::

```anchor real_correctness_error_le (project := ".") (module := SpqrBridge.Rng.RealScheme)
theorem real_correctness_error_le (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (hI : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (realScheme sampleInitKey i₁ i₂ seed) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
```
::::

# What stays outside Lean

* {bpref "bridge_real_scheme"}[$`\mathsf{realScheme}`] samples a new generator state for each send. This is a choice in the scheme, not a
  theorem. The theorems do not cover one generator over a whole run.
* libsignal passes `rand::rngs::OsRng`, which calls `getrandom`. No theorem connects {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`] to
  the kernel source.
* {bpref "bridge_send_total"}[`send_total`] ({bpref "bridge_send_total"}[]) excludes a refused send on a reachable state with
  an epoch below $`2^{64} - 1`, for a buffer of length $`\mathsf{sendLen}\ s`. It does not say that
  `fill_bytes` succeeds.
* The coupling of the sends ignores the leaked randomness. A security proof needs its joint
  distribution with the message, the key and the next state.

The appendix {ref "design-notes"}[Design notes] compares this model of the RNG with three others.
