import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge.Rng.RngScheme
import SpqrBridge.Rng.Equivalence
import SpqrBridge.Fips203Bound

/-! # Blueprint chapter: the code as an SCKA scheme -/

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

#doc (Manual) "The code as an SCKA scheme" =>
%%%
tag := "code-scheme"
%%%

This section defines what {bpref "bridge_code_correctness"}[] talks about: the code as an SCKA
scheme {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`], in which [`fill_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L175) returns uniform
bytes, the KEM {bpref "bridge_code_kem"}[$`\mathsf{codeKem}`] whose correctness error is
$`\varepsilon`, and the {ref "correctness-game"}[correctness game]. It also defines the scheme
$`\mathsf{rngScheme}`, the code run with a generator, which {bpref "bridge_rng_correctness"}[] talks about. On the
{ref "proof"}[map], $`\mathsf{codeScheme}` is the arrow from the code down to the schemes.

SpqrBridge treats `fill_bytes` as an *oracle*: a function that the program calls and the game answers.

::: bridgeSendLayersFigure
:::

The figure shows the three layers of a send. Layer 1 is the extracted [`States.send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L10501), with the RNG
`rng : R` as an argument. The extracted code has no implementation of `fill_bytes`. It is a
[field](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L175) of the `RngCore` part of the trait instance
[`i₁ : rand_1.rng.Rng R`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L182), which is also an argument. The code calls it as
`i₁.rand_core_1RngCoreInst.fill_bytes`. Layer 2 is the oracle program {bpref "bridge_send_program"}[$`\mathsf{sendProg}`]. Layer 3 is
{bpref "bridge_uniform_send"}[$`\mathsf{codeSendA}`], which answers the oracle with uniform bytes.
{bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`] uses $`\mathsf{codeSendA}` as the send of both parties.

:::group "bridge_randomness"
The randomness of a send, from the extracted code to a probabilistic computation.
:::

# The send as an oracle program (layer 2)
%%%
number := false
%%%

:::defTitle "bridge_send_program" "The send as an oracle program"
:::

::::definition "bridge_send_program" (parent := "bridge_randomness") (lean := "SpqrBridge.fillSpec, spqr.v1.chunked.states.sendLen, SpqrBridge.sendBuf, spqr.v1.chunked.states.sendRest, SpqrBridge.sendProg, SpqrBridge.runProg")
[$`\mathsf{fillSpec}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L144) is the oracle specification of [`fill_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L175): a query is a slice of bytes, and the
answer is a slice of bytes.

:::leanPillCaption "the oracle of fill_bytes"
:::

```anchor fillSpec (project := ".") (module := SpqrBridge.Code.Adapter)
abbrev fillSpec : OracleSpec (Slice Std.U8) := Slice Std.U8 →ₒ Slice Std.U8
```

[$`\mathsf{sendLen}`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/ConstRng.lean#L42)$`(s) \to n`: On input a state $`s`, output the number $`n` of bytes that a send from $`s`
requests from `fill_bytes`:

* 64 in [`KeysUnsampled`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L870) (key generation),
* 32 in [`HeaderReceived`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L940) (the first encapsulation stage),
* 0 in every other state.

$`\mathsf{sendBuf}(s) \to b`: On input a state $`s`, query `fill_bytes` once for $`\mathsf{sendLen}(s)` bytes and
output the answer $`b`. If $`\mathsf{sendLen}(s) = 0`, make no query and output the empty slice.

:::leanPillCaption "the calls of fill_bytes"
:::

```anchor sendBuf (project := ".") (module := SpqrBridge.Code.Adapter)
def sendBuf : States → OracleComp fillSpec (Slice Std.U8)
  | .KeysUnsampled _ => liftM (fillSpec.query buf64)
  | .HeaderReceived _ => liftM (fillSpec.query buf32)
  | _ => pure noBuf
```

[$`\mathsf{sendRest}`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/ConstRng.lean#L64)$`(s, b) \to r`: On input a state $`s` and a buffer $`b`, run the extracted `send` from $`s`
with a generator whose `fill_bytes` returns $`b`, and output its result $`r`.

$`\mathsf{sendProg}(s) \to (b, r)`: On input a state $`s`, run $`\mathsf{sendBuf}(s)` to get $`b`, and output
$`b` and $`r = \mathsf{sendRest}(s, b)`.

:::leanPillCaption "the send program"
:::

```anchor sendProg (project := ".") (module := SpqrBridge.Code.Adapter)
noncomputable def sendProg (s : States) :
    OracleComp fillSpec
      (Slice Std.U8 × Result (core.result.Result v1.chunked.states.Send spqr.Error)) := do
  let b ← sendBuf s
  return (b, sendRest s b)
```

$`\mathsf{runProg}(i, p, \mathit{rng}) \to (x, \mathit{rng}')`: On input an implementation $`i` of `Rng`, an oracle program $`p` and a
generator $`\mathit{rng}`, run $`p` and answer each query with the `fill_bytes` of $`i`, starting from
$`\mathit{rng}`. If every call and $`p` itself succeed, output the result $`x` of $`p` and the final
generator $`\mathit{rng}'`. Otherwise, output the error or the divergence.

:::leanPillCaption "running a program with a generator"
:::

```anchor runProg (project := ".") (module := SpqrBridge.Code.Adapter)
def runProg {R α : Type} (i : rand_1.rng.Rng R) (p : OracleComp fillSpec (Result α)) (rng : R) :
    Result (α × R) := do
  let (r, rng1) ← (simulateQ (fillImpl i) p).run rng
  let a ← r
  ok (a, rng1)
```
::::

{ref "rng-scheme"}[Section 3.7] states that [$`\mathsf{sendProg}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L194), run with the `fill_bytes` of an
RNG, gives the extracted `send` after it drops the buffer: $`\mathsf{sendResult}(s)` keeps only the
second component of the value of $`\mathsf{sendProg}(s)` ({bpref "bridge_send_eq_prog"}[]).
$`\mathsf{sendProg}` is an [$`\mathsf{OracleComp}`](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/VCVio/OracleComp/OracleComp.lean#L27) of VCVio.

# Uniform answers (layer 3)
%%%
number := false
%%%

:::defTitle "bridge_uniform_send" "The send of the code with uniform bytes"
:::

:::::::definition "bridge_uniform_send" (parent := "bridge_randomness") (lean := "SpqrBridge.unifImpl, SpqrBridge.sampleB, SpqrBridge.stepOf, SpqrBridge.codeSendA, SpqrBridge.codeSendRleak") (uses := "bridge_send_program")
$`\mathsf{unifImpl}` answers a query $`q` with $`|q|` uniform bytes ($`\mathsf{sampleB}`).
$`\mathsf{stepOf}(r)` turns the result $`r` of the extracted `send` into the key, the message, the
send epoch and the next state, or $`\bot` if $`r` is an error.
$`\mathsf{codeSendA}(s)` runs $`\mathsf{sendProg}(s)` with $`\mathsf{unifImpl}`. It returns the key, the
message, the send epoch (the epoch of the message minus one) and the next state, or $`\bot` if the send
fails. $`\mathsf{codeSendRleak}(s)` also returns the buffer $`b`, which is the leaked randomness.

::::::gameGrid
:::::gameCell "\\mathsf{codeSendA}(s)" (kind := "pair")
$`\begin{array}{l}
n \gets \mathsf{sendLen}(s); \\
b \sample \{0,1\}^{8n}; \pcomment{\text{no query if } n = 0} \\
r \gets \mathsf{sendRest}(s, b); \\
\Return \mathsf{stepOf}(r)
\end{array}`
:::::
:::::gameCell "\\mathsf{codeSendRleak}(s)" (kind := "pair")
$`\begin{array}{l}
n \gets \mathsf{sendLen}(s); \\
b \sample \{0,1\}^{8n}; \\
r \gets \mathsf{sendRest}(s, b); \\
\textbf{if } \mathsf{stepOf}(r) = (k, \rho, t, s') \textbf{ then } \Return (k, \rho, t, s', b); \\
\Return \bot
\end{array}`
:::::
::::::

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
:::::::

$`\mathsf{codeSendA}(s)` is a [$`\mathsf{ProbComp}`](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/VCVio/OracleComp/ProbComp/Basic.lean#L31) of VCVio.
[$`\mathsf{simulateQ}`](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/VCVio/OracleComp/SimSemantics/SimulateQ.lean#L43) answers each query of
$`\mathsf{sendProg}(s)` with $`\mathsf{unifImpl}`. The boxes show the program with this one query unfolded.
No theorem is needed between layers 2 and 3. By definition, $`\mathsf{codeSendA}` is [$`\mathsf{sendProg}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L194) with
uniform answers.
The section {ref "relation"}[From `BraidModel` to `SPQR.Chunked`] couples $`\mathsf{codeSendA}` with the send of
[`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Chunked.lean#L100) in {bpref "bridge_send_chunked"}[].

:::defTitle "bridge_code_scheme" "The code as an SCKA scheme"
:::

::::definition "bridge_code_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.InitKey, SpqrBridge.initAState, SpqrBridge.initBState, SpqrBridge.recvStep, SpqrBridge.codeScheme") (uses := "bridge_uniform_send")
[$`\mathsf{InitKey}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L54) is the type of initial keys $`k` with $`|k| + 32 \le` `Usize.max`, the keys on which
[`init_a`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L9758) and [`init_b`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L9734) succeed.

$`\mathsf{recvStep}(s, \rho)`: On input a state $`s` and a message $`\rho`, run the extracted receive and
output the key, the receive epoch (the epoch of $`\rho` minus one) and the next state, or $`\bot` if the
receive fails.

$`\mathsf{codeScheme}(\mathsf{sampleInitKey})` is the [SCKA scheme](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/Defs.lean#L80) with initial keys from
$`\mathsf{sampleInitKey}`, initial states $`\mathsf{initAState}(k)` and $`\mathsf{initBState}(k)`, the send
{bpref "bridge_uniform_send"}[$`\mathsf{codeSendA}`] and the receive [$`\mathsf{recvStep}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L266) for both parties.

A panic, a divergence or a Rust `Err` is a refused call ($`\bot`, `none` in Lean).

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

:::leanPillCaption "the receive of the code"
:::

```anchor recvStep (project := ".") (module := SpqrBridge.Code.Adapter)
noncomputable def recvStep (s : States) (msg : Message) : Option (Option (ℕ × B 32) × ℕ × States) := do
  let out ← codeRecv s msg
  let k ← keyOf out.key
  return (k, msg.epoch.val - 1, out.state)
```

:::leanPillCaption "the initial keys"
:::

```anchor InitKey (project := ".") (module := SpqrBridge.Code.Adapter)
def InitKey : Type := {k : Slice Std.U8 // k.length + 32 ≤ Std.Usize.max}
```
::::

The secure-messaging game decides what a refused call does. Its oracles are in
[`scka_oracles`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SCKA-Definitions/#--informal-preview-scka_oracles--statement).

# The KEM of the code
%%%
number := false
%%%

The correctness error $`\varepsilon` in {bpref "bridge_code_correctness"}[] is the correctness
error of the KEM of the code.

:::defTitle "bridge_code_kem" "The KEM of the code"
:::

::::definition "bridge_code_kem" (parent := "bridge_randomness") (lean := "SpqrBridge.codePrims, SpqrBridge.codeDet, SpqrBridge.codeKem")
[$`\mathsf{codePrims}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodePrims.lean#L69) is a record of primitives that agrees with the extracted code. [$`\mathsf{codeKem}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L163) is the
KEM of the code's ML-KEM-768 specifications. Its deterministic part [$`\mathsf{codeDet}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L142) takes the coins
as input: key generation reads 64 bytes, and the first encapsulation stage reads 32 bytes.
$`\mathsf{codeKem}` samples these coins.

:::leanPillCaption "the KEM of the code"
:::

```anchor codeKem (project := ".") (module := SpqrBridge.Code.CodeParams)
noncomputable abbrev codeKem : KEMScheme ProbComp (B 32) PK (B 2400) (B 960 × B 128) :=
  codeDet.toKEM
```
::::

# The correctness game
%%%
tag := "correctness-game"
number := false
%%%

The correctness game [`SCKAScheme.correctnessExp`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/Defs.lean#L804) is the node
[`scka_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SCKA-Definitions/#--informal-preview-scka_correctness--statement)
of secure-messaging, §3.1 of {Informal.citet SCKA25}[]. $`\mathsf{SendQueryBound}(\adv, q)` holds if the
adversary makes at most $`q` send queries, counted over both parties. The *correctness error* of a
scheme $`S` against $`\adv` is $`1 - \Pr\bigl[\Exp{\textsf{cor}}{S}(\adv) = 1\bigr]`.

# The code with a generator
%%%
number := false
%%%

A generator is a value of a type $`R` with a [`fill_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L175) function. It is not uniform by
definition. This section defines the assumption
{bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`] that its `fill_bytes` fills every
fixed list of buffers like {bpref "bridge_uniform_send"}[$`\mathsf{unifImpl}`], the assumption
{bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`] for every oracle program, which is equivalent to it, and the scheme
{bpref "bridge_rng_scheme"}[$`\mathsf{rngScheme}`], which runs the extracted code with a generator.
{bpref "bridge_rng_correctness"}[] states the bound for $`\mathsf{rngScheme}`, and the section
{ref "rng-scheme"}[The scheme with an ideal generator] explains how the Lean code proves it.

:::defTitle "bridge_fill_bytes_bridge" "Uniform fill_bytes"
:::

:::::::definition "bridge_fill_bytes_bridge" (parent := "bridge_randomness") (lean := "SpqrBridge.totalBytes, SpqrBridge.fillBytes, SpqrBridge.uniformFill, SpqrBridge.fill_bytes_bridge") (uses := "bridge_uniform_send")
Let $`g` be an implementation of [`RngCore`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L172) for a type $`R`, let
$`\mathit{initial}` be a distribution on $`R`, and let $`n` be a natural number. For a list
$`\mathit{bs}` of buffers, $`\mathsf{totalBytes}(\mathit{bs})` is the number of bytes in $`\mathit{bs}`.
$`\mathsf{fillBytes}(g, \mathit{rng}, \mathit{bs})` calls `fill_bytes` of $`g` on each buffer of
$`\mathit{bs}` in order, passes the state that each call returns to the next call, and returns the
filled buffers. $`\mathsf{uniformFill}(\mathit{bs})` fills each buffer $`b` of $`\mathit{bs}` with
$`\mathsf{unifImpl}(b)`. $`\mathsf{fill\_bytes\_bridge}(g, \mathit{initial}, n)` holds if, for every
list $`\mathit{bs}` with $`\mathsf{totalBytes}(\mathit{bs}) \le n`, the two programs below have the same
distribution.

::::::gameGrid
:::::gameCell "\\mathsf{Real}_{g,\\mathit{initial}}(\\mathit{bs})" (kind := "pair")
$`\begin{array}{l}
\mathit{rng} \sample \mathit{initial}; \\
\Return \mathsf{fillBytes}(g, \mathit{rng}, \mathit{bs})
\end{array}`
:::::
:::::gameCell "\\mathsf{Ideal}(\\mathit{bs})" (kind := "pair")
$`\begin{array}{l}
\mathit{filled} \sample \mathsf{uniformFill}(\mathit{bs}); \\
\Return \mathit{filled}
\end{array}`
:::::
::::::

:::leanPillCaption "fill a list of buffers"
:::

```anchor fillBytes (project := ".") (module := SpqrBridge.Rng.FillBytes)
def fillBytes {R : Type} (g : rand_core_1.RngCore R) :
    R → List (Slice Std.U8) → Result (List (Slice Std.U8))
  | _, [] => ok []
  | rng, buffer :: buffers => do
    let (rng1, bytes) ← g.fill_bytes rng buffer
    let filled ← fillBytes g rng1 buffers
    ok (bytes :: filled)
```

:::leanPillCaption "fill a list of buffers with uniform bytes"
:::

```anchor uniformFill (project := ".") (module := SpqrBridge.Rng.FillBytes)
def uniformFill : List (Slice Std.U8) → ProbComp (List (Slice Std.U8))
  | [] => pure []
  | buffer :: buffers => do
    let bytes ← unifImpl buffer
    let filled ← uniformFill buffers
    pure (bytes :: filled)
```

:::leanPillCaption "uniform fill_bytes"
:::

```anchor fill_bytes_bridge (project := ".") (module := SpqrBridge.Rng.UniformSend)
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
```
:::::::

The list of buffers is fixed before the first call. So $`\mathsf{fill\_bytes\_bridge}` is about the
joint distribution of the answers to such a list, and says nothing about the final state of the
generator. It also implies that `fill_bytes` does not fail on such a list, because
$`\mathsf{unifImpl}` never fails. The assumption has the form of the assumption on `fill_bytes` in
[bridging-examples](https://github.com/Beneficial-AI-Foundation/bridging-examples/blob/9aef1d5/BridgingExamples/ByteMask/Oracle/Bridge.lean).

bridging-examples names $`\mathsf{uniformFill}` `Crypto.fillBytes`, because there it applies the
model of `fill_bytes` in the crypto program of each example. secure-messaging has no model of
`fill_bytes`: its send draws its coins with `sampleKeygen` and `sampleEncaps1`. So this repository
defines $`\mathsf{uniformFill}` itself, from $`\mathsf{unifImpl}`.

:::defTitle "bridge_ideal_rng" "Ideal generator"
:::

:::::::definition "bridge_ideal_rng" (parent := "bridge_randomness") (lean := "SpqrBridge.ByteBound, SpqrBridge.IdealRng, SpqrBridge.idealRng_tape, SpqrBridge.tapeRng, SpqrBridge.tapeSeed") (uses := "bridge_uniform_send, bridge_send_program")
$`\mathsf{ByteBound}(p, n)` holds if, on every path of the oracle program $`p`, the queries ask for at
most $`n` bytes in total.

Let $`i` be an implementation of [`Rng`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L182) for a type $`R`, let $`\mathit{seed}` be a distribution on $`R`, and
let $`n` be a natural number. $`\mathsf{IdealRng}(i, \mathit{seed}, n)` holds if, for every program $`p`
with $`\mathsf{ByteBound}(p, n)`, the two programs below have the same distribution.

::::::gameGrid
:::::gameCell "\\mathsf{Real}_{i,\\mathit{seed}}(p)" (kind := "pair")
$`\begin{array}{l}
\mathit{rng} \sample \mathit{seed}; \\
\Return \mathsf{fst}(\mathsf{runProg}(i, p, \mathit{rng}))
\end{array}`
:::::
:::::gameCell "\\mathsf{Ideal}(p)" (kind := "pair")
$`\begin{array}{l}
\textbf{run } p \textbf{ with } \mathsf{unifImpl} \textbf{ to get } x; \\
\Return x
\end{array}`
:::::
::::::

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
:::::::

Here $`\mathsf{fst}` keeps the first component of a result pair and passes an error or a
divergence on. In $`\mathsf{Real}`, $`\mathit{seed}` samples the generator once, and the generator passes through all the
queries of $`p`. Therefore, $`\mathsf{IdealRng}` is about the joint distribution of the answers.
$`\mathsf{IdealRng}` also implies that `fill_bytes` does not fail within the budget, because
$`\mathsf{unifImpl}` never fails.

The assumption is satisfiable. Let $`n` be a natural number. Then
$`\mathsf{IdealRng}(\mathsf{tapeRng}, \mathsf{tapeSeed}(n), n)` holds, where $`\mathsf{tapeSeed}(n)` samples $`n`
uniform bytes and $`\mathsf{tapeRng}` answers each call of `fill_bytes` with the next bytes of that tape.

:::leanPillCaption "an ideal generator exists"
:::

```anchor idealRng_tape (project := ".") (module := SpqrBridge.Rng.IdealRng)
theorem idealRng_tape (n : ℕ) : IdealRng tapeRng (tapeSeed n) n
```

By {bpref "bridge_ideal_rng_fill"}[], the two assumptions are equivalent, so the tape generator also
meets $`\mathsf{fill\_bytes\_bridge}`.

:::defTitle "bridge_ideal_rng_fill" "The two assumptions on the generator are equivalent"
:::

::::theorem "bridge_ideal_rng_fill" (parent := "bridge_randomness") (lean := "SpqrBridge.idealRng_iff_fill_bytes_bridge, SpqrBridge.idealRng_fill_bytes_bridge, SpqrBridge.fill_bytes_bridge_idealRng, SpqrBridge.fill_bytes_bridge_tape") (uses := "bridge_ideal_rng, bridge_fill_bytes_bridge")
Let $`i`, $`\mathit{seed}` and $`n` be as in {bpref "bridge_ideal_rng"}[], and let $`i.\mathsf{core}` be
the implementation of `RngCore` in $`i`. Then $`\mathsf{IdealRng}(i, \mathit{seed}, n)` holds if and
only if $`\mathsf{fill\_bytes\_bridge}(i.\mathsf{core}, \mathit{seed}, n)` holds. In particular,
$`\mathsf{fill\_bytes\_bridge}(\mathsf{tapeCore}, \mathsf{tapeSeed}(n), n)` holds, where $`\mathsf{tapeCore}`
is the implementation of `RngCore` in $`\mathsf{tapeRng}`.

:::leanPillCaption "the two assumptions are equivalent"
:::

```anchor idealRng_iff_fill_bytes_bridge (project := ".") (module := SpqrBridge.Rng.Equivalence)
theorem idealRng_iff_fill_bytes_bridge {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R)
    (n : ℕ) : IdealRng i seed n ↔ fill_bytes_bridge i.rand_core_1RngCoreInst seed n
```

:::leanPillCaption "an ideal generator fills every list of buffers uniformly"
:::

```anchor idealRng_fill_bytes_bridge (project := ".") (module := SpqrBridge.Rng.IdealRng)
theorem idealRng_fill_bytes_bridge {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R)
    (n : ℕ) (h : IdealRng i seed n) : fill_bytes_bridge i.rand_core_1RngCoreInst seed n
```

:::leanPillCaption "the tape generator fills every list of buffers uniformly"
:::

```anchor fill_bytes_bridge_tape (project := ".") (module := SpqrBridge.Rng.IdealRng)
theorem fill_bytes_bridge_tape (n : ℕ) : fill_bytes_bridge tapeCore (tapeSeed n) n
```

:::leanPillCaption "uniform answers to fixed lists give uniform answers to every program"
:::

```anchor fill_bytes_bridge_idealRng (project := ".") (module := SpqrBridge.Rng.Equivalence)
theorem fill_bytes_bridge_idealRng {R : Type} (i : rand_1.rng.Rng R) (seed : ProbComp R)
    (n : ℕ) (h : fill_bytes_bridge i.rand_core_1RngCoreInst seed n) : IdealRng i seed n
```
::::

*Remark* (not proved in Lean). Let $`1 \le n \le 2^{64} - 1`. If $`\mathit{initial}` has fewer than
$`256^n` values, no generator meets $`\mathsf{fill\_bytes\_bridge}(g, \mathit{initial}, n)`: the list
with one buffer of $`n` bytes has $`256^n` results in $`\mathsf{Ideal}`, and at most one result for
each value of $`\mathit{initial}` in $`\mathsf{Real}`. By {bpref "bridge_ideal_rng_fill"}[], no generator
meets $`\mathsf{IdealRng}(i, \mathit{initial}, n)` either. So both assumptions are idealizations:
`OsRng` meets neither ({ref "assumptions"}[section 2.3]).

:::defTitle "bridge_rng_scheme" "The scheme with a generator"
:::

:::::::definition "bridge_rng_scheme" (parent := "bridge_randomness") (lean := "SpqrBridge.rngSendA, SpqrBridge.rngScheme") (uses := "bridge_code_scheme")
Let $`R` be a type, and let $`i_1` and $`i_2` be implementations of the Rust traits `Rng` and
[`CryptoRng`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L190) for $`R`. Let $`\mathit{seed}` be a distribution on $`R`.

$`\mathsf{rngSendA}(i_1, i_2, \mathit{seed}, s)`: On input a state $`s`, sample a generator from
$`\mathit{seed}`, run the extracted `send` from $`s` with it, drop the final generator, and output the
key, the message, the send epoch and the next state, or $`\bot` if the send fails.

$`\mathsf{rngScheme}(\mathsf{sampleInitKey}, i_1, i_2, \mathit{seed})` is
{bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}(\mathsf{sampleInitKey})`] with the send
$`\mathsf{rngSendA}(i_1, i_2, \mathit{seed}, \cdot)` for both parties. The leaking sends are those of
$`\mathsf{codeScheme}`.

::::::gameGrid
:::::gameCell "\\mathsf{rngSendA}(i_1, i_2, \\mathit{seed}, s)" (kind := "game")
$`\begin{array}{l}
\mathit{rng} \sample \mathit{seed}; \\
\Return \mathsf{stepOf}(\mathsf{fst}(\mathsf{States.send}(i_1, i_2, s, \mathit{rng}))) \pcomment{\text{the final } \mathit{rng} \text{ is dropped}}
\end{array}`
:::::
::::::

:::leanPillCaption "one send with a generator"
:::

```anchor rngSendA (project := ".") (module := SpqrBridge.Rng.UniformSend)
noncomputable def rngSendA {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (seed : ProbComp R) (s : States) :
    ProbComp (Option (Option (ℕ × B 32) × Message × ℕ × States)) := do
  let rng ← seed
  pure (stepOf (Prod.fst <$> States.send i₁ i₂ s rng))
```

:::leanPillCaption "the scheme with a generator"
:::

```anchor rngScheme (project := ".") (module := SpqrBridge.Rng.UniformSend)
noncomputable def rngScheme (sampleInitKey : ProbComp InitKey) {R : Type}
    (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R) :
    SCKAScheme ProbComp InitKey States States (B 32) Message (Slice Std.U8) :=
  { codeScheme sampleInitKey with
    sendA := rngSendA i₁ i₂ seed
    sendB := rngSendA i₁ i₂ seed }
```
:::::::

The Rust [`send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/src/v1/chunked/states.rs#L115-L273) takes a generator `rng: &mut R` with the bound `R: Rng + CryptoRng`. Aeneas turns each
trait bound into an argument that holds the methods of the trait. $`i_1` holds the methods of `Rng`,
among them `fill_bytes`. $`i_2` is the `CryptoRng` implementation, which adds no methods of its own.
$`\mathit{rng}` is the generator itself, the value that `fill_bytes` reads and updates.
