import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: the code takes every step of BraidModel -/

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

#doc (Manual) "The code takes every step of BraidModel" =>
%%%
tag := "code-facts"
%%%

:::group "bridge_code_facts"
Reachable runs of the code, and the steps of BraidModel that the code takes on them.
:::

The refinement theorems of SparsePostQuantumRatchet-verify map a successful step of the code, from
states related by [`Refines`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/Spqr/Specs/Braid/StateMachine/Relation.lean#L133), to a [`BraidModel`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/Spqr/Specs/Braid/StateMachine/Model.lean#L30) step. This section states the
converse on reachable runs: where `BraidModel` takes a step, the code takes the same step. The
section defines the reachable runs of the code and states $`\mathsf{BridgeObligations}`, the facts
about the code that the transfer needs besides `Refines` (top row of the {ref "proof"}[map]). Both
are about the code alone. The refinement theorems give a `BraidModel` step for some random bytes,
and they say nothing about a step that the code refuses.
The transfer needs more: a reachable send succeeds, it takes the `BraidModel` step on the same
bytes that the code read, and the code accepts every message that `BraidModel` accepts.

The step theorems {bpref "bridge_send_chunked"}[`send_chunked`] and
{bpref "bridge_receive_chunked"}[`receive_chunked`] of {ref "relation"}[section 3.5] take
$`\mathsf{BridgeObligations}` as a premise. The Lean proof of it uses theorems of SparsePostQuantumRatchet-verify.

Its
[refinement theorems](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-main_theorem--statement)
map a successful code step to a `BraidModel` step. Its
[totality of steps](https://beneficial-ai-foundation.github.io/spqr-blueprint/Reachable-states-and-a-step-wise-converse-of-refinement/#--informal-preview-step_totality--statement)
shows that the code succeeds where the model takes a step, on a state with the
[expected shape](https://beneficial-ai-foundation.github.io/spqr-blueprint/Reachable-states-and-a-step-wise-converse-of-refinement/#--informal-preview-shape_inv--statement).
These theorems have side conditions: a send must get its bytes (`fill_bytes` succeeds, or the
generator is the constant generator of a buffer of the right length), and a receive needs an
epoch that can grow by one in a `u64`.
The bridge needs these facts in another form: on the states of a reachable run, and for a send
that reads a buffer of $`\mathsf{sendLen}(s)` bytes, as the
{bpref "bridge_send_program"}[oracle program] of section 2.1 does. Only the bridge uses this form,
so this repository states it and proves it from the upstream theorems.

:::defTitle "bridge_reach" "Reachable runs of the code"
:::

::::definition "bridge_reach" (parent := "bridge_code_facts") (lean := "SpqrBridge.CodeReach, SpqrBridge.ReachParty, SpqrBridge.ReachRecv") (uses := "bridge_code_scheme")
$`\mathsf{CodeReach}\ s_A\ s_B\ m_A\ m_B\ n` holds if a run of the code from the
{bpref "bridge_code_scheme"}[initial states] ends in the party states $`s_A` and $`s_B` after $`n`
successful sends, where $`m_A` and $`m_B` are the messages that each party sent. Each send gets a
buffer of {bpref "bridge_send_program"}[$`\mathsf{sendLen}`] random bytes, and each receive gets a
message that the other party sent. $`\mathsf{ReachParty}\ s\ n` holds if $`s` is a party state of such a
run, and $`\mathsf{ReachRecv}\ s\ \mathit{msg}\ n` holds if, in addition, the other party sent
$`\mathit{msg}` in it.

:::leanPillCaption "reachable runs"
:::

```anchor CodeReach (project := ".") (module := SpqrBridge.Code.Adapter)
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
```
::::

{bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`] below states its facts on reachable
states. The step theorems of {ref "relation"}[section 3.5] hold on reachable states, and
{ref "transfer"}[section 3.6] uses $`\mathsf{CodeReach}` in the invariant
{bpref "bridge_code_game_inv"}[$`\mathsf{CodeGameInv}`] and in the {bpref "bridge_epoch_bound"}[epoch bound],
which gives the epoch premise of the step theorems.

:::defTitle "bridge_obligations" "The code takes the steps of BraidModel on reachable runs"
:::

::::theorem "bridge_obligations" (parent := "bridge_code_facts") (lean := "SpqrBridge.BridgeObligations, SpqrBridge.bridgeObligations") (uses := "bridge_reach, bridge_send_program")
The extracted code meets $`\mathsf{BridgeObligations}`, the conjunction of three statements
about a state $`s` of one party in a {bpref "bridge_reach"}[reachable run]:

* [`send_total`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/Obligations/Obligations.lean#L92): let the epoch of $`s` plus one be less than $`2^{64}`, and let $`\mathit{buf}`
  be a buffer of length $`\mathsf{sendLen}\ s`. Then $`\mathsf{codeSend}\ s\ \mathit{buf}` succeeds.
* [`recv_complete`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/Obligations/Obligations.lean#L129): let $`\mathit{msg}` be a message of the other party in the run, let the epoch
  of $`\mathit{msg}` plus one be less than $`2^{64}`, and let $`s` refine $`\sigma`. If
  `BraidModel` accepts $`\mathit{msg}` on $`\sigma`, then $`\mathsf{codeRecv}\ s\ \mathit{msg}`
  accepts it, with a state that refines the new model state and the same key.
* [`send_refines_bytes`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/Obligations/Obligations.lean#L108): under the premises of `send_total`, let $`s` refine $`\sigma`. If
  $`\mathsf{codeSend}\ s\ \mathit{buf}` succeeds, it takes the `BraidModel` send step on
  $`\sigma` with $`\mathit{buf}` as the random bytes.

:::leanPillCaption "The facts BridgeObligations"
:::

```anchor BridgeObligations (project := ".") (module := SpqrBridge.Obligations.CodeBound)
structure BridgeObligations : Prop where
  /-- Let `ReachParty s n`, `s.epochOf.val + 1 < 2 ^ 64` and `buf.length = sendLen s`. Then
  `codeSend s buf = some out` for some `out`. Issue #785, statement 1. -/
  send_total : ∀ (s : States) (n : ℕ) (buf : Slice Std.U8), ReachParty s n →
    s.epochOf.val + 1 < 2 ^ 64 → buf.length = sendLen s →
      ∃ out, codeSend s buf = some out
  /-- Let `ReachRecv s msg n`, `Refines s σ` and `msg.epoch.val + 1 < 2 ^ 64`. If
  `BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)`, then `codeRecv s msg = some out` for
  some `out` with `Refines out.state σ'` and `out.key.map absKey = k`. Issue #785, statement 2. -/
  recv_complete : ∀ (s : States) (n : ℕ) (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (msg : Message) (k : Option Key),
    ReachRecv s msg n → Refines s σ → msg.epoch.val + 1 < 2 ^ 64 →
      BraidModel.receive codePrims σ (absMsg msg) = some (σ', k) →
        ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k
  /-- Let `ReachParty s n`, `s.epochOf.val + 1 < 2 ^ 64`, `buf.length = sendLen s`,
  `Refines s σ` and `codeSend s buf = some out`. Let `(σ', m, k) = BraidModel.send codePrims σ buf.val`.
  Then `Refines out.state σ'`, `absMsg out.msg = m` and `out.key.map absKey = k`. Issue #787,
  statement 5. -/
  send_refines_bytes : ∀ (s : States) (n : ℕ) (σ : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (buf : Slice Std.U8) (out : v1.chunked.states.Send),
    ReachParty s n → s.epochOf.val + 1 < 2 ^ 64 → buf.length = sendLen s →
      Refines s σ → codeSend s buf = some out →
        Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
          absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
          out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2
```
::::

The proof of `bridgeObligations` applies the
[totality of steps](https://beneficial-ai-foundation.github.io/spqr-blueprint/Reachable-states-and-a-step-wise-converse-of-refinement/#--informal-preview-step_totality--statement)
of SparsePostQuantumRatchet-verify to the states of reachable runs.
