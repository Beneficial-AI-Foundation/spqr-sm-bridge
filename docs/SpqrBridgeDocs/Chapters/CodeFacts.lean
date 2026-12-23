import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: the facts about the code -/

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

#doc (Manual) "The facts `BridgeObligations`" =>
%%%
tag := "code-facts"
%%%

:::group "bridge_code_facts"
The facts about the extracted code that the transfer uses.
:::

$`\mathsf{BridgeObligations}` has three fields, each a statement about the code. Theorems of
SparsePostQuantumRatchet-verify, with lemmas of this repository, prove them. The main one is the
[totality of steps](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-step_totality--statement).

The [refinement theorems](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-main_theorem--statement) of SparsePostQuantumRatchet-verify go from a
successful code step to a `BraidModel` step. They do not say that the code succeeds, and they do
not name the random bytes of a send. So they give no distribution for these bytes. The three
fields close both gaps.

:::defTitle "bridge_send_total" "A reachable send succeeds"
:::

::::theorem "bridge_send_total" (parent := "bridge_code_facts") (lean := "SpqrBridge.send_total") (uses := "bridge_reach, bridge_send_program")
Let $`\mathsf{ReachParty}\ s\ n`, let the epoch of $`s` plus one be less than $`2^{64}`, and let $`\mathit{buf}` be a
buffer of length $`\mathsf{sendLen}\ s`. Then $`\mathsf{codeSend}\ s\ \mathit{buf} = \mathsf{some}\ \mathit{out}` for some $`\mathit{out}`.

This is the field `send_total`, issue
[#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785),
statement 1.

:::leanPillCaption "A reachable send succeeds"
:::

```anchor send_total (project := ".") (module := SpqrBridge.Obligations.Obligations)
theorem send_total (s : States) (n : ℕ) (buf : Slice Std.U8) (hreach : ReachParty s n)
    (_hep : s.epochOf.val + 1 < 2 ^ 64) (hbuf : buf.length = sendLen s) :
    ∃ out, codeSend s buf = some out
```
::::

:::defTitle "bridge_recv_complete" "A reachable receive is complete"
:::

::::theorem "bridge_recv_complete" (parent := "bridge_code_facts") (lean := "SpqrBridge.recv_complete") (uses := "bridge_reach, bridge_braid_model")
Let $`\mathsf{ReachRecv}\ s\ \mathit{msg}\ n`, let $`\mathsf{Refines}\ s\ \sigma`, and let the epoch of $`\mathit{msg}` plus one be less than
$`2^{64}`. If $`\mathsf{BraidModel.receive}\ \mathsf{codePrims}\ \sigma\ (\mathsf{absMsg}\ \mathit{msg}) = \mathsf{some}\ (\sigma', k)`, then
$`\mathsf{codeRecv}\ s\ \mathit{msg} = \mathsf{some}\ \mathit{out}` for some $`\mathit{out}` with $`\mathsf{Refines}\ \mathit{out}.\mathit{state}\ \sigma'` and the key $`k`.

This is the field `recv_complete`, issue
[#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785),
statement 2.

:::leanPillCaption "A reachable receive is complete"
:::

```anchor recv_complete (project := ".") (module := SpqrBridge.Obligations.Obligations)
theorem recv_complete (s : States) (n : ℕ)
    (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder encoding.polynomial.PolyDecoder)
    (msg : Message) (k : Option Key) (hreach : ReachRecv s msg n) (hσ : Refines s σ)
    (hep : msg.epoch.val + 1 < 2 ^ 64)
    (hm : BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)) :
    ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k
```
::::

:::defTitle "bridge_send_refines_bytes" "A reachable send uses the bytes of the RNG"
:::

::::theorem "bridge_send_refines_bytes" (parent := "bridge_code_facts") (lean := "SpqrBridge.send_refines_bytes") (uses := "bridge_reach, bridge_braid_model, bridge_send_program")
Let $`\mathsf{ReachParty}\ s\ n`, let the epoch of $`s` plus one be less than $`2^{64}`, let $`\mathit{buf}` have length
$`\mathsf{sendLen}\ s`, let $`\mathsf{Refines}\ s\ \sigma`, and let $`\mathsf{codeSend}\ s\ \mathit{buf} = \mathsf{some}\ \mathit{out}`. Let
$`(\sigma', m, k) = \mathsf{BraidModel.send}\ \mathsf{codePrims}\ \sigma\ \mathit{buf}`. Then $`\mathsf{Refines}\ \mathit{out}.\mathit{state}\ \sigma'`,
$`\mathsf{absMsg}\ \mathit{out}.\mathit{msg} = m`, and the key of $`\mathit{out}` is $`k`.

This is the field `send_refines_bytes`, issue
[#787](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/787),
statement 5. It names the bytes that the [refinement theorems](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-main_theorem--statement) leave open.

:::leanPillCaption "A reachable send uses the bytes of the RNG"
:::

```anchor send_refines_bytes (project := ".") (module := SpqrBridge.Obligations.Obligations)
theorem send_refines_bytes (s : States) (n : ℕ)
    (σ : BraidModel.State encoding.polynomial.PolyEncoder encoding.polynomial.PolyDecoder)
    (buf : Slice Std.U8) (out : v1.chunked.states.Send) (hreach : ReachParty s n)
    (_hep : s.epochOf.val + 1 < 2 ^ 64) (hbuf : buf.length = sendLen s) (hσ : Refines s σ)
    (hout : codeSend s buf = some out) :
    Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
      absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
      out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2
```
::::

:::defTitle "bridge_obligations" "The facts `BridgeObligations`"
:::

::::definition "bridge_obligations" (parent := "bridge_code_facts") (lean := "SpqrBridge.BridgeObligations")
$`\mathsf{BridgeObligations}` is the conjunction of `send_total`, `recv_complete` and
`send_refines_bytes`. It is a premise of {bpref "bridge_send_chunked"}[`send_chunked`] and {bpref "bridge_receive_chunked"}[`receive_chunked`].
::::

:::defTitle "bridge_obligations_proof" "The facts hold"
:::

::::theorem "bridge_obligations_proof" (parent := "bridge_code_facts") (lean := "SpqrBridge.bridgeObligations") (uses := "bridge_obligations, bridge_send_total, bridge_recv_complete, bridge_send_refines_bytes")
$`\mathsf{BridgeObligations}` holds.

:::leanPillCaption "The facts hold"
:::

```anchor bridgeObligations (project := ".") (module := SpqrBridge.Obligations.Obligations)
theorem bridgeObligations : BridgeObligations
```
::::
