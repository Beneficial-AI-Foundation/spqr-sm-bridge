import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge.Relation.ChunkedRel

/-! # Blueprint chapter: the three models of SPQR -/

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

#doc (Manual) "Three models of SPQR" =>
%%%
tag := "models"
%%%

*References:*

- {Informal.citet SPQR}[]
- {Informal.citet MLKEM_Braid}[]
- {Informal.citet SCKA25}[]

The appendix {ref "design-notes"}[Design notes] explains why the proof goes through
{bpref "bridge_braid_model"}[`BraidModel`].

::: bridgeGapFigure
:::

:::group "bridge_models"
The three models of chunked SPQR, and the facts about them that the bridge imports.
:::

# The extracted code

:::defTitle "bridge_code_machine" "The extracted state machine"
:::

::::definition "bridge_code_machine" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.States")
The *extracted code* is the Lean translation, by Charon and Aeneas, of the Rust enum `States` of
SparsePostQuantumRatchet v1.6.0 and of its functions `init_a`, `init_b`, `send` and `recv`. The
spqr-blueprint defines its
[states](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-state-machine/#--informal-preview-states--statement)
and the
[results of `send` and `recv`](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-state-machine/#--informal-preview-calls--statement).

The extraction is deterministic: each result is a function of the arguments. `send` takes an
RNG as an argument, and a send fails if `fill_bytes` fails.
::::

# The abstract machine `BraidModel`

:::defTitle "bridge_braid_model" "The abstract machine `BraidModel`"
:::

::::definition "bridge_braid_model" (parent := "bridge_models") (lean := "BraidModel.State, BraidModel.send, BraidModel.receive, BraidModel.Deviation")
`BraidModel` is the state machine of ML-KEM Braid §2.5 ({Informal.citet MLKEM_Braid}[]) in Lean,
for a record $`P` of primitives. The spqr-blueprint calls it
[$`\mathit{AbstractBraid}_P`](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-abstract_braid--statement).
It defines the
[primitive sets](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-primitives--statement)
and the condition $`\mathsf{CodeAgrees}\ P` that
[a primitive set agrees with the code](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-code_agrees--statement).
$`\mathsf{BraidModel.send}\ P\ \sigma\ r` takes the random bytes $`r` as an argument.

Where the code differs from §2.5, `BraidModel` follows the code. Three of these
[departures from the spec](https://beneficial-ai-foundation.github.io/spqr-blueprint/Departures-from-the-spec/#departures)
are other transitions: `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`. They are the
constructors $`\mathsf{futureEpochError}`, $`\mathsf{ct1AckAccepted}` and $`\mathsf{lateEkChunk}` of `BraidModel.Deviation`.
{ref "model-chunked"}[`SPQR.Chunked`] has the same three deviations.
::::

:::defTitle "bridge_refines" "Refinement relation `Refines`"
:::

::::definition "bridge_refines" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.Refines, spqr.v1.chunked.states.absMsg, spqr.v1.chunked.states.absKey, spqr.v1.chunked.states.CodeAgrees") (uses := "bridge_code_machine, bridge_braid_model")
$`\mathsf{Refines}\ s\ \sigma` relates a code state $`s` to a `BraidModel` state $`\sigma`. $`\mathsf{absMsg}` and $`\mathsf{absKey}` map
code messages and keys to model messages and keys. The spqr-blueprint defines the
[refinement relation](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-refines--statement)
and the
[abstraction maps](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-abs_maps--statement).
$`\mathsf{Refines}` fixes some sizes. Therefore, it holds on states that the code builds from `init`, not on every
state that the code restores from bytes.
::::

:::defTitle "bridge_refinement_theorems" "Refinement theorems of SparsePostQuantumRatchet-verify"
:::

::::theorem "bridge_refinement_theorems" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.init_refines, spqr.v1.chunked.states.send_refines, spqr.v1.chunked.states.recv_refines, spqr.v1.chunked.states.run_refines, spqr.v1.chunked.states.codeAgrees_exists") (uses := "bridge_refines")
Let $`P` be a record of primitives with $`\mathsf{CodeAgrees}\ P`. Every run of the code from `init_a` or
`init_b` gives a run of `BraidModel` with the same keys, and the end states satisfy $`\mathsf{Refines}`
([refinement of runs](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-main_theorem--statement)).
`send_refines` and `recv_refines` are the steps of this result. Such a $`P` exists
([`codeAgrees_exists`](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-seeded_exists--statement)).

*Remark.* These theorems go from a successful code step to a model step. They do not say that the
code succeeds, and `send_refines` does not name the bytes $`r`. Therefore, they give no distribution for
$`r`. The facts {bpref "bridge_obligations"}[] close both gaps.
::::

# The secure-messaging model `SPQR.Chunked`
%%%
tag := "model-chunked"
%%%

`SPQR.Chunked` is the node
[`spqr_chunked_scheme`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_chunked_scheme--statement)
of secure-messaging. It has the eleven states of §2.5 and the three deviations of the code. Keys
and ciphertexts have the types of a parameter record $`P : \mathsf{SPQR.Parameters}\ \mathsf{ProbComp}`, and epochs
are natural numbers. `send` samples its own coins, and `recv` is a function. The machine is
generic in its erasure code and in its four stream decoders (header, encapsulation key, `ct1`,
`ct2`). $`\mathsf{SPQR.scheme}\ P\ \mathit{auth}\ \mathsf{sampleInitKey}` is the machine as an SCKA scheme.
