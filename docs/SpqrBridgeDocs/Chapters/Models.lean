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

This section describes the machines of the top row of the
{ref "proof"}[map]. The appendix
{ref "design-notes"}[Design notes] explains why the proof goes through [`BraidModel`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/Model.lean#L30).

::: bridgeGapFigure
:::

The *extracted code* is the Lean translation, by Charon and Aeneas, of the Rust enum [`States`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L962) of
SparsePostQuantumRatchet v1.6.0 and of its functions [`init_a`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L9758), [`init_b`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L9734), [`send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L10501) and [`recv`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L12691). The
spqr-blueprint defines its
[states](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-state-machine/#--informal-preview-states--statement)
and the
[results of `send` and `recv`](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-state-machine/#--informal-preview-calls--statement).
The extraction is deterministic: each result is a function of the arguments. `send` takes an
RNG as an argument, and a send fails if [`fill_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L175) fails.

`BraidModel` is the state machine of ML-KEM Braid §2.5 ({Informal.citet MLKEM_Braid}[]) in Lean,
for a record $`P` of primitives. The spqr-blueprint
[defines the machine](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-abstract_braid--statement), the
[primitive sets](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-primitives--statement)
and the condition $`\mathsf{CodeAgrees}\ P` that
[a primitive set agrees with the code](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-code_agrees--statement).
$`\mathsf{BraidModel.send}\ P\ \sigma\ r` takes the random bytes $`r` as an argument. Where the
code differs from §2.5, `BraidModel` follows the code. Three of these
[departures from the spec](https://beneficial-ai-foundation.github.io/spqr-blueprint/Departures-from-the-spec/#departures)
are other transitions: `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`.
SparsePostQuantumRatchet-verify relates the code to `BraidModel` by the
[refinement relation](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-refines--statement)
[$`\mathsf{Refines}`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/Relation.lean#L133), with the
[maps](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-abs_maps--statement)
[$`\mathsf{absMsg}`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/Relation.lean#L113) and [$`\mathsf{absKey}`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/Relation.lean#L125) on messages and keys. SparsePostQuantumRatchet-verify proves that every run of the
code from `init_a` or `init_b` is a run of `BraidModel` with the same keys
([refinement of runs](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-main_theorem--statement)).

[`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Chunked.lean#L100) is the node
[`spqr_chunked_scheme`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_chunked_scheme--statement)
of secure-messaging. It has the eleven states of §2.5 and the same three departures as the code.
Keys and ciphertexts have the types of a parameter record
$`P : \mathsf{SPQR.Parameters}\ \mathsf{ProbComp}`, and epochs are natural numbers. `send` samples
its own coins, and `recv` is a function. The machine is generic in its erasure code and in its
four stream decoders (header, encapsulation key, `ct1`, `ct2`).
$`\mathsf{SPQR.scheme}\ P\ \mathit{auth}\ \mathsf{sampleInitKey}` is the machine as an SCKA scheme.
