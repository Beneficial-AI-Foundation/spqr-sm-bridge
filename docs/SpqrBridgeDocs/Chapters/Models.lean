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
The *extracted code* is the Lean translation of the Rust enum `States` of
SparsePostQuantumRatchet v1.6.0, in [`src/v1/chunked/states.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/src/v1/chunked/states.rs), and of its functions `init_a`,
`init_b`, `send` and `recv`. SparsePostQuantumRatchet-verify produces it with Charon and Aeneas.

* A state is one of eleven constructors. Epochs are `u64` values, and byte fields are Rust vectors
  or arrays of `u8`.
* $`\mathsf{States.send}\ i_1\ i_2\ s\ \mathit{rng}` takes two RNG instances on a type $`R` and a state $`\mathit{rng} : R`. It
  returns $`\mathsf{ok}\ (r, \mathit{rng}')` with a Rust `Result` $`r` and the next RNG state $`\mathit{rng}'`, or an Aeneas
  failure (a panic or a divergence).
* $`\mathsf{States.recv}\ s\ \mathit{msg}` reads no random bytes. It returns $`\mathsf{ok}\ r` with a Rust `Result` $`r`, or an
  Aeneas failure.

The extraction is deterministic: each result is a function of the arguments. A send fails if
`fill_bytes` fails.
::::

# The abstract machine `BraidModel`

:::defTitle "bridge_braid_model" "The abstract machine `BraidModel`"
:::

::::definition "bridge_braid_model" (parent := "bridge_models") (lean := "BraidModel.State, BraidModel.send, BraidModel.receive, BraidModel.Deviation")
`BraidModel` is the state machine of ML-KEM Braid §2.5 ({Informal.citet MLKEM_Braid}[]).
SparsePostQuantumRatchet-verify writes it by hand in Lean ([`Spqr/Specs/Braid/StateMachine`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/tree/42bcd443c1c87721a11f4401337aa960d9e0e182/Spqr/Specs/Braid/StateMachine)).

* It has the eleven states and thirteen transitions of §2.5. Two sends take random bytes: key
  generation and the first encapsulation stage. In the code, they read 64 and 32 bytes.
* It has no Rust `Result`, no Aeneas failure and no RNG state. Epochs are natural numbers, and
  byte fields are lists of bytes.
  $`\mathsf{BraidModel.send}\ P\ \sigma\ r` takes the random bytes $`r` as an argument.
* It takes a record $`P` of primitives. $`\mathsf{CodeAgrees}\ P` holds if each successful result of an
  extracted primitive is a result of $`P`: on the same inputs, and for key generation and the first
  encapsulation stage, on some random bytes.

Where the code differs from §2.5, `BraidModel` follows the code. The code differs in two kinds of
places. First, it uses other primitives: its `ek` check hashes `ek_vector ‖ ek_seed` and also
checks lengths and the encoding, and its `KDF_AUTH` and `PROTOCOL_INFO` differ from §2.2. Second,
it takes other transitions. Each such difference is a constructor of `BraidModel.Deviation`:

:::table +header (align := left)
*
  * Deviation
  * §2.5
  * The code, and `BraidModel`
*
  * $`\mathsf{futureEpochError}`
  * A party ignores a message of a later epoch, except at transition 13.
  * `recv` returns `Err(EpochOutOfRange)`, and the model returns `none`.
*
  * $`\mathsf{ct1AckAccepted}`
  * `EkSentCt1Received` sends a message of type `None`. No transition uses `Ct1Ack`.
  * The code sends `Ct1Ack(true)`, and `EkReceivedCt1Sampled` takes transition 12 on it.
*
  * $`\mathsf{lateEkChunk}`
  * `Ct1Acknowledged` drops a plain `Ek` chunk.
  * The chunk goes to the `ek` decoder, and it can complete transition 11.
:::

{ref "model-chunked"}[`SPQR.Chunked`] has the same three deviations.
::::

:::defTitle "bridge_refines" "Refinement relation `Refines`"
:::

::::definition "bridge_refines" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.Refines, spqr.v1.chunked.states.absMsg, spqr.v1.chunked.states.absKey, spqr.v1.chunked.states.CodeAgrees") (uses := "bridge_code_machine, bridge_braid_model")
$`\mathsf{Refines}\ s\ \sigma` relates a code state $`s` to a `BraidModel` state $`\sigma`. It holds if and only if
$`s` and $`\sigma` are the same of the eleven states, with equal epochs, corresponding
authenticators, equal byte fields, equal encoders and decoders, and, in four states, fixed sizes
(for example, the `ct2` decoder needs 80 points). The header of $`\sigma` in $`\mathsf{keysSampled}` and
$`\mathsf{ekReceivedCt1Sampled}` is free, because the code does not keep it in these states. $`\mathsf{absMsg}` and $`\mathsf{absKey}` map code messages and keys
to model messages and keys.

*Remark.* The sizes are necessary: a `ct2` decoder that needs 65 points completes on a 130-byte
message whose 2-byte MAC the code can accept, and the model refuses it. Therefore, $`\mathsf{Refines}` holds on
states that the code builds from `init`, not on every state that it restores from bytes.
::::

:::defTitle "bridge_refinement_theorems" "Refinement theorems of SparsePostQuantumRatchet-verify"
:::

::::theorem "bridge_refinement_theorems" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.init_refines, spqr.v1.chunked.states.send_refines, spqr.v1.chunked.states.recv_refines, spqr.v1.chunked.states.run_refines, spqr.v1.chunked.states.codeAgrees_exists") (uses := "bridge_refines")
Let $`P` be a record of primitives with $`\mathsf{CodeAgrees}\ P`. Such a $`P` exists (`codeAgrees_exists`).
In the last three items, let $`\mathsf{Refines}\ s\ \sigma`.

* `init_refines`: if $`\mathsf{init\_a}\ \mathit{key} = \mathsf{ok}\ s_0`, then $`s_0` refines $`\mathsf{initAlice}\ P\ \mathit{key}`. If
  $`\mathsf{init\_b}\ \mathit{key} = \mathsf{ok}\ s_0`, then $`s_0` refines $`\mathsf{initBob}\ P\ \mathit{key}`.
* `send_refines`: if $`\mathsf{States.send}\ i_1\ i_2\ s\ \mathit{rng} = \mathsf{ok}\ (\mathsf{Ok}\ \mathit{out}, \mathit{rng}')`, then for some bytes $`r`,
  $`\mathsf{BraidModel.send}\ P\ \sigma\ r` gives a state that $`\mathit{out}.\mathit{state}` refines, the message $`\mathsf{absMsg}\ \mathit{out}.\mathit{msg}`
  and the key of $`\mathit{out}`.
* `recv_refines`: if $`\mathsf{States.recv}\ s\ \mathit{msg} = \mathsf{ok}\ (\mathsf{Ok}\ \mathit{out})`, then
  $`\mathsf{BraidModel.receive}\ P\ \sigma\ (\mathsf{absMsg}\ \mathit{msg})` gives a state that $`\mathit{out}.\mathit{state}` refines and the key of
  $`\mathit{out}`.
* `run_refines`: a run of the code from $`s` gives a run of `BraidModel` from $`\sigma` with the
  same keys.

SparsePostQuantumRatchet-verify proves them in [`Spqr/Specs/Braid/StateMachine/Refinement.lean`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/Spqr/Specs/Braid/StateMachine/Refinement.lean).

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
