import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge.ChunkedRel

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

The proof relates three state machines that describe the chunked SPQR protocol. Each machine
belongs to a different repository. This chapter states what each machine is and which facts
about it the bridge takes from its repository.

:::group "bridge_models"
The three models of chunked SPQR, and the facts about them that the bridge imports.
:::

# The extracted code

:::defTitle "bridge_code_machine" "The extracted state machine"
:::

::::definition "bridge_code_machine" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.States")
The *extracted code* is the Lean translation of the Rust enum `States` of
SparsePostQuantumRatchet v1.6.0, in `src/v1/chunked/states.rs`, and of its functions `init_a`,
`init_b`, `send` and `recv`. SparsePostQuantumRatchet-verify produces it with Charon and Aeneas.

* A state is one of eleven constructors. Epochs are `u64` values, and byte fields are
  arrays of `u8`.
* `States.send i₁ i₂ s rng` takes two RNG instances of an arbitrary type `R` and a value
  `rng : R`. It returns `ok (r, rng')`, where `r` is a Rust `Result` and `rng'` is the next RNG
  state, or an Aeneas failure (a panic or a divergence).
* `States.recv s msg` reads no random bytes. It returns a Rust `Result` in the Aeneas
  `Result` monad.

The extraction is deterministic. It has no probabilities, and a theorem about it holds for every
value of `rng`.
::::

# The abstract machine `BraidModel`

:::defTitle "bridge_braid_model" "The abstract machine `BraidModel`"
:::

::::definition "bridge_braid_model" (parent := "bridge_models") (lean := "BraidModel.State, BraidModel.send, BraidModel.receive, BraidModel.Deviation")
`BraidModel` is the state machine of ML-KEM Braid §2.5 ({Informal.citet MLKEM_Braid}[]),
written by hand in Lean in SparsePostQuantumRatchet-verify (`Spqr/Specs/Braid/StateMachine`).

* It has the eleven states of §2.5 and thirteen transitions. Two transitions are sends that read
  random bytes: key generation reads 64 bytes, and the first encapsulation stage reads 32 bytes.
* It has no `Result`, no machine integers and no RNG state. Epochs are natural numbers.
  `BraidModel.send P σ r` takes the random bytes `r` as an argument.
* It does not fix the cryptography. It takes a record `P` of primitives. `CodeAgrees P` says
  that `P` computes what the extracted functions compute.

`BraidModel` follows the code at three places where the code differs from §2.5. Each place is a
constructor of `BraidModel.Deviation`:

:::table +header (align := left)
*
  * Deviation
  * §2.5
  * The code, and `BraidModel`
*
  * `futureEpochError`
  * A message of a later epoch is ignored, except at transition 13.
  * `recv` returns `Err(EpochOutOfRange)`, and the model returns `none`.
*
  * `ct1AckAccepted`
  * `EkSentCt1Received` sends a message of type `None`. `Ct1Ack` is not used.
  * The code sends `Ct1Ack(true)`, and `EkReceivedCt1Sampled` takes transition 12 on it.
*
  * `lateEkChunk`
  * `Ct1Acknowledged` drops a plain `Ek` chunk.
  * The chunk goes to the `ek` decoder, and it can complete transition 11.
:::

A declaration that follows the code at a deviation carries the attribute `@[braid_deviation …]`.
secure-messaging's `SPQR.Chunked` has the same three deviations.
::::

:::defTitle "bridge_refines" "Refinement relation `Refines`"
:::

::::definition "bridge_refines" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.Refines, spqr.v1.chunked.states.absMsg, spqr.v1.chunked.states.absKey, spqr.v1.chunked.states.CodeAgrees") (uses := "bridge_code_machine, bridge_braid_model")
`Refines s σ` relates a code state `s` to a `BraidModel` state $`\sigma`. It holds if and only if
`s` and $`\sigma` are the same of the eleven states, with:

* equal epochs (the `u64` value of `s` is the natural number of $`\sigma`),
* the model authenticator of the code authenticator,
* byte fields with equal values,
* the same encoder and decoder values, because the model uses the code's own encoder and decoder
  types,
* and, in five states, fixed sizes. For example, the decoder of `ct2` needs 80 points, and a
  received `ct1` has 960 bytes.

The sizes are necessary. A `ct2` decoder that needs 65 points completes with a 130-byte message,
and the code can accept its 2-byte MAC. The model refuses that message. So `Refines` holds on the
states that the code builds from `init`. A state that the code restores from bytes has no such
proof.

`absMsg` maps a code message to a model message, and `absKey` maps a code key to a model key.
::::

:::defTitle "bridge_refinement_theorems" "Refinement theorems of SparsePostQuantumRatchet-verify"
:::

::::theorem "bridge_refinement_theorems" (parent := "bridge_models") (lean := "spqr.v1.chunked.states.init_refines, spqr.v1.chunked.states.send_refines, spqr.v1.chunked.states.recv_refines, spqr.v1.chunked.states.run_refines, spqr.v1.chunked.states.codeAgrees_exists") (uses := "bridge_refines")
Let `P` be a record of primitives with `CodeAgrees P`. Such a `P` exists (`codeAgrees_exists`).

* `init_refines`: the states of `init_a key` and `init_b key` refine `initAlice P key` and
  `initBob P key`.
* `send_refines`: let `Refines s σ`. If `States.send i₁ i₂ s rng = ok (.Ok out, rng')`, then
  there are bytes `r` such that `BraidModel.send P σ r` gives a state that `out.state` refines,
  the message `absMsg out.msg`, and the key of `out`.
* `recv_refines`: let `Refines s σ`. If `States.recv s msg = ok (.Ok out)`, then
  `BraidModel.receive P σ (absMsg msg)` returns a state that `out.state` refines, and the key of
  `out`.
* `run_refines`: a run of the code from `s` gives a run of `BraidModel` from $`\sigma` with the
  same keys.

These theorems go in one direction: from a code step that succeeds to a model step. They do not
say that the code succeeds, and `send_refines` does not name the bytes `r`. A code that ignores its
RNG also meets `send_refines`: take its fixed bytes as `r`. So the theorems give no distribution
for `r`. The bound of this repository needs more: the facts {bpref "bridge_obligations"}[],
which other theorems of SparsePostQuantumRatchet-verify prove ({bpref "bridge_obligations_proof"}[]).
::::

:::proof "bridge_refinement_theorems"
SparsePostQuantumRatchet-verify proves these theorems in
`Spqr/Specs/Braid/StateMachine/Refinement.lean`, by cases on the eleven states and the arms of
`send` and `recv`. This repository imports them.
:::

# The secure-messaging model `SPQR.Chunked`

:::defTitle "sm_spqr_chunked" "secure-messaging's model `SPQR.Chunked`"
:::

::::definition "sm_spqr_chunked" (parent := "bridge_models") (lean := "SPQR.Chunked.PartyState, SPQR.Chunked.Message, SPQR.Chunked.send, SPQR.Chunked.recv, SPQR.scheme")
`SPQR.Chunked` is secure-messaging's model of chunked SPQR. It has the eleven states of §2.5 and
the three deviations of the code. Its values are typed: keys and ciphertexts are values of the
types of a parameter record `P : SPQR.Parameters ProbComp`, not byte arrays. Epochs are natural
numbers.

* `SPQR.Chunked.send` is a probabilistic computation. Key generation and the first
  encapsulation stage sample their own coins.
* `SPQR.Chunked.recv` is a function.
* The machine is generic in its erasure code and its stream decoders, one for each of the four
  streams: header, encapsulation key, `ct1` and `ct2`.

`SPQR.scheme P auth sampleInitKey` presents the machine as an SCKA scheme
({Informal.citet SCKA25}[]).
::::

# Why three models

::: bridgeGapFigure
:::

SparsePostQuantumRatchet-verify relates the code to `BraidModel`. secure-messaging proves a
correctness bound for `SPQR.Chunked`. Before this repository, nothing linked the two results.
This repository relates `BraidModel` to `SPQR.Chunked`, and it composes that relation with
`Refines`. The chapter {ref "design-notes"}[Design notes] explains why the proof goes through
`BraidModel` and does not relate the code to `SPQR.Chunked` directly.
