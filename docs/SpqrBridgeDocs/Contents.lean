import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridgeDocs.Chapters.Result
import SpqrBridgeDocs.Chapters.Models
import SpqrBridgeDocs.Chapters.SMProof
import SpqrBridgeDocs.Chapters.Randomness
import SpqrBridgeDocs.Chapters.Relation
import SpqrBridgeDocs.Chapters.Transfer
import SpqrBridgeDocs.Chapters.CodeFacts
import SpqrBridgeDocs.Chapters.Assumptions
import SpqrBridgeDocs.Chapters.Design
import SpqrBridgeDocs.Chapters.OpenWork

/-!
# SpqrBridge blueprint

The Verso manual of this repository: every chapter in one `#doc`.
`scripts/render-docs.sh` renders it.
-/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Informal

set_option doc.verso true

#doc (Manual) "SpqrBridge: SPQR correctness, from the model to the code" =>
%%%
authors := ["Beneficial AI Foundation"]
shortTitle := "SpqrBridge"
%%%

SpqrBridge is a Lean 4 proof about the chunked SPQR protocol of Signal. The repository
[secure-messaging](https://github.com/Beneficial-AI-Foundation/secure-messaging) proves a
correctness bound for `SPQR.Chunked`, its own Lean model of the protocol. SpqrBridge proves the
same bound for the *extracted code*: the Lean translation of the Rust implementation in
[SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet) v1.6.0. The
translation and its verification are in
[SparsePostQuantumRatchet-verify](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify).
{ref "names"}[Names] lists every state machine that the proof uses. The source code of SpqrBridge
is on [GitHub](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge).

The theorem has no premise about the code. It is about the Lean model of the code, and it depends on
a trusted base: two axioms, and Lean models of the external functions that the code calls. The
result gives no number yet, because the correctness error of the ML-KEM model is not bounded.

::: bridgeOverviewFigure
:::

# Names
%%%
tag := "names"
%%%

The proof uses four state machines and two SCKA schemes. An SCKA scheme is the interface of
secure-messaging for a continuous key agreement: an initial state for each party, a probabilistic
`send` and a `recv`. These docs use the names in the first column.

:::table +header (align := left)
*
  * Name
  * What it is
  * Repository
  * Lean name
*
  * The Rust code
  * The Rust enum `States` in `src/v1/chunked/states.rs`, with `init_a`, `init_b`, `send` and
    `recv`. It is not a Lean object.
  * SparsePostQuantumRatchet v1.6.0
  * none
*
  * The extracted code
  * The Lean translation of the Rust code by Charon and Aeneas. It is deterministic: `send`
    takes a random number generator (RNG) as an argument.
  * SparsePostQuantumRatchet-verify
  * `spqr.v1.chunked.states.States`
*
  * `BraidModel`
  * A hand-written abstract machine that follows ML-KEM Braid §2.5. `send` takes the random
    bytes as an argument.
  * SparsePostQuantumRatchet-verify
  * `BraidModel.State`
*
  * `SPQR.Chunked`
  * secure-messaging's model of chunked SPQR, with typed keys and ciphertexts. `send` is
    probabilistic.
  * secure-messaging
  * `SPQR.Chunked.PartyState`, `SPQR.scheme`
*
  * `codeScheme`
  * The SCKA scheme of the extracted code. Its `send` answers each request for random bytes with
    uniform bytes.
  * SpqrBridge
  * `SpqrBridge.codeScheme`
*
  * `realScheme`
  * The SCKA scheme of the extracted code with a real RNG, under the assumption `IdealRng`.
  * SpqrBridge
  * `SpqrBridge.realScheme`
:::

The proof transfers the bound from `SPQR.Chunked` to `codeScheme` and to `realScheme`. It goes
through `BraidModel` because SparsePostQuantumRatchet-verify relates the extracted code to
`BraidModel`. The step from the Rust code to the extracted code is trusted: it is the
correctness of Charon and Aeneas. In the later chapters, *the code* means the extracted code.

# Overview

The proof composes three relations.

1. *The extracted code and `BraidModel`.* SparsePostQuantumRatchet-verify relates the extracted
   code to `BraidModel`. The bound needs three facts from this relation, `BridgeObligations`:
   a send succeeds, it uses the bytes of the RNG, and the code accepts every message of the run
   that the model accepts. Theorems of SparsePostQuantumRatchet-verify prove them.
2. *`BraidModel` and `SPQR.Chunked`.* This repository relates `BraidModel` to secure-messaging's
   model, arm by arm, and composes the two relations into one relation `RA` between code states
   and secure-messaging states.
3. *The bound.* secure-messaging proves its bound with an invariant and a potential. This
   repository builds a potential for the code's game from secure-messaging's potential, and it
   proves the same bound for the code.

The chapters follow the proof:

* {ref "result"}[The result] states the two theorems.
* {ref "models"}[Three models of SPQR] states the three machines and the facts about them that the
  proof imports.
* {ref "sm-proof"}[The correctness bound of secure-messaging] states the result that the proof
  transfers, and its method.
* {ref "randomness"}[Randomness] builds the probabilistic send of the code, and states the
  assumption on a real generator.
* {ref "relation"}[From BraidModel to SPQR.Chunked] defines the relations and proves the step
  theorems.
* {ref "transfer"}[Transfer of the bound] proves that the bound moves along the relations.
* {ref "code-facts"}[The facts BridgeObligations] proves the three facts about the code that
  the transfer uses.
* {ref "assumptions"}[Assumptions and limits] lists the trusted base.
* {ref "design-notes"}[Design notes] compares the design with its alternatives.
* {ref "open-work"}[Open work] gives the status and the next steps.

Each definition and theorem is a blueprint node. A node links to its Lean declarations and
quotes their statements from the source. The dependency graph shows how the nodes depend on each
other. Every node of the proof has a Lean proof.

{blueprint_graph}

{blueprint_summary}

{include 0 SpqrBridgeDocs.Chapters.Result}

{include 0 SpqrBridgeDocs.Chapters.Models}

{include 0 SpqrBridgeDocs.Chapters.SMProof}

{include 0 SpqrBridgeDocs.Chapters.Randomness}

{include 0 SpqrBridgeDocs.Chapters.Relation}

{include 0 SpqrBridgeDocs.Chapters.Transfer}

{include 0 SpqrBridgeDocs.Chapters.CodeFacts}

{include 0 SpqrBridgeDocs.Chapters.Assumptions}

{include 0 SpqrBridgeDocs.Chapters.Design}

{include 0 SpqrBridgeDocs.Chapters.OpenWork}

{blueprint_bibliography}
