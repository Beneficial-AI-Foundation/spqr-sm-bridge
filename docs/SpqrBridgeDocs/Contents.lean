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

SpqrBridge transfers a correctness bound for the chunked SPQR protocol of Signal from a Lean
model to the code. The repository
[secure-messaging](https://github.com/Beneficial-AI-Foundation/secure-messaging) proves the bound
for {ref "model-chunked"}[`SPQR.Chunked`], its own Lean model of the protocol. SpqrBridge transfers this bound to the
*extracted code*: the Lean translation, by Charon and Aeneas, of the state machine of the Rust
crate [SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet) v1.6.0.
[SparsePostQuantumRatchet-verify](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify)
produces and verifies this translation, and its
[blueprint](https://beneficial-ai-foundation.github.io/spqr-blueprint/) states the results. The source is on
[GitHub](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge).

*Main result* ({bpref "bridge_code_correctness"}[]). Let $`\adv` be an SCKA correctness
adversary that makes at most $`q` send queries, with $`q + 2 < 2^{64}`. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where $`\mathsf{codeScheme}` ({bpref "bridge_code_scheme"}[]) is {bpref "bridge_code_machine"}[`States`] as an SCKA scheme with an ideal
random number generator (RNG).
`States` is the Lean translation of the Rust state machine, which SparsePostQuantumRatchet-verify
produces with Charon and Aeneas. $`\varepsilon` is the
correctness error of the code's specification of ML-KEM-768. Under the hypothesis
[$`\mathsf{CoefficientFailureBound}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/KEM/MLKEM/Correctness/NoiseModel.lean#L206), $`\varepsilon \le 2^{-164.8}`, and hence the bound is $`q \cdot 2^{-164.8}`
({bpref "bridge_fips203_correctness"}[]). No proof of this hypothesis exists yet
({ref "open-work"}[Open work]). {bpref "bridge_real_correctness"}[] gives the same bound for a real generator that meets the assumption {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`].

The theorem rests on two axioms about external Rust functions and on Lean specifications of
libcrux ML-KEM ({ref "assumptions"}[Assumptions and limits]).

::: bridgeOverviewFigure
:::

# Names
%%%
tag := "names"
%%%

The proof uses three state machines and three SCKA schemes. An *SCKA scheme* is the interface of
secure-messaging for a continuous key agreement: an initial state for each party, a probabilistic
`send` and a `recv`.

:::table +header (align := left)
*
  * Name
  * Lean declaration
  * Definition
  * Repository
*
  * {bpref "bridge_code_machine"}[The extracted code]
  * [`spqr.v1.chunked.states.States`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/SrcTranslated/Types.lean#L962)
  * The Charon and Aeneas translation of `States` in [`src/v1/chunked/states.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/src/v1/chunked/states.rs). Deterministic:
    `send` takes an RNG as an argument.
  * SparsePostQuantumRatchet-verify
*
  * {bpref "bridge_braid_model"}[`BraidModel`]
  * [`BraidModel.State`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/Spqr/Specs/Braid/StateMachine/Model.lean#L114)
  * An abstract machine that follows ML-KEM Braid §2.5,
    [$`\mathit{AbstractBraid}_P`](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-abstract_braid--statement) in the spqr-blueprint. `send`
    takes the random bytes as an argument.
  * SparsePostQuantumRatchet-verify
*
  * {ref "model-chunked"}[`SPQR.Chunked`]
  * [`SPQR.Chunked.PartyState`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Chunked.lean#L138),
    [`SPQR.scheme`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Construction.lean#L128)
  * secure-messaging's model, with typed keys and ciphertexts. `send` is probabilistic.
  * secure-messaging
*
  * {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`]
  * [`SpqrBridge.codeScheme`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/a11cb6b3f7b89e2289a5143c7376e75a8c8e48b0/SpqrBridge/Adapter.lean#L362)
  * The extracted code as an SCKA scheme. Each request for random bytes gets uniform bytes.
  * SpqrBridge
*
  * {bpref "bridge_real_scheme"}[$`\mathsf{realScheme}`]
  * [`SpqrBridge.realScheme`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/a11cb6b3f7b89e2289a5143c7376e75a8c8e48b0/SpqrBridge/IdealRng.lean#L268)
  * The extracted code as an SCKA scheme with a real RNG.
  * SpqrBridge
:::

In the later chapters, *the code* means the extracted code. The proof trusts the step from the
Rust code to the extracted code.

# Proof outline

The proof relates the code to {ref "model-chunked"}[`SPQR.Chunked`] in two steps, and then transfers the bound along the
composed relation.

1. *The code and {bpref "bridge_braid_model"}[`BraidModel`].* SparsePostQuantumRatchet-verify proves that the code
   [refines](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-main_theorem--statement) `BraidModel`. The transfer needs three more facts, {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`]: below the epoch
   $`2^{64} - 1`, a reachable send succeeds, it uses the bytes of the RNG, and the code accepts
   every message of its run that `BraidModel` accepts. Theorems of SparsePostQuantumRatchet-verify,
   with lemmas of this repository, prove them.
2. *`BraidModel` and `SPQR.Chunked`.* SpqrBridge relates `BraidModel` to `SPQR.Chunked` for every
   transition. The composition is a relation {bpref "bridge_ra"}[$`R_A`] between code states and secure-messaging states.
3. *The bound.* secure-messaging proves its bound with an invariant and a potential. SpqrBridge
   builds a potential for the game of the code from that potential, and shows that it meets the
   same premises while the run stays within a budget of sends.

The chapters {ref "result"}[The result] and {ref "assumptions"}[Assumptions and limits] state the
theorems and their assumptions. The next six chapters state the definitions and theorems of each
step. The Lean code holds the proofs.
The appendices discuss the design and the open work.

{blueprint_graph}

{blueprint_summary}

{include 0 SpqrBridgeDocs.Chapters.Result}

{include 0 SpqrBridgeDocs.Chapters.Assumptions}

{include 0 SpqrBridgeDocs.Chapters.Models}

{include 0 SpqrBridgeDocs.Chapters.SMProof}

{include 0 SpqrBridgeDocs.Chapters.Randomness}

{include 0 SpqrBridgeDocs.Chapters.Relation}

{include 0 SpqrBridgeDocs.Chapters.Transfer}

{include 0 SpqrBridgeDocs.Chapters.CodeFacts}

{include 0 SpqrBridgeDocs.Chapters.Design}

{include 0 SpqrBridgeDocs.Chapters.OpenWork}

{blueprint_bibliography}
