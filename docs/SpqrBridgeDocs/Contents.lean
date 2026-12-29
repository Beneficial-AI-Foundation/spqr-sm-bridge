import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridgeDocs.Chapters.Result
import SpqrBridgeDocs.Chapters.Proof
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
for {ref "models"}[`SPQR.Chunked`], its own Lean model of the protocol. SpqrBridge transfers this bound to the
*extracted code*: the Lean translation, by Charon and Aeneas, of the state machine of the Rust
crate [SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet) v1.6.0.
[SparsePostQuantumRatchet-verify](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify)
produces and verifies this translation, and its
[blueprint](https://beneficial-ai-foundation.github.io/spqr-blueprint/) states the results. The source is on
[GitHub](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge).

*Main result* ({bpref "bridge_code_correctness"}[]). Let $`\adv` be an SCKA correctness
adversary that makes at most $`q` send queries, with $`q + 2 < 2^{64}`. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where $`\mathsf{codeScheme}` ({bpref "bridge_code_scheme"}[]) is {ref "models"}[`States`] as an SCKA scheme with an ideal
random number generator (RNG).
[`States`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Types.lean#L962) is the Lean translation of the Rust state machine, which SparsePostQuantumRatchet-verify
produces with Charon and Aeneas. $`\varepsilon` is the
correctness error of the code's specification of ML-KEM-768. Under the hypothesis
[$`\mathsf{CoefficientFailureBound}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/KEM/MLKEM/Correctness/NoiseModel.lean#L206), $`\varepsilon \le 2^{-164.8}`, and hence the bound is $`q \cdot 2^{-164.8}`
({bpref "bridge_fips203_correctness"}[]). No proof of this hypothesis exists yet
({ref "open-work"}[Open work]). {bpref "bridge_rng_correctness"}[] gives the same bound for a generator that meets the assumption {bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`].

The theorem rests on two axioms about external Rust functions and on Lean specifications of
libcrux ML-KEM ({ref "assumptions"}[Assumptions and limits]).

The map shows the plan of the proof. {ref "proof"}[Chapter 3] walks through it.
In the figures of this manual, orange marks the Rust code and the objects built from it, blue
marks a model or a scheme built on a model, and green marks a theorem or a proved relation. A small
grey line at the bottom of a box names the project that provides it. A box without this line
belongs to this repository.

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
  * {ref "models"}[The extracted code]
  * [`spqr.v1.chunked.states.States`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Types.lean#L962)
  * The Charon and Aeneas translation of `States` in [`src/v1/chunked/states.rs`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/src/v1/chunked/states.rs). Deterministic:
    `send` takes an RNG as an argument.
  * SparsePostQuantumRatchet-verify
*
  * {ref "models"}[`BraidModel`]
  * [`BraidModel.State`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/Spqr/Specs/Braid/StateMachine/Model.lean#L114)
  * An [abstract machine](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-abstract_braid--statement) that follows ML-KEM Braid §2.5. `send` takes the random bytes as
    an argument.
  * SparsePostQuantumRatchet-verify
*
  * {ref "models"}[`SPQR.Chunked`]
  * [`SPQR.Chunked.PartyState`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Chunked.lean#L138),
    [`SPQR.scheme`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Construction.lean#L128)
  * secure-messaging's model, with typed keys and ciphertexts. `send` is probabilistic.
  * secure-messaging
*
  * {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`]
  * [`SpqrBridge.codeScheme`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L368)
  * The extracted code as an SCKA scheme. Each request for random bytes gets uniform bytes.
  * SpqrBridge
*
  * {bpref "bridge_code_params"}[$`\mathsf{smScheme}`]
  * [`SpqrBridge.smScheme`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L219)
  * `SPQR.scheme` over the parameters of the code. Each send samples its own coins.
  * SpqrBridge
*
  * {bpref "bridge_rng_scheme"}[$`\mathsf{rngScheme}`]
  * [`SpqrBridge.rngScheme`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Rng/IdealRng.lean#L269)
  * The extracted code as an SCKA scheme, run with a generator.
  * SpqrBridge
:::

In the later chapters, *the code* means the extracted code. The proof trusts the step from the
Rust code to the extracted code.

{blueprint_graph}

{blueprint_summary}

{include 0 SpqrBridgeDocs.Chapters.Result}

{include 0 SpqrBridgeDocs.Chapters.Proof}

{include 0 SpqrBridgeDocs.Chapters.Design}

{include 0 SpqrBridgeDocs.Chapters.OpenWork}

{blueprint_bibliography}
