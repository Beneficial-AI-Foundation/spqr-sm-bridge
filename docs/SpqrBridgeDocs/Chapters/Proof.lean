import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridgeDocs.Chapters.Result
import SpqrBridgeDocs.Chapters.Models
import SpqrBridgeDocs.Chapters.SMProof
import SpqrBridgeDocs.Chapters.ErasureCode
import SpqrBridgeDocs.Chapters.CodeFacts
import SpqrBridgeDocs.Chapters.Relation
import SpqrBridgeDocs.Chapters.RngScheme

/-! # Blueprint chapter: the proof -/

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

#doc (Manual) "The proof skeleton" =>
%%%
tag := "proof"
%%%


The figure below is a map of the proof. Its labels name the section that supplies each piece.

::: bridgeOverviewFigure
:::

{bpref "bridge_code_correctness"}[] is about
[$`\mathsf{codeScheme}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L368),
whose send and receive run the extracted Rust code. The correctness proof of secure-messaging is
about [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Chunked.lean#L100), a hand-written model with other states. The bridge
runs this model with the primitives of the code: the KEM $`\mathsf{codeKem}`, the erasure codes and
decoders, the KDF and the MACs. The result is the scheme
{bpref "bridge_code_params"}[$`\mathsf{smScheme}`], which is
[`SPQR.scheme`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Construction.lean#L128) of secure-messaging over these parameters
({ref "relation"}[section 3.5]). Both schemes use $`\mathsf{codeKem}`, so the same KEM error
$`\varepsilon` appears in both bounds.

The proof has two steps.

1. *Prove the obligations.* SparsePostQuantumRatchet-verify proves that the code
   [refines](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-main_theorem--statement)
   [`BraidModel`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/Spqr/Specs/Braid/StateMachine/Model.lean#L30), and {ref "relation"}[section 3.5] relates `BraidModel` to `SPQR.Chunked`. The
   composition is the relation {bpref "bridge_ra"}[$`R_A`] of party states, and
   {bpref "bridge_rm"}[$`R_M`] relates the messages. `BraidModel` has no scheme. It occurs only
   inside $`R_A`. Refinement alone does not say that a send of the code succeeds, or which random
   bytes it uses. The facts {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`] of
   {ref "code-facts"}[section 3.4] add this, and the epoch bound of {ref "relation"}[section 3.5]
   shows that the epochs fit in `u64`. With them, {bpref "bridge_code_obligations"}[] shows: from
   related game states that the two games can reach, within the send budget $`2^{64} - 2`, the two
   sends can be coupled, and the code accepts each recorded message whose counterpart the model
   accepts. After each query, the two games are related again, or the game of the model already
   failed.
2. *Apply the transfer.* The {bpref "bridge_budgeted_transfer"}[budgeted transfer] of
   secure-messaging ({ref "sm-inputs"}[section 3.2]) needs these obligations and sound decoders,
   which {bpref "bridge_decoder_sound"}[] gives ({ref "erasure-code"}[section 3.3]). It reuses the
   potential argument behind the correctness proof of `SPQR.Chunked`, and gives the bound
   $`q\varepsilon` for $`\mathsf{codeScheme}`. The premise $`q + 2 < 2^{64}` gives
   $`q \le 2^{64} - 2`.

The figure shows which section supplies each argument of the transfer.

::: bridgeResultPremisesFigure
:::

The Lean proof of {bpref "bridge_fips203_correctness"}[] is short. {bpref "bridge_code_correctness"}[] gives the bound $`q\varepsilon`. Under the hypothesis,
`codeKem_correctnessError_le_fips203` gives $`\varepsilon \le 2^{-164.8}`.

Section 3.1 describes the three machines, and sections 3.2 to 3.5 supply the pieces of the map.
Section 3.6 explains how the Lean code proves {bpref "bridge_rng_correctness"}[], the bound for a
generator that meets {bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`].

A green frame marks the main theorems: the theorems of {ref "correctness-bounds"}[section 2.2] and,
in each section of this chapter that has theorems, the theorems that the section exists to prove.
The other theorems are steps toward them. Sections 3.1 and 3.2 state no theorems of their own.

{include 1 SpqrBridgeDocs.Chapters.Models}

{include 1 SpqrBridgeDocs.Chapters.SMProof}

{include 1 SpqrBridgeDocs.Chapters.ErasureCode}

{include 1 SpqrBridgeDocs.Chapters.CodeFacts}

{include 1 SpqrBridgeDocs.Chapters.Relation}

{include 1 SpqrBridgeDocs.Chapters.RngScheme}
