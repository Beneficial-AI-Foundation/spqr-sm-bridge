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
import SpqrBridgeDocs.Chapters.Transfer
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


The figure below is a map of the proof. Read its bottom row from right to left. secure-messaging proves the bound
$`q\varepsilon` for $`\mathsf{smScheme}`, and {bpref "bridge_code_correctness"}[] states the same
bound for [$`\mathsf{codeScheme}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/Adapter.lean#L368). The budgeted transfer carries the bound from the right to the
left. The two rows above give what the transfer needs. Each label names the section that supplies
it.

::: bridgeOverviewFigure
:::

The map has a second scheme next to $`\mathsf{codeScheme}`:
{bpref "bridge_code_params"}[$`\mathsf{smScheme}`]. This repository defines it as the scheme
[`SPQR.scheme`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Construction.lean#L128) of secure-messaging with the parameters of the code: the KEM $`\mathsf{codeKem}`,
the erasure codes and decoders of the code, its KDF and its MACs ({ref "relation"}[section 3.5]).
So $`\mathsf{smScheme}` runs the hand-written model [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Chunked.lean#L100) with the primitives of the code.

{bpref "bridge_code_correctness"}[] does not mention $`\mathsf{smScheme}`, but the proof needs it.
The potential method needs an invariant and a potential on game states. It also needs lemmas that
every query keeps the invariant and raises the expected potential by at most $`\varepsilon`.
secure-messaging proves these facts for the states of `SPQR.Chunked`. The states of
$`\mathsf{codeScheme}` are the extracted Rust structures, so the facts do not apply to them.
The bridge does not prove them again for the Rust states. It relates each state of the code to
states of `SPQR.Chunked`, shows that related states take the same steps, and carries the potential
along the relation. Both schemes use $`\mathsf{codeKem}`. Therefore, with the same random bytes, a
send gives the same key in both schemes, and $`\varepsilon` is the same error on both sides.

The proof has three steps.

1. *Borrow a bound.* secure-messaging bounds the correctness error of $`\mathsf{smScheme}` by
   $`q\varepsilon` with an invariant and a potential ({ref "sm-inputs"}[section 3.2]). Its lemmas assume sound stream decoders, and
   {bpref "bridge_decoder_sound"}[] shows that the four decoders of $`\mathsf{codeParams}` are
   sound ({ref "erasure-code"}[section 3.3]).
2. *Relate the two games.* SparsePostQuantumRatchet-verify proves that the code
   [refines](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-main_theorem--statement)
   [`BraidModel`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/Model.lean#L30), and {ref "relation"}[section 3.5] relates `BraidModel` to `SPQR.Chunked` by
   [`ChunkedRel`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Relation/ChunkedRel.lean#L93). The composition of the two relations is the relation
   {bpref "bridge_ra"}[$`R_A`] of party states, and {bpref "bridge_rm"}[$`R_M`] relates the
   messages. `BraidModel` has no scheme. It occurs only inside $`R_A`. Assume
   $`\mathsf{BridgeObligations}`, and take states related by $`R_A` on a reachable run, whose
   epoch, or the epoch of the received message, can grow by one. Then the two sends agree, and the code accepts every message that the other party sent
   in the run and that is related by $`R_M` to a message that `SPQR.Chunked` accepts
   ({ref "step-theorems"}[the step theorems] of section 3.5, which opens with a map of its pieces).
   {bpref "bridge_code_obligations"}[] shows that $`\mathsf{codeScheme}` meets the budgeted
   obligations against $`\mathsf{smScheme}`, with the budget $`2^{64} - 2`. It combines the step
   theorems, the facts {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`] of
   {ref "code-facts"}[section 3.4] and the epoch bound of {ref "transfer"}[section 3.6].
3. *Transfer.* The {bpref "bridge_budgeted_transfer"}[budgeted transfer] of section 3.6 lifts
   $`R_A` and $`R_M` to the relation {bpref "bridge_game_rel"}[$`\mathsf{GameRel}`] of game
   states. It takes the invariant and the potential of step 1 and the obligations of step 2, and
   it gives the bound $`q\varepsilon` for $`\mathsf{codeScheme}`.

In detail, {bpref "bridge_code_correctness"}[] is the
{bpref "bridge_budgeted_transfer"}[budgeted transfer] with these arguments:

* $`S_1` is $`\mathsf{codeScheme}(\mathsf{sampleInitKey})`, and $`S_2` is
  $`\mathsf{smScheme}(\mathsf{sampleInitKey})`.
* $`\mathit{Inv}_2` and $`V_2` are the invariant and the potential of secure-messaging
  ({ref "sm-inputs"}[section 3.2]).
* $`\varepsilon` is the correctness error of {bpref "bridge_code_kem"}[$`\mathsf{codeKem}`].
* $`\mathit{Inv}_1` is {bpref "bridge_code_game_inv"}[$`\mathsf{CodeGameInv}`].
* $`R_A` and $`R_B` are both {bpref "bridge_ra"}[$`R_A`], and $`R_M` is {bpref "bridge_rm"}[$`R_M`].
* $`\mathit{budget}` is $`2^{64} - 2`.

Premises 1 and 2 on $`\mathit{Inv}_2` and $`V_2` are short lemmas of this repository
([`spqr_potential_ge_one`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Transfer/PotentialTransferSPQR.lean#L52) and [`spqr_potential_init`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Transfer/PotentialTransferSPQR.lean#L60)). The lemmas of
secure-messaging prove premises 3 and 4. They need the sound decoders of section 3.3. {bpref "bridge_code_obligations"}[] proves premise 5. The
premise $`q + 2 < 2^{64}` of {bpref "bridge_code_correctness"}[] gives $`q < \mathit{budget}`.
The figure shows which section supplies each argument.

::: bridgeResultPremisesFigure
:::

The proof of {bpref "bridge_code_kem_error"}[] does not use the transfer. It writes both
correctness experiments as one experiment on three independent uniform draws of 32 bytes. On
every draw, if K-PKE decryption with $`\mathsf{specPrims}` recovers the message, then
decapsulation in $`\mathsf{codeKem}` succeeds. So the failure event of $`\mathsf{codeKem}` is
contained in the failure event of K-PKE, and its probability is at most the K-PKE error.

Section 3.1 describes the three machines. Sections 3.2 to 3.6 supply the pieces of the map. Each
section uses only the sections before it, with one exception: the step theorems of section 3.5 use
the relations {bpref "bridge_step_rels"}[$`\mathsf{SendRel}` and $`\mathsf{RecvRel}`] of
section 3.6. Section 3.7 explains how the Lean code
proves {bpref "bridge_rng_correctness"}[], the bound for a generator that meets
{bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`]. The Lean code holds all the proofs.

A green frame marks the main theorems: the theorems of {ref "correctness-bounds"}[section 2.2] and,
in each section of this chapter that has theorems, the theorems that the section exists to prove.
The other theorems are steps toward them. Sections 3.1 and 3.2 state no theorems of their own.

{include 1 SpqrBridgeDocs.Chapters.Models}

{include 1 SpqrBridgeDocs.Chapters.SMProof}

{include 1 SpqrBridgeDocs.Chapters.ErasureCode}

{include 1 SpqrBridgeDocs.Chapters.CodeFacts}

{include 1 SpqrBridgeDocs.Chapters.Relation}

{include 1 SpqrBridgeDocs.Chapters.Transfer}

{include 1 SpqrBridgeDocs.Chapters.RngScheme}
