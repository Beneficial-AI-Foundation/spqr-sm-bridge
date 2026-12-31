import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessaging.SCKA.SPQR.Correctness.Transfer

/-! # Blueprint chapter: what the bridge takes from secure-messaging -/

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

#doc (Manual) "What the bridge takes from secure-messaging" =>
%%%
tag := "sm-inputs"
%%%

*References:*

- {Informal.citet SCKA25}[]
- {Informal.citet MLKEM_Braid}[]

This section supplies the right end of the bottom row of the {ref "proof"}[map].

[secure-messaging](https://github.com/Beneficial-AI-Foundation/secure-messaging) proves the
correctness bound $`q\varepsilon` for
[$`\mathsf{SPQR.scheme}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Construction.lean#L128)
([`spqr_protocol_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_protocol_correctness--statement)).
The bridge does not apply this bound. A bound alone says nothing about another scheme. The bridge
applies a transfer rule of secure-messaging that reuses the argument behind the bound, a
[potential](https://beneficial-ai-foundation.github.io/secure-messaging/Proof-Appendix/Potentials-and-Transfer/#--informal-preview-potential--statement). The rule
([transfer by coupling](https://beneficial-ai-foundation.github.io/secure-messaging/Proof-Appendix/Potentials-and-Transfer/#--informal-preview-potential_transfer--statement), applied to
[SCKA correctness](https://beneficial-ai-foundation.github.io/secure-messaging/Proof-Appendix/Potentials-and-Transfer/#--informal-preview-scka_correctness_potentials--statement) in the
[proof appendix](https://beneficial-ai-foundation.github.io/secure-messaging/Proof-Appendix/Potentials-and-Transfer/) of secure-messaging) carries the potential to a scheme whose steps can be
coupled with the steps of $`\mathsf{SPQR.scheme}`. The bridge never constructs an adversary
against $`\mathsf{SPQR.scheme}`, and the potential stays inside secure-messaging.

The {ref "correctness-game"}[correctness game] and the correctness error are defined in section 2.1.
In this section, $`S_1` and $`S_2` are SCKA schemes with the same type of epoch keys. Their
types of initial keys can differ.

:::group "bridge_sm_inputs"
The transfer rule of secure-messaging.
:::

:::defTitle "bridge_game_rel" "Related game states"
:::

::::definition "bridge_game_rel" (parent := "bridge_sm_inputs") (lean := "SCKAScheme.GameRel")
Let $`R_A` and $`R_B` relate the party states of $`S_1` and $`S_2`, and let $`R_M` relate
their messages. [$`\mathsf{GameRel}\ R_A\ R_B\ R_M\ s_1\ s_2`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Correctness/Transfer.lean#L43) holds for game states
$`s_1` and $`s_2` if:

* $`R_A` relates the states of party A, and $`R_B` relates the states of party B,
* $`R_M` relates the recorded messages, and their send epochs are equal,
* the key tables, the counters, the current epochs and the correctness flag are equal.

We write $`s_1 \sim s_2`.
::::

:::defTitle "bridge_step_rels" "Related results of one step"
:::

::::definition "bridge_step_rels" (parent := "bridge_sm_inputs") (lean := "SCKAScheme.SendRel, SCKAScheme.RecvRel")
[$`\mathsf{SendRel}\ R\ R_M\ r_1\ r_2`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Correctness/Transfer.lean#L63) holds if both sends refuse, or both succeed with
the same key and epoch, messages related by $`R_M`, and next states related by $`R`.

[$`\mathsf{RecvRel}\ R\ r_1\ r_2`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Correctness/Transfer.lean#L74) holds if the receive of $`S_2` refuses, or if both
receives succeed with the same key and epoch and next states related by $`R`. A refusal of
$`S_2` allows any result of $`S_1`, because it already fails the game of $`S_2`.
::::

:::defTitle "bridge_budgeted_obligations" "Budgeted transfer obligations"
:::

::::definition "bridge_budgeted_obligations" (parent := "bridge_sm_inputs") (lean := "SCKAScheme.BudgetedTransferObligations, SCKAScheme.Reachable") (uses := "bridge_game_rel, bridge_step_rels")
Let $`\mathit{budget}` bound the number of sends. A game state of a scheme is *reachable* if it is
a possible initial game state, or a possible result of one query of the correctness game from a
reachable game state.
[$`\mathsf{BudgetedTransferObligations}\ S_1\ S_2\ R_A\ R_B\ R_M\ \mathit{budget}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Correctness/Transfer.lean#L185)
holds if:

* *init*: for every initial key in the support of the key generator of $`S_1` and every pair of
  initial party states that it can give, some initial key in the support of the key generator of
  $`S_2` can give a pair of initial party states related by $`R_A` and $`R_B`.
* *send*: for $`s_1 \sim s_2`, where $`s_1` is reachable in the game of $`S_1` and $`s_2` in the
  game of $`S_2`, with the flag of $`s_1` true and
  $`n_A + n_B < \mathit{budget}`, a coupling of the two sends satisfies
  {bpref "bridge_step_rels"}[$`\mathsf{SendRel}`].
* *recv*: under the same premises with $`n_A + n_B \le \mathit{budget}`, on recorded messages
  with the same index and send epoch, related by $`R_M`, the receives satisfy
  {bpref "bridge_step_rels"}[$`\mathsf{RecvRel}`].
::::

:::defTitle "bridge_budgeted_transfer" "Budgeted transfer of the SPQR bound"
:::

::::theorem "bridge_budgeted_transfer" (parent := "bridge_sm_inputs") (lean := "SPQR.correctness_error_le_of_budgeted_transfer, SCKAScheme.correctness_error_le_of_budgeted_transfer") (uses := "bridge_budgeted_obligations")
Let $`\Pi = \mathsf{SPQR.scheme}\ P\ \mathit{auth}\ \mathsf{sampleInitKey}`, and let
$`\varepsilon` be the correctness error of the KEM of $`P`. Assume that the four stream decoders of
$`P` are sound, and that $`S_1` meets
{bpref "bridge_budgeted_obligations"}[$`\mathsf{BudgetedTransferObligations}`] against $`\Pi`
with $`\mathit{budget}`. Then every adversary against $`S_1` with at most
$`q \le \mathit{budget}` send queries has correctness error at most $`q\varepsilon`.
::::

The theorem assumes that the stream decoders of $`P` are *sound*
([`erasure_code_streaming`](https://beneficial-ai-foundation.github.io/secure-messaging/Erasure-Codes/Erasure-Code-Payloads-and-Streaming/#--informal-preview-erasure_code_streaming--statement)):
on chunks of a payload $`p`, a sound decoder decodes nothing or $`p`. A decoder that never
decodes is sound. {bpref "bridge_decoder_sound"}[] proves this for the decoders of the code
({ref "erasure-code"}[section 3.3]).
