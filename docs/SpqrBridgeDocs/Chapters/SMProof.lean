import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessaging.SCKA.SPQR.Correctness

/-! # Blueprint chapter: the correctness proof of secure-messaging -/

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

#doc (Manual) "The correctness bound of secure-messaging" =>
%%%
tag := "sm-proof"
%%%

*References:*

- {Informal.citet SCKA25}[]
- {Informal.citet MLKEM_Braid}[]

This chapter states the result of secure-messaging that SpqrBridge transfers, and the theorem
that derives it from an invariant and a potential. The full statements are in the
[secure-messaging blueprint](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/).

:::group "sm_results"
The definitions and theorems of secure-messaging that the bridge uses.
:::

# Correctness

The correctness game [`SCKAScheme.correctnessExp`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/Defs.lean#L804) is the node
[`scka_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SCKA-Definitions/#--informal-preview-scka_correctness--statement)
of secure-messaging, §3.1 of {Informal.citet SCKA25}[]. $`\mathsf{SendQueryBound}(\adv, q)` holds if the
adversary makes at most $`q` send queries, counted over both parties. The *correctness error* of a
scheme $`S` against $`\adv` is $`1 - \Pr\bigl[\Exp{\textsf{cor}}{S}(\adv) = 1\bigr]`.

# The potential method

Correctness is a property of a run: the two keys of an epoch come from calls of different
parties, with any number of queries between them. Therefore, the proof needs an invariant on both party
states.

:::defTitle "sm_potential_method" "Correctness from an invariant and a potential"
:::

::::theorem "sm_potential_method" (parent := "sm_results") (lean := "SCKAScheme.correctness_error_le_of_potential")
Let $`S` be an SCKA scheme. Let $`\mathit{Inv}` be a predicate on game states, indexed by the
initial key, and let $`V` be a function from game states to $`[0, \infty]`, the *potential*.
Assume that:

* $`V(s) \ge 1` for every game state $`s` whose flag is `false`,
* every initial game state satisfies $`\mathit{Inv}` and has $`V = 0`,
* every query keeps $`\mathit{Inv}`,
* for every state $`s` that satisfies $`\mathit{Inv}`, the expected potential after a query is
  at most $`V(s) + \varepsilon` for a send query, and at most $`V(s)` for every other query.

Then every adversary with at most $`q` send queries has correctness error at most
$`q\varepsilon`.
::::

# SPQR

A stream decoder is *sound*
([`erasure_code_streaming`](https://beneficial-ai-foundation.github.io/secure-messaging/Erasure-Codes/Erasure-Code-Payloads-and-Streaming/#--informal-preview-erasure_code_streaming--statement),
`StreamDecoder.Sound`) if, on chunks of a payload $`p`, it decodes nothing or $`p`. This is a
safety property: a decoder that never decodes is sound.

[`spqr_protocol_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_protocol_correctness--statement)
([`SPQR.correctness_error_le`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Correctness.lean#L197)) proves the bound $`q\varepsilon` for $`\mathsf{SPQR.scheme}\ P\ \mathit{auth}\ \mathsf{sampleInitKey}`
with sound stream decoders. Here $`\varepsilon` is the correctness error of the KEM of the
parameters $`P`. It applies {bpref "sm_potential_method"}[] with the invariant
[$`\mathsf{CorrectnessInv}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/MLKEMBraid/Correctness/Invariant.lean#L270), the extra invariant [$`\mathsf{Ct1AckInv}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Correctness/Relation.lean#L133), and the potential [$`\mathsf{failurePotential}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/MLKEMBraid/Correctness/Risk.lean#L84).
$`\mathsf{CorrectnessInv}` and $`\mathsf{failurePotential}` come from the proof of
[`mlkem_braid_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/ML-KEM-Braid/#--informal-preview-mlkem_braid_correctness--statement)
for ML-KEM Braid.

SpqrBridge uses this invariant and this potential, not the theorem itself. The chapter
{ref "transfer"}[Transfer of the bound] carries them over to the game of the code.
