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

This chapter states the result of secure-messaging that SpqrBridge transfers, and the method of
its proof. SpqrBridge reuses the invariant and the one-step bounds of that proof. The full
statements are in the
[secure-messaging blueprint](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/).

:::group "sm_results"
The definitions and theorems of secure-messaging that the bridge uses.
:::

# Correctness

The correctness game `SCKAScheme.correctnessExp` is the node
[`scka_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SCKA-Definitions/#--informal-preview-scka_correctness--statement)
of secure-messaging, Def. 3.1 of {Informal.citet SCKA25}[]. `SendQueryBound adv q` holds if the
adversary makes at most $`q` send queries, counted over both parties. The *correctness error* of a
scheme $`S` against $`\adv` is $`1 - \Pr\bigl[\Exp{\textsf{cor}}{S}(\adv) = 1\bigr]`.

# The potential method

Correctness is a property of a run: the two keys of an epoch come from calls of different
parties, with any number of queries between them. So the proof needs an invariant on both party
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

# ML-KEM Braid

:::defTitle "sm_braid_invariant" "The correctness invariant of ML-KEM Braid"
:::

::::definition "sm_braid_invariant" (parent := "sm_results") (lean := "Braid.CorrectnessInv, Braid.TranscriptConsistent")
`CorrectnessInv ik s` holds if the flag of $`s` is `false`, or if a transcript $`T` exists
such that `TranscriptConsistent ik T s`. For each epoch, $`T` records the key pair and the
first stage of the encapsulation that the run sampled.

* Both party states agree with $`T`: each holds the parts of the key pair and of the
  ciphertext that its state names.
* Every chunk in a recorded message belongs to a payload that $`T` defines.
* Both key tables agree with $`T`, so the keys of a completed epoch are equal.

$`T` exists only in the proof. Through $`T`, the invariant says that each party encapsulates to
the key pair in the state of the other party.
::::

:::defTitle "sm_failure_potential" "The failure potential of ML-KEM Braid"
:::

::::definition "sm_failure_potential" (parent := "sm_results") (lean := "Braid.failurePotential") (uses := "sm_braid_invariant")
`failurePotential s` is 1 if the flag of $`s` is `false`. Otherwise it is 0 if the two parties
are in different epochs. In the same epoch, it depends on the states of the two parties:

* in some states after key generation and before the encapsulation, it is the probability that
  the key pair of the generator fails to decapsulate,
* in some states after the encapsulation, if the encapsulator recorded an epoch key, it is 0 if
  decapsulation and key derivation give that key, and 1 otherwise,
* in all other cases, for example before key generation, it is 0.

On a state that satisfies `CorrectnessInv`, a send raises the expected potential by at most
$`\varepsilon`, the correctness error of the KEM.
::::

A stream decoder is *sound*
([`erasure_code_streaming`](https://beneficial-ai-foundation.github.io/secure-messaging/Erasure-Codes/Erasure-Code-Payloads-and-Streaming/#--informal-preview-erasure_code_streaming--statement),
`StreamDecoder.Sound`) if, on chunks of a payload $`p`, it decodes nothing or $`p`. This is a
safety property: a decoder that never decodes is sound.

[`mlkem_braid_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/ML-KEM-Braid/#--informal-preview-mlkem_braid_correctness--statement)
(`Braid.correctness_error_le`) proves the bound $`q\varepsilon` for ML-KEM Braid with sound
stream decoders, by {bpref "sm_potential_method"}[] with `CorrectnessInv` and `failurePotential`.

# SPQR

[`spqr_protocol_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_protocol_correctness--statement)
(`SPQR.correctness_error_le`) proves the same bound for `SPQR.scheme P auth sampleInitKey`. It
translates each game state to an ML-KEM Braid game state and reuses the invariant and the
potential. For the deviation `ct1AckAccepted`, it adds the invariant `Ct1AckInv`. For
`lateEkChunk`, it treats a late `Ek` chunk as an acknowledging chunk.

SpqrBridge uses the parts of this proof, not the theorem: the invariant `CorrectnessInv` with
`Ct1AckInv`, the potential `failurePotential`, and the one-step facts. The chapter
{ref "transfer"}[Transfer of the bound] applies them to the game of the code.
