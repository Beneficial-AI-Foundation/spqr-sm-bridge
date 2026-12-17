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

This chapter states the result of secure-messaging that the bridge moves to the code, and the
method of its proof. The bridge reuses the invariant and the one-step bounds of that proof. It
does not prove them again. The full statements are in the
[secure-messaging blueprint](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/).

:::group "sm_results"
The definitions and theorems of secure-messaging that the bridge uses.
:::

# Correctness

Two parties, $`\A` and $`\B`, call `send` and `recv` to exchange messages. Some calls output a
key $`(e, k)` for an epoch $`e`. The network can drop, delay, reorder or replay messages. Both
parties are honest. An SCKA scheme is correct if:

* every message that the other party sent is accepted,
* $`\A` and $`\B` output the same key for each epoch,
* each party outputs one key for each epoch, for the epochs $`1, 2, 3, \ldots` in order.

:::defTitle "sm_correctness_game" "SCKA correctness game"
:::

::::definition "sm_correctness_game" (parent := "sm_results") (lean := "SCKAScheme.correctnessExp, SCKAScheme.SendQueryBound")
The game `correctnessExp S adv` is Def. 3.1 of {Informal.citet SCKA25}[]. The adversary
$`\adv` plays the network. It asks either party to send, and it delivers recorded messages to
either party, unmodified, in any order and with replay. It does not inject messages.

The game keeps a flag `correct`. An assertion that fails sets the flag to `false`. The
assertions are: monotonic, matching and unique epochs, consistent keys, and a known prefix.
The game returns the flag.

`SendQueryBound adv q` holds if $`\adv` makes at most $`q` send queries, counted over both
parties. The *correctness error* of $`S` against $`\adv` is
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{S}(\adv) = 1\bigr].`
::::

# The potential method

ML-KEM Braid correctness is a property of a run, not of one call. The two keys of an epoch come
from calls of different parties, with any number of queries between them. Only the party states
carry the secret key and the ciphertext from one call to the next. So the proof needs a fact
about both states that every query keeps: an invariant.

:::defTitle "sm_potential_method" "Correctness from an invariant and a potential"
:::

::::theorem "sm_potential_method" (parent := "sm_results") (lean := "SCKAScheme.correctness_error_le_of_potential") (uses := "sm_correctness_game")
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

:::proof "sm_potential_method"
By induction on the run, the expected potential after the run is at most $`q\varepsilon`. A run
that ends with the flag `false` has potential at least 1. So the probability of that event is
at most the expected potential.
:::

# ML-KEM Braid

:::defTitle "sm_braid_invariant" "The correctness invariant of ML-KEM Braid"
:::

::::definition "sm_braid_invariant" (parent := "sm_results") (lean := "Braid.CorrectnessInv, Braid.TranscriptConsistent")
`CorrectnessInv ik s` holds if the flag of $`s` is `false`, or if a transcript $`T` exists
such that `TranscriptConsistent ik T s`. For each epoch, $`T` records the key pair and the
first stage of the encapsulation that the run sampled.

* Both party states agree with $`T`: each holds the parts of the key pair and of the
  ciphertext that its state names.
* The recorded messages carry chunks of the payloads that $`T` defines.
* Both key tables are read from $`T`, so the keys of a completed epoch are equal.

$`T` exists only in the proof. A fact about one call cannot say "this ciphertext was made for
the key pair in the other party's state". The invariant says it, through $`T`.
::::

:::defTitle "sm_failure_potential" "The failure potential of ML-KEM Braid"
:::

::::definition "sm_failure_potential" (parent := "sm_results") (lean := "Braid.failurePotential") (uses := "sm_braid_invariant")
`failurePotential s` is 1 if the flag of $`s` is `false`. If not, it is the probability that
the epochs that the two states already carry fail to decapsulate. It reads both party states,
because no single call holds the secret key and the ciphertext together. A send raises the
expected potential by at most $`\varepsilon`, the correctness error of the KEM.
::::

:::defTitle "sm_stream_decoder_sound" "Sound stream decoder"
:::

::::definition "sm_stream_decoder_sound" (parent := "sm_results") (lean := "ErasureCodePayload.Streaming.StreamDecoder, ErasureCodePayload.Streaming.StreamDecoder.Sound")
A stream decoder for an erasure-coded payload scheme `ecp` receives chunks one at a time. It is
*sound* if, for every payload $`p` and every nonempty list of chunk counters, the decoder that
receives the chunks of $`p` at those counters decodes nothing or $`p`.

The law is a safety property only. A decoder that never decodes is sound too. So the law says
nothing about progress.
::::

:::defTitle "sm_braid_correctness" "Correctness of ML-KEM Braid"
:::

::::theorem "sm_braid_correctness" (parent := "sm_results") (lean := "Braid.correctness_error_le") (uses := "sm_potential_method, sm_braid_invariant, sm_failure_potential, sm_stream_decoder_sound")
Let the KEM of ML-KEM Braid have correctness error at most $`\varepsilon`, and let its four
stream decoders be sound. Then every adversary with at most $`q` send queries has correctness
error at most $`q\varepsilon`.
::::

:::proof "sm_braid_correctness"
Apply {uses "sm_potential_method"}[] with the invariant `CorrectnessInv` and the potential
`failurePotential`. A start state has an empty transcript and potential 0. Each query keeps
the invariant. A send adds at most $`\varepsilon` to the expected potential, and a failed game
has potential at least 1.
:::

# SPQR

:::defTitle "sm_spqr_correctness" "Correctness of SPQR"
:::

::::theorem "sm_spqr_correctness" (parent := "sm_results") (lean := "SPQR.correctness_error_le") (uses := "sm_braid_correctness, sm_spqr_chunked")
Let `P : SPQR.Parameters ProbComp`, and let the four stream decoders of `P` be sound. Then every
adversary against `SPQR.scheme P auth sampleInitKey` with at most $`q` send queries has
correctness error at most $`q\varepsilon`, where $`\varepsilon` is the correctness error of
the KEM of `P`.
::::

:::proof "sm_spqr_correctness"
secure-messaging translates each `SPQR.Chunked` game state to an ML-KEM Braid game state, and
it reuses the invariant and the potential of {uses "sm_braid_correctness"}[]. Most queries are
the Braid query on the translated state. One query differs: a plain vector chunk that arrives
at a party in `ct1Acknowledged` (the deviation `lateEkChunk`). The translation relabels it as an
acknowledging chunk. The proof adds one invariant, `Ct1AckInv`, for this case.
:::

The bridge does not use `SPQR.correctness_error_le` itself. It uses the parts of its proof: the
invariant `CorrectnessInv` together with `Ct1AckInv`, the potential `failurePotential`, and the
facts that each query keeps the invariant and that a send adds at most $`\varepsilon`. The
chapter {ref "transfer"}[Transfer of the bound] applies these parts to the game of the code.
