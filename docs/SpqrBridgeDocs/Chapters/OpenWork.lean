import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation

/-! # Chapter: open work -/

set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "Appendix B. Open work" =>
%%%
tag := "open-work"
%%%

# Status

:::table +header (align := left)
*
  * Part
  * Where
  * Status
*
  * The code refines `BraidModel`
  * SparsePostQuantumRatchet-verify
  * Proved
*
  * Generic stream decoders
  * secure-messaging
  * Proved
*
  * `BraidModel` related to `SPQR.Chunked`
  * This repository
  * Proved, every arm
*
  * The Rust decoder is sound
  * This repository
  * Proved
*
  * Transfer of the bound
  * This repository
  * Proved, for $`q + 2 < 2^{64}`
*
  * The extracted `send` with a generator
  * This repository
  * Proved, under `IdealRng`
*
  * `BridgeObligations`
  * SparsePostQuantumRatchet-verify #830, #831, #847, and this repository
  * Proved
*
  * A number for $`\varepsilon`
  * #799, and a link between two models of ML-KEM
  * Open
:::

# Toward a numerical bound

secure-messaging bounds the correctness error of its own ML-KEM-768, `MLKEM.mlkem768Scheme`, by
$`2^{-164.8}` (`deltaCorrect_mlkem768`, under the hypothesis `CoefficientFailureBound`). The
error $`\varepsilon` of `codeKem` is the error of a different Lean model. To get a number, relate
the two models:

1. *Samplers.* Both models cap `SampleNTT` (FIPS 203, Appendix B): VCVio after 280 byte triples,
   SparsePostQuantumRatchet-verify after 1024 (#799). They agree unless a run of 280 triples
   fails.
2. *Primitives.* Both use opaque hash functions. A hypothesis that they compute the same
   functions is necessary.
3. *ML-KEM.* Prove that the two FIPS 203 models agree on key generation, encapsulation and
   decapsulation, given 1 and 2.
4. *The workaround for #788.* On states that the model wrote, the Rust body returns `None`
   (`encaps2EffectiveState_stateOut`).

Then $`\varepsilon \le \varepsilon_{\mathrm{SM}} + \delta`, where $`\delta` bounds the
probability that one of the nine `SampleNTT` runs for the $`3 \times 3` matrix fails within 280
triples. If one run fails with probability at most $`\delta_1`, then $`\delta \le 9\,\delta_1`.
A bound on $`\delta_1` needs a hypothesis on SHAKE128.

The step from these models to libcrux stays trusted, with testing as evidence.

# Transfer of other properties

The method transfers a bound proved by `correctness_error_le_of_potential`. Key secrecy,
authentication or security against injected messages need more.

The relations `ChunkedRel`, `RA` and `RM`, the facts about the Rust erasure code, the adapter
`codeScheme`, the epoch bound and `bridgeObligations` can be reused. The following parts hold
only for correctness:

* `RecvRel` lets the code do anything when secure-messaging refuses. For authentication, refusing
  a forged message is the wanted behavior.
* The *init* obligation compares supports, not distributions.
* `CodeGameInv` and the epoch bound assume that the other party sent every delivered message.
* `GameRel` relates only the fields of the correctness game.

A security property needs a transfer of the form
$$`\mathrm{Adv}_{\mathrm{code}}(\adv) \le \mathrm{Adv}_{\mathrm{SM}}(\adv') + \delta,`
with $`\adv'` built from $`\adv`. Its premises must show that the adversary sees the same outputs
in both games, that the initial distributions are related, that both machines accept or refuse
the same injected messages, that the exposure oracles correspond (including the leaked
randomness, which the current coupling ignores), and that the assumptions on the primitives hold
for the code's primitives.

Liveness needs progress laws for the decoders and assumptions about delivery.
