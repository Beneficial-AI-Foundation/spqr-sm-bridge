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

#doc (Manual) "Open work" =>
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
  * Proved, one direction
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
  * `send_total`, `recv_complete`
  * SparsePostQuantumRatchet-verify, #785
  * Open
*
  * `send_refines_bytes`
  * SparsePostQuantumRatchet-verify, #787
  * Open
*
  * A number for $`\varepsilon`
  * #799, and a link between two models of ML-KEM
  * Open
:::

The next step is to build the exact `BridgeObligations` record from theorems of
SparsePostQuantumRatchet-verify (#785, #787). A closed issue is not enough if its statement
differs from the field.

# Toward a numerical bound

secure-messaging proves a number for its own ML-KEM-768, `MLKEM.mlkem768Scheme`:
`deltaCorrect_mlkem768` bounds its correctness error by $`2^{-164.8}`, under the hypothesis
`CoefficientFailureBound`. The bridge bounds $`q \cdot \varepsilon` with $`\varepsilon` the
error of `codeKem`. The two KEMs are different Lean models, and neither is libcrux. To get a
number, relate them:

1. *The samplers.* Both models cap `SampleNTT`, as FIPS 203 Appendix B permits, and return the
   zero polynomial when the cap is reached. VCVio's instance stops after 280 byte triples, and
   SparsePostQuantumRatchet-verify after 1024 (#799). A run that succeeds within 280 triples
   also succeeds within 1024, with the same polynomial. So the two samplers agree outside the
   event that a run of 280 triples fails.
2. *The primitives.* Both models use opaque hash functions: `Fips203.stdPrimitives`, and VCVio's
   SHA3 and SHAKE. A hypothesis that they compute the same functions is necessary.
3. *The rest of ML-KEM.* Prove that the two FIPS 203 models agree on key generation,
   encapsulation and decapsulation, given 1 and 2.
4. *The workaround for #788.* `codeKem` applies it only to states that the model wrote. There,
   the words of $`e_2` are 0, 1, 2, 3327 and 3328, and the Rust body returns `None`.
   SparsePostQuantumRatchet-verify proves this as `encaps2EffectiveState_stateOut`.

Then $`\varepsilon \le \varepsilon_{\mathrm{SM}} + \delta`, where $`\varepsilon_{\mathrm{SM}}` is
the error of `mlkem768Scheme` and $`\delta` bounds the probability that one of the nine
`SampleNTT` runs for the matrix fails within 280 triples. Key generation samples the 3×3 matrix
from the seed $`\rho`. Encapsulation and the re-encryption in decapsulation rebuild the same
matrix from the same $`\rho`, so these are the only runs. If one run fails with probability at
most $`\delta_1`, then $`\delta \le 9\,\delta_1`. A bound on $`\delta_1` needs a hypothesis on
SHAKE128, because it is opaque in both models.

The step from these models to libcrux stays trusted. libcrux has no cap, so it agrees with each
model outside the event that the model reaches its cap. Its incremental API has no standard. The
evidence for both is testing, not proof.

# Transfer of other properties

The method transfers a bound that secure-messaging proves with
`correctness_error_le_of_potential`. A new theorem of secure-messaging, for example key secrecy,
authentication or security against injected messages, needs more than this repository gives.

These parts can be reused:

* the relations `ChunkedRel`, `RA` and `RM`, with the proofs for every arm,
* the facts about the Rust erasure code: `polyStreamDecoder_sound`, `PolyEncoderChunk` and
  `next_chunk_wrap`,
* the adapter `codeScheme`, the epoch bound and the three obligations, once they are proved.

These parts hold only for correctness:

* If secure-messaging refuses, `RecvRel` lets the code do anything. For authentication, the
  refusal of a forged message is the wanted behavior, so it cannot pay for an acceptance by the
  code.
* The *init* obligation compares supports only, not distributions.
* The invariant `CodeGameInv` and the epoch bound assume that the other party sent every
  delivered message.
* `GameRel` relates the fields of the correctness game only.

A security property needs a transfer theorem of the form
$$`\mathrm{Adv}_{\mathrm{code}}(\adv) \le \mathrm{Adv}_{\mathrm{SM}}(\adv') + \delta,`
where $`\adv'` is an adversary against secure-messaging built from $`\adv`. Its premises must
show:

* The adversary sees the same outputs in both games, at every query, and in both worlds of a
  distinguishing game.
* The distributions of the initial states are related, not only their supports.
* On an injected message, the code and secure-messaging both accept or both refuse. The parsers
  and the serializers agree.
* The exposure oracles correspond: corrupted states, leaked randomness and challenge keys. The
  current coupling of the sends ignores the leaked randomness. The code leaks the buffer that
  `fill_bytes` returned. In the two sampling states it has the same bytes as the leak of
  secure-messaging, but nothing proves this yet.
* The assumptions on the primitives hold for the primitives of the code, for example that HMAC
  is a PRF. Today these primitives are opaque.

The relation does not need to be a bijection. The information that it drops must not be visible
to the adversary. Liveness needs progress laws for the decoder and assumptions about delivery.
