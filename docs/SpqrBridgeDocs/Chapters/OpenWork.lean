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
  * The code refines {ref "models"}[`BraidModel`]
  * SparsePostQuantumRatchet-verify
  * [Proved](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-main_theorem--statement)
*
  * The bound of {ref "models"}[`SPQR.Chunked`] for every sound stream decoder
  * secure-messaging
  * [Proved](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_protocol_correctness--statement)
*
  * [`BraidModel`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/Model.lean#L30) related to [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Chunked.lean#L100)
  * This repository
  * {ref "step-theorems"}[Proved], every arm
*
  * The Rust decoder is sound
  * This repository
  * {bpref "bridge_decoder_sound"}[Proved]
*
  * Transfer of the bound
  * This repository
  * {bpref "bridge_budgeted_transfer"}[Proved], for $`q + 2 < 2^{64}`
*
  * The extracted [`send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L10501) with a generator
  * This repository
  * {bpref "bridge_send_bridge"}[Proved], under {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`]
*
  * A premise that a real generator meets
  * This repository
  * {ref "real-generator-premise"}[Open]
*
  * {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`]
  * SparsePostQuantumRatchet-verify #830, #831, #847, and this repository
  * {bpref "bridge_obligations"}[Proved]
*
  * A number for $`\varepsilon`
  * secure-messaging and this repository
  * {ref "epsilon-number"}[Open]
:::

# A number for $`\varepsilon`
%%%
tag := "epsilon-number"
%%%

The main theorem bounds the error by $`q\varepsilon`, where $`\varepsilon` is the correctness error
of {bpref "bridge_code_kem"}[$`\mathsf{codeKem}`]. {bpref "bridge_code_kem_error"}[] bounds
$`\varepsilon` by the K-PKE recovery error of the ML-KEM of VCVio with $`\mathsf{specPrims}`.
secure-messaging bounds that recovery error by $`2^{-164.8}`, under the hypothesis
$`\mathsf{CoefficientFailureBound}(\textsf{ML-KEM-768}, \mathsf{concreteNTTRingOps}, \mathsf{specPrims})`.
For each coefficient, this hypothesis bounds the probability of each pair of message bit and
noise residue that makes decoding fail. The bound is the value that the independent-coefficient
model of FIPS 203 gives. Neither this repository nor the pinned secure-messaging proves the
hypothesis for $`\mathsf{specPrims}`. $`\mathsf{specPrims}` derives the matrix, the secret and
the noise from SHA3 and SHAKE, which are opaque. Therefore, a proof needs extra assumptions about
these functions. A proof in the random-oracle model holds for that idealized model, not for
$`\mathsf{specPrims}` as it is. secure-messaging has the same open premise for its own
ML-KEM-768.

The specification of [`SampleNTT`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Crypto/Fips203/Sampling/SampleNTT.lean#L159) stops after 1024 byte triples
([#799](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/799)).
$`\mathsf{specPrims}` uses the same specification. Therefore, the bound needs no extra term for it. Whether libcrux behaves
the same on such seeds is a question about the specification, not about the proof.

# A premise for a real generator
%%%
tag := "real-generator-premise"
%%%

{bpref "bridge_rng_correctness"}[] assumes {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`], which asks
for exactly uniform answers. `OsRng` and every other generator with a small state do not meet it
({ref "assumptions"}[section 2.3]). A real generator needs a computational version: a bound
$`\varepsilon` on the advantage of a stated class of observers that try to tell the generator
from uniform bytes, and a rule for a failure of `fill_bytes`. The bound on the correctness error
then gains a term in $`\varepsilon`. For a seeded generator such as `ChaCha20Rng`, a proof can
start from a PRG or PRF assumption. For `OsRng`, the premise can be an assumption on its interface,
with $`\varepsilon` as a parameter. None of this exists yet.

# Transfer of other properties
%%%
tag := "transfer-of-other-properties"
%%%

The method transfers a bound proved by the {ref "sm-inputs"}[potential method] ([`correctness_error_le_of_potential`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/Correctness.lean#L563)). Key secrecy,
authentication or security against injected messages need more.

A transfer of another property can reuse the relations {bpref "bridge_chunked_rel"}[$`\mathsf{ChunkedRel}`], {bpref "bridge_ra"}[$`R_A`] and {bpref "bridge_rm"}[$`R_M`], the facts
about the Rust erasure code, the adapter {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`], the epoch bound and {bpref "bridge_obligations"}[`bridgeObligations`]. The following parts hold
only for correctness:

* {bpref "bridge_step_rels"}[$`\mathsf{RecvRel}`] lets the code do anything when secure-messaging refuses. For authentication, refusing
  a forged message is the wanted behavior.
* The *init* obligation compares supports, not distributions.
* {bpref "bridge_code_game_inv"}[$`\mathsf{CodeGameInv}`] and the epoch bound assume that the other party sent every delivered message.
* {bpref "bridge_game_rel"}[$`\mathsf{GameRel}`] relates only the fields of the correctness game.

A security property needs a transfer of the form
$$`\mathrm{Adv}_{\mathrm{code}}(\adv) \le \mathrm{Adv}_{\mathrm{SM}}(\adv') + \delta,`
with $`\adv'` built from $`\adv`. The premises of such a transfer must show five facts:

* the adversary sees the same outputs in both games,
* the initial distributions are related,
* both machines accept or refuse the same injected messages,
* the exposure oracles correspond, including the leaked randomness, which the current coupling
  ignores,
* the assumptions on the primitives hold for the primitives of the code.

Liveness needs progress laws for the decoders and assumptions about delivery.
