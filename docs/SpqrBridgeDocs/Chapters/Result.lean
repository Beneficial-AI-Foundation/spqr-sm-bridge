import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: the result -/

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

#doc (Manual) "The result" =>
%%%
tag := "result"
%%%

::: bridgeBridgeFigure
:::

:::group "bridge_result"
The correctness bound on the extracted code.
:::

:::defTitle "bridge_code_correctness" "Correctness of the extracted code"
:::

::::theorem "bridge_code_correctness" (parent := "bridge_result") (lean := "SpqrBridge.code_correctness_error_le, SpqrBridge.spqr_potential_ge_one, SpqrBridge.spqr_potential_init") (uses := "bridge_budgeted_transfer, bridge_code_obligations, bridge_decoder_sound, bridge_obligations_proof, bridge_code_scheme, bridge_code_params")
Let `sampleInitKey` be any distribution on the {bpref "bridge_code_scheme"}[initial keys]. Let
$`\adv` be an SCKA correctness adversary. Assume that $`\adv` makes at most $`q` send queries,
counted over both parties, and that $`q + 2 < 2^{64}`. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}(\mathsf{sampleInitKey})}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where $`\varepsilon` is the correctness error of {bpref "bridge_code_params"}[`codeKem`], the KEM of the code's ML-KEM-768
models.

In `codeScheme`, the game answers each call of `fill_bytes` with uniform bytes. A send calls it
once for 64 bytes (key generation), once for 32 bytes (the first encapsulation stage), or not at
all.

The theorem is an instance of {bpref "bridge_budgeted_transfer"}[], with `codeScheme` as $`S_1`,
`smScheme` as $`S_2` and the budget $`2^{64} - 2`. On the side of `SPQR.Chunked`, it takes the
invariant and the potential of
[`spqr_protocol_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_protocol_correctness--statement).
They need sound stream decoders, and {bpref "bridge_decoder_sound"}[] gives the four decoders of
`codeParams`. On the side of the code, {bpref "bridge_code_obligations"}[] gives the obligations.

:::leanPillCaption "Correctness error bound for the code"
:::

```anchor code_correctness_error_le (project := ".") (module := SpqrBridge.CodeCorrectness)
theorem code_correctness_error_le (sampleInitKey : ProbComp InitKey)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (codeScheme sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
```
::::

:::defTitle "bridge_real_correctness" "Correctness with a real generator"
:::

::::theorem "bridge_real_correctness" (parent := "bridge_result") (lean := "SpqrBridge.real_correctness_error_le") (uses := "bridge_code_correctness, bridge_real_scheme, bridge_real_scheme_exp, bridge_ideal_rng")
Let `sampleInitKey`, $`\adv` and $`q` be as in {bpref "bridge_code_correctness"}[]. Let `i₁` and
`i₂` be RNG instances on a type `R`, and let `seed` be a distribution on `R` with
`IdealRng i₁ seed 64`. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{realScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where each send of `realScheme sampleInitKey i₁ i₂ seed` runs the extracted `States.send` from a
new generator state.

:::leanPillCaption "Correctness error bound with a real generator"
:::

```anchor real_correctness_error_le (project := ".") (module := SpqrBridge.Rng.RealScheme)
theorem real_correctness_error_le (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (hI : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (realScheme sampleInitKey i₁ i₂ seed) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
```
::::

The correctness error $`\varepsilon` of {bpref "bridge_code_params"}[`codeKem`] is at most the
probability that K-PKE decryption fails to recover the message, in an honest run on uniform seeds
$`d`, $`z` and a uniform message $`m`. secure-messaging bounds this probability by the FIPS 203
Table 1 rate $`2^{-164.8}` of ML-KEM-768
([`underlyingCorrectnessError_le_fips203`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/KEM/MLKEM/Correctness/NoiseModel.lean#L303)),
under one hypothesis.

Decryption recovers each of the 256 message bits from one coefficient. That coefficient is the
encoded bit plus a decryption noise $`N_i`, which comes from the secret, the errors and the
compression. Decoding of bit $`i` fails when $`N_i` pushes the value past the rounding boundary.
FIPS 203 computes its rate in a model in which the noise coefficients are independent.
[`CoefficientFailureBound`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/KEM/MLKEM/Correctness/NoiseModel.lean#L206)
states that in the honest run, each pair of a bit and a noise value at which decoding fails is at
most as likely as in that model. A union bound over the 256 coefficients then gives the FIPS 203
rate. The hypothesis is a strong condition on the failing pairs. It is not the same as the
assumption that the hash functions are random functions. No axiom asserts it, and no proof of it
exists yet ({ref "coefficient-failure-bound"}[Open work]).

secure-messaging uses the ML-KEM of VCVio. It takes the hash functions and samplers as a
parameter `prims` of type
[`MLKEM.Primitives`](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/LatticeCrypto/MLKEM/Primitives.lean#L24).
`specPrims` fills this parameter with the
[FIPS 203 models](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/tree/f9dea52f8315265567537ef11a75ea4fd46952fd/Spqr/Crypto/Fips203)
of SparsePostQuantumRatchet-verify, which are the functions that the code calls. So no hypothesis
says that the hash functions of the two projects agree.

:::defTitle "bridge_fips203_correctness" "Correctness with the FIPS 203 rate"
:::

::::theorem "bridge_fips203_correctness" (parent := "bridge_result") (lean := "SpqrBridge.code_correctness_error_le_fips203, SpqrBridge.real_correctness_error_le_fips203, SpqrBridge.specPrims, SpqrBridge.codeKem_correctnessError_le, SpqrBridge.codeKem_correctnessError_le_fips203") (uses := "bridge_code_correctness, bridge_real_correctness, bridge_code_params")
Let `sampleInitKey`, $`\adv` and $`q` be as in {bpref "bridge_code_correctness"}[]. If
`CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims` holds, then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}(\mathsf{sampleInitKey})}(\adv) = 1\bigr] \le q \cdot 2^{-164.8}.`
The same bound holds for `realScheme` under `IdealRng`.

:::leanPillCaption "Correctness error bound with the FIPS 203 rate"
:::

```anchor code_correctness_error_le_fips203 (project := ".") (module := SpqrBridge.Fips203Bound)
theorem code_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      specPrims)
    (sampleInitKey : ProbComp InitKey) (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (codeScheme sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768
```
::::

# Scope

* The game is the correctness experiment of {Informal.citet SCKA25}[], §3.1: monotonic,
  matching and unique epochs, consistent keys, and a known prefix. The adversary delivers recorded
  messages in any order and with replay. It does not inject or modify messages.
* `sampleInitKey` is arbitrary, for example a constant. The proof needs no entropy in the initial
  key. `SendQueryBound adv q` counts send queries on every path of $`\adv`. It does not count
  receives and replays.
* The theorems cover the chunked `States` machine, not the rest of the library, for example
  serialization or the public API.
* The number $`2^{-164.8}` for $`\varepsilon` holds under the premise
  `CoefficientFailureBound`. Without it, the bound is $`q\varepsilon` and gives no number. If
  the bound on the right side is at least 1, it gives no information.
* A refused send leaves the game unchanged, so the bound alone does not exclude a code that
  refuses every send. {bpref "bridge_send_total"}[] excludes it for a reachable state whose epoch
  plus one is less than $`2^{64}`.
