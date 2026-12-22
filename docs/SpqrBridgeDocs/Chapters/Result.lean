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

::::theorem "bridge_code_correctness" (parent := "bridge_result") (lean := "SpqrBridge.code_correctness_error_le, SpqrBridge.spqr_potential_ge_one, SpqrBridge.spqr_potential_init") (uses := "bridge_obligations_proof, bridge_code_scheme, bridge_code_params")
Let `sampleInitKey` be a distribution on initial keys `InitKey`. Let $`\adv` be an SCKA
correctness adversary. Assume that $`\adv` makes at most $`q` send queries, counted over both
parties, and that $`q + 2 < 2^{64}`. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where $`\varepsilon` is the correctness error of `codeKem`, the KEM of the code's ML-KEM-768
models.

In `codeScheme`, the game answers each call of `fill_bytes` with uniform bytes. A send calls it
once for 64 bytes (key generation), once for 32 bytes (the first encapsulation stage), or not at
all.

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

:::proof "bridge_code_correctness"
Apply {uses "bridge_budgeted_transfer"}[] with `codeScheme sampleInitKey` as $`S_1` and
`smScheme sampleInitKey` as $`S_2`. On the side of
secure-messaging, the invariant is `CorrectnessInv` with `Ct1AckInv`, and the potential is
`failurePotential`. Their premises are the parts of the proof of
[`spqr_protocol_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_protocol_correctness--statement)
in secure-messaging: the potential is at least 1 on a failed game and 0 at the start, each query keeps the invariant,
and a send raises the expected potential by at most $`\varepsilon`. These parts need sound stream decoders, and
{uses "bridge_decoder_sound"}[] gives the four decoders of `codeParams`. The obligations are
{uses "bridge_code_obligations"}[], with the budget $`2^{64} - 2`. The hypothesis
$`q + 2 < 2^{64}` gives $`q < 2^{64} - 2`.
:::

:::defTitle "bridge_real_correctness" "Correctness with a real generator"
:::

::::theorem "bridge_real_correctness" (parent := "bridge_result") (lean := "SpqrBridge.real_correctness_error_le") (uses := "bridge_code_correctness, bridge_real_scheme, bridge_ideal_rng")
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

:::proof "bridge_real_correctness"
By {uses "bridge_real_scheme_exp"}[], the game of `realScheme` has the distribution of the game
of `codeScheme`. Then apply {uses "bridge_code_correctness"}[].
:::

# The FIPS 203 failure rate

secure-messaging bounds the K-PKE recovery error of its ML-KEM by the FIPS 203 Table 1 rate
$`2^{-164.8}` (`underlyingCorrectnessError_le_fips203`). Its ML-KEM takes the hash functions and
samplers as a parameter `prims`. `specPrims` fills this parameter with the FIPS 203 models of
SparsePostQuantumRatchet-verify, which are the functions that the code calls. So no premise says
that the hash functions of the two projects agree.

:::defTitle "bridge_codekem_bound" "The error of the code's ML-KEM"
:::

::::theorem "bridge_codekem_bound" (parent := "bridge_result") (lean := "SpqrBridge.specPrims, SpqrBridge.codeKem_correctnessError_le, SpqrBridge.codeKem_correctnessError_le_fips203") (uses := "bridge_code_params")
The correctness error $`\varepsilon` of `codeKem` is at most the probability that K-PKE
decryption with `specPrims` fails to recover the message, in an honest run on uniform seeds
$`d`, $`z` and a uniform message $`m`. If `CoefficientFailureBound .MLKEM768
concreteNTTRingOps specPrims` holds, then $`\varepsilon \le 2^{-164.8}`.
::::

:::proof "bridge_codekem_bound"
Both experiments draw three independent uniform 32-byte strings: the code splits its 64
key-generation bytes into $`d` and $`z`. On each draw, if K-PKE recovers $`m`, then the code's
decapsulation returns the key of the first encapsulation stage. The proof compares the two FIPS
203 models of K-PKE as polynomials: the NTT, the secret, the noise, $`u`, $`v` and the message
decoding. It reuses the round trip of SparsePostQuantumRatchet-verify with the recovery as
premise. The second claim follows from `underlyingCorrectnessError_le_fips203` of
secure-messaging, with the ring laws `concreteNTTRingLaws` of VCVio.
:::

:::defTitle "bridge_fips203_correctness" "Correctness with the FIPS 203 rate"
:::

::::theorem "bridge_fips203_correctness" (parent := "bridge_result") (lean := "SpqrBridge.code_correctness_error_le_fips203, SpqrBridge.real_correctness_error_le_fips203") (uses := "bridge_code_correctness, bridge_real_correctness, bridge_codekem_bound")
Let `sampleInitKey`, $`\adv` and $`q` be as in {bpref "bridge_code_correctness"}[]. If
`CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims` holds, then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}}(\adv) = 1\bigr] \le q \cdot 2^{-164.8}.`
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

:::proof "bridge_fips203_correctness"
Combine {uses "bridge_code_correctness"}[] and {uses "bridge_real_correctness"}[] with
{uses "bridge_codekem_bound"}[].
:::

## The premise `CoefficientFailureBound`
%%%
tag := "coefficient-failure-bound"
%%%

`CoefficientFailureBound` is a premise, not an axiom. For each coefficient and each pair of
message bit and decryption noise at which decoding fails, it bounds the probability of that pair
in the honest run by its probability in the independent-coefficient model of FIPS 203. secure-messaging needs the same premise for its own
ML-KEM-768. No proof of it exists for either set of primitives, because the hash functions are
opaque.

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
