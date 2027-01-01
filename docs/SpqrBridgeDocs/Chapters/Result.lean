import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridgeDocs.Chapters.CodeScheme
import SpqrBridgeDocs.Chapters.Assumptions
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

This chapter states the theorems. {ref "code-scheme"}[Section 2.1] defines what they talk about,
{ref "correctness-bounds"}[section 2.2] states them, and {ref "assumptions"}[section 2.3] lists
what they assume. A green frame marks the three theorems of section 2.2. A reader can stop here
and know what is claimed.
{ref "proof"}[Chapter 3] explains how the Lean code proves them.

{include 1 SpqrBridgeDocs.Chapters.CodeScheme}

# The correctness bounds
%%%
tag := "correctness-bounds"
%%%

:::group "bridge_result"
The correctness bound on the extracted code.
:::

:::defTitle "bridge_code_correctness" "Correctness of the extracted code"
:::

::::theorem "bridge_code_correctness" (parent := "bridge_result") (lean := "SpqrBridge.code_correctness_error_le") (uses := "bridge_code_scheme, bridge_code_kem, bridge_budgeted_transfer, bridge_code_obligations, bridge_decoder_sound, bridge_code_params")
Let $`\mathsf{sampleInitKey}` be any distribution on the {bpref "bridge_code_scheme"}[initial keys]. Let
$`\adv` be an SCKA correctness adversary. Assume that $`\adv` makes at most $`q` send queries,
counted over both parties, and that $`q + 2 < 2^{64}`. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}(\mathsf{sampleInitKey})}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where $`\varepsilon` is the correctness error of {bpref "bridge_code_kem"}[$`\mathsf{codeKem}`], the KEM of the code's ML-KEM-768
specifications.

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

In {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`], the game answers each call of [`fill_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Types.lean#L175) with uniform bytes. A send calls it
once for 64 bytes (key generation), once for 32 bytes (the first encapsulation stage), or not at
all. {bpref "bridge_rng_correctness"}[] carries the bound to a generator that
meets the assumption {bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`]. This assumption is
exact, and `OsRng` does not meet it ({ref "assumptions"}[section 2.3]).

The bound holds for every $`\mathsf{sampleInitKey}`, for example a constant. The proof needs no entropy in
the initial key.
[$`\mathsf{SendQueryBound}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Defs.lean#L791)
$`(\adv, q)` counts send queries on every path of $`\adv`. It does not count receives and replays.

The correctness error $`\varepsilon` of {bpref "bridge_code_kem"}[$`\mathsf{codeKem}`] is at most the
probability that K-PKE decryption fails to recover the message, in an honest run on uniform seeds
$`d`, $`z` and a uniform message $`m`. secure-messaging bounds this probability by the FIPS 203
Table 1 rate $`2^{-164.8}` of ML-KEM-768
([`underlyingCorrectnessError_le_fips203`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/KEM/MLKEM/Correctness/NoiseModel.lean#L303)),
under the hypothesis
[$`\mathsf{CoefficientFailureBound}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/KEM/MLKEM/Correctness/NoiseModel.lean#L206).
No proof of this hypothesis exists yet ({ref "coefficient-failure-bound"}[Open work]).

secure-messaging uses the ML-KEM of VCVio. The ML-KEM of VCVio takes the hash functions and samplers as a
parameter $`\mathsf{prims}` of type
[`MLKEM.Primitives`](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/LatticeCrypto/MLKEM/Primitives.lean#L24).
Its NTT arithmetic is [$`\mathsf{concreteNTTRingOps}`](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/LatticeCrypto/MLKEM/Concrete/NTT.lean#L560), which the hypothesis also names.
[$`\mathsf{specPrims}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Kem/SpecPrims.lean#L94)
fills this parameter with the
[FIPS 203 specifications](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/tree/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/Spqr/Crypto/Fips203)
of SparsePostQuantumRatchet-verify, which are the functions that the code calls. The one
exception is the rejection function $`J`, which $`\mathsf{specPrims}` sets to the zero string. The
K-PKE recovery experiment does not read it.
Therefore, the theorem needs no hypothesis that the hash functions of the two projects agree.

:::defTitle "bridge_fips203_correctness" "Correctness with the FIPS 203 rate"
:::

::::theorem "bridge_fips203_correctness" (parent := "bridge_result") (lean := "SpqrBridge.code_correctness_error_le_fips203, SpqrBridge.specPrims, SpqrBridge.codeKem_correctnessError_le, SpqrBridge.codeKem_correctnessError_le_fips203") (uses := "bridge_code_scheme, bridge_code_kem, bridge_code_correctness")
Let $`\mathsf{sampleInitKey}`, $`\adv` and $`q` be as in {bpref "bridge_code_correctness"}[]. If
$`\mathsf{CoefficientFailureBound}(\textsf{ML-KEM-768}, \mathsf{concreteNTTRingOps}, \mathsf{specPrims})` holds, then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}(\mathsf{sampleInitKey})}(\adv) = 1\bigr] \le q \cdot 2^{-164.8}.`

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

:::defTitle "bridge_rng_correctness" "Correctness with an ideal generator"
:::

::::theorem "bridge_rng_correctness" (parent := "bridge_result") (lean := "SpqrBridge.rng_correctness_error_le, SpqrBridge.rng_correctness_error_le_fips203") (uses := "bridge_code_kem, bridge_rng_scheme, bridge_fill_bytes_bridge, bridge_code_correctness, bridge_fips203_correctness, bridge_rng_scheme_exp")
Let $`\mathsf{sampleInitKey}`, $`\adv` and $`q` be as in {bpref "bridge_code_correctness"}[]. Let $`R`, $`i_1`,
$`i_2` and $`\mathit{initial}` be as in {bpref "bridge_rng_scheme"}[], with
$`\mathsf{fill\_bytes\_bridge}(i_1.\mathsf{core}, \mathit{initial}, 64)`. Then, for $`\mathsf{rngScheme}(\mathsf{sampleInitKey}, i_1, i_2, \mathit{initial})`,
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{rngScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon.`
If $`\mathsf{CoefficientFailureBound}(\textsf{ML-KEM-768}, \mathsf{concreteNTTRingOps}, \mathsf{specPrims})` also holds, the bound is
$`q \cdot 2^{-164.8}`, as in {bpref "bridge_fips203_correctness"}[].

:::leanPillCaption "Correctness error bound with an ideal generator"
:::

```anchor rng_correctness_error_le (project := ".") (module := SpqrBridge.Rng.RngScheme)
theorem rng_correctness_error_le (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R)
    (hF : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
```
::::

{include 1 SpqrBridgeDocs.Chapters.Assumptions}
