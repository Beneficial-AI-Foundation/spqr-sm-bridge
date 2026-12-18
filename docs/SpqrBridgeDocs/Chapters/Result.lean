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

This chapter states the two theorems of the repository. They have no premise about the code.
The chapter {ref "code-facts"}[The facts BridgeObligations] proves the facts about the code that
they use. The chapter {ref "assumptions"}[Assumptions and limits] lists the trusted base.

::: bridgeBridgeFigure
:::

:::group "bridge_result"
The correctness bound on the extracted code.
:::

:::defTitle "bridge_code_correctness" "Correctness of the extracted code"
:::

::::theorem "bridge_code_correctness" (parent := "bridge_result") (lean := "SpqrBridge.code_correctness_error_le") (uses := "bridge_obligations_proof, bridge_code_scheme, bridge_code_params")
Let `sampleInitKey` sample initial keys of type `InitKey`. Let
$`\adv` be an SCKA correctness adversary that makes at most $`q` send queries across both
parties, with $`q + 2 < 2^{64}`. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{codeScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where $`\varepsilon` is the correctness error of `codeKem`, the KEM that the code's ML-KEM-768
models define.

In `codeScheme`, the RNG of a send is an oracle for `fill_bytes`. Given the earlier calls, the
game answers each call with uniform bytes. A send calls it once for 64 bytes (key generation),
once for 32 bytes (the first encapsulation stage), or not at all. The statement gives no bound
for another RNG. {bpref "bridge_real_correctness"}[] covers a generator that meets `IdealRng`.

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
and a send adds at most $`\varepsilon`. These parts need sound stream decoders, and
{uses "bridge_decoder_sound"}[] gives the four decoders of `codeParams`. The obligations are
{uses "bridge_code_obligations"}[], with the budget $`2^{64} - 2`. The hypothesis
$`q + 2 < 2^{64}` gives $`q < 2^{64} - 2`.
:::

:::defTitle "bridge_real_correctness" "Correctness with a real generator"
:::

::::theorem "bridge_real_correctness" (parent := "bridge_result") (lean := "SpqrBridge.real_correctness_error_le") (uses := "bridge_code_correctness, bridge_real_scheme, bridge_ideal_rng")
Assume `IdealRng i₁ seed 64`. Let `sampleInitKey`, $`\adv` and $`q`
be as in {bpref "bridge_code_correctness"}[]. Then
$$`1 - \Pr\bigl[\Exp{\textsf{cor}}{\mathsf{realScheme}}(\adv) = 1\bigr] \le q \cdot \varepsilon,`
where `realScheme sampleInitKey i₁ i₂ seed` runs the extracted `States.send` from a new
generator state for each send.

:::leanPillCaption "Correctness error bound with a real generator"
:::

```anchor real_correctness_error_le (project := ".") (module := SpqrBridge.RealScheme)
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

# What the result covers

* The correctness experiment is Def. 3.1 of {Informal.citet SCKA25}[]: monotonic, matching and
  unique epochs, consistent keys, and a known prefix.
* The adversary delivers unmodified recorded messages, in any order and with replay. It does not
  inject messages. The result says nothing about liveness or state rollback.
* The game samples one initial key and gives it to both parties. `sampleInitKey` can be any
  sampler, for example a constant. `SendQueryBound adv q` counts the send queries on every path
  of the adversary, not the receives or replays.
* The result covers the chunked `States` machine of SparsePostQuantumRatchet v1.6.0, not the
  rest of the library, such as serialization or the public API.
* $`\varepsilon` has no numerical bound yet. If $`q\varepsilon \ge 1`, the bound says nothing.
  The chapter {ref "open-work"}[Open work] describes the steps to a number.
