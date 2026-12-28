import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridgeDocs.Chapters.Result
import SpqrBridge.Rng.RngScheme
import SpqrBridge.Fips203Bound

/-! # Blueprint chapter: the scheme with an ideal generator -/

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

#doc (Manual) "The scheme with an ideal generator" =>
%%%
tag := "rng-scheme"
%%%

This section explains how the Lean code proves {bpref "bridge_rng_correctness"}[] of
{ref "correctness-bounds"}[section 2.2]: the bound of
{bpref "bridge_code_correctness"}[] also holds for {bpref "bridge_rng_scheme"}[$`\mathsf{rngScheme}`],
the code with a generator that meets {bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`].
$`\mathsf{fill\_bytes\_bridge}` is an idealization that `OsRng` does not meet ({ref "assumptions"}[section 2.3]). The
Lean proof shows that the correctness games of $`\mathsf{rngScheme}` and
{bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`] have the same distribution. The first step splits
the extracted [`send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Funs.lean#L10501) into its one call of `fill_bytes` and the rest
([`send_eq_fill`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Braid/StateMachine/ConstRng.lean#L71), proved in SparsePostQuantumRatchet-verify for every generator).

:::defTitle "bridge_send_fill_bridge" "One extracted send from a uniform fill_bytes"
:::

::::theorem "bridge_send_fill_bridge" (parent := "bridge_randomness") (lean := "SpqrBridge.send_fill_bridge") (uses := "bridge_fill_bytes_bridge, bridge_rng_scheme, bridge_uniform_send")
Let $`R`, $`i_1` and $`i_2` be as in {bpref "bridge_rng_scheme"}[], and let $`\mathit{initial}` be a
distribution on $`R` with $`\mathsf{fill\_bytes\_bridge}(i_1.\mathsf{core}, \mathit{initial}, 64)`. Then, for
every state $`s`, $`\mathsf{rngSendA}(i_1, i_2, \mathit{initial}, s)` and
{bpref "bridge_uniform_send"}[$`\mathsf{codeSendA}(s)`] have the same distribution.

:::leanPillCaption "extracted send under a uniform fill_bytes"
:::

```anchor send_fill_bridge (project := ".") (module := SpqrBridge.Rng.UniformSend)
theorem send_fill_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (initial : ProbComp R) (h : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (s : States) :
    rngSendA i₁ i₂ initial s =ᵈ codeSendA s
```
::::

A send calls `fill_bytes` at most once, on 64 or 32 bytes
({bpref "bridge_send_program"}[$`\mathsf{sendLen}`]). So the budget is 64 bytes, and the proof uses the
assumption only on the lists with one buffer of 64 bytes or one buffer of 32 bytes.

:::defTitle "bridge_send_bridge" "One extracted send from an ideal generator"
:::

::::theorem "bridge_send_bridge" (parent := "bridge_randomness") (lean := "SpqrBridge.send_bridge") (uses := "bridge_ideal_rng_fill, bridge_send_fill_bridge")
Let $`R`, $`i_1`, $`i_2` and $`\mathit{seed}` be as in {bpref "bridge_rng_scheme"}[], with
$`\mathsf{IdealRng}(i_1, \mathit{seed}, 64)`. Then, for every state $`s`,
$`\mathsf{rngSendA}(i_1, i_2, \mathit{seed}, s)` and {bpref "bridge_uniform_send"}[$`\mathsf{codeSendA}(s)`] have the
same distribution.

:::leanPillCaption "extracted send under an ideal generator"
:::

```anchor send_bridge (project := ".") (module := SpqrBridge.Rng.IdealRng)
theorem send_bridge {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (seed : ProbComp R) (h : IdealRng i₁ seed 64) (s : States) :
    rngSendA i₁ i₂ seed s =ᵈ codeSendA s
```
::::

:::defTitle "bridge_rng_scheme_exp" "The two games have the same distribution"
:::

::::theorem "bridge_rng_scheme_exp" (parent := "bridge_randomness") (lean := "SpqrBridge.rngScheme_correctnessExp_of_fill_bytes_bridge, SpqrBridge.rngScheme_correctnessExp, SpqrBridge.correctnessExp_evalDistEq") (uses := "bridge_rng_scheme, bridge_send_fill_bridge, bridge_ideal_rng_fill")
Let $`R`, $`i_1`, $`i_2` and $`\mathit{initial}` be as in {bpref "bridge_send_fill_bridge"}[], with
$`\mathsf{fill\_bytes\_bridge}(i_1.\mathsf{core}, \mathit{initial}, 64)`. Then, for every [correctness adversary](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/Defs.lean#L777) $`\adv`, the
[correctness experiments](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/Defs.lean#L804)
$$`\mathsf{correctnessExp}(\mathsf{rngScheme}(\mathsf{sampleInitKey}, i_1, i_2, \mathit{initial}), \adv) \quad\text{and}\quad \mathsf{correctnessExp}(\mathsf{codeScheme}(\mathsf{sampleInitKey}), \adv)`
have the same distribution. By {bpref "bridge_ideal_rng_fill"}[], the same holds if
$`\mathsf{IdealRng}(i_1, \mathit{initial}, 64)`.

:::leanPillCaption "equal game distributions"
:::

```anchor rngScheme_correctnessExp_of_fill_bytes_bridge (project := ".") (module := SpqrBridge.Rng.RngScheme)
theorem rngScheme_correctnessExp_of_fill_bytes_bridge (sampleInitKey : ProbComp InitKey)
    {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (initial : ProbComp R)
    (h : fill_bytes_bridge i₁.rand_core_1RngCoreInst initial 64)
    (adv : SCKACorrectnessAdversary Message) :
    correctnessExp (rngScheme sampleInitKey i₁ i₂ initial) adv =ᵈ
      correctnessExp (codeScheme sampleInitKey) adv
```
::::

The Lean proof of {bpref "bridge_rng_correctness"}[] is short. By {bpref "bridge_rng_scheme_exp"}[], the correctness games of $`\mathsf{rngScheme}` and
$`\mathsf{codeScheme}` have the same distribution, so the two schemes have the same correctness
error. {bpref "bridge_code_correctness"}[] and {bpref "bridge_fips203_correctness"}[] give the bounds.

The oracle program {bpref "bridge_send_program"}[$`\mathsf{sendProg}`] of section 2.1, which
defines $`\mathsf{codeSendA}`, is the extracted send for every generator.

:::defTitle "bridge_send_eq_prog" "The program is the extracted send"
:::

::::theorem "bridge_send_eq_prog" (parent := "bridge_randomness") (lean := "SpqrBridge.send_eq_prog") (uses := "bridge_send_program")
Let $`R` be a type, and let $`i_1` and $`i_2` be implementations of the Rust traits [`Rng`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L182) and [`CryptoRng`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L190)
for $`R`. Let $`\mathit{rng} : R` be a generator, and let $`s` be a state. Then
$$`\mathsf{States.send}(i_1, i_2, s, \mathit{rng}) = \mathsf{runProg}(i_1, \mathsf{sendResult}(s), \mathit{rng}),`
where $`\mathsf{sendResult}(s)` runs $`\mathsf{sendProg}(s)` to get $`(b, r)` and returns $`r`.

:::leanPillCaption "the program is the extracted send"
:::

```anchor send_eq_prog (project := ".") (module := SpqrBridge.Rng.SendProgram)
theorem send_eq_prog {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (rng : R) :
    States.send i₁ i₂ s rng = runProg i₁ (sendResult s) rng
```
::::

The appendix {ref "design-notes"}[Design notes] compares this model of the RNG with four others.
