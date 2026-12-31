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
the code with a generator that meets {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`].
$`\mathsf{IdealRng}` is an idealization that `OsRng` does not meet ({ref "assumptions"}[section 2.3]). The
Lean proof shows that the correctness games of $`\mathsf{rngScheme}` and
{bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`] have the same distribution. The first step
relates the extracted [`send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Funs.lean#L10501) to the oracle program
{bpref "bridge_send_program"}[$`\mathsf{sendProg}`] of section 2.1.

:::defTitle "bridge_send_eq_prog" "The program is the extracted send"
:::

::::theorem "bridge_send_eq_prog" (parent := "bridge_randomness") (lean := "SpqrBridge.send_eq_prog") (uses := "bridge_send_program")
Let $`R` be a type, and let $`i_1` and $`i_2` be implementations of the Rust traits [`Rng`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Types.lean#L182) and [`CryptoRng`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Types.lean#L190)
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

:::defTitle "bridge_send_bridge" "One extracted send from an ideal generator"
:::

::::theorem "bridge_send_bridge" (parent := "bridge_randomness") (lean := "SpqrBridge.send_bridge") (uses := "bridge_ideal_rng, bridge_rng_scheme, bridge_send_eq_prog, bridge_uniform_send")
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

The budget is 64 bytes because a send asks for at most 64 bytes ({bpref "bridge_send_program"}[$`\mathsf{sendLen}`]).

:::defTitle "bridge_rng_scheme_exp" "The two games have the same distribution"
:::

::::theorem "bridge_rng_scheme_exp" (parent := "bridge_randomness") (lean := "SpqrBridge.rngScheme_correctnessExp, SpqrBridge.correctnessExp_evalDistEq") (uses := "bridge_rng_scheme, bridge_send_bridge")
Let $`R`, $`i_1`, $`i_2` and $`\mathit{seed}` be as in {bpref "bridge_rng_scheme"}[], with
$`\mathsf{IdealRng}(i_1, \mathit{seed}, 64)`. Then, for every [correctness adversary](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Defs.lean#L786) $`\adv`, the
[correctness experiments](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Defs.lean#L813)
$$`\mathsf{correctnessExp}(\mathsf{rngScheme}(\mathsf{sampleInitKey}, i_1, i_2, \mathit{seed}), \adv) \quad\text{and}\quad \mathsf{correctnessExp}(\mathsf{codeScheme}(\mathsf{sampleInitKey}), \adv)`
have the same distribution.

:::leanPillCaption "equal game distributions"
:::

```anchor rngScheme_correctnessExp (project := ".") (module := SpqrBridge.Rng.RngScheme)
theorem rngScheme_correctnessExp (sampleInitKey : ProbComp InitKey) {R : Type}
    (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R) (seed : ProbComp R)
    (h : IdealRng i₁ seed 64) (adv : SCKACorrectnessAdversary Message) :
    correctnessExp (rngScheme sampleInitKey i₁ i₂ seed) adv =ᵈ
      correctnessExp (codeScheme sampleInitKey) adv
```
::::

The Lean proof of {bpref "bridge_rng_correctness"}[] is short. By {bpref "bridge_rng_scheme_exp"}[], the correctness games of $`\mathsf{rngScheme}` and
$`\mathsf{codeScheme}` have the same distribution, so the two schemes have the same correctness
error. {bpref "bridge_code_correctness"}[] and {bpref "bridge_fips203_correctness"}[] give the bounds.

The appendix {ref "design-notes"}[Design notes] compares this model of the RNG with three others.
