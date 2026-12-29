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
the extracted [`send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Funs.lean#L10501) into its one call of `fill_bytes` and the rest
([`send_eq_fill`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/Spqr/Specs/Braid/StateMachine/ConstRng.lean#L71), proved in SparsePostQuantumRatchet-verify for every generator).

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

:::defTitle "bridge_rng_scheme_exp" "The two games have the same distribution"
:::

::::theorem "bridge_rng_scheme_exp" (parent := "bridge_randomness") (lean := "SpqrBridge.rngScheme_correctnessExp, SpqrBridge.correctnessExp_evalDistEq") (uses := "bridge_rng_scheme, bridge_send_fill_bridge")
Let $`R`, $`i_1`, $`i_2` and $`\mathit{initial}` be as in {bpref "bridge_send_fill_bridge"}[], with
$`\mathsf{fill\_bytes\_bridge}(i_1.\mathsf{core}, \mathit{initial}, 64)`. Then, for every [correctness adversary](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Defs.lean#L786) $`\adv`, the
[correctness experiments](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/Defs.lean#L813)
$$`\mathsf{correctnessExp}(\mathsf{rngScheme}(\mathsf{sampleInitKey}, i_1, i_2, \mathit{initial}), \adv) \quad\text{and}\quad \mathsf{correctnessExp}(\mathsf{codeScheme}(\mathsf{sampleInitKey}), \adv)`
have the same distribution.

:::leanPillCaption "equal game distributions"
:::

```anchor rngScheme_correctnessExp (project := ".") (module := SpqrBridge.Rng.RngScheme)
theorem rngScheme_correctnessExp (sampleInitKey : ProbComp InitKey)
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

The appendix {ref "design-notes"}[Design notes] compares this model of the RNG with four others.
