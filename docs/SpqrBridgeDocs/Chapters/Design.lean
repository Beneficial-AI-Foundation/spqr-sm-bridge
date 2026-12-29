import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures

/-! # Chapter: design notes -/

set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "Appendix A. Design notes" =>
%%%
tag := "design-notes"
%%%

This appendix records two design choices and their alternatives.

# Why `BraidModel` is in the middle

Any proof must relate code states to secure-messaging states by a relation carried along a run,
because [`send`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Funs.lean#L10501) maps a state to a state and the two state types differ. SpqrBridge uses one
relation {bpref "bridge_ra"}[$`R_A`] for both parties. The step facts also
need a reachability invariant ({bpref "bridge_reach"}[$`\mathsf{CodeReach}`]), because on other states they fail or no
theorem states them:

* at the epoch $`2^{64} - 1`, the code can refuse a step that secure-messaging takes,
* the facts that a step of the code succeeds assume a state of a run ({bpref "bridge_obligations"}[`send_total`]), and also a
  message that the other party sent in it ({bpref "bridge_obligations"}[`recv_complete`]),
* if secure-messaging refuses a message, the code can do anything, because the game of
  secure-messaging has already failed.

{ref "models"}[`BraidModel`] in the middle is a choice. Route A relates the code to {ref "models"}[`SPQR.Chunked`] directly.
Route B, the one taken, composes [$`\mathsf{Refines}`](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-refines--statement) with {bpref "bridge_chunked_rel"}[$`\mathsf{ChunkedRel}`].

::: bridgeRoutesFigure
:::

A step of route A mixes two kinds of facts:

:::table +header (align := left)
*
  * About the code (functional correctness)
  * About the models (model matching)
*
  * `Result`: panics, divergence, `Err`
  * Byte fields against typed values
*
  * `u64` and `usize` bounds
  * Epochs: `u64` against natural numbers
*
  * Bytes, slices, serialization
  * Soundness of the Rust stream decoder
*
  * Calls to ML-KEM, HKDF, HMAC
  * Encoder counter modulo $`2^{32}`
*
  * Which random bytes each send reads
  * Deviations of the code from §2.5
:::

Route B proves the left column once, against [`BraidModel`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/Spqr/Specs/Braid/StateMachine/Model.lean#L30), in SparsePostQuantumRatchet-verify,
and the right column in this repository. Therefore, each repository proves facts about what it owns, and `BraidModel` reads like the
specification with each deviation named. A new version of the code redoes $`\mathsf{Refines}` and its
theorems, and the proofs of this repository that unfold extracted functions, for example
[`next_chunk_wrap`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/ErasureCode/NextChunkWrap.lean#L121) and the soundness of the decoder. The cost is one more model to maintain.

# How to model the RNG

The extracted code is deterministic, and VCVio proofs need a distribution. `OsRng` holds no state:
each call of [`fill_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/SrcTranslated/Types.lean#L175) asks the generator of the operating system for new bytes. Every
approach below models these bytes as exactly uniform. `OsRng` does not give exactly uniform
bytes in this sense ({ref "assumptions"}[section 2.3]), so this is an idealization. The approaches differ in how
they state it.

:::table +header (align := left)
*
  * Approach
  * Aeneas unchanged
  * Hypothesis in Lean
  * Cost
*
  * 1. Random tape: sample all bytes first
  * Yes
  * No
  * A tape length per function, and lemmas about unread bytes
*
  * 2. Contract on the generator state
  * Yes
  * Yes
  * Draw counts, and the randomness must live in the generator state
*
  * 3. Oracle program and $`\mathsf{IdealRng}`
  * Yes
  * Yes
  * A hand-written program per function, and a fixed budget
*
  * 4. Sampling effect in the Aeneas `Result` monad
  * No
  * Yes
  * Changes Aeneas for all users, and functional proofs stop at a draw
*
  * 5. Fixed list of buffers and {bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`] (current)
  * Yes
  * Yes
  * The function as its calls of `fill_bytes`, and a fixed budget
:::

This repository used approach 1 before PR #10, and approach 3 after it. Approach 5 copies the premise of
bridging-examples in `BridgingExamples/ByteMask/Oracle/Bridge.lean`. It is in
{bpref "bridge_fill_bytes_bridge"}[] and {bpref "bridge_send_fill_bridge"}[]. The premise $`\mathsf{IdealRng}` of
approach 3, and the proof that it is equivalent to $`\mathsf{fill\_bytes\_bridge}`, are archived at commit
[`496c817`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/tree/496c817). In approaches 3, 4 and 5, the hypothesis asks for exactly
uniform bytes, and `OsRng` does not meet it. A computational hypothesis is open work
({ref "real-generator-premise"}[Appendix B]).
