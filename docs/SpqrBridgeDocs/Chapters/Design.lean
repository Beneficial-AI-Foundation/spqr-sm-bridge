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
because `send` maps a state to a state and the two state types differ. SpqrBridge uses one
relation {bpref "bridge_ra"}[$`R_A`] for both parties. The step facts also
need a reachability invariant ({bpref "bridge_reach"}[$`\mathsf{CodeReach}`]), because on other states they fail or no
theorem states them:

* at the epoch $`2^{64} - 1`, the code can refuse a step that secure-messaging takes,
* the facts that a step of the code succeeds assume a state of a run ({bpref "bridge_send_total"}[`send_total`]), and also a
  message that the other party sent in it ({bpref "bridge_recv_complete"}[`recv_complete`]),
* if secure-messaging refuses a message, the code can do anything, because the game of
  secure-messaging has already failed.

{bpref "bridge_braid_model"}[`BraidModel`] in the middle is a choice. Route A relates the code to {ref "model-chunked"}[`SPQR.Chunked`] directly.
Route B, the one taken, composes [$`\mathsf{Refines}`](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-refines--statement) with {bpref "bridge_chunked_rel"}[$`\mathsf{ChunkedRel}`].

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

Route B proves the left column once, against `BraidModel`, in SparsePostQuantumRatchet-verify,
and the right column in this repository. Therefore, each repository proves facts about what it owns, and `BraidModel` reads like the
specification with each deviation named. A new version of the code redoes $`\mathsf{Refines}` and its
theorems, and the proofs of this repository that unfold extracted functions, for example
{bpref "bridge_send_eq_prog"}[`send_eq_prog`], [`next_chunk_wrap`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/a11cb6b3f7b89e2289a5143c7376e75a8c8e48b0/SpqrBridge/NextChunkWrap.lean#L121) and the soundness of the decoder. The cost is one more model to maintain.

# How to model the RNG

The extracted code is deterministic, and VCVio proofs need a distribution. `OsRng` holds no state:
each call of `fill_bytes` asks the generator of the operating system for new bytes. Every
approach below trusts that these bytes are uniform. They differ in how they state the hypothesis.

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
  * 2. Contract on the generator state ($`\mathsf{RngContract}`)
  * Yes
  * Yes
  * Draw counts, and the randomness must live in the generator state
*
  * 3. Oracle program and {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`] (current)
  * Yes
  * Yes
  * A hand-written program per function, and a fixed budget
*
  * 4. Sampling effect in the Aeneas `Result` monad
  * No
  * Yes
  * Changes Aeneas for all users, and functional proofs stop at a draw
:::

This repository used approach 1 before PR #10. Approach 3 is in {bpref "bridge_send_program"}[]
and {bpref "bridge_ideal_rng"}[]. In approaches 3 and 4, the claim that `OsRng` meets the
hypothesis stays outside Lean.
