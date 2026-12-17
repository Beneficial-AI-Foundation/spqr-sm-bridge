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

#doc (Manual) "Design notes" =>
%%%
tag := "design-notes"
%%%

This chapter records two design choices of the proof and the alternatives to them. It has no
blueprint nodes.

# Why `BraidModel` is in the middle

A simpler plan maps the functions one by one: `send` to `send`, `recv` to `recv`, `init` to
`init`. The bridge contains that mapping: `send_chunked`, `receive_chunked` and the *init*
obligation. The transfer theorem takes exactly these three as input. But the statement of each
step needs three facts about states.

* *Related inputs* (`RA s st`). The types of the two machines differ, so their states cannot be
  equal.
* *A reachable state* (`ReachParty s`). A run from `init` ends in `s`.
* *An epoch below the `u64` limit.*

The output of a send depends on its input state, and that state depends on the earlier calls.
So the proof carries `RA` from `init` to every step of the run. One square for each function,
chained along a run, is a simulation between two state machines. The mapping of one function is
one step of it.

For an arbitrary pair of related states, the step is false or not claimed:

* At the epoch $`2^{64} - 1`, the code refuses and secure-messaging continues.
* For a state that no run produces, #785 and #787 make no claim about `send`.
* For a message that the other party never sent, there is no claim about `recv`.
* If secure-messaging refuses a message, the code can do anything. This case is reachable. The
  game permits it because the game of secure-messaging has failed already. An equality of two
  functions cannot state this.

`CodeReach` is inductive over `init`, `send` and `recv` of both parties, so "reachable" needs the
machine. The following table separates the parts that the proof needs from the parts that are a
choice.

:::table +header (align := left)
*
  * Part
  * Needed
  * Reason
*
  * A relation between code states and secure-messaging states (`RA`)
  * Yes
  * The types differ, and `send` takes a state and returns one.
*
  * A reachability invariant (`CodeReach`)
  * Yes
  * The step facts fail, or are not claimed, outside it.
*
  * A game-level argument (invariant and potential)
  * Yes
  * The property is about runs of two parties.
*
  * A map of states for corruptions
  * For security
  * The adversary of a security game reads the state.
*
  * `BraidModel` between the code and secure-messaging
  * A choice
  * One direct relation is possible (route A below).
*
  * The eleven named states
  * Not a choice of this repository
  * The Rust type `States` is an enum, and `send` matches on it.
:::

::: bridgeRoutesFigure
:::

Both routes must give one relation `RA` between code states and secure-messaging states, with
coupled sends and receives that keep it until secure-messaging fails. Route B builds `RA` as a
composition through `BraidModel`. A step of route A relates one Rust step to one `SPQR.Chunked`
step, so it mixes two kinds of facts:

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
  * Streaming decoder against set decoder
*
  * Calls to ML-KEM, HKDF, HMAC
  * Encoder counter modulo $`2^{32}`
*
  * Which random bytes each send reads
  * Deviations of the code from §2.5
:::

Route A needs the left column too. It can reuse lemmas of SparsePostQuantumRatchet-verify, but it
states each step against the types of secure-messaging. Route B states the facts about the code
once, against `BraidModel`, in SparsePostQuantumRatchet-verify (`Refines`, #785, #787). This
repository states the facts about the models (`ChunkedRel`).

The reasons for route B:

* Each repository proves what it owns: the facts about the Rust code next to the extraction, and
  the facts about secure-messaging's model next to secure-messaging.
* If the interface of `BraidModel` stays stable, a change on one side redoes one relation only. A
  new version of the code redoes `Refines`. A new model needs a new relation from `BraidModel`.
* `BraidModel` reads like the specification, with each deviation named.

The cost is one more model to maintain. `ChunkedRel` still needs two facts about the code: the
Rust decoder is sound, and the encoder counter wraps.

# How to model the RNG

The extracted code is deterministic. Its `fill_bytes` returns what the generator writes: one
fixed answer for each generator state. VCVio proofs need a distribution. Inside `send`, each call
of `fill_bytes` on `OsRng` is a system call, and `OsRng` holds no state. Every approach below
trusts that the bytes of the kernel are uniform. They differ in how they state the hypothesis
"if the generator gives uniform bytes".

1. *Random tape.* Sample all the bytes first, and let the code read them. This needs no change to
   Aeneas, and it is simple. But the hypothesis is prose, not Lean. Each function needs a tape
   length, and the proofs need lemmas about the bytes that the code does not read. This
   repository used a tape before PR #10.
2. *Contract on the generator state.* Assume what the state looks like before each draw
   (`RngContract`). The hypothesis is in Lean. Each function needs a count of draws, and the
   randomness must come from the generator state, but `OsRng` keeps it in the operating system.
3. *Oracle program and `IdealRng`.* This is the current approach
   ({bpref "bridge_send_program"}[], {bpref "bridge_ideal_rng"}[]). The extracted function, run
   with a generator that returns `b`, takes the bytes as an argument. The hypothesis is in Lean,
   and it is not empty: a uniform tape meets it. Each function needs a hand-written program, the
   budget is fixed, and each program has one generator state.
4. *Sampling effect in `Result`.* Sample the bytes inside the code, at the call. The hypothesis is
   in Lean, no extra program is needed, and the approach fits a stateless `OsRng`. But it changes
   the `Result` monad of Aeneas for all its users, and functional proofs stop at a draw.

:::table +header (align := left)
*
  * Approach
  * Aeneas unchanged
  * Hypothesis in Lean
  * Extra work
*
  * 1. Random tape
  * Yes
  * No
  * A tape length
*
  * 2. Contract on the state
  * Yes
  * Yes
  * Draw counts
*
  * 3. Oracle program
  * Yes
  * Yes
  * A program for each function
*
  * 4. Sampling effect
  * No
  * Yes
  * None
:::

In approaches 3 and 4, the claim that `OsRng` meets the hypothesis stays outside Lean.
