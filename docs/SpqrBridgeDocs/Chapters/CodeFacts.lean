import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: the facts about the code -/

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

#doc (Manual) "The facts `BridgeObligations`" =>
%%%
tag := "code-facts"
%%%

:::group "bridge_code_facts"
The facts about the extracted code that the transfer uses, and their proofs.
:::

`BridgeObligations` has three fields. Each field is a statement about the code, and theorems of
SparsePostQuantumRatchet-verify prove it. The three nodes below quote the proofs in
`SpqrBridge/Obligations.lean`.

Each proof uses the shape invariant `ShapeInv` of SparsePostQuantumRatchet-verify. Every state of
a run of the code satisfies it (`codeReach_shapeInv`): the initial states do (`init_a_ok`,
`init_b_ok`), and each successful step keeps it (`shapeInv_send`, `shapeInv_recv`).

:::defTitle "bridge_send_total" "A reachable send succeeds"
:::

::::theorem "bridge_send_total" (parent := "bridge_code_facts") (lean := "SpqrBridge.send_total") (uses := "bridge_reach, bridge_send_program")
Let `ReachParty s n`, let the epoch of `s` plus one be less than $`2^{64}`, and let `buf` be a
buffer of length `sendLen s`. Then `codeSend s buf = some out` for some `out`.

This is the field `send_total`, issue
[#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785),
statement 1.

:::leanPillCaption "A reachable send succeeds"
:::

```anchor send_total (project := ".") (module := SpqrBridge.Obligations)
theorem send_total (s : States) (n : ℕ) (buf : Slice Std.U8) (hreach : ReachParty s n)
    (_hep : s.epochOf.val + 1 < 2 ^ 64) (hbuf : buf.length = sendLen s) :
    ∃ out, codeSend s buf = some out
```
::::

:::proof "bridge_send_total"
`ReachParty s n` gives a `BraidModel` state that `s` refines (`reachParty_refines`), and
`ShapeInv s`. Then the upstream `send_ok` with `codePrims_seededAgrees` gives the result. The
bound on the epoch is not used.
:::

:::defTitle "bridge_recv_complete" "A reachable receive is complete"
:::

::::theorem "bridge_recv_complete" (parent := "bridge_code_facts") (lean := "SpqrBridge.recv_complete") (uses := "bridge_reach, bridge_refines")
Let `ReachRecv s msg n`, let `Refines s σ`, and let the epoch of `msg` plus one be less than
$`2^{64}`. If `BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)`, then
`codeRecv s msg = some out` for some `out` with `Refines out.state σ'` and the key `k`.

This is the field `recv_complete`, issue
[#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785),
statement 2.

:::leanPillCaption "A reachable receive is complete"
:::

```anchor recv_complete (project := ".") (module := SpqrBridge.Obligations)
theorem recv_complete (s : States) (n : ℕ)
    (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder encoding.polynomial.PolyDecoder)
    (msg : Message) (k : Option Key) (hreach : ReachRecv s msg n) (hσ : Refines s σ)
    (hep : msg.epoch.val + 1 < 2 ^ 64)
    (hm : BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)) :
    ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k
```
::::

:::proof "bridge_recv_complete"
The upstream `recv_ok` bounds the epoch of the state, not of the message. The two bounds differ
only for a stale message, which has a lower epoch than the state. A stale message leaves the
state unchanged and outputs no key (`codeRecv_stale`), and `recv_refines` gives the rest. For any
other message, the bound on the message gives the bound on the state. This is
`recv_complete_of_state_epoch`. The version with the bound on the state is `recv_ok` with
`ShapeInv s`, which `ReachRecv s msg n` gives.
:::

:::defTitle "bridge_send_refines_bytes" "A reachable send uses the bytes of the RNG"
:::

::::theorem "bridge_send_refines_bytes" (parent := "bridge_code_facts") (lean := "SpqrBridge.send_refines_bytes") (uses := "bridge_reach, bridge_refines, bridge_send_program")
Let `ReachParty s n`, let the epoch of `s` plus one be less than $`2^{64}`, let `buf` have length
`sendLen s`, let `Refines s σ`, and let `codeSend s buf = some out`. Let
`(σ', m, k) = BraidModel.send codePrims σ buf`. Then `Refines out.state σ'`,
`absMsg out.msg = m`, and the key of `out` is `k`.

This is the field `send_refines_bytes`, issue
[#787](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/787),
statement 5. It names the bytes that `send_refines` leaves open: they are the buffer that
`fill_bytes` returned.

:::leanPillCaption "A reachable send uses the bytes of the RNG"
:::

```anchor send_refines_bytes (project := ".") (module := SpqrBridge.Obligations)
theorem send_refines_bytes (s : States) (n : ℕ)
    (σ : BraidModel.State encoding.polynomial.PolyEncoder encoding.polynomial.PolyDecoder)
    (buf : Slice Std.U8) (out : v1.chunked.states.Send) (hreach : ReachParty s n)
    (_hep : s.epochOf.val + 1 < 2 ^ 64) (hbuf : buf.length = sendLen s) (hσ : Refines s σ)
    (hout : codeSend s buf = some out) :
    Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
      absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
      out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2
```
::::

:::proof "bridge_send_refines_bytes"
The upstream `send_ok` gives an `out'` with `codeSend s buf = some out'` and the three equations.
`codeSend s buf = some out` gives `out = out'`. The bound on the epoch is not used.
:::

:::defTitle "bridge_obligations" "The facts `BridgeObligations`"
:::

::::definition "bridge_obligations" (parent := "bridge_code_facts") (lean := "SpqrBridge.BridgeObligations")
`BridgeObligations` is the proposition with the three fields `send_total`, `recv_complete` and
`send_refines_bytes`. `send_chunked` and `receive_chunked` take it as a premise.

:::leanPillCaption "the three facts"
:::

```anchor BridgeObligations (project := ".") (module := SpqrBridge.CodeBound)
structure BridgeObligations : Prop where
  /-- Let `ReachParty s n`, `s.epochOf.val + 1 < 2 ^ 64` and `buf.length = sendLen s`. Then
  `codeSend s buf = some out` for some `out`. Issue #785, statement 1. -/
  send_total : ∀ (s : States) (n : ℕ) (buf : Slice Std.U8), ReachParty s n →
    s.epochOf.val + 1 < 2 ^ 64 → buf.length = sendLen s →
      ∃ out, codeSend s buf = some out
  /-- Let `ReachRecv s msg n`, `Refines s σ` and `msg.epoch.val + 1 < 2 ^ 64`. If
  `BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)`, then `codeRecv s msg = some out` for
  some `out` with `Refines out.state σ'` and `out.key.map absKey = k`. Issue #785, statement 2. -/
  recv_complete : ∀ (s : States) (n : ℕ) (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (msg : Message) (k : Option Key),
    ReachRecv s msg n → Refines s σ → msg.epoch.val + 1 < 2 ^ 64 →
      BraidModel.receive codePrims σ (absMsg msg) = some (σ', k) →
        ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k
  /-- Let `ReachParty s n`, `s.epochOf.val + 1 < 2 ^ 64`, `buf.length = sendLen s`,
  `Refines s σ` and `codeSend s buf = some out`. Let `(σ', m, k) = BraidModel.send codePrims σ buf.val`.
  Then `Refines out.state σ'`, `absMsg out.msg = m` and `out.key.map absKey = k`. Issue #787,
  statement 5. -/
  send_refines_bytes : ∀ (s : States) (n : ℕ) (σ : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (buf : Slice Std.U8) (out : v1.chunked.states.Send),
    ReachParty s n → s.epochOf.val + 1 < 2 ^ 64 → buf.length = sendLen s →
      Refines s σ → codeSend s buf = some out →
        Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
          absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
          out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2
```
::::

:::defTitle "bridge_obligations_proof" "The facts hold"
:::

::::theorem "bridge_obligations_proof" (parent := "bridge_code_facts") (lean := "SpqrBridge.bridgeObligations") (uses := "bridge_obligations, bridge_send_total, bridge_recv_complete, bridge_send_refines_bytes")
`BridgeObligations` holds.

:::leanPillCaption "The facts hold"
:::

```anchor bridgeObligations (project := ".") (module := SpqrBridge.Obligations)
theorem bridgeObligations : BridgeObligations
```
::::

:::proof "bridge_obligations_proof"
The fields are {uses "bridge_send_total"}[], {uses "bridge_recv_complete"}[] and
{uses "bridge_send_refines_bytes"}[].
:::

The fields take the premises that the proof can supply from the invariant `CodeGameInv` of the
code's game:

* the state is reachable (`ReachParty`): a run of the code's own sends, and of receives of sent
  messages, ends in it,
* the epoch leaves room for one more,
* `send_total` and `send_refines_bytes` cover only buffers of length `sendLen s`: 64, 32 or 0
  bytes,
* `recv_complete` covers only messages that the other party sent in the same run (`ReachRecv`).

The adapter maps a panic, a divergence and a Rust `Err` to a refused call. The game treats the
two directions differently. A refused send leaves the game unchanged. A refused delivery of a
recorded message sets the correctness flag to false. So the bound alone does not exclude a code
that refuses every send. `send_total` excludes it.
