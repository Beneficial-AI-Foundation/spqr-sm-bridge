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

`BridgeObligations` has three fields, each a statement about the code. They take the premises
that the invariant `CodeGameInv` supplies: a reachable state, an epoch below $`2^{64} - 1`, a
buffer of length `sendLen s`, and, for `recv`, a message that the other party sent in the same
run. Theorems of SparsePostQuantumRatchet-verify prove them, with its shape invariant
`ShapeInv`. Every state of a run satisfies `ShapeInv` (`codeReach_shapeInv`, from `init_a_ok`,
`init_b_ok`, `shapeInv_send` and `shapeInv_recv`).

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
`ReachParty s n` gives a `BraidModel` state that `s` refines (`reachParty_refines`) and
`ShapeInv s`. Apply `send_ok` with `codePrims_seededAgrees`. The epoch bound is not used.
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
`recv_ok` bounds the epoch of the state, not of the message. The bounds differ only for a stale
message, which leaves the state unchanged and outputs no key (`codeRecv_stale`), and there
`recv_refines` applies. For other messages, the bound on the message gives the bound on the state
(`recv_complete_of_state_epoch`), and `recv_ok` applies with `ShapeInv s`.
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
statement 5. It names the bytes that `send_refines` leaves open.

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
`send_ok` gives `out'` with `codeSend s buf = some out'` and the three equations, and
`out = out'`. The epoch bound is not used.
:::

:::defTitle "bridge_obligations" "The facts `BridgeObligations`"
:::

::::definition "bridge_obligations" (parent := "bridge_code_facts") (lean := "SpqrBridge.BridgeObligations")
`BridgeObligations` is the conjunction of `send_total`, `recv_complete` and
`send_refines_bytes`. It is a premise of `send_chunked` and `receive_chunked`.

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

*Remark.* A refused send leaves the game unchanged, so the bound alone does not exclude a code
that refuses every send. `send_total` excludes it.
