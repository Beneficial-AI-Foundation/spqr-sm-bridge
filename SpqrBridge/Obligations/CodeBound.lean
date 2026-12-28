/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.Adapter
import SpqrBridge.Code.CodePrims

/-!
# Reachable states and `BridgeObligations`

* `ReachParty` and `ReachRecv`: the party states of a reachable run of the code, and the messages
  that the other party sent in that run.
* `BridgeObligations`: the facts about the extracted code on the states of reachable runs.
-/
namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel

/-! ## Reachable states -/

/-- Whether `s` is the state of one party in a reachable run of the code with `n` sends. -/
-- ANCHOR: ReachParty
def ReachParty (s : States) (n : ℕ) : Prop :=
  ∃ sA sB mA mB, CodeReach sA sB mA mB n ∧ (s = sA ∨ s = sB)
-- ANCHOR_END: ReachParty

/-- Whether `s` is the state of one party in a reachable run of the code with `n` sends, and `msg`
is a message that the other party sent in that run. -/
-- ANCHOR: ReachRecv
def ReachRecv (s : States) (msg : Message) (n : ℕ) : Prop :=
  ∃ sA sB mA mB, CodeReach sA sB mA mB n ∧ ((s = sA ∧ msg ∈ mB) ∨ (s = sB ∧ msg ∈ mA))
-- ANCHOR_END: ReachRecv

/-! ## The facts about the code -/

/-- The facts about the extracted code on a state `s` of one party in a reachable run. If
`s.epochOf.val + 1 < 2⁶⁴`, sends with `sendLen s` bytes succeed and take the `BraidModel` send
step. If `msg` is a message of the other party in that run and `msg.epoch.val + 1 < 2⁶⁴`, the code
accepts `msg` whenever `BraidModel` accepts it. -/
-- ANCHOR: BridgeObligations
structure BridgeObligations : Prop where
  /-- From a reachable state `s` with `s.epochOf.val + 1 < 2⁶⁴`, a send with `sendLen s` bytes
  succeeds. -/
  send_total : ∀ (s : States) (n : ℕ) (buf : Slice Std.U8), ReachParty s n →
    s.epochOf.val + 1 < 2 ^ 64 → buf.length = sendLen s →
      ∃ out, codeSend s buf = some out
  /-- If `ReachRecv s msg n`, `s` refines `σ`, `msg.epoch.val + 1 < 2⁶⁴` and `BraidModel` accepts
  `absMsg msg` in `σ`, the code accepts `msg` in `s` with a state that refines the new model state
  and the corresponding key. -/
  recv_complete : ∀ (s : States) (n : ℕ) (σ σ' : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (msg : Message) (k : Option Key),
    ReachRecv s msg n → Refines s σ → msg.epoch.val + 1 < 2 ^ 64 →
      BraidModel.receive codePrims σ (absMsg msg) = some (σ', k) →
        ∃ out, codeRecv s msg = some out ∧ Refines out.state σ' ∧ out.key.map absKey = k
  /-- If `s` is reachable, refines `σ` and satisfies `s.epochOf.val + 1 < 2⁶⁴`, a successful send
  with `sendLen s` bytes `buf` gives a state, message and key that correspond to the outputs of
  `BraidModel.send` on `σ` and `buf`. -/
  send_refines_bytes : ∀ (s : States) (n : ℕ) (σ : BraidModel.State encoding.polynomial.PolyEncoder
      encoding.polynomial.PolyDecoder) (buf : Slice Std.U8) (out : v1.chunked.states.Send),
    ReachParty s n → s.epochOf.val + 1 < 2 ^ 64 → buf.length = sendLen s →
      Refines s σ → codeSend s buf = some out →
        Refines out.state (BraidModel.send codePrims σ buf.val).1 ∧
          absMsg out.msg = (BraidModel.send codePrims σ buf.val).2.1 ∧
          out.key.map absKey = (BraidModel.send codePrims σ buf.val).2.2
-- ANCHOR_END: BridgeObligations

end SpqrBridge
