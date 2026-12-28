/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Code.Adapter
import SpqrBridge.Code.CodePrims
import SpqrBridge.Transfer.BudgetedPotential

/-!
# The code invariant, the budgeted transfer and `BridgeObligations`

* `CodeGameInv`: the party states and the lists of messages recorded in the transit arrays of a
  code game state come from one `CodeReach` run, and the send counters are the lengths of those
  lists.
* `BudgetedTransferObligations`: the obligations of `TransferObligations` with an invariant `Inv₁`
  of the first scheme, required only on states that satisfy `Inv₁`, for a send below a `budget` of
  sends and for a receive up to it.
* `BridgeObligations`: the facts about the extracted code on the states of reachable runs.

## Main results

Let `S₁` and `S₂` be SCKA schemes with the same epoch-key type.

* `correctness_error_le_of_budgeted_transfer`: if `S₂` meets the premises of the potential method
  with error `ε` and `S₁` meets `BudgetedTransferObligations` against `S₂`, then every adversary
  against `S₁` with at most `q < budget` send queries breaks correctness with probability at most
  `q · ε`.
-/
namespace SpqrBridge

open Aeneas Aeneas.Std Result spqr spqr.v1.chunked.states BraidModel
open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open SCKAScheme

/-! ## The code-side game invariant -/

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

/-- Whether the transit array `msg` with send count `count` records `ms`: `count = ms.length`,
entry `k + 1` of `msg` is `some (ms[k], t)` for some `t` for every `k < count`, and every other
entry is `none`. -/
def RecordedAs (msg : ℕ → Option (Message × ℕ)) (count : ℕ) (ms : List Message) : Prop :=
  count = ms.length ∧ msg 0 = none ∧ ∀ k, (msg (k + 1)).map Prod.fst = ms[k]?

/-- Whether the party states and the message lists recorded in `s.msgA` and `s.msgB` come from one
`CodeReach` run with `s.nA + s.nB` sends, and the lists have lengths `s.nA` and `s.nB`. -/
-- ANCHOR: CodeGameInv
def CodeGameInv (s : GameState States States (B 32) Message) : Prop :=
  ∃ mA mB, CodeReach s.stA s.stB mA mB (s.nA + s.nB) ∧
    RecordedAs s.msgA s.nA mA ∧ RecordedAs s.msgB s.nB mB
-- ANCHOR_END: CodeGameInv

/-! ## The budgeted transfer -/

section Budgeted

variable {IK₁ StA₁ StB₁ Rho₁ Rand₁ IK₂ StA₂ StB₂ Rho₂ Rand₂ I : Type} [DecidableEq I]

/-- The obligations of `TransferObligations` between `S₁` and `S₂`, with an invariant `Inv₁` of
`S₁` that holds initially and that every query keeps. The send obligations hold on states of `Inv₁`
with `nA + nB < budget`, and the receive obligations on states of `Inv₁` with `nA + nB ≤ budget`. -/
-- ANCHOR: BudgetedTransferObligations
structure BudgetedTransferObligations
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    (S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂)
    (Inv₂ : IK₂ → GameState StA₂ StB₂ I Rho₂ → Prop)
    (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
    (budget : ℕ) : Prop where
  init : ∀ ik₁ ∈ support S₁.initKeyGen, ∀ stA₁ ∈ support (S₁.initA ik₁),
    ∀ stB₁ ∈ support (S₁.initB ik₁),
      Inv₁ (initGameState stA₁ stB₁) ∧
      ∃ ik₂ ∈ support S₂.initKeyGen, ∃ stA₂ ∈ support (S₂.initA ik₂),
        ∃ stB₂ ∈ support (S₂.initB ik₂), RA stA₁ stA₂ ∧ RB stB₁ stB₂
  pres : QueryImpl.PreservesInv (sckaCorrectnessImpl S₁) Inv₁
  sendA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM)
  sendB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM)
  recvA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂)
  recvB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)
-- ANCHOR_END: BudgetedTransferObligations

/-- Let `S₁` and `S₂` be SCKA schemes with the same epoch-key type. Assume:

* In the correctness game of `S₂`, `V₂` is at least one when the correctness flag is false.
* Every initial state of `S₂` satisfies `Inv₂` for its initial key, and `V₂` is zero on it.
* Every query of `S₂` preserves `Inv₂` and, on states satisfying it, raises the expected value of
  `V₂` by at most `ε` for a send and by at most zero for other queries.
* `BudgetedTransferObligations S₁ S₂ Inv₂ Inv₁ RA RB RM budget` holds for an invariant `Inv₁`
  of `S₁`, the party-state relations `RA`, `RB` and the message relation `RM`.
* `adv` makes at most `q` send queries and `q < budget`.

Then `1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`. -/
-- ANCHOR: correctness_error_le_of_budgeted_transfer
theorem correctness_error_le_of_budgeted_transfer
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    (S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂)
    (Inv₂ : IK₂ → GameState StA₂ StB₂ I Rho₂ → Prop) (V₂ : GameState StA₂ StB₂ I Rho₂ → ℝ≥0∞)
    (ε : ℝ≥0∞)
    (hV₂ : ∀ s, s.correct = false → 1 ≤ V₂ s)
    (hinit₂ : ∀ ik ∈ support S₂.initKeyGen, ∀ stA ∈ support (S₂.initA ik),
      ∀ stB ∈ support (S₂.initB ik), Inv₂ ik (initGameState stA stB) ∧ V₂ (initGameState stA stB) = 0)
    (hpres₂ : ∀ ik, QueryImpl.PreservesInv (sckaCorrectnessImpl S₂) (Inv₂ ik))
    (hstep₂ : ∀ ik (t : (sckaCorrectnessSpec Rho₂).Domain) s, Inv₂ ik s →
      wp ((sckaCorrectnessImpl S₂ t).run s) (fun z => V₂ z.2) ≤
        V₂ s + if isSendQuery (Rho := Rho₂) t then ε else 0)
    (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) (budget : ℕ)
    (hobl : BudgetedTransferObligations S₁ S₂ Inv₂ Inv₁ RA RB RM budget)
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q) (hqB : q < budget) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤ q * ε
-- ANCHOR_END: correctness_error_le_of_budgeted_transfer
    :=
  correctness_error_le_of_budgeted_steps S₁ S₂ Inv₂ V₂ ε hV₂ hinit₂ hpres₂ hstep₂ Inv₁ RA RB RM
    budget hobl.init hobl.pres hobl.sendA hobl.sendB hobl.recvA hobl.recvB adv q hq hqB

end Budgeted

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
