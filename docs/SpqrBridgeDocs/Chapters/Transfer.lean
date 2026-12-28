import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: transfer of the bound -/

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

#doc (Manual) "Transfer of the bound" =>
%%%
tag := "transfer"
%%%

This section supplies [`GameRel`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Transfer/PotentialTransfer.lean#L64) and the budgeted transfer of the bottom row of the {ref "proof"}[map].
{bpref "bridge_code_correctness"}[] is an instance of the budgeted transfer, and
{bpref "bridge_code_obligations"}[] proves its last premise for the code. The start of {ref "proof"}[chapter 3] shows how the pieces of the proof of
{bpref "bridge_code_correctness"}[] fit.

The section builds a potential $`V_1` for the game of the code from the potential $`V_2` of
{ref "models"}[`SPQR.Chunked`]. $`V_1` meets the premises of the {ref "sm-inputs"}[potential method] of secure-messaging in a budgeted form:
the step premise holds only on states that satisfy an invariant of the code and stay within a
budget of sends. This form gives the same bound for adversaries with fewer sends than the budget.

::: bridgeTransferStepFigure
:::

:::group "bridge_transfer"
The generic transfer of a potential bound, and its instance for the code.
:::

# The generic transfer
%%%
number := false
%%%

In this section, $`S_1` and $`S_2` are SCKA schemes with the same key type.

:::defTitle "bridge_game_rel" "Related game states"
:::

::::definition "bridge_game_rel" (parent := "bridge_transfer") (lean := "SpqrBridge.GameRel")
Let $`R_A` and $`R_B` relate the party states of $`S_1` and $`S_2`, and let $`R_M` relate
their messages. $`\mathsf{GameRel}\ R_A\ R_B\ R_M\ s_1\ s_2` holds for game states $`s_1` and $`s_2` if:

* $`R_A` relates the states of party A, and $`R_B` relates the states of party B,
* $`R_M` relates the recorded messages, and their send epochs are equal,
* the key tables, the counters, the current epochs and the correctness flag are equal.

We write $`s_1 \sim s_2`.

:::leanPillCaption "related game states"
:::

```anchor GameRel (project := ".") (module := SpqrBridge.Transfer.PotentialTransfer)
structure GameRel (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop)
    (RM : Rho₁ → Rho₂ → Prop)
    (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂) : Prop where
  stA : RA s₁.stA s₂.stA
  stB : RB s₁.stB s₂.stB
  keyA : s₂.keyA = s₁.keyA
  keyB : s₂.keyB = s₁.keyB
  msgA : ∀ n, Option.Rel (fun p q => RM p.1 q.1 ∧ q.2 = p.2) (s₁.msgA n) (s₂.msgA n)
  msgB : ∀ n, Option.Rel (fun p q => RM p.1 q.1 ∧ q.2 = p.2) (s₁.msgB n) (s₂.msgB n)
  nA : s₂.nA = s₁.nA
  nB : s₂.nB = s₁.nB
  tcurA : s₂.tcurA = s₁.tcurA
  tcurB : s₂.tcurB = s₁.tcurB
  correct : s₂.correct = s₁.correct
```
::::

:::defTitle "bridge_step_rels" "Related results of one step"
:::

::::definition "bridge_step_rels" (parent := "bridge_transfer") (lean := "SpqrBridge.SendRel, SpqrBridge.RecvRel")
$`\mathsf{SendRel}\ R\ R_M\ r_1\ r_2` holds if both sends refuse, or both succeed with the same key and epoch,
messages related by $`R_M`, and next states related by $`R`.

$`\mathsf{RecvRel}\ R\ r_1\ r_2` holds if the receive of $`S_2` refuses, or if both receives succeed with the
same key and epoch and next states related by $`R`. A refusal of $`S_2` allows any result of
$`S_1`, because it already fails the game of $`S_2`.

:::leanPillCaption "send results"
:::

```anchor SendRel (project := ".") (module := SpqrBridge.Transfer.PotentialTransfer)
def SendRel {St₁ St₂ : Type} (R : St₁ → St₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) :
    Option (Option (ℕ × I) × Rho₁ × ℕ × St₁) → Option (Option (ℕ × I) × Rho₂ × ℕ × St₂) → Prop
  | none, none => True
  | some (k₁, ρ₁, t₁, st₁), some (k₂, ρ₂, t₂, st₂) =>
      k₂ = k₁ ∧ RM ρ₁ ρ₂ ∧ t₂ = t₁ ∧ R st₁ st₂
  | _, _ => False
```

:::leanPillCaption "receive results"
:::

```anchor RecvRel (project := ".") (module := SpqrBridge.Transfer.PotentialTransfer)
def RecvRel {St₁ St₂ : Type} (R : St₁ → St₂ → Prop) :
    Option (Option (ℕ × I) × ℕ × St₁) → Option (Option (ℕ × I) × ℕ × St₂) → Prop
  | _, none => True
  | some (k₁, t₁, st₁), some (k₂, t₂, st₂) => k₂ = k₁ ∧ t₂ = t₁ ∧ R st₁ st₂
  | none, some _ => False
```
::::

:::defTitle "bridge_transfer_potential" "The transferred potential"
:::

::::definition "bridge_transfer_potential" (parent := "bridge_transfer") (lean := "SpqrBridge.transferPotential, SpqrBridge.transferPotential_le_one, SpqrBridge.transferPotential_le") (uses := "bridge_game_rel")
Let $`V_2` be a potential on the game states of $`S_2`. The potential of a game state
$`s_1` of $`S_1` is
$$`V_1(s_1) = \begin{cases} 1 & \text{if the flag of } s_1 \text{ is false,} \\ \min\bigl(1,\ \inf\{\, V_2(s_2) \mid s_1 \sim s_2,\ \exists\, ik,\ \mathit{Inv}_2\ ik\ s_2 \,\}\bigr) & \text{otherwise.} \end{cases}`
An infimum over the empty set is $`\infty`. Therefore, a state with no related state has potential 1.

:::leanPillCaption "transferred potential"
:::

```anchor transferPotential (project := ".") (module := SpqrBridge.Transfer.PotentialTransfer)
noncomputable def transferPotential (s₁ : GameState StA₁ StB₁ I Rho₁) : ℝ≥0∞ :=
  if s₁.correct then
    min 1 (⨅ (s₂ : GameState StA₂ StB₂ I Rho₂)
      (_ : GameRel RA RB RM s₁ s₂ ∧ ∃ ik₂, Inv₂ ik₂ s₂), V₂ s₂)
  else 1
```
::::

*Remark.* Fix a query and a state $`s_1` with flag true, and assume that the obligation of the
query holds at $`s_1` ({bpref "bridge_budgeted_obligations"}[]). For every $`s_2` with
$`s_1 \sim s_2` and $`\mathit{Inv}_2\ s_2`,
$$`\mathbb{E}[V_1(s_1')] \le \mathbb{E}[V_2(s_2')] \le V_2(s_2) + c,`
with $`c = \varepsilon` for a send and $`c = 0` otherwise. The first inequality holds because,
after the coupled step, the states are related again or the game of $`S_2` failed, and then
$`V_2 \ge 1 \ge V_1`. The second is the step premise of $`S_2`. Taking the infimum over $`s_2`
gives the step premise for $`V_1`.

# The game invariant of the code
%%%
number := false
%%%

The step theorems of {ref "step-theorems"}[From `BraidModel` to `SPQR.Chunked`] hold only on the
states of a {bpref "bridge_reach"}[reachable run]. Therefore, the transfer carries an invariant on
the game of the code.

:::defTitle "bridge_code_game_inv" "The game invariant of the code"
:::

::::definition "bridge_code_game_inv" (parent := "bridge_transfer") (lean := "SpqrBridge.RecordedAs, SpqrBridge.CodeGameInv") (uses := "bridge_reach")
$`\mathsf{CodeGameInv}\ s` holds if the party states, recorded messages and send counters of the
game state $`s` come from one run of {bpref "bridge_reach"}[$`\mathsf{CodeReach}`].

:::leanPillCaption "the game invariant of the code"
:::

```anchor CodeGameInv (project := ".") (module := SpqrBridge.Code.GameInvSteps)
def CodeGameInv (s : GameState States States (B 32) Message) : Prop :=
  ∃ mA mB, CodeReach s.stA s.stB mA mB (s.nA + s.nB) ∧
    RecordedAs s.msgA s.nA mA ∧ RecordedAs s.msgB s.nB mB
```
::::

:::defTitle "bridge_epoch_bound" "Epochs never overflow"
:::

::::theorem "bridge_epoch_bound" (parent := "bridge_transfer") (lean := "SpqrBridge.epoch_bound, SpqrBridge.epoch_budget, SpqrBridge.codeGameInv_epochs, SpqrBridge.codeGameInv_init, SpqrBridge.codeGameInv_pres") (uses := "bridge_reach, bridge_code_game_inv")
Let $`\mathsf{CodeReach}\ s_A\ s_B\ m_A\ m_B\ n`. Then the epochs of $`s_A`, of $`s_B` and of every message in
$`m_A \mathbin{+\!\!+} m_B` are at most $`n + 1`. Therefore, if $`n \le q` and $`q + 2 < 2^{64}`, each of these epochs
plus one is less than $`2^{64}`. Moreover, {bpref "bridge_code_game_inv"}[$`\mathsf{CodeGameInv}`] holds initially, every query keeps it,
and under it the party epochs are at most $`n_A + n_B + 1` and the message epochs at most
$`n_A + n_B`.
::::

*Remark.* The code's `u64` epochs and the natural-number epochs of [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Chunked.lean#L100) differ only at
$`2^{64} - 1`. By the theorem above, the transfer needs the step obligations only while at most
$`2^{64} - 2` sends happened, which $`q + 2 < 2^{64}` ensures.

# The budgeted transfer
%%%
number := false
%%%

:::defTitle "bridge_budgeted_obligations" "Budgeted transfer obligations"
:::

::::definition "bridge_budgeted_obligations" (parent := "bridge_transfer") (lean := "SpqrBridge.BudgetedTransferObligations") (uses := "bridge_game_rel, bridge_step_rels")
Let $`\mathit{Inv}_1` be an invariant on the game states of $`S_1`, and let $`\mathit{budget}` bound the
number of sends. $`\mathsf{BudgetedTransferObligations}\ S_1\ S_2\ \mathit{Inv}_2\ \mathit{Inv}_1\ R_A\ R_B\ R_M\ \mathit{budget}` holds if:

* *init*: every initial game state of $`S_1` satisfies $`\mathit{Inv}_1`, and for every pair of
  initial states in the support of $`S_1`, the support of $`S_2` has a related pair.
* *pres*: every query of $`S_1` keeps $`\mathit{Inv}_1`.
* *send*: on related game states $`s_1 \sim s_2` with the flag of $`s_1` true,
  $`\mathit{Inv}_1\ s_1`, $`\mathit{Inv}_2\ s_2` and $`n_A + n_B < \mathit{budget}`, a coupling of
  the two sends satisfies {bpref "bridge_step_rels"}[$`\mathsf{SendRel}`].
* *recv*: under the same premises with $`n_A + n_B \le \mathit{budget}`, on recorded messages with
  the same index and send epoch, related by $`R_M`, the receives satisfy {bpref "bridge_step_rels"}[$`\mathsf{RecvRel}`].

:::leanPillCaption "the budgeted obligations"
:::

```anchor BudgetedTransferObligations (project := ".") (module := SpqrBridge.Transfer.BudgetedPotential)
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
```
::::

:::defTitle "bridge_budgeted_transfer" "Budgeted transfer of a potential bound"
:::

::::theorem "bridge_budgeted_transfer" (parent := "bridge_transfer") (lean := "SpqrBridge.correctness_error_le_of_budgeted_transfer, SpqrBridge.correctness_error_le_of_budgeted_steps") (uses := "bridge_budgeted_obligations, bridge_transfer_potential")
Let $`S_1` and $`S_2` be SCKA schemes with the same key type, let $`\mathit{Inv}_1` be an
invariant on the game states of $`S_1`, and let $`\mathit{budget}` be a natural number. Let
$`\mathit{Inv}_2` be a predicate on the game states of $`S_2`, indexed by the initial key, let
$`V_2` be a function from the game states of $`S_2` to $`[0, \infty]`, and let
$`\varepsilon \in [0, \infty]`. Assume that:

1. $`V_2(s) \ge 1` for every game state $`s` of $`S_2` whose flag is `false`,
2. every initial game state of $`S_2` satisfies $`\mathit{Inv}_2` and has $`V_2 = 0`,
3. every query of $`S_2` keeps $`\mathit{Inv}_2`,
4. for every state $`s` of $`S_2` that satisfies $`\mathit{Inv}_2`, the expected value of $`V_2`
   after a query is at most $`V_2(s) + \varepsilon` for a send query, and at most $`V_2(s)` for
   every other query,
5. $`S_1` meets {bpref "bridge_budgeted_obligations"}[$`\mathsf{BudgetedTransferObligations}`] against $`S_2` with $`\mathit{budget}`.

Then every adversary against $`S_1` with at most $`q < \mathit{budget}` send queries has
correctness error at most $`q\varepsilon`.

:::leanPillCaption "budgeted transfer"
:::

```anchor correctness_error_le_of_budgeted_transfer (project := ".") (module := SpqrBridge.Transfer.BudgetedPotential)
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
```
::::

The theorem does not fix $`\varepsilon`. Premise 4 ties $`\varepsilon` to $`S_2`: a send of
$`S_2` raises $`V_2` by at most $`\varepsilon` in expectation. With premises 1 to 3, this alone
gives the bound $`q\varepsilon` for $`S_2`, by the potential method. Premise 5 carries the bound
to $`S_1`: $`S_1` follows $`S_2` step by step, for at most $`\mathit{budget}` sends. The proof
turns $`V_2` into the {bpref "bridge_transfer_potential"}[potential $`V_1`] of $`S_1` and applies
the potential method to $`S_1`. So the theorem is a reduction: for every $`\varepsilon` that
premises 1 to 4 prove for $`S_2`, the error of $`S_1` is at most $`q\varepsilon`. A large $`\varepsilon` gives a
true but weak bound. For example, for $`q \ge 1`, $`\varepsilon = \infty` gives no information.

For {bpref "bridge_code_correctness"}[], $`\varepsilon` is the correctness error of
{bpref "bridge_code_kem"}[$`\mathsf{codeKem}`]. The lemmas of secure-messaging prove premise 4 for
this $`\varepsilon` and [$`\mathsf{smScheme}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L219), with the potential [$`\mathsf{failurePotential}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/MLKEMBraid/Correctness/Risk.lean#L84)
({ref "sm-inputs"}[section 3.2]). {bpref "bridge_code_obligations"}[] proves
premise 5 for $`\mathsf{codeScheme}`, with $`\mathit{budget} = 2^{64} - 2`. The conclusion is then
the statement of {bpref "bridge_code_correctness"}[]. Under the hypothesis
$`\mathsf{CoefficientFailureBound}`, {bpref "bridge_fips203_correctness"}[] bounds this
$`\varepsilon` by $`2^{-164.8}`.

:::defTitle "bridge_code_obligations" "The code meets the budgeted obligations"
:::

::::theorem "bridge_code_obligations" (parent := "bridge_transfer") (lean := "SpqrBridge.codeBudgetedObligations") (uses := "bridge_budgeted_obligations, bridge_reach, bridge_code_game_inv, bridge_epoch_bound, bridge_init_rel, bridge_send_chunked, bridge_receive_chunked, bridge_obligations")
Let $`\mathsf{sampleInitKey}` be a distribution on {bpref "bridge_code_scheme"}[$`\mathsf{InitKey}`]. Then $`\mathsf{codeScheme}\ \mathsf{sampleInitKey}` meets
$`\mathsf{BudgetedTransferObligations}` against $`\mathsf{smScheme}\ \mathsf{sampleInitKey}`,
with the invariant of [`SPQR.correctness_error_le`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Correctness.lean#L197), the code invariant {bpref "bridge_code_game_inv"}[$`\mathsf{CodeGameInv}`], the
relation {bpref "bridge_ra"}[$`R_A`] for the states of both parties, the relation
{bpref "bridge_rm"}[$`R_M`] of messages, and the budget $`2^{64} - 2`.
::::

The field *init* comes from {bpref "bridge_init_rel"}[], *send* from
{bpref "bridge_send_chunked"}[] and *recv* from {bpref "bridge_receive_chunked"}[]. For a send
below the budget and for a receive up to the budget, {bpref "bridge_epoch_bound"}[] gives the
epoch bounds that these theorems need. At the budget, a receive uses the bound $`n_A + n_B` on the
message epochs.
