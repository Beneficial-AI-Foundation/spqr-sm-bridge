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

secure-messaging proves its bound with the potential method ({bpref "sm_potential_method"}[]):
an invariant $`\mathit{Inv}_2` and a potential $`V_2` on the game states of `SPQR.Chunked`. This
chapter builds a potential $`V_1` on the game states of the code from $`V_2`, and proves that
$`V_1` meets the premises of the same method. The game states of the two schemes are related
query by query, with the step theorems of the chapter {ref "relation"}[From BraidModel to SPQR.Chunked].

::: bridgeTransferStepFigure
:::

:::group "bridge_transfer"
The generic transfer of a potential bound, and its instance for the code.
:::

# The generic transfer

The definitions and theorems of this section hold for two arbitrary SCKA schemes $`S_1` and
$`S_2` with the same key type.

:::defTitle "bridge_game_rel" "Related game states"
:::

::::definition "bridge_game_rel" (parent := "bridge_transfer") (lean := "SpqrBridge.GameRel") (uses := "sm_correctness_game")
Let $`R_A` and $`R_B` relate the party states of $`S_1` and $`S_2`, and let $`R_M` relate
their messages. `GameRel RA RB RM s₁ s₂` holds if the party states of the game states
$`s_1` and $`s_2` are related by $`R_A` and $`R_B`, the recorded messages are related by
$`R_M` with equal send epochs, and the key tables, the counters, the current epochs and the
correctness flag are equal. We write $`s_1 \sim s_2`.

:::leanPillCaption "related game states"
:::

```anchor GameRel (project := ".") (module := SpqrBridge.PotentialTransfer)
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
`SendRel R RM r₁ r₂` holds if both sends refuse, or both succeed with the same key and epoch,
messages related by $`R_M`, and next states related by $`R`.

`RecvRel R r₁ r₂` holds if the receive of $`S_2` refuses, or if both receives succeed with the
same key and epoch and next states related by $`R`. A refusal of $`S_2` is compatible with any
result of $`S_1`, because it clears the correctness flag of the game of $`S_2`.

:::leanPillCaption "send results"
:::

```anchor SendRel (project := ".") (module := SpqrBridge.PotentialTransfer)
def SendRel {St₁ St₂ : Type} (R : St₁ → St₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) :
    Option (Option (ℕ × I) × Rho₁ × ℕ × St₁) → Option (Option (ℕ × I) × Rho₂ × ℕ × St₂) → Prop
  | none, none => True
  | some (k₁, ρ₁, t₁, st₁), some (k₂, ρ₂, t₂, st₂) =>
      k₂ = k₁ ∧ RM ρ₁ ρ₂ ∧ t₂ = t₁ ∧ R st₁ st₂
  | _, _ => False
```

:::leanPillCaption "receive results"
:::

```anchor RecvRel (project := ".") (module := SpqrBridge.PotentialTransfer)
def RecvRel {St₁ St₂ : Type} (R : St₁ → St₂ → Prop) :
    Option (Option (ℕ × I) × ℕ × St₁) → Option (Option (ℕ × I) × ℕ × St₂) → Prop
  | _, none => True
  | some (k₁, t₁, st₁), some (k₂, t₂, st₂) => k₂ = k₁ ∧ t₂ = t₁ ∧ R st₁ st₂
  | none, some _ => False
```
::::

:::defTitle "bridge_transfer_obligations" "Transfer obligations"
:::

::::definition "bridge_transfer_obligations" (parent := "bridge_transfer") (lean := "SpqrBridge.TransferObligations") (uses := "bridge_game_rel, bridge_step_rels")
`TransferObligations S₁ S₂ Inv₂ RA RB RM` holds if:

* *init*: every pair of initial states that $`S_1` can start in is related to a pair that
  $`S_2` can start in. This is a statement about supports only.
* *send*: on related game states, with the flag of $`s_1` true and $`\mathit{Inv}_2\ s_2`, the
  sends of the two schemes are coupled on `SendRel`. The obligation asks for the coupling only.
  For the code, {bpref "bridge_send_chunked"}[] builds it from equal byte samples.
* *recv*: on related game states and related recorded messages, the receives satisfy
  `RecvRel`. If $`S_2` accepts, $`S_1` accepts too, with related results.

:::leanPillCaption "the transfer obligations"
:::

```anchor TransferObligations (project := ".") (module := SpqrBridge.PotentialTransfer)
structure TransferObligations [DecidableEq I]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    (S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂)
    (Inv₂ : IK₂ → GameState StA₂ StB₂ I Rho₂ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) : Prop where
  init : ∀ ik₁ ∈ support S₁.initKeyGen, ∀ stA₁ ∈ support (S₁.initA ik₁),
    ∀ stB₁ ∈ support (S₁.initB ik₁),
      ∃ ik₂ ∈ support S₂.initKeyGen, ∃ stA₂ ∈ support (S₂.initA ik₂),
        ∃ stB₂ ∈ support (S₂.initB ik₂), RA stA₁ stA₂ ∧ RB stB₁ stB₂
  sendA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM)
  sendB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM)
  recvA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂)
  recvB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)
```
::::

:::defTitle "bridge_transfer_potential" "The transferred potential"
:::

::::definition "bridge_transfer_potential" (parent := "bridge_transfer") (lean := "SpqrBridge.transferPotential, SpqrBridge.transferPotential_le_one, SpqrBridge.transferPotential_le") (uses := "bridge_game_rel")
Let $`V_2` be a potential on the game states of $`S_2`. The potential of a game state
$`s_1` of $`S_1` is
$$`V_1(s_1) = \begin{cases} 1 & \text{if the flag of } s_1 \text{ is false,} \\ \min\bigl(1,\ \inf\{\, V_2(s_2) \mid s_1 \sim s_2,\ \exists\, ik,\ \mathit{Inv}_2\ ik\ s_2 \,\}\bigr) & \text{otherwise.} \end{cases}`
An infimum over the empty set is $`\infty`, so a state with no related state has potential 1.

:::leanPillCaption "transferred potential"
:::

```anchor transferPotential (project := ".") (module := SpqrBridge.PotentialTransfer)
noncomputable def transferPotential (s₁ : GameState StA₁ StB₁ I Rho₁) : ℝ≥0∞ :=
  if s₁.correct then
    min 1 (⨅ (s₂ : GameState StA₂ StB₂ I Rho₂)
      (_ : GameRel RA RB RM s₁ s₂ ∧ ∃ ik₂, Inv₂ ik₂ s₂), V₂ s₂)
  else 1
```
::::

The step bound survives the infimum and the cap. Fix a query and a code state $`s_1` with flag
true. For *every* related $`s_2` with $`\mathit{Inv}_2\ s_2`,
$$`\mathbb{E}[V_1(s_1')] \le \mathbb{E}[V_2(s_2')] \le V_2(s_2) + c,`
with $`c = \varepsilon` for a send and $`c = 0` for every other query. The first inequality
holds because, after the coupled step, the states are related again, or the game of $`S_2`
failed. A failed game of $`S_2` has $`V_2 \ge 1 \ge V_1`. The second inequality is the step
premise of $`S_2`. The bound holds for every related $`s_2`, so it holds for the infimum. No
witness is chosen, and the two games need not show the adversary equal values.

:::defTitle "bridge_spqr_transfer" "Transfer of the SPQR bound"
:::

::::theorem "bridge_spqr_transfer" (parent := "bridge_transfer") (lean := "SpqrBridge.spqr_correctness_error_le_of_transfer, SpqrBridge.correctness_error_le_of_transfer, SpqrBridge.spqr_potential_ge_one, SpqrBridge.spqr_potential_init") (uses := "bridge_transfer_obligations, bridge_transfer_potential, sm_potential_method, sm_spqr_correctness")
Let $`S_1` be an SCKA scheme with the epoch keys of `SPQR.scheme P auth sampleInitKey`. Let
$`S_1` meet `TransferObligations` against that scheme, with the invariant of
`SPQR.correctness_error_le`. Let the four stream decoders of `P` be sound. Then every adversary
against $`S_1` with at most $`q` send queries has correctness error at most $`q\varepsilon`,
where $`\varepsilon` is the correctness error of the KEM of `P`.

```anchor spqr_correctness_error_le_of_transfer (project := ".") (module := SpqrBridge.PotentialTransferSPQR)
theorem spqr_correctness_error_le_of_transfer
    (P : SPQR.Parameters ProbComp) [DecidableEq P.K] [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    {IK₁ StA₁ StB₁ Rho₁ Rand₁ : Type}
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ P.EpochKey Rho₁ Rand₁)
    (RA : StA₁ → SPQR.Chunked.PartyState P AuthState → Prop)
    (RB : StB₁ → SPQR.Chunked.PartyState P AuthState → Prop)
    (RM : Rho₁ → SPQR.Chunked.Message P.Sym → Prop)
    (hob : TransferObligations S₁ (SPQR.scheme P auth sampleInitKey)
      (fun ik s => Braid.CorrectnessInv auth ik (SPQR.GameState.toBraid s) ∧
        SPQR.Ct1AckInv s) RA RB RM)
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
```
::::

:::proof "bridge_spqr_transfer"
Apply {uses "sm_potential_method"}[] to $`S_1` with the potential $`V_1` of
{uses "bridge_transfer_potential"}[]. The potential of secure-messaging is at least 1 on a failed
game (`spqr_potential_ge_one`) and 0 at the start (`spqr_potential_init`). The step premise of
$`S_1` follows from the step premise of `SPQR.scheme` and the obligations, as above.
:::

# Reachable runs

The step theorems of the code do not hold for every pair of related states. They hold on the
states that a run of the code reaches, and on messages that the other party sent in that run.
For example, at the epoch $`2^{64} - 1` the code refuses where secure-messaging continues, and
`recv_complete` makes no claim about a message that nobody sent. So the transfer carries an
invariant on the game of the code too.

:::defTitle "bridge_reach" "Reachable runs of the code"
:::

::::definition "bridge_reach" (parent := "bridge_transfer") (lean := "SpqrBridge.CodeReach, SpqrBridge.ReachParty, SpqrBridge.ReachRecv, SpqrBridge.RecordedAs, SpqrBridge.CodeGameInv") (uses := "bridge_code_scheme")
`CodeReach sA sB mA mB n` holds if a run of the code from `init` ends in the party states
`sA` and `sB`, after `n` successful sends, where `mA` and `mB` are the messages that each party
sent. The run is built from `init`, from sends with a buffer of length `sendLen`, and from
receives of messages that the other party sent.

`ReachParty s n` holds if `s` is a party state of such a run. `ReachRecv s msg n` also requires
that `msg` is a message that the other party sent in that run. `CodeGameInv s` holds if the
party states, the recorded messages and the send counters of the game state `s` are those of
one `CodeReach` run.

:::leanPillCaption "reachable runs"
:::

```anchor CodeReach (project := ".") (module := SpqrBridge.Adapter)
inductive CodeReach : States → States → List Message → List Message → ℕ → Prop
  | init (k : InitKey) : CodeReach (initAState k) (initBState k) [] [] 0
  | sendA {sA sB mA mB n} (buf : Slice Std.U8) (out : v1.chunked.states.Send) :
      CodeReach sA sB mA mB n → buf.length = sendLen sA → codeSend sA buf = some out →
      CodeReach out.state sB (mA ++ [out.msg]) mB (n + 1)
  | sendB {sA sB mA mB n} (buf : Slice Std.U8) (out : v1.chunked.states.Send) :
      CodeReach sA sB mA mB n → buf.length = sendLen sB → codeSend sB buf = some out →
      CodeReach sA out.state mA (mB ++ [out.msg]) (n + 1)
  | recvA {sA sB mA mB n} (m : Message) (out : v1.chunked.states.Recv) :
      CodeReach sA sB mA mB n → m ∈ mB → codeRecv sA m = some out →
      CodeReach out.state sB mA mB n
  | recvB {sA sB mA mB n} (m : Message) (out : v1.chunked.states.Recv) :
      CodeReach sA sB mA mB n → m ∈ mA → codeRecv sB m = some out →
      CodeReach sA out.state mA mB n
```

:::leanPillCaption "the game invariant of the code"
:::

```anchor CodeGameInv (project := ".") (module := SpqrBridge.CodeBound)
def CodeGameInv (s : GameState States States (B 32) Message) : Prop :=
  ∃ mA mB, CodeReach s.stA s.stB mA mB (s.nA + s.nB) ∧
    RecordedAs s.msgA s.nA mA ∧ RecordedAs s.msgB s.nB mB
```

```anchor ReachParty (project := ".") (module := SpqrBridge.CodeBound)
def ReachParty (s : States) (n : ℕ) : Prop :=
  ∃ sA sB mA mB, CodeReach sA sB mA mB n ∧ (s = sA ∨ s = sB)
```

```anchor ReachRecv (project := ".") (module := SpqrBridge.CodeBound)
def ReachRecv (s : States) (msg : Message) (n : ℕ) : Prop :=
  ∃ sA sB mA mB, CodeReach sA sB mA mB n ∧ ((s = sA ∧ msg ∈ mB) ∨ (s = sB ∧ msg ∈ mA))
```
::::

:::defTitle "bridge_epoch_bound" "Epochs never overflow"
:::

::::theorem "bridge_epoch_bound" (parent := "bridge_transfer") (lean := "SpqrBridge.epoch_bound, SpqrBridge.epoch_budget, SpqrBridge.codeGameInv_epochs, SpqrBridge.codeGameInv_init, SpqrBridge.codeGameInv_pres") (uses := "bridge_reach")
Let `CodeReach sA sB mA mB n`. Then the epochs of `sA`, of `sB` and of every message in
`mA ++ mB` are at most $`n + 1`. So, if $`n \le q` and $`q + 2 < 2^{64}`, each of these epochs
plus one is less than $`2^{64}`.

`CodeGameInv` holds at the start of the game and every query keeps it. A game state with
`CodeGameInv` has party epochs at most $`n_A + n_B + 1` and recorded message epochs at most
$`n_A + n_B`.

:::leanPillCaption "epoch bound of a run"
:::

```anchor epoch_bound (project := ".") (module := SpqrBridge.EpochBound)
theorem epoch_bound {sA sB : States} {mA mB : List Message} {n : ℕ}
    (h : CodeReach sA sB mA mB n) :
    sA.epochOf.val ≤ n + 1 ∧ sB.epochOf.val ≤ n + 1 ∧
      ∀ m ∈ mA ++ mB, m.epoch.val ≤ n + 1
```

```anchor codeGameInv_epochs (project := ".") (module := SpqrBridge.CodeContracts)
theorem codeGameInv_epochs (s : GameState States States (B 32) Message) (h : CodeGameInv s) :
    s.stA.epochOf.val ≤ s.nA + s.nB + 1 ∧ s.stB.epochOf.val ≤ s.nA + s.nB + 1 ∧
      ∀ n m t, (s.msgA n = some (m, t) ∨ s.msgB n = some (m, t)) →
        m.epoch.val ≤ s.nA + s.nB
```

```anchor epoch_budget (project := ".") (module := SpqrBridge.EpochBound)
theorem epoch_budget {sA sB : States} {mA mB : List Message} {n q : ℕ}
    (h : CodeReach sA sB mA mB n) (hn : n ≤ q) (hq64 : q + 2 < 2 ^ 64) :
    sA.epochOf.val + 1 < 2 ^ 64 ∧ sB.epochOf.val + 1 < 2 ^ 64 ∧
      ∀ m ∈ mA ++ mB, m.epoch.val + 1 < 2 ^ 64
```
::::

:::proof "bridge_epoch_bound"
By induction on the run, for a stronger statement in which every message epoch is at most $`n`
(`epoch_bound_strong`). A successful send keeps the epoch of its party and stamps the message with
it (`send_epoch`). A successful receive gives an epoch of at most the larger of the old epoch and
the message epoch plus one (`recv_epoch_le`).
:::

The code's epochs are `u64` values, and `recv` fails past $`2^{64} - 1`. secure-messaging's
epochs are natural numbers. So the two machines differ at the limit, and they cannot be related
there. The theorem above shows that the limit is out of reach: the step obligations are needed
only below a cap $`B = 2^{64} - 2` on the sends. A send needs fewer than $`B` earlier sends, and
a receive needs at most $`B`, because deliveries continue after the last send. With
$`q + 2 < 2^{64}`, the $`q` sends of the adversary stay below $`B`.

# The budgeted transfer

:::defTitle "bridge_budgeted_obligations" "Budgeted transfer obligations"
:::

::::definition "bridge_budgeted_obligations" (parent := "bridge_transfer") (lean := "SpqrBridge.BudgetedTransferObligations") (uses := "bridge_transfer_obligations")
`BudgetedTransferObligations S₁ S₂ Inv₂ Inv₁ RA RB RM Bud` is `TransferObligations` with two
changes. The initial game states of $`S_1` satisfy an invariant $`\mathit{Inv}_1`, and every
query of $`S_1` keeps it. The send obligation needs to hold only if $`\mathit{Inv}_1\ s_1` and
$`n_A + n_B < \mathit{Bud}`, and the receive obligation only if $`\mathit{Inv}_1\ s_1` and
$`n_A + n_B \le \mathit{Bud}`.

:::leanPillCaption "the budgeted obligations"
:::

```anchor BudgetedTransferObligations (project := ".") (module := SpqrBridge.CodeBound)
structure BudgetedTransferObligations
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    (S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂)
    (Inv₂ : IK₂ → GameState StA₂ StB₂ I Rho₂ → Prop)
    (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
    (Bud : ℕ) : Prop where
  init : ∀ ik₁ ∈ support S₁.initKeyGen, ∀ stA₁ ∈ support (S₁.initA ik₁),
    ∀ stB₁ ∈ support (S₁.initB ik₁),
      Inv₁ (initGameState stA₁ stB₁) ∧
      ∃ ik₂ ∈ support S₂.initKeyGen, ∃ stA₂ ∈ support (S₂.initA ik₂),
        ∃ stB₂ ∈ support (S₂.initB ik₂), RA stA₁ stA₂ ∧ RB stB₁ stB₂
  pres : QueryImpl.PreservesInv (sckaCorrectnessImpl S₁) Inv₁
  sendA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < Bud → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM)
  sendB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < Bud → GameRel RA RB RM s₁ s₂ → Inv₂ ik₂ s₂ →
      RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM)
  recvA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ Bud → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂)
  recvB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ Bud → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)
```
::::

:::defTitle "bridge_budgeted_transfer" "Budgeted transfer of a potential bound"
:::

::::theorem "bridge_budgeted_transfer" (parent := "bridge_transfer") (lean := "SpqrBridge.correctness_error_le_of_budgeted_transfer, SpqrBridge.correctness_error_le_of_budgeted_steps") (uses := "bridge_budgeted_obligations, bridge_transfer_potential, sm_potential_method")
Let $`S_2` meet the premises of {bpref "sm_potential_method"}[] with invariant
$`\mathit{Inv}_2`, potential $`V_2` and error $`\varepsilon`. Let $`S_1` meet
`BudgetedTransferObligations` against $`S_2` with budget $`\mathit{Bud}`. Then every adversary
against $`S_1` with at most $`q < \mathit{Bud}` send queries has correctness error at most
$`q\varepsilon`.

:::leanPillCaption "budgeted transfer"
:::

```anchor correctness_error_le_of_budgeted_transfer (project := ".") (module := SpqrBridge.CodeBound)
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
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) (Bud : ℕ)
    (hobl : BudgetedTransferObligations S₁ S₂ Inv₂ Inv₁ RA RB RM Bud)
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q) (hqB : q < Bud) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤ q * ε
```
::::

:::proof "bridge_budgeted_transfer"
The potential is $`V_1` of {bpref "bridge_transfer_potential"}[], as for
{bpref "bridge_spqr_transfer"}[]. The potential method of secure-messaging has a fixed invariant.
Here the invariant is indexed by the number $`k` of send queries that the adversary has left
(`wp_simulateQ_run_le_budget`): it is $`\mathit{Inv}_1\ s \wedge n_A + n_B + k \le q`. A send
query raises $`n_A + n_B` by at most one and uses one unit of $`k`. Every other query keeps
$`n_A + n_B` (`nA_add_nB_le`). So a send query sees $`n_A + n_B < q < \mathit{Bud}`, and every
query sees $`n_A + n_B \le q`, where the budgeted obligations apply.
:::

:::defTitle "bridge_code_obligations" "The code meets the budgeted obligations"
:::

::::theorem "bridge_code_obligations" (parent := "bridge_transfer") (lean := "SpqrBridge.codeBudgetedObligations") (uses := "bridge_budgeted_obligations, bridge_reach, bridge_epoch_bound, bridge_init_rel, bridge_send_chunked, bridge_receive_chunked, bridge_obligations")
Assume `BridgeObligations`. Then `codeScheme sampleInitKey` meets
`BudgetedTransferObligations` against `smScheme sampleInitKey`, with the invariant of
`SPQR.correctness_error_le` on the side of secure-messaging, `CodeGameInv` on the side of the
code, the relations `RA`, `RA` and `RM`, and the budget $`2^{64} - 2`.
::::

:::proof "bridge_code_obligations"
*init* is {uses "bridge_init_rel"}[]. *pres* is `codeGameInv_pres`. For *send*,
`CodeGameInv` gives `ReachParty` (`reachParty_of_codeGameInv`), and the budget with
{uses "bridge_epoch_bound"}[] gives the epoch bound, so {uses "bridge_send_chunked"}[] applies.
For *recv*, `CodeGameInv` gives `ReachRecv` for a recorded message (`reachRecv_of_codeGameInv`),
so {uses "bridge_receive_chunked"}[] applies.
:::
