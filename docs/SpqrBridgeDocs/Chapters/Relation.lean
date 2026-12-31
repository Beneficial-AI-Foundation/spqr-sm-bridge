import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: from `BraidModel` to `SPQR.Chunked` -/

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

#doc (Manual) "From `BraidModel` to `SPQR.Chunked`" =>
%%%
tag := "relation"
htmlSplit := .never
%%%

This section relates the code to [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Chunked.lean#L100), the model of secure-messaging. Its main results
are the step theorems. They relate the steps of
{bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`] and [$`\mathsf{smScheme}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L219) on related states that
a run of the code reaches, while the epoch that a step increments can grow by one in `u64`: the initial states are related, the sends
agree, and the code accepts each message of the other party whose counterpart under $`R_M`
`SPQR.Chunked` accepts. If `SPQR.Chunked` refuses, the step theorems say nothing about the code.

The step theorems need two pieces, and the section builds them in this order. First, `SPQR.Chunked`
must run over the primitives of the code. The parameters [$`\mathsf{codeParams}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L179) give this scheme,
$`\mathsf{smScheme}`. $`\mathsf{codeParams}` contains the erasure code and the decoder of the Rust code
({bpref "bridge_decoder_def"}[] in {ref "erasure-code"}[section 3.3]). Second, the
relation $`R_A` relates the party states of the code and of `SPQR.Chunked`, and $`R_M` relates their
messages. The step theorems also need the reachable runs
{bpref "bridge_reach"}[$`\mathsf{CodeReach}`], an epoch below $`2^{64} - 1` and the facts
{bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`], all from {ref "code-facts"}[section 3.4].

::: bridgeRelationMapFigure
:::

The last subsection proves the obligations of the code ({bpref "bridge_code_obligations"}[]) from
the step theorems. On the
{ref "proof"}[map of the proof], this section supplies [`ChunkedRel`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Relation/ChunkedRel.lean#L93), $`R_A`, $`R_M` and
$`\mathsf{smScheme}`.

:::group "bridge_relation"
The relation between the code and `SPQR.Chunked`, and the step theorems.
:::

# The parameters of the code
%%%
number := false
%%%

SpqrBridge builds the parameter record of [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Chunked.lean#L100) from the primitives of the code, so that
the code and `SPQR.Chunked` compute with the same functions. The record contains the KEM
{bpref "bridge_code_kem"}[$`\mathsf{codeKem}`] of {ref "code-scheme"}[section 2.1], which the statement of
{bpref "bridge_code_correctness"}[] needs. The proof needs the whole record.

:::defTitle "bridge_code_params" "The secure-messaging parameters of the code"
:::

::::definition "bridge_code_params" (parent := "bridge_relation") (lean := "SpqrBridge.codeParams, SpqrBridge.codeAuth, SpqrBridge.smScheme") (uses := "bridge_code_kem, bridge_decoder_def")
[$`\mathsf{codeParams}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L179) is the parameter record with fixed-length byte lists for keys, secrets and MACs,
and the KEM {bpref "bridge_code_kem"}[$`\mathsf{codeKem}`]. For the header, the encapsulation key and the two parts of the
ciphertext, it has the erasure code $`\mathsf{ecp}` and the decoder $`\mathsf{polyStreamDecoder}`
of {bpref "bridge_decoder_def"}[], with $`K = 3, 36, 30, 5` chunks. [$`\mathsf{codeAuth}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L207) is the
authenticator of {ref "models"}[`BraidModel`]. $`\mathsf{smScheme}\ \mathsf{sampleInitKey}` is
$`\mathsf{SPQR.scheme}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ \mathsf{sampleInitKey}`.

:::leanPillCaption "the parameter record"
:::

```anchor codeParams (project := ".") (module := SpqrBridge.Code.CodeParams)
noncomputable def codeParams : SPQR.Parameters ProbComp where
  K := B 32
  PK := PK
  SK := B 2400
  C := B 960 × B 128
  det := codeDet
  EpochKey := B 32
  Mac := B 32
  Sym := L2.Sym
  kdfOK := kdfOKTotal
  ecpHdr := L2.ecp 3 (by decide) (by decide) hdrCodec
  ecpEk := L2.ecp 36 (by decide) (by decide) ekCodec
  ecpCt1 := L2.ecp 30 (by decide) (by decide) ct1Codec
  ecpCt2 := L2.ecp 5 (by decide) (by decide) ct2Codec
  decHdr := L2.polyStreamDecoder 3 (by decide) hdrCodec
  decEk := L2.polyStreamDecoder 36 (by decide) ekCodec
  decCt1 := L2.polyStreamDecoder 30 (by decide) ct1Codec
  decCt2 := L2.polyStreamDecoder 5 (by decide) ct2Codec
```
::::

Therefore, a send of `SPQR.Chunked` samples 64 bytes in the state $`\mathsf{keysUnsampled}`, 32 bytes in
$`\mathsf{headerReceived}` and no bytes in the other states, as the code does
({ref "code-scheme"}[section 2.1]).

# The relations
%%%
number := false
%%%

$`R_A` relates a code state to an [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Chunked.lean#L100) state through a [`BraidModel`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/Spqr/Specs/Braid/StateMachine/Model.lean#L30) state, and $`R_M`
relates the messages of the two.

::: bridgeRelationsFigure
:::

:::defTitle "bridge_chunked_rel" "Relation ChunkedRel"
:::

::::definition "bridge_chunked_rel" (parent := "bridge_relation") (lean := "SpqrBridge.BState, SpqrBridge.SMState, SpqrBridge.SameState, SpqrBridge.ChunkedRel") (uses := "bridge_code_params, bridge_decoder_def")
$`\mathsf{ChunkedRel}\ \sigma\ \mathit{st}` relates a {ref "models"}[`BraidModel`] state $`\sigma` to an
{ref "models"}[`SPQR.Chunked`] state $`\mathit{st}` over [$`\mathsf{codeParams}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L179). It holds if and only if the
MAC key of $`\sigma` has 32 bytes and $`\mathsf{SameState}\ \sigma\ \mathit{st}` holds. $`\mathsf{SameState}\ \sigma\ \mathit{st}` says:

* $`\sigma` and $`\mathit{st}` are in the same one of the eleven protocol states, with equal epochs and
  authenticators,
* each byte field of $`\sigma` is the byte list of the typed value in $`\mathit{st}`,
* the decoders of $`\sigma` and $`\mathit{st}` are equal, need $`16K` points and have sorted slots,
* if the state has an encoder, the encoder of $`\mathit{st}` uses the erasure code of $`\mathsf{codeParams}`,
  and the encoder of $`\sigma` holds the same payload, with the counter of $`\mathit{st}` modulo $`2^{32}`.

:::leanPillCaption "the relation"
:::

```anchor ChunkedRel (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def ChunkedRel (σ : BState) (st : SMState) : Prop :=
  (authOf σ).macKey.length = 32 ∧ SameState σ st
```
::::

:::defTitle "bridge_ra" "Relation RA of party states"
:::

::::definition "bridge_ra" (parent := "bridge_relation") (lean := "SpqrBridge.RA") (uses := "bridge_chunked_rel")
$`R_A\ s\ \mathit{st}` holds if some `BraidModel` state $`\sigma` links the code state $`s` and the
`SPQR.Chunked` state $`\mathit{st}`:
$$`R_A\;s\;\mathit{st} \iff \exists \sigma,\ \mathsf{Refines}\ s\ \sigma \wedge \mathsf{ChunkedRel}\ \sigma\ \mathit{st}.`
Here [$`\mathsf{Refines}`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d9b15d0cf912f5b98ce758bbe9eca23b0acb6b0c/Spqr/Specs/Braid/StateMachine/Relation.lean#L133) is the
[refinement relation](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-refines--statement)
of SparsePostQuantumRatchet-verify.

:::leanPillCaption "the composed relation"
:::

```anchor RA (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def RA (s : States) (st : SMState) : Prop := ∃ σ, Refines s σ ∧ ChunkedRel σ st
```
::::

:::defTitle "bridge_rm" "Relation RM of messages"
:::

::::definition "bridge_rm" (parent := "bridge_relation") (lean := "SpqrBridge.chunkOfCode, SpqrBridge.PayloadRel, SpqrBridge.RM")
$`R_M\ m\ m'` holds if the code message $`m` and the `SPQR.Chunked` message $`m'` have equal epochs
and corresponding payloads ([$`\mathsf{PayloadRel}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Relation/ChunkedRel.lean#L111)). Two payloads correspond if they have the same
constructor and each chunk $`c` of $`m` is the pair $`(c.\mathit{index}, c.\mathit{data})`
([$`\mathsf{chunkOfCode}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Relation/ChunkedRel.lean#L105)). The code payload `Ct1Ack false` corresponds to `none`. This
correspondence is
[$`\mathsf{absMsg}`](https://beneficial-ai-foundation.github.io/spqr-blueprint/The-code-refines-a-model-of-the-spec/#--informal-preview-abs_maps--statement)
followed by $`\mathsf{chunkOfCode}`.

:::leanPillCaption "the message relation"
:::

```anchor RM (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def RM (m : Message) (m' : SPQR.Chunked.Message L2.Sym) : Prop :=
  m.epoch.val = m'.epoch ∧ PayloadRel m.payload m'.payload
```

:::leanPillCaption "chunks as pairs"
:::

```anchor chunkOfCode (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def chunkOfCode (c : encoding.Chunk) : ℕ × L2.Sym := (c.index.val, c.data)
```

:::leanPillCaption "corresponding payloads"
:::

```anchor PayloadRel (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def PayloadRel : MessagePayload → SPQR.Chunked.Payload L2.Sym → Prop
  | .None, .none => True
  | .Ct1Ack false, .none => True
  | .Hdr c, .hdr x => x = chunkOfCode c
  | .Ek c, .ek x => x = chunkOfCode c
  | .EkCt1Ack c, .ekCt1Ack x => x = chunkOfCode c
  | .Ct1Ack true, .ct1Ack => True
  | .Ct1 c, .ct1 x => x = chunkOfCode c
  | .Ct2 c, .ct2 x => x = chunkOfCode c
  | _, _ => False
```
::::

The step theorems below use $`R_A` and $`R_M`. The relation
{bpref "bridge_game_rel"}[$`\mathsf{GameRel}`] of {ref "sm-inputs"}[section 3.2] lifts them to game
states, with $`R_A` for the states of both parties.

# The step theorems
%%%
tag := "step-theorems"
number := false
%%%

The step theorems relate one step of the code to the same step of [`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Chunked.lean#L100), on the states of a
{bpref "bridge_reach"}[reachable run] of the code. On other states the relation can fail. For example, at the epoch
$`2^{64} - 1` the code can refuse a step that `SPQR.Chunked` takes.

:::defTitle "bridge_init_rel" "Initial states are related"
:::

::::theorem "bridge_init_rel" (parent := "bridge_relation") (lean := "SpqrBridge.ra_initA, SpqrBridge.ra_initB") (uses := "bridge_ra, bridge_code_scheme")
Let $`k` be an initial key in {bpref "bridge_code_scheme"}[$`\mathsf{InitKey}`]. Then
$`R_A\ (\mathsf{initAState}\ k)\ (\mathsf{SPQR.Chunked.initA}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ k)` and
$`R_A\ (\mathsf{initBState}\ k)\ (\mathsf{SPQR.Chunked.initB}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ k)`.

:::leanPillCaption "the initial state of A"
:::

```anchor ra_initA (project := ".") (module := SpqrBridge.Relation.ChunkedSendAll)
theorem ra_initA (k : InitKey) :
    RA (initAState k) (SPQR.Chunked.initA codeParams codeAuth k)
```

:::leanPillCaption "the initial state of B"
:::

```anchor ra_initB (project := ".") (module := SpqrBridge.Relation.ChunkedSendAll)
theorem ra_initB (k : InitKey) :
    RA (initBState k) (SPQR.Chunked.initB codeParams codeAuth k)
```
::::

:::defTitle "bridge_send_chunked" "The sends are coupled"
:::

::::theorem "bridge_send_chunked" (parent := "bridge_relation") (lean := "SpqrBridge.send_chunked") (uses := "bridge_ra, bridge_rm, bridge_uniform_send, bridge_code_params, bridge_obligations, bridge_reach, bridge_step_rels")
Let $`\mathsf{ReachParty}\ s\ n` and $`R_A\ s\ \mathit{st}`. Assume that {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`] holds and that
the epoch of $`s` plus one is less than $`2^{64}`. Then
$$`\mathsf{RelTriple}\ (\mathsf{codeSendA}\ s)\ (\mathsf{smScheme.sendA}\ \mathit{st})\ (\mathsf{SendRel}\ R_A\ R_M).`
That is, a coupling of the send {bpref "bridge_uniform_send"}[$`\mathsf{codeSendA}`] of the code and the
send of [$`\mathsf{smScheme}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodeParams.lean#L219) exists whose results satisfy {bpref "bridge_step_rels"}[$`\mathsf{SendRel}\ R_A\ R_M`]:
both sends refuse, or both succeed with the same key and epoch, related messages and related next
states.

:::leanPillCaption "send coupling"
:::

```anchor send_chunked (project := ".") (module := SpqrBridge.Relation.ChunkedSendAll)
theorem send_chunked (hB : BridgeObligations) (sampleInitKey : ProbComp InitKey) (s : States)
    (n : ℕ) (st : SMState) (hreach : ReachParty s n) (hep : s.epochOf.val + 1 < 2 ^ 64)
    (hRA : RA s st) :
    RelTriple (codeSendA s) ((smScheme sampleInitKey).sendA st) (SendRel RA RM)
```
::::

:::defTitle "bridge_receive_chunked" "The receives agree"
:::

::::theorem "bridge_receive_chunked" (parent := "bridge_relation") (lean := "SpqrBridge.receive_chunked") (uses := "bridge_ra, bridge_rm, bridge_obligations, bridge_reach, bridge_step_rels, bridge_code_scheme")
Let $`\mathsf{ReachRecv}\ s\ \mathit{msg}\ n`, $`R_A\ s\ \mathit{st}` and $`R_M\ \mathit{msg}\ \mathit{msg}'`. Assume that
{bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`] holds and that the epoch of $`\mathit{msg}` plus one is less than $`2^{64}`. Then
$$`\mathsf{RecvRel}\ R_A\ (\mathsf{recvStep}\ s\ \mathit{msg})\ (\mathsf{SPQR.recvSCKA}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ \mathit{st}\ \mathit{msg}').`
That is, the results of the receive {bpref "bridge_code_scheme"}[$`\mathsf{recvStep}`] of the code and the
[receive](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Construction.lean#L117)
of `SPQR.Chunked` satisfy {bpref "bridge_step_rels"}[$`\mathsf{RecvRel}\ R_A`]: if `SPQR.Chunked` accepts
$`\mathit{msg}'`, then the code accepts $`\mathit{msg}` with the same key and epoch and a related next state.

:::leanPillCaption "receive agreement"
:::

```anchor receive_chunked (project := ".") (module := SpqrBridge.Relation.ChunkedRecvAll)
theorem receive_chunked (hB : BridgeObligations) (s : States) (n : ℕ) (st : SMState)
    (msg : Message) (msg' : SPQR.Chunked.Message L2.Sym) (hreach : ReachRecv s msg n)
    (hep : msg.epoch.val + 1 < 2 ^ 64) (hRA : RA s st) (hRM : RM msg msg') :
    RecvRel RA (recvStep s msg) (SPQR.recvSCKA codeParams codeAuth st msg')
```
::::

# The obligations of the code
%%%
tag := "code-obligations"
number := false
%%%

This subsection proves the obligations of the {bpref "bridge_budgeted_transfer"}[budgeted transfer]
of {ref "sm-inputs"}[section 3.2] for the code: {bpref "bridge_code_obligations"}[]. The step theorems above hold only on
the states of a {bpref "bridge_reach"}[reachable run], and only while the epoch that a step
increments can grow by one in `u64`. The obligations give reachable game states. An invariant
turns them into reachable runs, and an epoch bound gives the room in `u64`.

:::defTitle "bridge_code_game_inv" "The game invariant of the code"
:::

::::definition "bridge_code_game_inv" (parent := "bridge_relation") (lean := "SpqrBridge.RecordedAs, SpqrBridge.CodeGameInv, SpqrBridge.codeGameInv_init, SpqrBridge.codeGameInv_pres, SpqrBridge.codeGameInv_of_reachable") (uses := "bridge_reach")
$`\mathsf{CodeGameInv}\ s` holds if the party states, the recorded messages and the send counters
of the game state $`s` come from one run of {bpref "bridge_reach"}[$`\mathsf{CodeReach}`].

Every reachable game state of $`\mathsf{codeScheme}` satisfies it. The initial game state
satisfies it, because both message tables are empty and both counters are zero. Every query keeps
it. Induction on reachability gives the claim.

:::leanPillCaption "the game invariant of the code"
:::

```anchor CodeGameInv (project := ".") (module := SpqrBridge.Code.GameInvSteps)
def CodeGameInv (s : GameState States States (B 32) Message) : Prop :=
  ∃ mA mB, CodeReach s.stA s.stB mA mB (s.nA + s.nB) ∧
    RecordedAs s.msgA s.nA mA ∧ RecordedAs s.msgB s.nB mB
```
::::

:::defTitle "bridge_epoch_bound" "Epoch bounds within the send budget"
:::

::::theorem "bridge_epoch_bound" (parent := "bridge_relation") (lean := "SpqrBridge.epoch_bound_strong, SpqrBridge.codeGameInv_epochs") (uses := "bridge_reach, bridge_code_game_inv")
Let $`n = n_A + n_B` be the number of sends in a game state that satisfies
{bpref "bridge_code_game_inv"}[$`\mathsf{CodeGameInv}`]. Then each party epoch is at most $`n + 1`,
and each recorded message epoch is at most $`n`.
::::

Let $`B = 2^{64} - 2`. Before a send, $`n < B`, so the party epoch plus one is less than $`2^{64}`.
Before a receive, $`n \le B`, so the epoch of the received message plus one is less than $`2^{64}`.
Therefore, the transfer allows receives at the budget, but not sends. The `u64` epochs of the code
and the natural-number epochs of
[`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/439f20daec64a088861aaa1ea4578b52d62d294e/SecureMessaging/SCKA/SPQR/Chunked.lean#L100)
differ only at $`2^{64} - 1`, so they agree on every step that the transfer needs.

:::defTitle "bridge_code_obligations" "The code meets the budgeted obligations"
:::

::::theorem "bridge_code_obligations" (parent := "bridge_relation") (lean := "SpqrBridge.codeBudgetedObligations") (uses := "bridge_budgeted_obligations, bridge_reach, bridge_code_game_inv, bridge_epoch_bound, bridge_init_rel, bridge_send_chunked, bridge_receive_chunked, bridge_obligations")
Let $`\mathsf{sampleInitKey}` be a distribution on {bpref "bridge_code_scheme"}[$`\mathsf{InitKey}`]. Then
$`\mathsf{codeScheme}\ \mathsf{sampleInitKey}` meets $`\mathsf{BudgetedTransferObligations}`
against $`\mathsf{smScheme}\ \mathsf{sampleInitKey}`, with the relation {bpref "bridge_ra"}[$`R_A`]
for the states of both parties, the relation {bpref "bridge_rm"}[$`R_M`] of messages, and the budget
$`2^{64} - 2`.
::::

The field *init* comes from {bpref "bridge_init_rel"}[], the two *send* fields from
{bpref "bridge_send_chunked"}[] and the two *recv* fields from {bpref "bridge_receive_chunked"}[].
The invariant gives the reachable run that these theorems need, and the epoch bound gives their
epoch premises.
