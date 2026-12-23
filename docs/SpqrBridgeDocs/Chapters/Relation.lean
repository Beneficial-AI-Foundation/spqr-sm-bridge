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
%%%

This chapter defines the relation {bpref "bridge_ra"}[$`R_A`] between party states and the relation {bpref "bridge_rm"}[$`R_M`] between
messages of the code and of `SPQR.Chunked`. Assume {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`], and a reachable code state
$`s` that $`R_A` relates to a state $`\mathit{st}` of `SPQR.Chunked`. If the epoch of $`s` is below
$`2^{64} - 1`, then {bpref "bridge_send_chunked"}[`send_chunked`] couples a send from $`s` with a send from $`\mathit{st}`. If $`R_M` relates a
code message $`\mathit{msg}` to a message $`\mathit{msg}'`, the epoch of $`\mathit{msg}` is below $`2^{64} - 1`, and
the other party sent $`\mathit{msg}` in the same reachable run, then {bpref "bridge_receive_chunked"}[`receive_chunked`] shows: if
`SPQR.Chunked` accepts $`\mathit{msg}'`, then the code accepts $`\mathit{msg}` with the same key and a related state.

::: bridgeRelationsFigure
:::

:::group "bridge_relation"
The relation between the code and `SPQR.Chunked`, and the step theorems.
:::

# The parameters of the code

SpqrBridge builds the parameter record of {ref "model-chunked"}[`SPQR.Chunked`] from the primitives of the code, so
that both machines compute with the same functions.

:::defTitle "bridge_code_params" "The secure-messaging parameters of the code"
:::

::::definition "bridge_code_params" (parent := "bridge_relation") (lean := "SpqrBridge.codePrims, SpqrBridge.keyGenOf, SpqrBridge.encaps1Of, SpqrBridge.codeDet, SpqrBridge.codeKem, SpqrBridge.codeParams, SpqrBridge.codeAuth, SpqrBridge.smScheme") (uses := "bridge_decoder_def")
$`\mathsf{codePrims}` is a record of primitives that agrees with the extracted code. $`\mathsf{codeDet}` is the
incremental KEM of the code's ML-KEM-768 specifications, with explicit coins: key generation reads 64
bytes ($`\mathsf{keyGenOf}`), the first encapsulation stage reads 32 bytes ($`\mathsf{encaps1Of}`), and the rest is
deterministic. $`\mathsf{codeKem}` is the KEM of $`\mathsf{codeDet}`, which samples the coins.

$`\mathsf{codeParams}` is the parameter record with fixed-length byte lists for keys, secrets and MACs,
the KEM $`\mathsf{codeKem}`, and the code's polynomial erasure code and decoder for the four streams, with
$`K = 3, 36, 30, 5` chunks. $`\mathsf{codeAuth}` is the authenticator of {bpref "bridge_braid_model"}[`BraidModel`], and
$`\mathsf{smScheme}\ \mathsf{sampleInitKey}` is $`\mathsf{SPQR.scheme}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ \mathsf{sampleInitKey}`. Therefore, a send of
`SPQR.Chunked` samples 64 bytes in $`\mathsf{keysUnsampled}`, 32 bytes in $`\mathsf{headerReceived}` and no bytes in
the other states, as the code does.

:::leanPillCaption "the KEM of the code"
:::

```anchor codeKem (project := ".") (module := SpqrBridge.Code.CodeParams)
noncomputable abbrev codeKem : KEMScheme ProbComp (B 32) PK (B 2400) (B 960 × B 128) :=
  codeDet.toKEM
```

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

# The erasure code of the code

The Rust decoder stores points as they arrive and skips some of them. Therefore, its state depends on the
arrival order. {ref "model-chunked"}[`SPQR.Chunked`] is generic in its stream decoders and needs only soundness.

:::defTitle "bridge_decoder_def" "The Rust decoder as a stream decoder"
:::

::::definition "bridge_decoder_def" (parent := "bridge_relation") (lean := "SpqrBridge.L2.ec, SpqrBridge.L2.ecp, SpqrBridge.L2.Codec, SpqrBridge.L2.codePoly, SpqrBridge.L2.polyStreamDecoder, SpqrBridge.L2.Inv")
A payload of $`K` chunks of 32 bytes gives 16 *slot polynomials* over
$`\mathrm{GF}(2^{16})`, each of degree less than $`K` ($`\mathsf{codePoly}`). The chunk with index $`i`
holds the values of the 16 polynomials at the point $`i`. $`\mathsf{ecp}\ K\ \mathit{cd}` is the erasure-coded
payload scheme of one stream, for a codec $`\mathit{cd}` between payloads and chunk lists.

$`\mathsf{polyStreamDecoder}\ K\ \mathit{cd}` is the code's $`\mathsf{PolyDecoder}` as a stream decoder. A failure of
`add_chunk` leaves the state unchanged, and a failure of `decoded_message` gives `none`.
$`\mathsf{Inv}\ \mathit{msg}\ d` holds if the decoder needs $`16K` points, its slots are sorted sets, and every point
of slot $`j` lies on the polynomial of slot $`j` for the payload chunks $`\mathit{msg}`.

::: bridgeDecoderFigure
:::

:::leanPillCaption "decoder invariant"
:::

```anchor Inv (project := ".") (module := SpqrBridge.ErasureCode.PolyCodec)
def Inv {K : ℕ} (msg : Fin K → Sym) (d : PolyDecoder) : Prop :=
  d.pts_needed.val = 16 * K ∧ PolyDecoder.PointsValid d.pts ∧
    ∀ s < 16, ∀ pt ∈ (d.pts.val[s]!).val, pt.y.toGF216 = (codePoly msg s).eval pt.x.toGF216
```
::::

:::defTitle "bridge_decoder_sound" "The Rust decoder is sound"
:::

::::theorem "bridge_decoder_sound" (parent := "bridge_relation") (lean := "SpqrBridge.L2.polyStreamDecoder_sound") (uses := "bridge_decoder_def")
Let $`0 < K \le 2^{16}`, and let $`\mathit{cd}` be a codec. Then $`\mathsf{polyStreamDecoder}\ K\ \mathit{cd}` is sound for
$`\mathsf{ecp}\ K\ \mathit{cd}`.

::: bridgeDecoderSoundFigure
:::

:::leanPillCaption "soundness of the Rust decoder"
:::

```anchor polyStreamDecoder_sound (project := ".") (module := SpqrBridge.ErasureCode.PolyDecoderSound)
theorem polyStreamDecoder_sound {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (cd : Codec M K) :
    (polyStreamDecoder K hKN cd).Sound (ecp K hK hKN cd)
```
::::

# The relations

:::defTitle "bridge_chunked_rel" "Relation `ChunkedRel`"
:::

::::definition "bridge_chunked_rel" (parent := "bridge_relation") (lean := "SpqrBridge.BState, SpqrBridge.SMState, SpqrBridge.DecWF, SpqrBridge.EncRel, SpqrBridge.SameState, SpqrBridge.ChunkedRel") (uses := "bridge_braid_model, bridge_code_params, bridge_decoder_def")
$`\mathsf{ChunkedRel}\ \sigma\ \mathit{st}` relates a {bpref "bridge_braid_model"}[`BraidModel`] state $`\sigma` to an {ref "model-chunked"}[`SPQR.Chunked`] state $`\mathit{st}` over
{bpref "bridge_code_params"}[$`\mathsf{codeParams}`]. It holds if and only if the MAC key of $`\sigma` has 32 bytes and $`\mathsf{SameState}\ \sigma\ \mathit{st}`:

* $`\sigma` and $`\mathit{st}` are the same of the eleven states, with equal epochs and authenticators,
* each byte field of $`\sigma` is the byte list of the typed value in $`\mathit{st}`,
* the decoders are equal and well formed ($`\mathsf{DecWF}\ K`: $`16K` points needed, sorted slots),
* the encoder of $`\mathit{st}` uses the erasure code of $`\mathsf{codeParams}`, and each encoder of $`\sigma` holds
  the payload of the encoder of $`\mathit{st}`, with the counter modulo $`2^{32}` ($`\mathsf{EncRel}`).

:::leanPillCaption "the relation"
:::

```anchor ChunkedRel (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def ChunkedRel (σ : BState) (st : SMState) : Prop :=
  (authOf σ).macKey.length = 32 ∧ SameState σ st
```
::::

:::defTitle "bridge_ra" "Relation `RA` of party states"
:::

::::definition "bridge_ra" (parent := "bridge_relation") (lean := "SpqrBridge.RA") (uses := "bridge_braid_model, bridge_chunked_rel")
$`R_A\ s\ \mathit{st}` holds if a `BraidModel` state lies between the code state $`s` and the `SPQR.Chunked`
state $`\mathit{st}`:
$$`R_A\;s\;\mathit{st} \iff \exists \sigma,\ \mathsf{Refines}\ s\ \sigma \wedge \mathsf{ChunkedRel}\ \sigma\ \mathit{st}.`
Both parties use $`R_A`.

:::leanPillCaption "the composed relation"
:::

```anchor RA (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def RA (s : States) (st : SMState) : Prop := ∃ σ, Refines s σ ∧ ChunkedRel σ st
```
::::

:::defTitle "bridge_rm" "Relation `RM` of messages"
:::

::::definition "bridge_rm" (parent := "bridge_relation") (lean := "SpqrBridge.chunkOfCode, SpqrBridge.PayloadRel, SpqrBridge.RM") (uses := "bridge_braid_model")
$`R_M\ m\ m'` holds if the code message $`m` and the `SPQR.Chunked` message $`m'` have equal epochs and
payloads that correspond by constructor, where a chunk $`c` corresponds to $`(c.\mathit{index}, c.\mathit{data})`.
This is [$`\mathsf{absMsg}`](https://beneficial-ai-foundation.github.io/spqr-blueprint/Every-step-of-the-code-is-a-step-of-the-spec/#--informal-preview-abs_maps--statement) followed by the chunk map.

:::leanPillCaption "the message relation"
:::

```anchor RM (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def RM (m : Message) (m' : SPQR.Chunked.Message L2.Sym) : Prop :=
  m.epoch.val = m'.epoch ∧ PayloadRel m.payload m'.payload
```

```anchor chunkOfCode (project := ".") (module := SpqrBridge.Relation.ChunkedRel)
def chunkOfCode (c : encoding.Chunk) : ℕ × L2.Sym := (c.index.val, c.data)
```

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

# The step theorems
%%%
tag := "step-theorems"
%%%

The step theorems relate one query of the code to the same query of {ref "model-chunked"}[`SPQR.Chunked`], on states
that a run of the code reaches ({bpref "bridge_reach"}[]).

:::defTitle "bridge_init_rel" "Initial states are related"
:::

::::theorem "bridge_init_rel" (parent := "bridge_relation") (lean := "SpqrBridge.ra_initA, SpqrBridge.ra_initB") (uses := "bridge_ra, bridge_code_scheme, bridge_braid_model")
Let $`k : \mathsf{InitKey}`. Then $`R_A\ (\mathsf{initAState}\ k)\ (\mathsf{SPQR.Chunked.initA}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ k)` and
$`R_A\ (\mathsf{initBState}\ k)\ (\mathsf{SPQR.Chunked.initB}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ k)`.

:::leanPillCaption "the initial states"
:::

```anchor ra_initA (project := ".") (module := SpqrBridge.Relation.ChunkedSendAll)
theorem ra_initA (k : InitKey) :
    RA (initAState k) (SPQR.Chunked.initA codeParams codeAuth k)
```

```anchor ra_initB (project := ".") (module := SpqrBridge.Relation.ChunkedSendAll)
theorem ra_initB (k : InitKey) :
    RA (initBState k) (SPQR.Chunked.initB codeParams codeAuth k)
```
::::

:::defTitle "bridge_send_chunked" "The sends are coupled"
:::

::::theorem "bridge_send_chunked" (parent := "bridge_relation") (lean := "SpqrBridge.send_chunked") (uses := "bridge_ra, bridge_rm, bridge_uniform_send, bridge_code_params, bridge_obligations, bridge_send_total, bridge_send_refines_bytes, bridge_reach")
Let $`\mathsf{ReachParty}\ s\ n` and $`R_A\ s\ \mathit{st}`. Assume that {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`] holds and that the epoch of
$`s` plus one is less than $`2^{64}`. Then
$$`\mathsf{RelTriple}\ (\mathsf{codeSendA}\ s)\ (\mathsf{smScheme.sendA}\ \mathit{st})\ (\mathsf{SendRel}\ R_A\ R_M).`
That is, both sends refuse, or both succeed with the same key and epoch, related messages and
related next states.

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

::::theorem "bridge_receive_chunked" (parent := "bridge_relation") (lean := "SpqrBridge.receive_chunked") (uses := "bridge_ra, bridge_rm, bridge_obligations, bridge_recv_complete, bridge_decoder_sound, bridge_reach")
Let $`\mathsf{ReachRecv}\ s\ \mathit{msg}\ n`, $`R_A\ s\ \mathit{st}` and $`R_M\ \mathit{msg}\ \mathit{msg}'`. Assume that $`\mathsf{BridgeObligations}` holds and
that the epoch of $`\mathit{msg}` plus one is less than $`2^{64}`. Then
$`\mathsf{RecvRel}\ R_A\ (\mathsf{recvStep}\ s\ \mathit{msg})\ (\mathsf{SPQR.recvSCKA}\ \mathsf{codeParams}\ \mathsf{codeAuth}\ \mathit{st}\ \mathit{msg}')`. That is, if
`SPQR.Chunked` accepts $`\mathit{msg}'`, then the code accepts $`\mathit{msg}` with the same key and epoch and a
related next state.

:::leanPillCaption "receive agreement"
:::

```anchor receive_chunked (project := ".") (module := SpqrBridge.Relation.ChunkedRecvAll)
theorem receive_chunked (hB : BridgeObligations) (s : States) (n : ℕ) (st : SMState)
    (msg : Message) (msg' : SPQR.Chunked.Message L2.Sym) (hreach : ReachRecv s msg n)
    (hep : msg.epoch.val + 1 < 2 ^ 64) (hRA : RA s st) (hRM : RM msg msg') :
    RecvRel RA (recvStep s msg) (SPQR.recvSCKA codeParams codeAuth st msg')
```
::::
