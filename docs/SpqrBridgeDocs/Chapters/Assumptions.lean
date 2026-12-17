import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: assumptions and limits -/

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

#doc (Manual) "Assumptions and limits" =>
%%%
tag := "assumptions"
%%%

The theorems rest on three groups of assumptions. The first two are visible in Lean: the premise
`BridgeObligations` and the output of `#print axioms`. The third group is in definitions, so
Lean does not list it.

::: bridgeTrustFigure
:::

:::group "bridge_assumptions"
The premises of the result about the extracted code.
:::

# The premise `BridgeObligations`

`BridgeObligations` has three fields. Each field is a statement about the code, and an issue of
SparsePostQuantumRatchet-verify owns its proof. The three statements below are not proved, so
the blueprint shows them as open.

:::defTitle "bridge_send_total" "A reachable send succeeds"
:::

::::theorem "bridge_send_total" (parent := "bridge_assumptions") (uses := "bridge_reach, bridge_send_program")
Let `ReachParty s n`, let the epoch of `s` plus one be less than $`2^{64}`, and let `buf` be a
buffer of length `sendLen s`. Then `codeSend s buf = some out` for some `out`.

This is the field `send_total`, issue
[#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785),
statement 1.

:::leanPill "missing"
:::
::::

:::defTitle "bridge_recv_complete" "A reachable receive is complete"
:::

::::theorem "bridge_recv_complete" (parent := "bridge_assumptions") (uses := "bridge_reach, bridge_refines")
Let `ReachRecv s msg n`, let `Refines s σ`, and let the epoch of `msg` plus one be less than
$`2^{64}`. If `BraidModel.receive codePrims σ (absMsg msg) = some (σ', k)`, then
`codeRecv s msg = some out` for some `out` with `Refines out.state σ'` and the key `k`.

This is the field `recv_complete`, issue
[#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785),
statement 2.

The upstream `recv_ok` bounds the epoch of the state, not of the message. The bound on the
message can hold while the bound on the state fails only for a stale message, which has a lower
epoch than the state. The bridge proves that the field follows from the version with the state's
bound (`recv_complete_of_state_epoch`). A stale message leaves the state unchanged and outputs no
key (`codeRecv_stale`), so it needs no bound. For any other message, the bound on the message
gives the bound on the state. To get the version with the state's bound from `recv_ok`, the
bridge must also prove that every state in `ReachRecv` satisfies the upstream shape invariant
`ShapeInv`. That proof is open.

:::leanPill "missing"
:::
::::

:::defTitle "bridge_send_refines_bytes" "A reachable send uses the bytes of the RNG"
:::

::::theorem "bridge_send_refines_bytes" (parent := "bridge_assumptions") (uses := "bridge_reach, bridge_refines, bridge_send_program")
Let `ReachParty s n`, let the epoch of `s` plus one be less than $`2^{64}`, let `buf` have length
`sendLen s`, let `Refines s σ`, and let `codeSend s buf = some out`. Let
`(σ', m, k) = BraidModel.send codePrims σ buf`. Then `Refines out.state σ'`,
`absMsg out.msg = m`, and the key of `out` is `k`.

This is the field `send_refines_bytes`, issue
[#787](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/787),
statement 5. It names the bytes that `send_refines` leaves open: they are the buffer that
`fill_bytes` returned.

:::leanPill "missing"
:::
::::

:::defTitle "bridge_obligations" "The premise `BridgeObligations`"
:::

::::definition "bridge_obligations" (parent := "bridge_assumptions") (lean := "SpqrBridge.BridgeObligations") (uses := "bridge_send_total, bridge_recv_complete, bridge_send_refines_bytes")
`BridgeObligations` is the proposition with the three fields `send_total`, `recv_complete` and
`send_refines_bytes`. To construct it, one needs proofs of all three.

:::leanPillCaption "the premise"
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

Nobody has shown yet that the three fields hold together. If one is false, the theorems say
nothing. To lower that risk, the fields take the premises that the proof can supply from the
invariant `CodeGameInv` of the code's game:

* the state is reachable (`ReachParty`): a run of the code's own sends, and of receives of sent
  messages, ends in it,
* the epoch leaves room for one more,
* `send_total` and `send_refines_bytes` cover only buffers of length `sendLen s`: 64, 32 or 0
  bytes,
* `recv_complete` covers only messages that the other party sent in the same run (`ReachRecv`).

`send_total` is necessary. The adapter maps a panic, a divergence and a Rust `Err` to a refused
call, and a refused send leaves the game unchanged. Without `send_total`, a code that refuses
every send meets the bound too.

`send_refines` and `recv_refines` ({bpref "bridge_refinement_theorems"}[]) are proved, but
`code_correctness_error_le` does not use them. They go from a code step that succeeds to a model
step. The bound also needs the other direction: if the model accepts a message and the code
refuses it, the code's game fails where secure-messaging's game continues.

# Axioms

Beyond the three standard axioms of Lean, `#print axioms code_correctness_error_le` lists two
axioms of the trusted base of SparsePostQuantumRatchet-verify:

* `spqr.kdf.hkdf_to_slice_spec`, for HKDF,
* `libcrux_hmac.hmac_sha256_tag32_spec`, for HMAC.

# Models and other trusted parts

The theorems are about the Lean model of the code. The steps from the Rust code to that model are
trusted, and Lean does not list them.

* *Lean models of libcrux ML-KEM.* In `SrcTranslated/FunsExternal.lean` of
  SparsePostQuantumRatchet-verify, `from_seed`, `encapsulate1`, `encapsulate2` and
  `decapsulate_compressed_key` are Lean definitions that follow FIPS 203
  ({Informal.citet FIPS203}[]). They are not extractions of libcrux. That they agree with libcrux
  is trusted. FIPS 203 does not standardize the incremental API (`encapsulate1`, `encapsulate2`
  and the 2080-byte state between them). The model ties it to FIPS 203 only through a composition
  law: the two stages together give ML-KEM encapsulation.
* *Opaque functions.* `Fips203.stdPrimitives` (SHA3 and SHAKE), `crypto.HMAC_SHA256` and
  `libcrux_hmac.hmac` have no definition. So the theorems hold for every function of their type
  that meets the axioms above.
* *Total wrappers.* `pick` and `fit` make the code's primitives total. Outside the inputs on which
  the code succeeds, they return an arbitrary value or zeros. `SpqrBridge/CodeContracts.lean`
  proves that the code's results match them on those inputs.
* *The RNG.* `codeScheme` assumes an ideal RNG (`unifImpl`). secure-messaging makes the same
  assumption. `IdealRng` states it in Lean for a generator. The chapter {ref "randomness"}[Randomness]
  lists the steps that stay outside Lean.
* *The extraction and the tools.* Charon, Aeneas and its library, VCVio and Lean.

`#print axioms` audits only the axioms. A wrong model does not always break a premise, because
both sides of the bridge can agree on it. So the theorems are about the models, and their
adequacy is a separate claim. $`\varepsilon` is built from these models, so a bad primitive makes
the bound weak, not false.

# Limits

* The theorems are conditional on the three fields of `BridgeObligations`.
* $`\varepsilon` is the correctness error of `codeKem`, a KEM built from the Lean models of
  libcrux. It has no numerical bound yet.
* The theorems cover the correctness game only: no injected messages, no liveness, no state
  rollback.
* They cover runs in which the current code produces every state. Before the fix of
  [cryspen/libcrux#1275](https://github.com/cryspen/libcrux/issues/1275), libcrux on AVX2 wrote
  the encapsulation state with byte-swapped words. States that those versions persisted are
  outside the scope. SPQR's workaround repairs such a state unless every word of $`e_2` is 0 or
  $`-1`. For an honestly sampled $`e_2`, that case has probability
  $`(10/16)^{256} \approx 2^{-173.6}`.
* The source references in `SrcTranslated/FunsExternal.lean` name libcrux-ml-kem 0.0.7 and
  libcrux-hmac 0.0.6, but `Cargo.lock` pins 0.0.10 and 0.0.8. For ML-KEM, the incremental API,
  the state layout, sampling and serialization are the same in 0.0.7 and 0.0.10. So only the
  references are stale.
* The model of the 2080-byte encapsulation state writes each coefficient as its value in
  $`[0, q)`. libcrux writes signed 16-bit values, which are often negative. The model reads back
  what it writes, so `codeKem` and the theorems are not affected. Statements about the bytes that
  libcrux writes do not hold, for example about a persisted state
  ([#800](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/800)).
