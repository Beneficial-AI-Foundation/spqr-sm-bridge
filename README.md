# SpqrBridge

A Lean 4 proof that transfers the SCKA correctness bound of
[secure-messaging](https://github.com/Beneficial-AI-Foundation/secure-messaging) from its model of
SPQR to the chunked `States` machine of
[SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet) v1.6.0, presented
as an SCKA scheme by an adapter. The machine is the Aeneas extraction verified in
[SparsePostQuantumRatchet-verify](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify).
The result does not cover the rest of the library, such as serialization or the public API.

This is a proof of concept. The theorem is conditional on three facts about the code that are not
proved yet. It also depends on a trusted base: two axioms, and Lean models of the external
functions that the code calls. Both lists are in [Assumptions](#assumptions).

## Result

Let `sampleInitKey` sample initial keys that the code accepts. Let `adv` be an SCKA correctness
adversary that makes at most `q` send queries across both parties, with `q + 2 < 2^64`. Let `codeScheme`
be the code's chunked `States` machine, presented as an SCKA scheme. The RNG of a send is an
oracle for `fill_bytes`. Given the earlier calls, the game answers each call with uniform bytes. A send calls it once for 64 bytes (key generation), once for 32 bytes (`Encaps1`), or not
at all. Then

```text
1 - Pr[ correctnessExp (codeScheme sampleInitKey) adv = true ]  ≤  q · ε
```

where `ε` is the correctness error of `codeKem`, the KEM that the code's ML-KEM-768 models define.

```lean
theorem code_correctness_error_le (hB : BridgeObligations) (sampleInitKey : ProbComp InitKey)
    (adv : SCKACorrectnessAdversary Message) (q : ℕ)
    (hq : SendQueryBound adv q) (hq64 : q + 2 < 2 ^ 64) :
    1 - Pr{let x ← correctnessExp (codeScheme sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * codeKem.correctnessError ProbCompRuntime.probComp
```

`real_correctness_error_le` (`SpqrBridge/RealScheme.lean`) gives the same bound for
`realScheme`. In `realScheme`, each send samples a new generator state from `seed`, runs the
extracted `States.send`, and drops the final generator state. No state passes from one send to
the next. The leaking sends of `realScheme` are those of `codeScheme`. The theorem has one more
hypothesis, `IdealRng i₁ seed 64`: from a state that `seed` samples, the generator answers every
program that asks for at most 64 bytes like the uniform oracle. A uniform tape meets this
hypothesis (`idealRng_tape`).

The correctness experiment is Def. 3.1 of [ADJKS25]: monotonic, matching and unique epochs,
consistent keys, and a known prefix. The adversary delivers unmodified recorded messages, in any
order and with replay. It does not inject messages.

## Method

The proof composes three relations:

1. **Code to `BraidModel`.** SparsePostQuantumRatchet-verify relates the extracted `States` machine to an
   abstract machine `BraidModel` that follows ML-KEM Braid [MLKEMBraid], with the code's deviations.
   Its proved theorems, `send_refines` and `recv_refines`, cover one direction: a step of the code
   that succeeds refines a `BraidModel` step, for some randomness. The bound needs more: `send` does not
   fail, its randomness is the bytes that `fill_bytes` returned, and the code accepts every message
   of the same run that `BraidModel` accepts. These are the fields `send_total`, `send_refines_bytes` and `recv_complete` of
   `BridgeObligations`. So the part of step 1 that the theorem uses is assumed, not proved, and
   `code_correctness_error_le` does not use `send_refines` or `recv_refines`.
2. **`BraidModel` to `SPQR.Chunked`.** This repository relates `BraidModel` to secure-messaging's model
   `SPQR.Chunked`, arm by arm (`send_chunked`, `receive_chunked`). The transfer in step 3 compares
   the code's game with secure-messaging's, so it uses the composition `RA`. If some `BraidModel` state
   lies between a code state and a secure-messaging state, `RA` relates them. Messages
   are related by `BraidModel`'s message map followed by the chunk map (`RM`).
3. **The bound.** secure-messaging proves `SPQR.correctness_error_le` with one lemma,
   `correctness_error_le_of_potential`, over an invariant and a function on its game states (its
   potential). This repository reuses that invariant and its one-step bounds for the code's game
   (`correctness_error_le_of_budgeted_transfer`). The code-side function is the infimum of the
   secure-messaging one over the related game states that satisfy the invariant, capped at 1. The
   relation of game states (`GameRel`) relates both party states by `RA` and the recorded messages
   by `RM`. The key tables, counters and flag are equal. After each step, the game states are
   related again, or the secure-messaging game failed. A failed secure-messaging game has potential
   at least 1. The code-side function is at most 1, so a failure pays for any behavior of the code.
   If secure-messaging refuses a recorded message, `RecvRel` puts no requirement on the code. That
   refusal already loses the correctness game. The code's epochs
   are `u64`, but an epoch never exceeds the number of sends plus one. So the obligations are
   needed only in runs with fewer than `2^64 - 2` sends, and the code never overflows there.

Two facts make the second relation possible:

- **Generic stream decoders.** The Rust erasure decoder skips points as they arrive, so its
  state depends on the arrival order. secure-messaging PR 402 makes `Braid` and `SPQR.Chunked`
  generic in their stream decoder, with one safety law, `StreamDecoder.Sound`. Its own set-based
  decoder is an instance. The generic theorems take the law as a premise in place of erasure-code
  correctness, and the concrete v1 bound keeps its statement.
- **The Rust decoder is sound.** `polyStreamDecoder_sound`: for every payload `p` and every
  nonempty list of counters, the decoder that receives the chunks of `p` at those counters decodes
  nothing or `p`. The proof keeps an invariant: the decoder holds only points of `p`. The law is a
  safety property only. A decoder that never returns a payload also satisfies it, so the law says
  nothing about progress.

## Assumptions

The theorem rests on three groups of assumptions. The first two are visible in Lean: the premise
`BridgeObligations` and the output of `#print axioms`. The third group is in definitions, so Lean
does not list it.

### Premises

`BridgeObligations` has three fields. Each is a statement about the code, owned by an issue of
SparsePostQuantumRatchet-verify:

| Field | Statement | Issue |
|---|---|---|
| `send_total` | on a reachable state whose epoch plus one fits in a `u64`, `send` succeeds when `fill_bytes` returns a buffer of the length that the send asks for | [#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785) |
| `recv_complete` | on a reachable state that refines a `BraidModel` state, for a message that the other party sent in the same run, whose epoch plus one fits in a `u64` and that `BraidModel` accepts, `recv` succeeds with a state that refines `BraidModel`'s next state and with the same key | [#785](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/785) |
| `send_refines_bytes` | on a reachable state whose epoch plus one fits in a `u64`, a successful `send` takes the `BraidModel` step whose randomness is the bytes that `fill_bytes` returned, for a buffer of the length that the send asks for: the next states are related, and the message and key are the same | [#787](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/787) |

The exact statements are the fields of `BridgeObligations` in `SpqrBridge/CodeBound.lean`.

Nobody has shown yet that the three fields hold together. If one is false, the theorem says
nothing. To lower that risk, the fields about `send` and `recv` take the premises that the proof
can supply from the code-side game invariant `CodeGameInv`. The state is reachable
(`ReachParty`): a run of the code's own sends, and receives of sent messages (`CodeReach`), ends
in it. The epochs leave room for one more, as the table states. `send_total` and
`send_refines_bytes` cover only buffers of the length that the send asks for (`sendLen`): 64, 32
or 0 bytes. `recv_complete` covers only messages that the other party sent in the same run
(`ReachRecv`).

### Axioms

Beyond Lean's three axioms, `#print axioms code_correctness_error_le` lists two axioms of the
trusted base of SparsePostQuantumRatchet-verify: `spqr.kdf.hkdf_to_slice_spec` and
`libcrux_hmac.hmac_sha256_tag32_spec`.

### Models and other trusted parts

The theorem is about the Lean model of the code. The steps from the Rust code to that model are
trusted, and Lean does not list them:

- **Lean models of libcrux ML-KEM.** In `SrcTranslated/FunsExternal.lean` of
  SparsePostQuantumRatchet-verify, `from_seed`, `encapsulate1`, `encapsulate2` and
  `decapsulate_compressed_key` are Lean definitions that follow FIPS 203, not extractions of
  libcrux. The theorem holds for these definitions. That they agree with libcrux is trusted.
  Theorems such as `from_seed_eq_mlkemKeyGen` hold by `rfl`, so they relate two Lean definitions
  and say nothing about libcrux code. Two known differences from libcrux are listed in [Limits](#limits).
  FIPS 203 does not standardize the incremental API (`encapsulate1`, `encapsulate2` and the
  2080-byte state between them). The model ties it to FIPS 203 only through a composition law:
  the two rounds together give ML-KEM.Encaps (`Spqr/Crypto/Fips203/KEM/EncapsIncremental.lean`).
- **Opaque functions.** These constants have no definition. So the theorem holds for every
  function of their type that meets the axioms above. The constants are `Fips203.stdPrimitives`
  (SHA3 and SHAKE), `crypto.HMAC_SHA256` and `libcrux_hmac.hmac`.
- **Total wrappers.** `pick` and `fit` (`SpqrBridge/CodePrims.lean`) make the code's primitives
  total. Outside the inputs on which the code succeeds, they return an arbitrary value or zeros.
  `SpqrBridge/CodeContracts.lean` proves that the code's results match them on those inputs.
- **The RNG.** The theorem assumes an ideal RNG (`unifImpl`). Given the earlier calls, each call
  of `fill_bytes` returns uniform bytes of the requested length. SM makes the same assumption.
  `real_correctness_error_le` states it in Lean, as the hypothesis `IdealRng i₁ seed 64` on a
  generator. Two steps stay outside Lean. First, that `OsRng` behaves like a generator that
  meets `IdealRng`. libsignal passes `rand::rngs::OsRng`, which calls `getrandom`. `IdealRng` is
  an exact equality of distributions, and no theorem connects it to the kernel source. Second,
  that each send starts from a new generator state, independent of the earlier sends.
  `realScheme` makes this choice. A new `OsRng` handle does not reset the kernel source. The calls to `fill_bytes` in a send (`sendBuf`) are written by
  hand. `send_eq_prog` (`SpqrBridge/RngMonad.lean`) proves that they agree with the extracted
  code, for an RNG of any type.
- **Refused calls.** The adapter maps an Aeneas panic, a divergence and a Rust `Err` to a refused call. A refused send leaves the
  game unchanged. So `send_total` is necessary: without it, a code that refuses every send also
  meets the bound.
- **The extraction and the tools.** Charon, Aeneas and its library, VCVio and Lean.

## Limits

- The theorem is conditional on the three fields above.
- `ε` is the correctness error of `codeKem`, a KEM built from the Lean models of libcrux. It is
  not yet bounded, so the result gives no number. If `q · ε ≥ 1`, the bound says nothing. See
  [Toward a numerical bound](#toward-a-numerical-bound).
- It covers the correctness game only: no injected messages, no liveness, no state rollback.
- It covers runs in which the current code produces every state. States that libcrux versions
  before the fix of [cryspen/libcrux#1275](https://github.com/cryspen/libcrux/issues/1275)
  persisted are outside its scope. On AVX2, those versions wrote the encapsulation state with
  byte-swapped words. SPQR's workaround repairs such a state unless every word of `e₂` is 0 or
  -1. For an honestly sampled `e₂`, that case has probability `(10/16)^256 ≈ 2^-173.6`.
- The source references in `SrcTranslated/FunsExternal.lean` name libcrux-ml-kem 0.0.7 and
  libcrux-hmac 0.0.6, but `Cargo.lock` pins 0.0.10 and 0.0.8. For ML-KEM, the incremental API,
  the state layout, sampling and serialization are the same in 0.0.7 and 0.0.10, so only the
  references are stale.
- The model of the 2080-byte encapsulation state writes each coefficient as its value in
  `[0, q)`. libcrux writes signed 16-bit values, which are often negative
  (`Spqr/Crypto/Fips203/Refinement/EncapsBytes.lean`). The model reads back what it writes, so
  `codeKem` and the theorem are not affected. Statements about the bytes that libcrux writes do not
  hold, for example about a persisted state. See [#800](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/800).

## Toward a numerical bound

secure-messaging proves a number for its own ML-KEM-768, `MLKEM.mlkem768Scheme`:
`deltaCorrect_mlkem768` bounds its correctness error by `2^(-164.8)`, under the hypothesis
`CoefficientFailureBound`. Its concrete SPQR bound is `q` times this error. The bridge bounds
`q · ε` with `ε` the error of `codeKem`. The two KEMs are different Lean models, and neither is
libcrux. To get a number, relate them:

1. **The samplers.** Both models cap `SampleNTT`, as FIPS 203 Appendix B permits, and return the
   zero polynomial on exhaustion. VCVio's concrete instance stops after 280 byte triples
   (`Extern/MLKEM/Instance.lean`), and SparsePostQuantumRatchet-verify after 1024
   (`Spqr/Crypto/Fips203/Sampling/SampleNTT.lean`). See [#799](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/799). A run that succeeds within 280 triples also
   succeeds within 1024, with the same polynomial. So the two samplers agree outside the event
   that a 280-triple run fails.
2. **The primitives.** Both use opaque hash functions: `Fips203.stdPrimitives` and VCVio's FFI
   SHA3 and SHAKE. A hypothesis that they compute the same functions is necessary.
3. **The rest of ML-KEM.** Prove that the two FIPS 203 models agree on key generation,
   encapsulation and decapsulation, given 1 and 2.
4. **The #788 workaround.** `codeKem` applies it only to states that the model wrote. There, the
   words of `e₂` are 0, 1, 2, 3327 and 3328, and the Rust body returns `None`.
   SparsePostQuantumRatchet-verify proves this as `encaps2EffectiveState_stateOut`.

Then `ε ≤ ε_SM + δ`, where `ε_SM` is the error of `mlkem768Scheme` and `δ` bounds the
probability that one of the nine `SampleNTT` runs for the matrix fails within 280 triples. Key
generation samples the 3×3 matrix from the seed `ρ`. Encapsulation and the re-encryption in
decapsulation rebuild the same matrix from the same `ρ`, so these are the only runs. If one run
fails with probability at most `δ₁`, then `δ ≤ 9 δ₁`. A bound on `δ₁` needs a hypothesis on
SHAKE128, because it is opaque in both models.

The step from these models to libcrux stays trusted. libcrux has no cap, so it agrees with each
model outside its exhaustion event. Its incremental API has no standard. The evidence for both is
testing, not proof.

## Transfer of other properties

The method transfers a bound proved with `correctness_error_le_of_potential`. A new theorem of
secure-messaging, for example key secrecy, authentication or security against injected messages,
needs more than this repository gives.

These parts can be reused:

- The relations `ChunkedRel`, `RA` and `RM`, with the proofs for every arm.
- The facts about the Rust erasure code: `polyStreamDecoder_sound`, `PolyEncoderChunk` and
  `next_chunk_wrap`.
- The adapter `codeScheme`, the epoch bound and the three obligations, once they are proved.

These parts hold only for correctness:

- If secure-messaging refuses, `RecvRel` lets the code do anything. For authentication, a refusal
  of a forged message is the wanted behavior, so it cannot pay for an acceptance by the code.
- The obligation `init` compares supports only, not distributions.
- The code-side invariant `CodeGameInv` and the epoch bound assume that every delivered message
  was sent by the other party.
- `GameRel` relates the fields of the correctness game only.

A security property needs a transfer theorem of the form
`Adv_code(A) ≤ Adv_SM(A') + δ`, where `A'` is an adversary against secure-messaging built from `A`.
Its premises must show:

- The adversary sees the same outputs in both games, at every query, and in both worlds of a
  distinguishing game.
- The distributions of the initial states are related, not only their supports.
- On an injected message, the code and secure-messaging both accept or both refuse. The parsers
  and serializers agree.
- The exposure oracles correspond: corrupted states, leaked randomness and challenge keys. The
  current send coupling ignores the leaked randomness. The code's leak is the buffer that
  `fill_bytes` returned. In the two sampling states it has the same bytes as the leak of
  secure-messaging, but nothing proves this yet.
- The assumptions on the primitives, for example that HMAC is a PRF, hold for the code's
  primitives. Today these primitives are opaque.

The relation does not need to be a bijection. The information that it drops must not be visible
to the adversary. Liveness needs progress laws for the decoder and delivery assumptions.

## Dependencies and build

| Package | Repository | Branch | Commit |
|---|---|---|---|
| `Spqr` | SparsePostQuantumRatchet-verify | `main` | `8ce21df` |
| `SecureMessaging` | secure-messaging | `main` | `19964e7` |

The `Spqr` commit includes the rename of its namespace `Braid` to `BraidModel`
([#826](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/pull/826)),
because secure-messaging defines `Braid` too. It also includes the move to Aeneas
`nightly-2026.11.03-ab34bd2` and Lean `v4.35.0`
([#828](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/pull/828)).
`lakefile.toml` pins both commits. Both packages use Lean `v4.35.0` and Mathlib
`56a00585`. The first build compiles both dependencies and takes a while. `lake exe cache get`
fetches Mathlib only.

Install Lean through [elan](https://github.com/leanprover/elan), which reads `lean-toolchain`.
Then, from the repository root:

```bash
lake exe cache get
lake build
```

## Documentation

`docs/` holds a [Verso Blueprint](https://github.com/leanprover/verso-blueprint) manual of the
proof, in the style of the secure-messaging blueprint. Each definition and theorem is a blueprint
node that links to its Lean declarations. A node quotes the Lean statements from the source,
between `-- ANCHOR:` and `-- ANCHOR_END:` markers. If a quote differs from the source, the build
fails. The three fields of `BridgeObligations` are nodes without a Lean proof, so the dependency graph and
the summary show them as open.

To build the manual and render it to `_out/site/html-multi`, run this command from the
repository root:

```bash
scripts/render-docs.sh
```

The figures are SVG files in `docs/SpqrBridgeDocs/Visuals/figures`, made from the TikZ sources in
`docs/SpqrBridgeDocs/Visuals/tikz`. If you change a source, regenerate the figures with
`scripts/tikz-to-verso-svg.py`. The header of `docs/SpqrBridgeDocs/Visuals/Figures.lean` gives the
command. The script needs `pdflatex` and `pdftocairo` or `pdf2svg`.

## Files

| File | Content |
|---|---|
| `CodeCorrectness.lean` | the theorem |
| `CodeBound.lean` | `BridgeObligations`, the code-side game invariant, the budgeted transfer statement |
| `Adapter.lean`, `EpochBound.lean` | the code as an SCKA scheme, and its epoch bound |
| `RngMonad.lean` | the send program is equal to the extracted `send`, for every RNG |
| `IdealRng.lean` | the assumption `IdealRng` on the generator. `send_bridge`: under it, one extracted `send` from a sampled state has the distribution of `codeSendA`. `idealRng_tape`: a uniform tape meets it |
| `RealScheme.lean` | `realScheme`: each send runs the extracted `send` from a new generator state. `real_correctness_error_le`: the bound for it under `IdealRng` |
| `CodePrims.lean`, `CodeParams.lean` | the code's primitives, and secure-messaging parameters built from them |
| `ChunkedRel.lean`, `ChunkedSend*.lean`, `ChunkedRecv*.lean` | the relation between `BraidModel` and `SPQR.Chunked`, with every arm |
| `PolyDecoderSound.lean`, `PolyEncoderChunk.lean`, `NextChunkWrap.lean` | the Rust erasure code against secure-messaging's interface |
| `PotentialTransfer.lean`, `BudgetedPotential.lean` | the transfer of the bound |

## References

- [MLKEMBraid] Signal. *The ML-KEM Braid Protocol*, Revision 1.
  https://signal.org/docs/specifications/mlkembraid/
- [ADJKS25] Auerbach, Dodis, Jost, Katsumata, Schmidt. *How to Compare Bandwidth Constrained
  Two-Party Secure Messaging Protocols: A Quest for A More Efficient and Secure Post-Quantum
  Protocol.* USENIX Security 2025, https://eprint.iacr.org/2025/2267.pdf

## License

MIT. See `LICENSE`.
