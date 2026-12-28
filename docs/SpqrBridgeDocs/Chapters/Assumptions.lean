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
htmlSplit := .never
%%%

The theorems rest on two kinds of assumptions. The axioms are visible in Lean, as the output of
`#print axioms`. Lean does not list the specifications, because they are definitions.

::: bridgeTrustFigure
:::

# Axioms
%%%
number := false
%%%

Beyond the three standard axioms of Lean, the theorems use two axioms of the trusted base of
SparsePostQuantumRatchet-verify. Each axiom states a contract of an external Rust function.

* [`libcrux_hmac.hmac_sha256_tag32_spec`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1595):
  if the key and the data fit in a `u32` length,
  [`libcrux_hmac.hmac`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1548) with SHA-256 and a requested tag length of 32 returns 32 bytes. The axiom fixes the length of the tag, not its
  value.
* [`spqr.kdf.hkdf_to_slice_spec`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Specs/Kdf/HkdfToSlice.lean#L29):
  if the output length is at most $`255 \cdot 32`,
  [`spqr::kdf::hkdf_to_slice`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L2498) returns the bytes of the Lean specification
  [`hkdf`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Crypto/Hkdf.lean#L45) (RFC 5869 with
  [`crypto.HMAC_SHA256`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Crypto/Hkdf.lean#L34)). The Rust function [calls](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/src/kdf.rs#L15) the RustCrypto crates `hkdf` and `sha2`.

*Remark.* The HKDF axiom has no bound on the length of the input key material, but SHA-256
accepts less than $`2^{64}` bits. The initial key is part of that input, and {bpref "bridge_code_scheme"}[$`\mathsf{InitKey}`] allows
lengths up to `usize::MAX - 32`. Therefore, for initial keys of about $`2^{61}` bytes or more, the axiom
claims more than the Rust code gives.

[CI](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/.github/workflows/ci.yml#L68) runs `lake comparator` on the main theorems, on
{bpref "bridge_obligations"}[`bridgeObligations`] and on the three facts about the Rust erasure code, as listed in
[`comparator.json`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/comparator.json). The CI job fails if one of them uses another axiom, or if a
statement differs from the trusted copy in
[`comparator/ComparatorChallenge.lean`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/comparator/ComparatorChallenge.lean).

# Trusted steps
%%%
number := false
%%%

The theorems are about the Lean translation of the code. The proof trusts the following steps
from the Rust code to that translation.

* *ML-KEM.* In SparsePostQuantumRatchet-verify, the functions of the incremental ML-KEM-768 API
  of libcrux that the code calls are Lean specifications that follow FIPS 203
  ({Informal.citet FIPS203}[]), not extractions of libcrux. They are [`from_seed`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1745), [`pk1`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1775), [`pk2`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1814),
  [`sk`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1852), [`validate_pk_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1892), [`encapsulate1`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1946), [`encapsulate2`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1715), [`decapsulate_compressed_key`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L2013) and
  the length constants. FIPS 203 does not standardize the
  incremental API. The specification ties it to FIPS 203 through one law: the two stages together give
  ML-KEM encapsulation. The specification of [`SampleNTT`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Crypto/Fips203/Sampling/SampleNTT.lean#L159) stops after 1024 byte triples and then uses the
  zero polynomial, as FIPS 203, Appendix B, permits.
* *Opaque functions.* [`Fips203.stdPrimitives`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Crypto/Fips203/Primitives.lean#L72) (SHA3 and SHAKE), [`crypto.HMAC_SHA256`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Spqr/Crypto/Hkdf.lean#L34) and
  [`libcrux_hmac.hmac`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/FunsExternal.lean#L1548) have no definition. The theorems hold for every function of their type that
  meets the axioms.
* *Total wrappers.* secure-messaging needs total primitives, but the code's primitives succeed
  only on part of their inputs. [$`\mathsf{fit}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodePrims.lean#L40)
  reads a byte list as $`n` bytes and uses zero bytes when the length is wrong.
  [$`\mathsf{pick}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodePrims.lean#L50)
  chooses a value with a given property when one exists. {bpref "bridge_code_kem"}[$`\mathsf{codePrims}`]
  uses $`\mathsf{pick}` to make the primitives of the code total. Its key generation and `Encaps1`
  are the FIPS 203 specifications `fipsKeyGen` and `fipsEncaps1`, which are total already.
  {bpref "bridge_code_params"}[$`\mathsf{codeParams}`] uses $`\mathsf{fit}` to read byte strings of fixed length.
  [`codePrims_seededAgrees`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodePrims.lean#L113)
  in [`SpqrBridge/Code/CodePrims.lean`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Code/CodePrims.lean) proves that
  $`\mathsf{codePrims}` agrees with the code wherever the code succeeds.
  [`SpqrBridge/Code/CodePrimsFacts.lean`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/391294b49b817bf1c16702c4440246c0a040ef60/SpqrBridge/Code/CodePrimsFacts.lean)
  and the files under `SpqrBridge/Relation` prove, for each call that the proof uses, that $`\mathsf{codePrims}` agrees with the code there and that
  $`\mathsf{fit}` returns its input unchanged.
* *The RNG.* {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`] answers each request with uniform bytes, as secure-messaging does.
  {bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`] states in Lean an exact form of the assumption that a generator gives uniform bytes, and
  {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`] a form for adaptive oracle programs that implies it.
  No proof shows that the first form is strictly weaker. A generator meets either form only
  if its initial state has at least $`256^{64}` values, and `OsRng` does not.
  The limits below explain why.
* *The tools.* Charon, Aeneas and its library, VCVio and Lean.

*Remark.* The bound is a statement about the specifications. A wrong specification breaks no
premise, because both sides of the proof use the same specification. $`\varepsilon` is the error
of the specification of ML-KEM. If that specification differs from libcrux, the theorems say
nothing about the error of libcrux, which can be larger than $`\varepsilon`. The adequacy of the
specifications is a separate claim.

# Limits
%%%
number := false
%%%

* The game is the
  [correctness experiment](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SCKA-Definitions/#--informal-preview-scka_correctness--statement)
  of {Informal.citet SCKA25}[], §3.1: monotonic, matching and unique epochs, consistent keys, and
  a known prefix. The adversary delivers recorded messages in any order and with replay. It does
  not inject or modify messages.
* The theorems cover the chunked {ref "models"}[`States`] machine, not the rest of
  the library, for example serialization or the public API.
* The number $`2^{-164.8}` for $`\varepsilon` ({bpref "bridge_fips203_correctness"}[]) holds under
  the hypothesis
  [$`\mathsf{CoefficientFailureBound}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/KEM/MLKEM/Correctness/NoiseModel.lean#L206).
  Without it, the bound is $`q\varepsilon` and gives no number. If the bound on the right side is
  at least 1, it gives no information.
* A refused send leaves the game unchanged. Therefore, the bound alone does not exclude a code that
  refuses every send. The field [`send_total`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/3454fe5447e44ad054fe8a2cd1268943e20c15e8/SpqrBridge/Obligations/Obligations.lean#L92) of {bpref "bridge_obligations"}[$`\mathsf{BridgeObligations}`] excludes it for a reachable state whose epoch
  plus one is less than $`2^{64}`, for a buffer of length $`\mathsf{sendLen}(s)`. `send_total`
  does not say that [`fill_bytes`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/SrcTranslated/Types.lean#L175) succeeds.
* {bpref "bridge_rng_scheme"}[$`\mathsf{rngScheme}`] samples a new generator from
  $`\mathit{initial}` before each send and drops it after the send. The protocol states of both
  parties carry over from send to send. So {bpref "bridge_rng_correctness"}[] is a bound on the
  whole run, as {bpref "bridge_code_correctness"}[] is. The new generator for each send is a choice
  in the scheme, not a theorem. Under $`\mathsf{fill\_bytes\_bridge}`, it makes the bytes of different sends
  independent, as in {bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`]. The theorem does not
  cover one generator whose state passes from one send to the next, for example a seeded
  `ChaCha20Rng`. The natural premise for that case is $`\mathsf{IdealRng}` with the budget
  $`64q` for the whole run, because it states the adaptive case directly. The generator is
  deterministic, so each path of such a run fills one fixed list of buffers. So
  $`\mathsf{fill\_bytes\_bridge}` with the same budget probably implies $`\mathsf{IdealRng}`, but
  Lean does not prove this converse. Lean does not state or prove this case either. For correctness, the
  difference matters less than for security. The bound $`q\varepsilon` comes from a union bound
  over the KEM exchanges, and a union bound needs no independence between exchanges. It needs, for
  each exchange, that the coins of the key generation and of the encapsulation are uniform and
  independent of each other. In SPQR, one party generates the keys and the other party
  encapsulates. With one generator for each party whose state passes on, this requirement is a
  premise on the two generators. Independent initial states and uniform outputs do not imply it
  alone, because the schedule of the adversary decides which outputs an exchange uses. This
  argument is not in Lean.
* libsignal v0.84.0 wraps [`rand::rngs::OsRng`](https://docs.rs/rand_core/0.9.3/rand_core/struct.OsRng.html) with `unwrap_err` in
  [`SessionCipher_EncryptMessage`](https://github.com/signalapp/libsignal/blob/c02859f57552477680fb7928c3c3426193040313/rust/bridge/shared/src/protocol.rs#L1039-L1056) and passes the result down to
  [`spqr::send`](https://github.com/signalapp/libsignal/blob/c02859f57552477680fb7928c3c3426193040313/rust/protocol/src/state/session.rs#L614). `OsRng` calls [`getrandom`](https://docs.rs/getrandom/0.3.3/getrandom/). `OsRng` meets
  neither {bpref "bridge_fill_bytes_bridge"}[$`\mathsf{fill\_bytes\_bridge}`] nor
  {bpref "bridge_ideal_rng"}[$`\mathsf{IdealRng}`]. In the extracted signature, a generator is a
  value of a type $`R`, and `fill_bytes` is a function of this value and the buffer. `OsRng` is a
  struct with no fields, and its `unwrap_err` wrapper holds only an `OsRng`. So $`R` has one value, $`\mathit{initial}` is the constant value, and
  `fill_bytes` gives one fixed answer for each buffer. The list with one buffer of one byte then
  has one result instead of 256, and $`\mathsf{fill\_bytes\_bridge}` fails for the budget 1. The same
  count rules out every generator whose $`\mathit{initial}` has fewer than $`256^{64}` values, for the
  budget 64 of one send (the remark after {bpref "bridge_ideal_rng_fill"}[]). By
  {bpref "bridge_ideal_rng_fill"}[], such a generator does not meet $`\mathsf{IdealRng}` either.
  Therefore, both assumptions are idealizations, and {bpref "bridge_rng_correctness"}[] does not
  apply to `OsRng`. A real generator needs a computational premise instead, which is open work
  ({ref "real-generator-premise"}[Appendix B]).
* {bpref "bridge_rng_correctness"}[] relates the sends of the two schemes without the leaked
  randomness ({bpref "bridge_send_fill_bridge"}[`send_fill_bridge`]). A security proof needs the joint
  distribution of the leaked randomness with the message, the key and the next state. Appendix B
  lists this among the {ref "transfer-of-other-properties"}[premises of a security transfer].
* The theorems say nothing about libcrux, `OsRng` or the compiled code beyond the trusted steps
  above.
* The game runs one step of one party at a time. A crash between sending a message and saving
  the new state, or two sends from the same saved state, are outside it. So are liveness and
  state rollback.
* The theorems cover runs in which the current code produces every state. They do not cover
  states that libcrux persisted on AVX2 before the fix of
  [cryspen/libcrux#1275](https://github.com/cryspen/libcrux/issues/1275). SPQR repairs such a
  state, except when every word of $`e_2` is 0 or $`-1`: probability
  $`(10/16)^{256} \approx 2^{-173.6}` if the sampler of $`e_2` reads uniform bits. No theorem
  proves this probability.
* The specification writes each coefficient of the 2080-byte encapsulation state in $`[0, q)`, but libcrux
  writes signed 16-bit values
  ([#800](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/800)).
  This difference does not affect the theorems, because the specification reads back what it writes. Statements about the bytes
  that libcrux writes do not follow.
* The specification cites libcrux-ml-kem 0.0.7 and libcrux-hmac 0.0.6, but [`Cargo.lock`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/d6464b8d3035d9944719e6eb50c2ef8cb463eb2c/Cargo.lock) pins 0.0.10 and
  0.0.8. A reading of the source finds the same incremental API, state layout, sampling and
  serialization in both ML-KEM versions. No proof relates the specification to either version.
