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

The theorems rest on two kinds of assumptions. The axioms are visible in Lean, as the output of
`#print axioms`. The models are definitions, so Lean does not list them.

::: bridgeTrustFigure
:::

# Axioms

Beyond the three standard axioms of Lean, the theorems use two axioms of the trusted base of
SparsePostQuantumRatchet-verify. Each axiom states a contract of an external Rust function.

* `libcrux_hmac.hmac_sha256_tag32_spec`: if the key and the data fit in a `u32` length,
  `libcrux_hmac.hmac` with SHA-256 returns 32 bytes. The axiom fixes the length of the tag, not its
  value.
* `spqr.kdf.hkdf_to_slice_spec`: if the output length is at most $`255 \cdot 32`,
  `spqr::kdf::hkdf_to_slice` returns the bytes of the Lean model `hkdf` (RFC 5869 with
  `crypto.HMAC_SHA256`). The Rust function calls the RustCrypto crates `hkdf` and `sha2`.

*Remark.* The HKDF axiom has no bound on the length of the input key material, but SHA-256
accepts less than $`2^{64}` bits. The initial key is part of that input, and `InitKey` allows
lengths up to `usize::MAX - 32`. So for initial keys of about $`2^{61}` bytes or more, the axiom
claims more than the Rust code gives.

CI runs `lake comparator` on the main theorems, on `bridgeObligations` and on the three facts
about the Rust erasure code. It fails if one of them uses another axiom, or if a statement
differs from the trusted copy in `comparator/ComparatorChallenge.lean`.

# Models

The theorems are about the Lean model of the code. The following steps from the Rust code to
that model are trusted.

* *ML-KEM.* In SparsePostQuantumRatchet-verify, `from_seed`, `encapsulate1`, `encapsulate2` and
  `decapsulate_compressed_key` are Lean definitions that follow FIPS 203
  ({Informal.citet FIPS203}[]), not extractions of libcrux. FIPS 203 does not standardize the
  incremental API. The model ties it to FIPS 203 through one law: the two stages together give
  ML-KEM encapsulation.
* *Opaque functions.* `Fips203.stdPrimitives` (SHA3 and SHAKE), `crypto.HMAC_SHA256` and
  `libcrux_hmac.hmac` have no definition. The theorems hold for every function of their type that
  meets the axioms.
* *Total wrappers.* `pick` and `fit` make the primitives of the code total.
  `SpqrBridge/CodeContracts.lean` proves that they agree with the code where the code succeeds.
* *The RNG.* `codeScheme` answers each request with uniform bytes, as secure-messaging does.
  `IdealRng` states this assumption in Lean for a real generator. The chapter
  {ref "randomness"}[Randomness] lists what stays outside Lean.
* *The tools.* Charon, Aeneas and its library, VCVio and Lean.

*Remark.* A wrong model need not break a premise, because both sides of the proof can agree on
it. The adequacy of the models is a separate claim. Since $`\varepsilon` is built from the
models, a wrong primitive makes the bound weak, not false.

# Limits

* The theorems say nothing about libcrux, `OsRng` or the compiled code beyond the trusted steps
  above.
* The game runs one step of one party at a time. A crash between sending a message and saving
  the new state, or two sends from the same saved state, are outside it. So are liveness and
  state rollback.
* The theorems cover runs in which the current code produces every state. They do not cover
  states that libcrux persisted on AVX2 before the fix of
  [cryspen/libcrux#1275](https://github.com/cryspen/libcrux/issues/1275). SPQR repairs such a
  state, except when every word of $`e_2` is 0 or $`-1`: probability
  $`(10/16)^{256} \approx 2^{-173.6}` for an honestly sampled $`e_2`.
* The model writes each coefficient of the 2080-byte encapsulation state in $`[0, q)`, but libcrux
  writes signed 16-bit values
  ([#800](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/800)).
  The model reads back what it writes, so the theorems are not affected. Statements about the bytes
  that libcrux writes do not follow.
* The model cites libcrux-ml-kem 0.0.7 and libcrux-hmac 0.0.6, but `Cargo.lock` pins 0.0.10 and
  0.0.8. A reading of the source finds the same incremental API, state layout, sampling and
  serialization in both ML-KEM versions. No proof relates the model to either version.
