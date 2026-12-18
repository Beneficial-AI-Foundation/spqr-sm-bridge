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

The theorems rest on two groups of assumptions. The axioms are visible in Lean, as the output of
`#print axioms`. The models and other trusted parts are in definitions, so Lean does not list
them.

::: bridgeTrustFigure
:::

# Axioms

Beyond the three standard axioms of Lean, `#print axioms code_correctness_error_le` lists two
axioms of the trusted base of SparsePostQuantumRatchet-verify. Each one states a contract of an
external Rust function.

* `libcrux_hmac.hmac_sha256_tag32_spec`: if the key and the data fit in a `u32` length,
  `libcrux_hmac.hmac` with SHA-256 and a 32-byte tag returns 32 bytes. It states the length of
  the tag only, not its value. The value is trusted, and it is not related to the opaque
  `crypto.HMAC_SHA256` that the HKDF model uses.
* `spqr.kdf.hkdf_to_slice_spec`: if the output length is at most $`255 \cdot 32`, the wrapper
  `spqr::kdf::hkdf_to_slice` returns the bytes of the Lean model `hkdf` (RFC 5869 with
  `crypto.HMAC_SHA256`). The Rust wrapper calls the RustCrypto `hkdf` and `sha2` crates, not
  libcrux. The axiom has no bound on the length of the input key material. SHA-256 limits its
  input to less than $`2^{64}` bits, that is about $`2^{61}` bytes. The initial key is part of
  the input key material of the first call (`Authenticator::new`), and `InitKey` allows lengths
  up to `usize::MAX - 32`. So for initial keys of about $`2^{61}` bytes or more, the axiom claims
  more than the Rust code gives.

CI runs `lake comparator` on `bridgeObligations`, the two theorems and the three facts about the
Rust erasure code. If one of them uses another axiom, or if its statement differs from the
trusted copy in `comparator/ComparatorChallenge.lean`, CI fails.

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

* The theorems are about the Lean model of the code, with the trusted parts above. They say
  nothing about libcrux, `OsRng` or the compiled code beyond them.
* $`\varepsilon` is the correctness error of `codeKem`, a KEM built from the Lean models of
  libcrux. It has no numerical bound yet.
* The theorems cover the correctness game only: no injected messages, no liveness, no state
  rollback. The game runs one step of one party at a time. A crash between sending a message and
  saving the new state, or two sends that start from the same saved state, are outside it.
* They cover runs in which the current code produces every state. Before the fix of
  [cryspen/libcrux#1275](https://github.com/cryspen/libcrux/issues/1275), libcrux on AVX2 wrote
  the encapsulation state with byte-swapped words. States that those versions persisted are
  outside the scope. SPQR's workaround repairs such a state unless every word of $`e_2` is 0 or
  $`-1`. For an honestly sampled $`e_2`, that case has probability
  $`(10/16)^{256} \approx 2^{-173.6}`.
* The source references in `SrcTranslated/FunsExternal.lean` name libcrux-ml-kem 0.0.7 and
  libcrux-hmac 0.0.6, but `Cargo.lock` pins 0.0.10 and 0.0.8. For ML-KEM, the incremental API,
  the state layout, sampling and serialization are the same in 0.0.7 and 0.0.10, as far as we
  checked by reading the source. No proof relates the model to either version.
* The model of the 2080-byte encapsulation state writes each coefficient as its value in
  $`[0, q)`. libcrux writes signed 16-bit values, which are often negative. The model reads back
  what it writes, so `codeKem` and the theorems are not affected. Statements about the bytes that
  libcrux writes do not hold, for example about a persisted state
  ([#800](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/issues/800)).
