/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge

/-!
# Axiom audit of the main theorems

Run with `lake env lean scripts/CheckAxioms.lean` after `lake build`. For each theorem in
`required`, the script collects the axioms that its proof uses. It fails if the theorem is not in
the environment or if one of its axioms is not in `allowed`. It compares full names, so an axiom
with the same last component in another namespace fails.
-/

open Lean Elab Command

/-- Lean's three standard axioms, and two of the specs that SparsePostQuantumRatchet-verify
assumes for external Rust functions: the HMAC of libcrux, and `spqr.kdf.hkdf_to_slice`, which
calls the RustCrypto `hkdf` crate. -/
def allowed : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound,
   `libcrux_hmac.hmac_sha256_tag32_spec, `spqr.kdf.hkdf_to_slice_spec]

/-- The theorems that the audit checks: `bridgeObligations`, the two main theorems, and the
facts about the Rust erasure code. -/
def required : List Name :=
  [`SpqrBridge.bridgeObligations, `SpqrBridge.code_correctness_error_le,
   `SpqrBridge.real_correctness_error_le, `SpqrBridge.L2.polyStreamDecoder_sound,
   `SpqrBridge.L2.encode_bytes_inv, `SpqrBridge.L2.next_chunk_eq_encode]

run_cmd do
  for n in required do
    unless (← getEnv).contains n do
      throwError "{n} is not in the environment"
    let axs ← collectAxioms n
    let bad := axs.filter (· ∉ allowed)
    unless bad.isEmpty do
      throwError "{n} uses axioms outside the allowlist: {bad.toList}"
    logInfo m!"{n}: {axs.toList}"
