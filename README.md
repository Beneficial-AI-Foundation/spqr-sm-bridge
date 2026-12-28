# SpqrBridge

A Lean 4 proof of a correctness bound for the chunked SPQR protocol of Signal, as the Rust crate
[SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet) v1.6.0
implements it.
[secure-messaging](https://github.com/Beneficial-AI-Foundation/secure-messaging) proves the bound
for its own model of SPQR. SpqrBridge transfers it to the Lean extraction of the Rust state
machine `States`, which
[SparsePostQuantumRatchet-verify](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify)
produces with Charon and Aeneas.

## Result

Let `adv` be an SCKA correctness adversary that makes at most `q` send queries, with
`q + 2 < 2^64`. Then

```text
1 - Pr[ correctnessExp (codeScheme sampleInitKey) adv = true ]  ≤  q · ε
```

This is `code_correctness_error_le` in `SpqrBridge/CodeCorrectness.lean`. Here `codeScheme` is
`States` as an SCKA scheme whose random number generator returns uniform bytes. `States` is the
Lean translation of the Rust state machine, which SparsePostQuantumRatchet-verify produces.
`ε` is the correctness error of the code's
ML-KEM-768 model. The game is the correctness experiment of §3.1 of [ADJKS25].
`rng_correctness_error_le_of_fill_bytes_bridge` gives the same bound for a generator that meets
the assumption `fill_bytes_bridge`, in the form of bridging-examples. `rng_correctness_error_le`
gives it under `IdealRng`. The two premises are equivalent for the same budget
(`idealRng_iff_fill_bytes_bridge` in `SpqrBridge/Rng/Equivalence.lean`). In both theorems, each
send draws a new generator state, so they do not cover one generator whose state passes from one
send to the next. Both ask for exactly uniform bytes. They are idealizations: `OsRng` meets
neither, and a premise for a real generator is open work (Appendix B of the manual).

`code_correctness_error_le_fips203` in `SpqrBridge/Fips203Bound.lean` gives a number. If the
premise `CoefficientFailureBound .MLKEM768 concreteNTTRingOps specPrims` holds, then

```text
1 - Pr[ correctnessExp (codeScheme sampleInitKey) adv = true ]  ≤  q · 2^(-164.8)
```

`2^(-164.8)` is the FIPS 203 Table 1 decapsulation-failure rate of ML-KEM-768.
`CoefficientFailureBound` is a premise of secure-messaging about the decryption noise of the
honest run. secure-messaging needs it for its own ML-KEM-768 too, and no proof of it exists yet.
`rng_correctness_error_le_fips203_of_fill_bytes_bridge` gives the same number for a generator
that meets `fill_bytes_bridge`, and `rng_correctness_error_le_fips203` for one that meets
`IdealRng`.

Both theorems rest on:

- two axioms of SparsePostQuantumRatchet-verify, which give the contracts of the HMAC and HKDF
  functions that the code calls,
- Lean models of libcrux ML-KEM that follow FIPS 203, and opaque SHA3, SHAKE and HMAC,
- the correctness of Charon, Aeneas, VCVio and Lean.

The result covers the correctness game only, not security, liveness, serialization or the public
API.

## Documentation

The [manual](https://beneficial-ai-foundation.github.io/spqr-sm-bridge/) gives the statements,
the idea and the steps of the proof, the full list of assumptions and limits, and the open work. Each definition and
theorem links to its Lean declarations. [docs/maintenance.md](docs/maintenance.md) describes how
to build the manual, `lake comparator`, the figures and the source files.

## Build

| Package | Repository | Branch | Commit |
|---|---|---|---|
| `Spqr` | SparsePostQuantumRatchet-verify | `main` | `d6464b8` |
| `SecureMessaging` | secure-messaging | `main` | `5cc3869` |

Both packages use Lean `v4.36.0` and Mathlib `fc4f59e5`. `lakefile.toml` pins both commits.
Install Lean through [elan](https://github.com/leanprover/elan). Then, from the repository root,
run:

```bash
lake exe cache get
lake build
```

The first build compiles both dependencies and takes a while.

## References

- [MLKEMBraid] Signal. *The ML-KEM Braid Protocol*, Revision 1.
  https://signal.org/docs/specifications/mlkembraid/
- [ADJKS25] Auerbach, Dodis, Jost, Katsumata, Schmidt. *How to Compare Bandwidth Constrained
  Two-Party Secure Messaging Protocols: A Quest for A More Efficient and Secure Post-Quantum
  Protocol.* USENIX Security 2025, https://eprint.iacr.org/2025/2267.pdf

## License

MIT. See `LICENSE`.
