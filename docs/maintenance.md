# Maintenance

This file is for people who change the proof or the manual.

## Dependencies

`lakefile.toml` pins `Spqr` at `d6464b8` on `main` of SparsePostQuantumRatchet-verify. That
commit includes
[#855](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/pull/855),
which moves to Lean `v4.36.0` and Aeneas `nightly-2026.12.17-ab0f217`. It includes the theorems
that prove `BridgeObligations`:

- the refinement with the bytes that `fill_bytes` returned
  ([#830](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/pull/830)),
- the shape invariant on reachable states
  ([#831](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/pull/831)),
- `send_ok` and `recv_ok`
  ([#847](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/pull/847)).

`lake exe cache get` fetches the build cache of Mathlib and its dependencies, not of `Spqr`,
`SecureMessaging` or this repository.

## The comparator

`lake comparator` audits ten theorems: `bridgeObligations`, `code_correctness_error_le`,
`rng_correctness_error_le`, `rng_correctness_error_le_of_fill_bytes_bridge`,
`code_correctness_error_le_fips203`, `rng_correctness_error_le_fips203`,
`rng_correctness_error_le_fips203_of_fill_bytes_bridge`, `polyStreamDecoder_sound`,
`encode_bytes_inv` and `next_chunk_eq_encode`. `comparator.json` lists them and the permitted axioms: the three axioms of
Lean, `libcrux_hmac.hmac_sha256_tag32_spec` and `spqr.kdf.hkdf_to_slice_spec`.

`comparator/ComparatorChallenge.lean` states the ten theorems with `sorry`. It imports no module
that proves them, so it is the trusted copy of the statements.
`comparator/ComparatorSolution.lean` imports the modules that prove them. `lake comparator` makes
sure that each proved theorem has the statement of the challenge, about the same definitions. It
also makes sure that each proof uses only the permitted axioms and replays in a fresh kernel. If
you change one of these statements, change the challenge too.

The comparator checks the statements against the definitions of this repository. It does not
check that `fill_bytes_bridge`, `fillBytes` and `uniformFill` match the bridging-examples
definitions they follow. bridging-examples names `uniformFill` `Crypto.fillBytes`. Review
`SpqrBridge/Rng/FillBytes.lean` and `SpqrBridge/Rng/UniformSend.lean` by hand when they change.

`lake comparator` runs in a `bwrap` sandbox. It needs `bubblewrap` and unprivileged user
namespaces, so it runs on Linux only. After `lake build`, run:

```bash
lake build ComparatorChallenge ComparatorSolution
```

```bash
lake comparator --config comparator.json
```

## The manual

The manual is in `docs/SpqrBridgeDocs`. A blueprint node quotes Lean statements from the source,
between `-- ANCHOR:` and `-- ANCHOR_END:` markers. If a quote differs from the source, the build
fails. `scripts/render-docs.sh` builds the manual and renders it to `_out/site/html-multi`.

The figures are SVG files in `docs/SpqrBridgeDocs/Visuals/figures`, made from the TikZ sources in
`docs/SpqrBridgeDocs/Visuals/tikz`. If you change a source, regenerate the figures with
`scripts/tikz-to-verso-svg.py`. The header of `docs/SpqrBridgeDocs/Visuals/Figures.lean` gives the
command. The script needs `pdflatex`, and `pdftocairo` or `pdf2svg`.

## Source files

All files are in `SpqrBridge/`. The subfolders group the files by topic, close to the sections of the manual.

| File | Content |
|---|---|
| `CodeCorrectness.lean` | the main theorem |
| `Fips203Bound.lean` | the correctness bound with the FIPS 203 failure rate |
| `Rng/RngScheme.lean` | `rng_correctness_error_le_of_fill_bytes_bridge` and `rng_correctness_error_le`, the bounds for `rngScheme` under `fill_bytes_bridge` and under `IdealRng` |
| `Rng/FillBytes.lean` | `fillBytes`, `uniformFill` and `totalBytes`, the helpers of `fill_bytes_bridge` |
| `Rng/UniformSend.lean` | `fill_bytes_bridge`, `send_fill_bridge`, `rngSendA` and `rngScheme` |
| `Rng/IdealRng.lean` | `IdealRng`, `idealRng_fill_bytes_bridge`, `send_bridge` and `idealRng_tape` |
| `Rng/Equivalence.lean` | `fill_bytes_bridge_idealRng` and `idealRng_iff_fill_bytes_bridge`: the two premises are equivalent |
| `Rng/SendProgram.lean` | the extracted `send` equals the send program `sendResult` run with the RNG, for every RNG |
| `Obligations/Obligations.lean` | `bridgeObligations`, the proof of `BridgeObligations` |
| `Obligations/CodeBound.lean` | `BridgeObligations` and the reachable states of the code |
| `Obligations/ReachRefines.lean` | every reachable code state refines a `BraidModel` state |
| `Code/Adapter.lean`, `Code/EpochBound.lean` | the code as an SCKA scheme, and its epoch bound |
| `Code/SampleBytes.lean` | `sampleB_split`: for `m ≤ n`, `sampleB n` has the distribution of independent draws of `sampleB m` and `sampleB (n - m)`, concatenated |
| `Code/CodePrims.lean`, `Code/CodeParams.lean` | the primitives of the code with their total wrappers, which agree with the code where it succeeds, and the secure-messaging parameters built from them |
| `Code/GameInvSteps.lean` | `CodeGameInv`, the game invariant of the code: it holds initially, every query keeps it, and it bounds the epochs |
| `Code/KeyLength.lean`, `Code/CodePrimsFacts.lean` | facts about the code |
| `Relation/ChunkedRel.lean`, `Relation/ChunkedSend*.lean`, `Relation/ChunkedRecv*.lean`, `Relation/ChunkedFacts.lean` | the relation between `BraidModel` and `SPQR.Chunked`, with every arm |
| `ErasureCode/PolyCodec.lean` | the Rust erasure code as secure-messaging objects |
| `ErasureCode/Interpolation.lean` | the Lagrange interpolation facts that the decoder and the encoder proofs share |
| `ErasureCode/PolyDecoderSound.lean`, `ErasureCode/PolyEncoderChunk.lean`, `ErasureCode/NextChunkWrap.lean` | the Rust erasure code against the interface of secure-messaging |
| `Kem/*.lean` | the KEM of the code against the ML-KEM of VCVio, and the correctness error of the KEM |
| `Transfer/PotentialTransfer.lean`, `Transfer/PotentialTransferSPQR.lean`, `Transfer/BudgetedPotential.lean` | the transfer of the bound |

## Imports

Each file imports only `SpqrBridge` modules whose declarations it uses. It does not import a
module that another of its imports already brings, so some modules that it uses come in
indirectly. `scripts/ImportDeps.lean` finds an import that a module
does not use. Run it after `lake build`:

```bash
lake env lean --run scripts/ImportDeps.lean
```
