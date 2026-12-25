import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SpqrBridgeDocs.Visuals.Figures
import SpqrBridge

/-! # Blueprint chapter: the Rust erasure code -/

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

#doc (Manual) "The Rust erasure code" =>
%%%
tag := "erasure-code"
%%%

This section states that the decoder of the Rust code is sound, and describes the definitions that
the statement uses. The decoder is [`PolyDecoder`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/src/encoding/polynomial.rs#L766) of
`src/encoding/polynomial.rs`, which Aeneas extracts to
[Lean](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/SrcTranslated/Types.lean#L739) in the spqr project. SpqrBridge wraps it as a
[stream decoder](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/ErasureCode/Streaming.lean#L83) of secure-messaging,
and defines the erasure code whose chunks it decodes.

[`SPQR.Chunked`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Chunked.lean#L100) sends long values in chunks, with an erasure code and a stream decoder for
each of four streams: the header, the encapsulation key and the two parts of the ciphertext. It is
generic in these. The parameters {bpref "bridge_code_params"}[$`\mathsf{codeParams}`] of
{ref "relation"}[section 3.5] use [$`\mathsf{ecp}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/ErasureCode/PolyCodec.lean#L160) and [$`\mathsf{polyStreamDecoder}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/ErasureCode/PolyCodec.lean#L224) of this section.
{bpref "bridge_code_correctness"}[] uses the soundness for the four decoders of $`\mathsf{codeParams}`,
because the bound of secure-messaging assumes sound decoders ({ref "sm-inputs"}[section 3.2]).

The Rust decoder stores points as they arrive. It keeps a point if its slot still needs points or
if the point has a small index, and it skips the point otherwise. So its state depends on the
arrival order. Soundness holds for every order,
because every stored point lies on the polynomial of its slot (figure below).

:::group "bridge_erasure_code"
The definitions and the soundness theorem for the Rust decoder.
:::

::: bridgeDecoderFigure
:::

:::defTitle "bridge_decoder_def" "The Rust decoder as a stream decoder"
:::

::::definition "bridge_decoder_def" (parent := "bridge_erasure_code") (lean := "SpqrBridge.L2.ecp, SpqrBridge.L2.Codec, SpqrBridge.L2.polyStreamDecoder")
A *codec* $`\mathit{codec} : \mathsf{Codec}\ M\ K` for a payload type $`M` has two functions.
$`\mathsf{ser}` cuts a payload into $`K` chunks of 32 bytes. $`\mathsf{parse}` reads $`K` chunks back
into a payload, or fails. Parsing a serialized payload gives the payload back.

SpqrBridge defines the erasure code $`\mathsf{ecp}\ K\ \mathit{codec}` of one stream. A payload of $`K`
chunks of 32 bytes gives 16 *slot polynomials* over $`\mathrm{GF}(2^{16})`, each of
degree less than $`K`. The chunk with index $`i` holds the values of the 16 polynomials at the
point $`i`. $`\mathsf{ecp}\ K\ \mathit{codec}` is the erasure-coded payload scheme of one stream with these
chunks. Its set-based decoder is not
used, so it is the constant `none`. The encoder of $`\mathsf{ecp}` is a definition by
interpolation, not Rust code. For $`K \in \{1, 3, 5, 30, 34, 36\}`, an encoder that holds the serialized payload and a counter below
$`2^{16}`, [`next_chunk_eq_encode`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/ErasureCode/PolyEncoderChunk.lean#L274) in SpqrBridge shows
that a successful call of the Rust encoder [`next_chunk`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/SrcTranslated/Funs.lean#L8185) emits the chunk of $`\mathsf{ecp}`.
For the four stream sizes, [`next_chunk_wrap`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/ErasureCode/NextChunkWrap.lean#L121) shows that `next_chunk` succeeds and
emits the chunk of $`\mathsf{ecp}` for every counter, which the encoder stores modulo $`2^{32}`.

$`\mathsf{polyStreamDecoder}\ K\ \mathit{codec}` wraps the extracted $`\mathsf{PolyDecoder}` as a stream decoder.
SpqrBridge chooses that a failure of [`add_chunk`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/SrcTranslated/Funs.lean#L8931) leaves the state unchanged, and that a failure of
[`decoded_message`](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify/blob/42bcd443c1c87721a11f4401337aa960d9e0e182/SrcTranslated/Funs.lean#L8823) gives `none`.
::::

The figure shows what soundness says. The chunks of a payload $`p` arrive in any order and with
repeats, and the decoder gives nothing or $`p`, never another value.

::: bridgeDecoderSoundFigure
:::

:::defTitle "bridge_decoder_sound" "The Rust decoder is sound"
:::

::::theorem "bridge_decoder_sound" (parent := "bridge_erasure_code") (lean := "SpqrBridge.L2.polyStreamDecoder_sound") (uses := "bridge_decoder_def")
Let $`0 < K \le 2^{16}`, and let $`\mathit{codec} : \mathsf{Codec}\ M\ K` be a codec. Then $`\mathsf{polyStreamDecoder}\ K\ \mathit{codec}` is
[sound](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/ErasureCode/Streaming.lean#L107)
for $`\mathsf{ecp}\ K\ \mathit{codec}`: on chunks of a payload $`p`, it decodes nothing or $`p`.

:::leanPillCaption "soundness of the Rust decoder"
:::

```anchor polyStreamDecoder_sound (project := ".") (module := SpqrBridge.ErasureCode.PolyDecoderSound)
theorem polyStreamDecoder_sound {M : Type} (K : ℕ) (hK : 0 < K) (hKN : K ≤ 2 ^ 16)
    (codec : Codec M K) :
    (polyStreamDecoder K hKN codec).Sound (ecp K hK hKN codec)
```
::::
