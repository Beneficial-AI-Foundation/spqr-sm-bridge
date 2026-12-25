import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessaging.SCKA.SPQR.Correctness

/-! # Blueprint chapter: what the bridge takes from secure-messaging -/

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

#doc (Manual) "What the bridge takes from secure-messaging" =>
%%%
tag := "sm-inputs"
%%%

*References:*

- {Informal.citet SCKA25}[]
- {Informal.citet MLKEM_Braid}[]

This section supplies the right end of the bottom row of the {ref "proof"}[map]: the bound for
[$`\mathsf{smScheme}`](https://github.com/Beneficial-AI-Foundation/spqr-sm-bridge/blob/56d9fa08abc4f51613ddbf6ceb23bbcae723a01d/SpqrBridge/Code/CodeParams.lean#L219), with its invariant and its potential.

[secure-messaging](https://github.com/Beneficial-AI-Foundation/secure-messaging) proves the correctness bound $`q\varepsilon` for
[$`\mathsf{SPQR.scheme}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Construction.lean#L128)
([`spqr_protocol_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/#--informal-preview-spqr_protocol_correctness--statement)).
$`\mathsf{SPQR.scheme}` is built from {ref "models"}[`SPQR.Chunked`], a Lean model of the protocol
that secure-messaging writes by hand. The bridge wants the bound for the Rust code. So it needs a
scheme whose send and receive run the extracted code:
{bpref "bridge_code_scheme"}[$`\mathsf{codeScheme}`]. A bound for $`\mathsf{SPQR.scheme}` says
nothing about $`\mathsf{codeScheme}` until a proof relates the two schemes. Therefore, the bridge
does not apply `spqr_protocol_correctness`. It takes two things from secure-messaging: the
method of the proof, and the ingredients that the proof uses for $`\mathsf{SPQR.scheme}`. The full
statements are in the
[secure-messaging blueprint](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/).

The {ref "correctness-game"}[correctness game] and the correctness error are defined in section 2.1.

The *potential method*
([`SCKAScheme.correctness_error_le_of_potential`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/Correctness.lean#L563))
bounds the correctness error of a scheme by $`q\varepsilon`. It needs an invariant on game states
and a *potential*: a function on game states that is at least 1 once the game has failed, and
that a send raises by at most $`\varepsilon` in expectation. The bridge applies this method to
$`\mathsf{codeScheme}`, in the proof of {bpref "bridge_budgeted_transfer"}[], which lists the
premises in full.

The proof of `spqr_protocol_correctness`
([`SPQR.correctness_error_le`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Correctness.lean#L197)) applies the potential method to
$`\mathsf{SPQR.scheme}\ P\ \mathit{auth}\ \mathsf{sampleInitKey}`, where $`\varepsilon` is the
correctness error of the KEM of the parameters $`P`. Its invariant is
[$`\mathsf{CorrectnessInv}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/MLKEMBraid/Correctness/Invariant.lean#L270) together with
[$`\mathsf{Ct1AckInv}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/SPQR/Correctness/Relation.lean#L133), and its potential is
[$`\mathsf{failurePotential}`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/SCKA/MLKEMBraid/Correctness/Risk.lean#L84).
$`\mathsf{CorrectnessInv}` and $`\mathsf{failurePotential}` come from the proof of
[`mlkem_braid_correctness`](https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/ML-KEM-Braid/#--informal-preview-mlkem_braid_correctness--statement)
for ML-KEM Braid. The bridge takes this invariant, this potential, and the lemmas of the proof
that show the premises of the method for $`\mathsf{SPQR.scheme}`. The section
{ref "transfer"}[Transfer of the bound] builds from them a potential for $`\mathsf{codeScheme}`.

The proof assumes that the stream decoders of $`P` are *sound*
([`erasure_code_streaming`](https://beneficial-ai-foundation.github.io/secure-messaging/Erasure-Codes/Erasure-Code-Payloads-and-Streaming/#--informal-preview-erasure_code_streaming--statement),
[`StreamDecoder.Sound`](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/5cc3869e0126c69c4816b3c9fe97eaa3f68b3fa0/SecureMessaging/ErasureCode/Streaming.lean#L107)): on chunks of a payload $`p`, a
sound decoder decodes nothing or $`p`. Soundness is a safety property: a decoder that never
decodes is sound.

The bridge proves this premise for the decoders of the code ({bpref "bridge_decoder_sound"}[], stated in
{ref "erasure-code"}[section 3.3]).
