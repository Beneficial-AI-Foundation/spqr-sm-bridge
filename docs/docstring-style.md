# Docstring style

This guide fixes the form of module headers (`/-! -/`) and declaration docstrings (`/-- -/`) in
`SpqrBridge`. It follows the reviewed SPQR and ML-KEM Braid modules of secure-messaging
(`SecureMessaging/SCKA/SPQR/`, `SecureMessaging/SCKA/MLKEMBraid/`). It also follows the review
comments of sergiubur on secure-messaging PRs 44 to 436: 1,181 inline comments, 176 PR comments
and 56 review summaries. The quotes below come from those comments.

The bar: a reader who opens one file, with no other context, can read each statement and check
it against the Lean type. The text says what the declaration is or states, and nothing else.

## 1. Content

1. State what holds. Do not say what the code does not do, what is not needed, or what is not
   modelled, unless that fact is part of the statement. "Here and elsewhere: why we say what we
   don't do? We should clearly state results without argumentative discourse." (PR 229) "We
   should just present the definition naturally. Without negations." (PR 390)
2. Do not justify a modelling choice or a name. "There is no need to always motivate our naming
   choices. Once they are good, they will be obvious." (PR 58) "We don't need to explain the
   protocol or justify our modelling choices." (PR 282)
3. Do not put a proof argument in a statement or definition docstring. The proof outline goes in
   a `## Proof` section of the module header. Remarks on one proof step go as `--` comments
   inside the proof. "This mixes statement and argument." (PR 296) "No need for proof argument in
   statement." (PR 365)
4. Do not name consumers, the proof route, other modules or other PRs. "This talks about how it
   is used in our proof. Docstring should be kept general here." (PR 296) "Not sure why we
   mention the consumer." (PR 296)
5. Do not describe Lean mechanics: why a hypothesis is unused, why an argument is explicit, which
   field "carries" a premise, `Classical.choose`, unfolding, elaboration. "The last phrase is
   peculiar to VCVio / Lean." (PR 390)
6. No history, review traces, issue numbers or process notes. "We should aim not to bring review
   history in docstrings." (PR 234)
7. State exactly what the type states. Keep every hypothesis, the same quantifiers, the same
   direction. Do not claim more. "Docstring says much more than what I can read from the brief
   abbrev." (PR 229)
8. Do not repeat a fact that the type, a nearby docstring or the module header already gives.
   "The second sentence follows from Option / none." (PR 363)
9. If a departure from Rust, the paper or secure-messaging changes what is proved, state it
   once, in the module header. Do not mention other departures. Minor modelling choices "don't deserve a
   mention." (PR 363)

## 2. Self-containment and terms

1. Define every symbol and term before its first use, in the docstring or in the module header.
   "Since the docstring may be read outside the context of the file, would be good to explicit
   φ." (PR 344)
2. Use the vocabulary of the source: the Rust names, the names of the ML-KEM Braid
   specification and FIPS 203, and the names of secure-messaging. Do not coin words. "Reblock?
   Another neologism." (PR 234) Use one word for one concept in the whole repo.
3. Use standard mathematical words. Write "distribution", not "law". Write "bit string", not
   "bitstring".
4. Write the main theorem so that a reader can parse it without the rest of the file. "This is
   the main theorem and deserves for its docstring terms to be defined here or above." (PR 296)

## 3. Declaration docstrings

Form by kind, as in secure-messaging:

| Kind | Form | Typical length |
|---|---|---|
| theorem, lemma | a declarative sentence in the present tense that states the result | 1 to 3 lines |
| def, abbrev | a noun phrase ("The state …"), an imperative verb for an operation ("Adapt …"), or "Whether …" for a `Bool` or `Prop` | 1 to 2 lines |
| structure | a noun phrase that lists the parameters with their meaning | 2 to 4 lines |
| field, constructor | one line, the property or the meaning | 20 to 60 characters |

1. Put hypotheses first, by concept and not by binder name: "If the four erasure codes of `P`
   are correct and `Adv` makes at most `q` send queries, then …", "In a reachable state, …",
   "From an honest state, …".
2. If a theorem has several hypotheses that need names, use "Let … Assume: … Then …". List
   the hypotheses as `*` bullets after "Assume:". Do not chain "Let … let … let …" sentences.
   "Instead of a single 'Let sentence ..' I think we can more clearly list the two conditions in
   an itemize 'Assume that:'." (PR 421)
3. A short lemma whose statement reads as easily as the prose gets one line, or the formula
   alone in backticks: "`sckaGuessAdvantage = sckaDistAdvantage / 2`."
4. A mirrored lemma says "The version of `foo_A` for B."
5. Private helpers get one line.
6. Do not open with "Proves", "Shows", "This lemma" or "We".

## 4. Module headers

1. One header after the imports. It opens with `# Title`, a short noun phrase.
2. Then a short paragraph on what the file defines or proves.
3. For a results file, use the template of `SPQR/Correctness.lean`:
   * a "Let:" bullet list that names the scheme, the game and the bound.
   * `## Main results`: bullets of the form `` `name`: statement ``.
   * `## Proof`: the proof outline, one bullet per step, each naming its lemma.
   * `## References`: the cited sources. Omit this section if the file cites none.
4. A header is shorter than the content of its file. A file of three lemmas gets a header of a
   few lines. "The module docstring can also be trimmed." (PR 396)
5. Use a ```` ```text ```` block for a formula, a state machine or a diagram that is clearer
   than prose.

## 5. Notation and layout

1. Math in backticks with Unicode: `≤`, `·`, `∀`, `ε`, `2⁶⁴`, `ℝ≥0∞`. No LaTeX `$…$`.
2. Lean names in backticks. Qualify a name outside the current namespace.
3. Cite Rust as "Rust `States::send`" and code locations as `lib.rs:298`. Pin the release once,
   in the header that needs it.
4. Lines of at most 100 characters. Continuation lines of a top-level docstring start at
   column 0. Field docstrings are indented 2 spaces.
5. `*` for bullets. No bold labels. No em dashes. American spelling ("modeling").
6. End every docstring with a period.
7. No load-bearing content in parentheses. If it is needed, make it a sentence.
8. "So", "hence" and "therefore" only for a real implication.

## 6. Examples from secure-messaging

```lean
/-- With lawful stream decoders, every adversary making at most `q` sends across both parties causes
a false correctness flag with probability at most `q` times the KEM correctness error. -/

/-- Every `ct1Ack` recorded by a party has an epoch below the party's epoch, or the party is still
in `ekSentCt1Received` at that epoch. -/

/-- Adapt `Chunked.recv` to SCKA; an error refuses delivery and a success forwards its report. -/

  /-- Pure decapsulation agreeing with `kem.decaps`. -/
```

sergiubur's own rewrites:

```lean
/-- Randomness used during a send. Each field is none if the corresponding operation was not
performed. -/

/-- Decoded peer public keys indexed by epoch. -/
```

## 7. Review checklist

For each block, answer each question with yes:

1. Does it state only what the type states, with every hypothesis?
2. Is every symbol and term defined here or in the module header?
3. Is it free of proof narration, consumers, Lean mechanics, history and justification?
4. Is it free of negative statements that are not part of the result?
5. Is it as short as the form table allows?
6. Does it use the source's vocabulary and the notation rules?
