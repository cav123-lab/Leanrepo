# Fifth audit — is the *experience report* novel?

*The seventh novelty check in this project, and the first one run on the thesis
rather than on the artifact. It took an hour and it closed the question.*

## Verdict

**No. The experience report is scooped, comprehensively, by an ICML 2026 paper
that has our thesis, our taxonomy, our proposed tool, and 800× our evidence.**

---

## 1. The paper

**[arXiv:2606.29493 — *Faults in Our Formal Benchmarking: Dataset Defects and
Evaluation Failures in Lean Theorem Proving*](https://arxiv.org/abs/2606.29493)**,
Ammanamanchi, Bhat & Biderman, 28 June 2026. **Accepted at ICML 2026.**
Checkers public: [`Shashi456/atp-checkers`](https://github.com/Shashi456/atp-checkers).

Their abstract, first sentence of the problem statement:

> "the kernel only checks that a proof establishes a *formal* statement; it does
> not verify that the statement faithfully encodes the intended informal
> problem, nor that evaluation harnesses are robust to trivial or adversarial
> solutions."

That is our thesis, in their words, published first.

| what we planned | what they have |
|---|---|
| six failure modes | "a **fault taxonomy**" |
| a detector built on `leanverify` | "a suite of **automated checkers**", released |
| vacuity, trivial witnesses | "**vacuous theorems**", counterexamples, unsound axioms |
| one library, anecdotal | **five benchmarks, 4,833 findings, 398 mechanically certified** |
| — | ICML 2026 acceptance |

## 2. And it is not alone

- [arXiv:2604.19459](https://arxiv.org/abs/2604.19459) — *Do LLMs Game
  Formalization?* Names the behaviour "**formalization gaming**", identifies two
  modes of unfaithfulness, notes LLM-as-judge misses the subtle ones.
- [arXiv:2605.26457](https://arxiv.org/abs/2605.26457) — *Verus-SpecGym*, an
  agentic environment for evaluating specification autoformalization.
- [arXiv:2606.14867](https://arxiv.org/abs/2606.14867) — robustness of proof
  autoformalization in Lean 4.
- [arXiv:2606.20642](https://arxiv.org/abs/2606.20642) — flagged in AUDIT_3.
- MerLean — already ran faithfulness checking and autoinformalization review.

The space is not merely occupied. It is crowded, and 2026 is when it filled.

## 3. What, if anything, survives — stated narrowly

One distinction is real, and it is the only one:

**Their checkers ask "is this theorem vacuous?" Every theorem in AUDIT_4 §4b is
individually true and non-trivial.** The defect there is not in any statement;
it is in the *composition*:

- `Circuit.abstract`'s matrix is the identity — but that is a definition, not a
  false theorem;
- `HasExactCounts` is true by `rfl` — but it is *true*;
- `ResourceCorrectWitness` holds a circuit and two proofs that never mention it —
  every field is correctly proved.

Nothing is vacuous. Nothing is unsound. The artifact nevertheless does not
establish "verified algorithm X with verified gate counts", because the
correctness claim and the cost claim are about **different objects**. A
statement-level checker cannot see that; it needs to ask what the theorems are
*jointly* about.

So the surviving claim is: **composition-level defects in verification artifacts
are invisible to statement-level checkers.** That is one finding, in one library.
Their paper has 4,833 across five. Ours is a case study, not a paper — a short
workshop note at best, and only if the next check passes.

## 4. The one experiment that would settle it

**Run their checkers on Lean-QuantumAlg.** `atp-checkers` is public.

- If the checkers **miss** §4b: that is direct evidence for the narrow claim, and
  it is evidence obtained on someone else's tool rather than asserted. It also
  makes a concrete contribution *to their line of work* — a fault class their
  taxonomy does not cover.
- If the checkers **catch** it: the narrow claim dies too, and we have saved
  ourselves writing it.

Either outcome is worth an afternoon. Neither requires writing a paper first.

## 4b. Results of the two checks

### Check 1 — run `atp-checkers` on Lean-QuantumAlg: **BLOCKED, not done**

`git clone https://github.com/Shashi456/atp-checkers.git` fails with
`HTTP 403 from proxy`. The experiment could not be run in this environment.

**It is still the right experiment**, and it is runnable locally in a few
minutes. Until it is run, the claim "statement-level checkers miss
composition-level defects" is an assertion about someone else's tool, made
without testing it. That is precisely the kind of claim this project has been
wrong about before, and it should not appear in any document as established.

### Check 2 — is the "what does a verified resource estimate certify" framing taken?

**No direct hit — but this is weak evidence, and weaker than the checks that
killed the other three ideas.**

What the searches did find:

- The quantum-computing literature critiques resource estimates **heavily**, but
  on *hardware and architectural* assumptions: gate error rates, code choice,
  cycle times, sustained-operation requirements. E.g. the RSA-2048 estimates
  from Gidney (2025), the Iceberg "Pinnacle" architecture, and the widely
  criticised "372 qubits" claim. That is a critique of *the model's inputs*.
- The formal-methods-for-quantum literature (MDPI 2026 review; ACM ToQC survey
  *Formal Verification of Quantum Programs*) discusses what verification
  guarantees in general, and VOQC is cited as certifying resource-related
  properties — but nothing surfaced on what a *formally verified gate count*
  certifies when the circuit it is attached to is a placeholder.

**Why this is weak.** The three previous audits returned a *direct hit on the
first or second query* — SQIR for `4/π²`, the QuAIR paper for Shor-in-Lean, the
ICML paper for the failure-mode taxonomy. This one returned nothing on point,
which is a much softer signal: it is equally consistent with "nobody has asked
this" and with "we have not yet found the right words for it."

**Before relying on it**, at minimum: read the MDPI 2026 review's treatment of
resource estimation, and search the resource-estimation literature directly
rather than the formal-methods literature.

## 5. Verdict on the project

| | |
|---|---|
| verification paper | dead (AUDIT_3, confirmed AUDIT_4) |
| `4/π²` as a contribution | dead — SQIR 2022, PNAS 2023 |
| experience report | **dead — ICML 2026** |
| upstream PRs | **unaffected, still worth doing** |
| the `Circuit.abstract` issue report | **unaffected, still worth filing** |
| `Ladder` + `BitPerm` + `Addressing` | **unaffected — real, and wanted upstream** |

The artifact is good. The papers are gone. Those are separate facts and the
second does not diminish the first.

## 6. Process note — the seventh check, and the first done right

Six previous novelty judgements in this project were made by assessing before
checking, five of them optimistically. This one was made *before* any writing
started, by searching for what a competitor would title the work rather than
what we would call ours — "vacuous theorems proof assistant", "autoformalization
faithfulness" — and the first query returned the paper that ends the question.

Cost of this audit: about an hour.
Cost of the six that were skipped: most of this project's writing time.

The lesson is not "search more". It is **search first, and search for their
words.**
