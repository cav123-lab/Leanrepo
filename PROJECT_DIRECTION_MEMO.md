# Project direction: findings, and options for the paper

*A memo for the team. Written to be shared. Bottom line up front, evidence after,
options at the end — including the option of not changing course.*

---

## 1. What we set out to do

Autoformalize the HHL algorithm (Zaman, Morrell & Wong, *IEEE Access* 2023) into
Lean 4 / Mathlib, in the style of **MerLean** ([arXiv:2602.16554](https://arxiv.org/abs/2602.16554)),
and publish the result. We later added QSVT (Gilyén–Su–Low–Wiebe) as a second
target.

**We built it.** Two Lean 4 projects, both compiling green:

| | modules | theorems | axioms | `sorry` |
|---|---|---|---|---|
| HHL-Lean | 21 | 155 | 17 | 0 |
| QSVT-Lean | 11 | 75 | 9 | 0 |

Plus a cost-analysis layer, a proved quantum-error-correction module, a
self-verification protocol (`Verify.lean`), a negative control, and a tiered
account of every remaining assumption (`AXIOM_ROADMAP.md`).

---

## 2. What we found when we checked the literature

This is the part that changes the plan, and it is **not** about the quality of
what we built.

### 2a. The verification claim is already occupied

- **SQIR / VOQC (Coq)** verified **Shor's algorithm end-to-end**, published in
  **PNAS**, with a genuine mechanized circuit semantics and extraction to
  OpenQASM. That is strictly more than we have: our main theorem still *assumes*
  what the QPE circuit computes.
- **2026 preprints** exist on end-to-end formalization of quantum error
  correction (arXiv:2605.16523) and verified QPE circuits at 1,000+ qubits
  (arXiv:2603.08762) — i.e. our two strongest sub-claims each have a more
  advanced 2026 result.
- **Lean already has quantum libraries**: Lean-QuantumInfo (~15,000 lines,
  1,000+ theorems), Lean-QIT, inQWIRE/LeanQuantum.

"We formalized a quantum algorithm in Lean" is not, on its own, a 2026
contribution.

### 2b. Our source paper was a tutorial

The Zaman/Morrell/Wong paper is explicitly pedagogical — *"to Enhance
Understanding of Critical Quantum Computing Concepts,"* with a 4-qubit worked
example, Matlab code and a Qiskit circuit. It is a good tutorial and does not
claim novel results. Formalizing a tutorial produces a formalized tutorial. The
ceiling was set by the source, and we did not notice that at the outset.

### 2c. MerLean already addresses the methodological gap we thought we'd found

During the project we hit several ways a formalization can compile, pass
`#print axioms`, and still say nothing. We considered writing that up as a
critique of autoformalization evaluation.

**On reading MerLean properly, that thesis does not hold.** The paper explicitly
targets this:

> "A critical challenge is ensuring that formalized code accurately reflects the
> original text, **rather than merely compiling without errors**… making it
> immediately apparent if the agent has proven a trivial variation or fabricated
> a definition to satisfy the compiler."

They run a faithfulness-checking pipeline, autoinformalize back to LaTeX for
human semantic review, and manually review all new definitions and axioms. They
also warn that axioms should not be "too advanced… trivializing the derivation of
the main results."

So the critique framing is out. Two narrower observations survive, and they are
refinements rather than gaps:

1. MerLean's stated axiom concern is axioms that are **too strong** (trivializing
   the result). Ours were **too weak** — satisfiable by `0`, `−1`, the empty
   circuit, or a constant function. Those don't trivialize anything; they
   silently contribute nothing to the theorems citing them.
2. **Pairwise inconsistency.** Autoinformalization renders each axiom
   individually for review; a reader has no particular prompt to notice that two
   axioms *jointly* imply `False`. We produced exactly such a pair during a
   refactor and caught it by reasoning, not by tooling.

Neither is a paper on its own.

---

## 3. What is genuinely ours

Stated conservatively, after the above:

- **A quantum error-correction layer proved from first principles** — 13
  theorems, **zero axioms**, including that a bit-flip provably flips a syndrome
  and that the code space is exactly the logical qubit.
- **A fault-tolerant cost model where every figure traces to a kernel-checked
  identity** rather than a spreadsheet cell (`qsvtPhysicalQubits_split`,
  `_degree_zero`, `qsvtGates_length`, `hhl_clock_qft_cost`, …), with two
  cost-analysis documents built on them.
- **A trust-boundary discipline**: `Verify.lean` reports the complete axiom
  dependency of every capstone; `NegativeControl.lean` demonstrates the checker
  rejects falsehoods; `AXIOM_ROADMAP.md` tiers every remaining assumption by
  difficulty, with two of our own estimates publicly corrected.
- **A concrete tooling failure**: our `leanverify` harness silently reported
  success on *every* input under Windows (a regex that could not match a
  drive-letter colon meant zero diagnostics parsed). Undetected until a
  deliberate negative test.

---

## 4. Options

Presented with honest assessments. **Option A is not obviously wrong** and the
team may reasonably prefer it.

### Option A — proceed as planned, narrow the claim

Publish the HHL/QSVT formalization as an **application / experience report**:
"applying agentic autoformalization to quantum linear-systems algorithms."

- *For:* the work exists and builds; MerLean formalized three different papers,
  so we are not duplicating; venues like ITP and CPP accept experience reports;
  no change of direction to explain.
- *Against:* thin contribution. A reviewer will ask what we learned that MerLean
  did not already report. The honest answer is "not much that is new."
- *Additional work:* related-work section, artifact packaging. **Days to weeks.**

### Option B — machine-checked resource estimation

Reframe around the cost layer: fault-tolerant resource estimates whose formulas
are **theorems, not spreadsheet cells**.

- *For:* the niche appears genuinely open. Resource-estimation tools that drive
  real hardware decisions — **Azure Quantum Resource Estimator, Google Qualtran,
  MIT Lincoln Lab pyLIQTR** — are all unverified. Formal verification of quantum
  *programs* is active; we found nothing joining the two. Most of the machinery
  already exists in our repo. It does not collide with SQIR, because we would not
  be claiming to verify algorithms.
- *Against:* it is a genuine change of subject from what the team signed up for,
  and the audience is the resource-estimation community rather than the
  formal-methods one.
- *Additional work:* prove the middle of the cost chain (T-count scaling,
  magic-state factory arithmetic); re-derive one published resource estimate
  end-to-end in Lean as a demonstration; position against Azure RE / Qualtran /
  pyLIQTR. **Weeks.**

### Option C — pursue the verification claim properly

Prove what the QPE circuit computes from its gate structure, making
`HHL_correct` non-circular.

- *For:* it would be a real verification result.
- *Against:* **6–18 months**, and at the end it still competes with SQIR, which
  did more, earlier, in a peer-reviewed venue.

---

## 5. Recommendation, held lightly

**Option B** if the team is open to a change of subject: it is the only one of
the three where we would be first rather than late, and it is weeks of work
rather than months.

**Option A** is defensible if the team prefers to finish what was started. It
should be published as an application paper with modest claims, not as a
verification result.

**Option C** is only worth it if someone wants a multi-year formalization
programme, and even then the competitive position is poor.

---

## 6. What went wrong in our process, stated plainly

Worth recording so it does not repeat:

- We did not survey the prior art before building. SQIR's verified Shor
  predates this work and would have reshaped the plan on day one.
- We did not check whether the source paper was a research contribution or a
  tutorial.
- We drafted a critique of MerLean's evaluation **before reading MerLean.** It
  did not survive reading it. That is the same overclaiming the project was
  otherwise careful to avoid.

None of these affect the correctness of the Lean. They affect what it is worth.
