# Third audit — is the paper publishable now?

*Run after the QPE merge, approximate QPE, and the Shor chain. Verdict first.*

## Verdict

**No. Not publishable as a verification result, and the reason is not fixable by
more proving.**

The artifact is in the best shape it has ever been. The field moved faster.

---

## Part 1 — the artifact, measured

| | |
|---|---|
| HHL-Lean | **242 theorems, 11 axioms, 0 `sorry`** |
| QSVT-Lean | **88 theorems, 9 axioms, 0 `sorry`** |
| `HHL_correct` rests on | **one** physics axiom (`kickbackCircuit_branch`) |
| Approximate QPE | proved end to end, axiom-free |
| Shor order-finding chain | proved against an abstract oracle, axiom-free |
| Kernel check | 54 `#print axioms` endpoints, all as documented |

Every mechanical check passes. No vacuous theorems, no `sorry`, no undocumented
axioms, and the dependency structure is now clean after the failure-mode #6 fix.

**This is a good artifact.** That is not the problem.

---

## Part 2 — what closed the door

**[arXiv:2607.14082](https://arxiv.org/abs/2607.14082) — "Building Shor's
Algorithm in Lean: An Agentic Formalization of Quantum Attacks on RSA-2048 and
P-256"**, Zhang, Zhao, Yao & Wang (QuAIR Lab, HKUST-Guangzhou), **24 July 2026**.
Public code: [`QudeLeap/Lean-QuantumAlg`](https://github.com/QudeLeap/Lean-QuantumAlg),
Apache-2.0, Lean v4.31.0.

Their library contains, by name:

| our work | theirs |
|---|---|
| exact QPE (`qpe_interference`) | `QuantumAlg.Algorithms.QPE`; order finding **exact dyadic specialization** |
| approximate QPE (`four_div_pi_sq_le_prob`) | order finding, general case |
| orbit eigenstates (`permMatrix_orbitState`, `sum_orbitState`) | **modular-multiplication eigenstructure** |
| the Shor chain (`order_recovered`) | `OrderFinding.ShorSourceJoint.main` |
| reduction to factoring (`factor_of_even_order`) | `Factoring.ShorStyle.main` |
| phase kickback (assumed) | `Primitives` — phase kickback |
| QSVT-Lean (QSP, block encoding, qubitization) | `Primitives` — QSP, QSVT, LCU |
| cost/resource layer | RSA-2048 **and** P-256 logical-resource estimates |
| agentic formalization methodology | *same methodology*, stated in the title |
| "no `sorry`, no new axioms" discipline | *same*, stated in their contributing guide |

They also have Grover, Deutsch–Jozsa, Bernstein–Vazirani, Simon, amplitude
estimation, teleportation, superdense coding, plus a second paper on QNNs
([arXiv:2607.12981](https://arxiv.org/abs/2607.12981)).

**And they have `E`** — reversible circuits for modular and elliptic-curve
arithmetic — which we never started and correctly identified as the multi-year
part.

There is no axis on which this project is ahead.

---

## Part 3 — what, if anything, survives

Stated conservatively, and to be verified before relying on it:

1. **HHL is absent from Lean-QuantumAlg — verified**, by grepping their full
   published theorem index (`qudeleap.github.io/Lean-QuantumAlg`). No `HHL`, no
   `Harrow`, no linear-systems endpoint.

   **But HHL is already formally verified in Coq.**
   [CoqQ](https://arxiv.org/pdf/2207.11350) proves it in ~280 lines (90 setup, 15
   program definition, 170 correctness), and
   [applied Quantum Hoare Logic](https://dl.acm.org/doi/10.1145/3314221.3314584)
   (PLDI 2019) verified it earlier. So the available claim is *"first **Lean**
   formalization of HHL"* — a port of a known result to another prover.

   One deflation: their index contains **"Phase kickback"** and **"Phase
   kickback (generalized)"** as proved primitives, so that result is theirs too.

   **UPDATE — the rigor gap is now closed.** `HHL_correct` depends on
   `[propext, Classical.choice, Quot.sound]` and nothing else: **zero domain
   axioms**, HHL 14 → 6, with all six survivors outside the correctness path
   (gate synthesis, Trotter, surface code). CoqQ's proof is complete within
   quantum Hoare logic; this one is complete at the matrix level, in Lean 4,
   against Mathlib.

   That makes the upstream contribution substantially more attractive than when
   this audit was written — an axiom-free HHL is a real artifact, not a weaker
   port. It does **not** change the publication verdict.

2. **The failure-mode catalogue** (six modes, with the two-directional
   axiom-count result). Weakened by [arXiv:2606.20642](https://arxiv.org/abs/2606.20642),
   which already reports axiom-clean-but-weaker theorems with a systematic audit.
   What remains distinct is narrow: vacuity, pairwise inconsistency, and
   redundant dependency paths, versus their over-strengthened hypotheses.

Neither supports a verification paper.

---

## Part 4 — a process failure worth recording

**Novelty was assessed wrongly five times in this project, always optimistically,
always because the literature was not checked first.**

The last instance is the most instructive. Earlier in this same session I
searched *"Lean 4 formalization quantum phase estimation approximate 2026"*, got
back Lean-QuantumInfo / Lean-QIT / physlib, and concluded the space was open —
then wrote that this was "plausibly the first Lean 4 formalization of approximate
phase estimation." The obvious query — *"Shor in Lean"* — was not run until the
audit, and it returns the competing work as the second hit.

The lesson is not "search more." It is: **search for the thing a competitor would
call their work, not for the thing you call yours.** A search for the technique
missed a paper whose title names the application.

Timing note, in fairness: 2607.14082 was posted 24 July 2026, during this
project. An earlier survey would not have found it. But three searches during
this session would have.

---

## Part 5 — options

### A. Contribute HHL upstream to Lean-QuantumAlg

Apache-2.0, accepts PRs, explicitly wants "small, source-backed" contributions,
and appears to lack a linear-systems algorithm. Our HHL development —
242 theorems, one physics axiom, a full trust-boundary account — is a genuine fit.

*For:* the work gets used; it is a real contribution to a real library;
authorship is acknowledged in a project with momentum.
*Against:* not a paper, and requires porting from Lean v4.15 to v4.31 and to
their `Core` conventions.

### B. Write the methodology note anyway, heavily narrowed

A short workshop note on failure modes that survive `build` + `#print axioms`,
positioned honestly against 2606.20642 and the QuAIR papers, with the
two-directional axiom-count result as the concrete contribution.

*For:* the material is real and the worked examples are ours.
*Against:* thin, and reviewers will ask why it is not a section of someone
else's paper.

### C. Stop, and treat the artifact as what it is

A well-instrumented, honestly documented, 330-theorem Lean development built as a
learning exercise, with an unusually candid record of how a formalization project
can go wrong. That has value independent of publication.

---

## Bottom line

The Lean is good. The paper is not there, and the gap is competitive, not
technical. **Recommendation: A, with B only if someone wants the writing
experience.** Proving more will not change the verdict.
