# Second audit — is this publishable as is?

*Run after the Tier-A/B work. Verdict up front, evidence below.*

## Verdict

**Technically clean. Not publishable as a verification paper.**

The hygiene is genuinely good — better than most formalization repos. What blocks
publication is **novelty and the strength of two remaining axioms**, not sloppiness.

---

## Part 1 — what the audit found (all clean)

| check | result |
|---|---|
| Total content | **247 theorems, 23 axioms, 0 `sorry`** |
| Vacuous theorems (`X = X`) | **none** |
| Vacuous axioms (unconstrained `∃`) | **none remaining** — all now carry real constraints |
| Both projects build | green |
| `#print axioms` on every capstone | standard axioms + documented ones only |
| Negative control rejects falsehoods | passes |

The five vacuous axioms found in the first audit are fixed. Every `∃`-axiom now
has a genuine constraint — approximation clauses on `cliffordT_synthesis`,
`trotter_error_bound`, `inverse_poly_exists`, `jacobi_anger_poly`; explicit
circuit equality on `qft_exact_synthesis`; real content on `qsp_characterization`
and `qubitization_lifting`.

**Two exceptions, flagged below.**

---

## Part 2 — what blocks publication

### B1. Novelty — the biggest problem, and not fixable by more proving

The field is not empty:

- **SQIR / VOQC (Coq)** — verified **Shor's algorithm end to end**, published in
  PNAS, with a real mechanized circuit semantics and extraction to OpenQASM.
- **2026: end-to-end formalization of quantum error correction** (arXiv:2605.16523).
- **2026: verified QPE circuits at 1,000+ qubits** (arXiv:2603.08762).
- **Lean-QuantumInfo** — ~15,000 lines, 250 definitions, 1,000+ theorems.
- **Lean-QIT**, **inQWIRE/LeanQuantum** — Lean quantum libraries already exist.

"We formalized a quantum algorithm in Lean" is not a 2026 contribution. Worse,
the two obvious sub-claims — the QEC layer and the QPE content — each have a 2026
paper that appears to go further.

### B2. `HHL_correct` still rests on an assumed forward behaviour

```
HHL_correct  ⇐  qpeCircuit_forward  ("the QPE circuit maps Ψ₉ ↦ Ψ₆")
```

This is much better than the old vacuous `∃ U`: the circuit is *named*, its
well-formedness is separate, and **uncomputation is now proved** rather than
assumed. But the claim itself is still satisfiable by a one-gate circuit
containing whatever unitary makes it true. A reviewer will say the quantum
content of the headline theorem is assumed, and they will be right.

### ~~B3. `phaseKickback` and `qpe_interference` remain weak~~ — ✅ RESOLVED

Both are still `∃ U unitary, applyGate U Ψₐ = Ψ_b`. Between equal-norm vectors
such a `U` always exists, so their content is close to `‖Ψₐ‖ = ‖Ψ_b‖`. These are
the last two vacuity-adjacent axioms in the repo. **Fixed:** both are now theorems, derived from named circuits
(`kickbackCircuit`, `iqftCircuit`) via `Sem.Implements`. Their unitarity is
proved; the composition `Ψ₂ ↦ Ψ₄` is proved (`Implements.append`, circuit
sequencing = list append); and uncomputation `Ψ₄ ↦ Ψ₂` is proved
(`Implements.dagger`). **The weak `∃ U unitary, applyGate U ψ = φ` shape no
longer appears in any HHL axiom.** What remains assumed is what the two circuits
*compute* — phase accumulation and interference — the genuine physics.

### ~~B4. QSVT has no worked example~~ — ✅ RESOLVED

`HHL-Lean` has `Example.lean`: a concrete 2×2 system with real numbers, where
`A x = b` and `U² = [[0,−1],[−1,0]]` are checked against the source paper.
**Fixed:** `QSVT/Example.lean` now validates the definitions on concrete numbers.
The key check is `chebT_two_half_via_cos`, which computes `T₂(1/2)` two
independent ways — through the *recurrence* (`2x² − 1 = −1/2`) and through the
*cosine identity* (`1/2 = cos π/3`, so `cos 2π/3 = −1/2`). Agreement on an actual
number is evidence the definitions describe Chebyshev polynomials rather than
some self-consistent family; `chebT_cos` alone cannot show this. Also pinned:
`groverDegree(1/4) = 2` (4 items ⇒ 2 queries, the classical answer), the signal
operator's entries at `x = 1/2`, and `IsBlockEncoding` on a hand-checkable 2×2
reflection.

### B5. No positioning against prior art anywhere in the repo

No file compares this work to SQIR, CoqQ, Qbricks, or the Lean quantum libraries.
A paper cannot be written without that section, and writing it honestly may
change what the paper claims to be.

---

## Part 3 — what IS publishable

Ranked by how defensible each would be.

1. **The `leanverify` soundness bug.** A tool whose entire purpose is never to
   fabricate a proof was, on Windows, rubber-stamping *everything* — a regex that
   could not match a drive-letter colon meant zero diagnostics parsed, so every
   check returned success. It went undetected until a deliberate test. That is a
   real, topical negative result about trusting AI-assisted formalization
   pipelines. **Workshop paper or a well-written note.**

2. **Vacuous axioms as a failure mode.** The first audit found five axioms that
   were satisfiable by `0`, `−1`, the empty circuit, or a constant function —
   while `lake build` was green, `#print axioms` was clean, and the negative
   control passed. **No automated check catches this.** I have not seen this
   written up as a methodology point, and it generalizes to every formalization
   project. Pairs naturally with (1).

3. **A fifth failure mode, found during the B2 refactor: an added axiom can
   silently contradict an existing one.** Stating the QPE branch axiom about
   `kickbackCircuit` would, with the existing `kickbackCircuit_spec`, have implied
   `Ψ₃ = Ψ₄` — two states that differ by definition. The axiom set could then
   prove `False`, and from `False`, everything. **No tool reports this**: the
   build is green, `#print axioms` lists both without comment, and the negative
   control tests the checker rather than the axiom set. An inconsistent axiom set
   presents *as total success*. Caught only by reasoning about the interaction —
   while doing work specifically intended to strengthen the assumptions.

4. **A sixth failure mode: REDUNDANT ASSUMPTION PATHS — an assumption can be
   discharged without the headline theorem noticing.**

   We proved the IQFT half of QPE outright: `rootOfUnity_orthogonality` →
   `iqft_extracts_phase` → … → `iqftCircuit_spec`, converting two axioms into a
   definition and a theorem. Real work, all machine-checked.

   Then `#print axioms HHL.HHL_correct` printed:

   ```
   [propext, Classical.choice, HHL.qpeCircuit,
    HHL.qpeCircuit_forward, HHL.qpeCircuit_wellFormed, Quot.sound]
   ```

   **None of the discharged axioms appear — because the main theorem never used
   them.** `Algorithm.lean` carries its own blanket `qpeCircuit_forward`, a
   second, independent assumption about the same physics. The carefully
   structured QPE axioms (`kickbackCircuit`, `iqftCircuit`, `qpeLayers`) are, with
   respect to `HHL_correct`, **decorative**.

   Why this is worth writing up: the repo-level metrics all improved. Axiom count
   fell 16 → 14. A previously-assumed theorem became proved. The build stayed
   green. A reader of the diff, the roadmap, or the axiom count would conclude the
   main result got stronger. **It did not change at all.** The only instrument
   that detects this is `#print axioms` *on the specific theorem you care about* —
   not on the project, not on the module, not on the axiom list.

   Generalization: in any development with more than one route to a result,
   "we discharged axiom X" and "our theorem is less assumed" are independent
   claims, and the first does not imply the second. We spent effort on a branch
   of the dependency graph that the conclusion does not traverse — and every
   check we had said we were succeeding.

   **The converse case, found immediately after fixing it — and this is what
   makes the point publishable rather than anecdotal.** We replaced the blanket
   `qpeCircuit_forward` (behaviour on one composite state) with the branch-level
   `qpeCircuit_branch` (behaviour on one eigenvector, arbitrary ancilla), and
   *proved* everything in between: the superposition lift, the coefficients
   `bⱼ/λ̃ⱼ`, the normalization `𝒩`, and `normalizedSolution_eq` — that HHL's
   b-register really is the normalized solution of `Ax = b`.

   **Axiom count before: 14. After: 14.** One removed, one added. By every
   repo-level metric, nothing happened. In fact the main theorem went from
   assuming its own conclusion-shaped statement to assuming a per-eigenvector
   physical fact.

   So the two directions together give the actual finding:

   > **Axiom count is uninformative in both directions.** It fell while the
   > headline theorem was untouched; it held constant while the headline
   > theorem's assumption became substantially weaker. The only sound
   > instrument is `#print axioms` on the specific theorem, read together with
   > the *statements* of the axioms it returns — because what matters is not
   > how many assumptions there are, but how strong each one is.

   That is a concrete, reproducible methodology claim with a worked example in
   both directions, and it is not something the MerLean pipeline's per-axiom
   review would surface: each axiom here is individually reasonable, correctly
   informalized, and non-trivial. The problem is only visible in the
   *dependency structure*.

   **Resolution.** The duplication is now gone: `qpeCircuit` is defined as
   `iqftCircuit ++ kickbackCircuit ++ hadamardCircuit`, the same object
   `qpeLayers` refers to, and `HHL_correct` rests on the kickback triple alone.
   Axiom count 14 → **11**.

   ⚠ **Prior-art caveat, added after checking.** The general observation here —
   green build + `sorryAx`-free + axiom-clean is compatible with a theorem that
   says less than it appears to — **is already published**. See
   [arXiv:2606.20642](https://arxiv.org/abs/2606.20642), whose LAM case study
   reports "an axiom-clean, sorry-free chain with a strictly over-strengthened
   hypothesis boundary, and hence a weaker theorem than the standard LAM
   statement," together with a systematic row-level hypothesis audit and an
   80,700-line library. What remains distinct here is narrower: their failure
   mode is *hypotheses over-strengthened relative to source text*; ours are about
   *axioms' logical content* (vacuity, pairwise inconsistency) and *dependency
   redundancy*. That is a refinement, not a new thesis, and this material should
   be positioned as a section of a paper about something else — not as its
   contribution.

5. **Resource estimation with machine-checked cost formulas.** Fault-tolerant
   qubit counts derived from kernel-verified identities
   (`qsvtPhysicalQubits_split`, `_degree_zero`) rather than spreadsheets. Modest,
   but I am not aware of prior work doing exactly this.

**Not publishable as-is:** "a verified formalization of HHL / QSVT."

---

## Part 4 — what would need to be done

### To publish the methodology paper (1 + 2) — weeks

- [ ] Write up the `leanverify` bug with the before/after regex and the empirical
      test that exposed it.
- [ ] Write up the five vacuous axioms as case studies, with the point that three
      independent checks all passed while they were vacuous.
- [ ] Add the third failure mode found later: **an axiom's stated justification
      can itself be false** — `spectral_decomposition`'s docstring claimed Mathlib
      lacked the machinery; Mathlib had all of it.
- [ ] Position honestly: this is a cautionary-methods contribution, not a
      verification result.

### To make the verification claim defensible — 6–18 months

- [ ] **Restate `phaseKickback` and `qpe_interference`** using `CircuitSem`
      (named circuits, forward behaviour only). Removes the last weak axioms.
      *Weeks.*
- [ ] **Prove what the QPE circuit computes** from its gate structure — this is
      the actual Tier C work and what would make `HHL_correct` non-circular.
      *Months.*
- [ ] **Add a QSVT worked example.** Cheapest high-value item. *Days.*
- [ ] **Write the prior-art comparison** and be honest about where SQIR already
      goes further. *Days, but may change the paper's thesis.*
- [ ] Finish `exp_apply_eigvec` and `rootOfUnity_orthogonality`. *Weeks.*

### Never, realistically, within this project

`qsp_characterization` (Fejér–Riesz), `qubitization_lifting` (two-projector normal
form), `cliffordT_synthesis` (Ross–Selinger), `logical_error_suppressed` (the
threshold theorem). Each is a publishable formalization project in its own right.

---

## Bottom line

The repo is honest, clean, and well-instrumented. It is a **good artifact and a
weak paper** — because the interesting, defensible findings are about *the
process of formalizing* (tools that lie, axioms that say nothing, justifications
that are wrong), not about HHL or QSVT, where prior work is already further along.

The fastest route to a real publication is to write the paper the work actually
supports, rather than the one it was aimed at.
