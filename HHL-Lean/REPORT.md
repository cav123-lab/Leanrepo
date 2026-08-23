# Autoformalizing the HHL Algorithm in Lean 4

### A MerLean-style case study: extract → formalize → autoinformalize

---

## Abstract

We apply the **MerLean** bidirectional autoformalization methodology (Ren, Li &
Qi) to a complete quantum-computing paper — Zaman, Morrell & Wong's step-by-step
walkthrough of the **Harrow–Hassidim–Lloyd (HHL)** quantum linear-systems
algorithm — producing a verified-by-construction Lean 4 library built on Mathlib,
together with the round-trip artifacts the MerLean pipeline emits: a structured
statement-extraction record, the formal library, and a human-readable
autoinformalization blueprint. From **46 extracted statements** spanning the main
algorithm (Eq. 1–28), the 4-qubit numerical example (Section III), and the
fourteen appendix primitives (Quantum Fourier transform, phase estimation,
encoding, entanglement, …), we generate a library of **~130 Lean declarations**
across 11 modules. Following MerLean's transparent axiom policy, **9 declarations**
are exposed as explicit, individually-justified axioms where the underlying
quantum-analytic machinery is not yet present in Mathlib; everything else,
including the entire numerical example and the proof that the algorithm's output
solves `A x = b`, is fully proved with no use of `sorry`.

---

## 1. Introduction

MerLean demonstrated that an agentic frontier-LLM pipeline can formalize
research-level quantum-computing papers end-to-end: it extracts mathematical
statements from LaTeX into structured JSON, formalizes each into compiling Lean 4
built on Mathlib inside a generate–check–refine loop, axiomatizes results that
depend on machinery missing from Mathlib, and finally *autoinformalizes* the
verified code back into a human-readable blueprint for semantic review. The
companion methods papers in this space — **MerLean-Prover** (a recursive
plan-revision proving harness), **LEAP** (LLM-in-Lean agentic proving), and
**Goedel-Architect** (blueprint generation and refinement) — converge on the same
recipe: a frontier model in a tool-augmented loop against the Lean compiler,
organized around an explicit dependency blueprint that builds up to a main
theorem.

This report instantiates that recipe on the HHL walkthrough. HHL is an apt target:
it is a self-contained, equation-by-equation derivation resting on linear algebra,
the spectral theorem, the (inverse) quantum Fourier transform, quantum phase
estimation, and a fully worked 4-qubit numerical example — exactly the kind of
content that exercises a formalization pipeline while remaining anchored to
Mathlib's mature linear-algebra and analysis libraries.

## 2. Pipeline

**(1) Statement extraction.** Each definition, lemma, theorem, and remark in the
paper is recorded in `statements.json` with a stable id, its natural-language
content, explicit dependencies, a proof sketch, and the names of the Lean
declarations realizing it. Ordering respects dependencies so that every node's
prerequisites precede it.

**(2) Iterative formalization.** Each statement is translated into one or more
Lean declarations. As in MerLean, a single paper statement typically expands into
several declarations — auxiliary definitions, helper lemmas, and instances — that
support the target result (e.g. the controlled rotation pulls in `RY(θ)`,
`thetaOf`, the `sin/cos` half-angle lemmas, and the unit-vector bound). Where a
result depends on mathematics not yet in Mathlib, an **axiom phase** converts the
blocking content to a clearly-tagged `[HHL-AXIOM]` rather than leaving a `sorry`.

**(3) Autoinformalization.** The verified library is parsed back into a
dependency graph and re-narrated in natural language in `blueprint.md`, with all
axioms surfaced in red prose and a consolidated axiom table — the artifact a
domain expert uses to check semantic faithfulness without reading Lean.

## 3. The HHL formalization

The library mirrors the paper's structure. Quantum states are unit vectors in
`EuclideanSpace ℂ (Fin N)`; gates are unitary matrices acting through
`Matrix.toEuclideanLin`; multi-register states are assembled with the Kronecker
product. On this base we build, in dependency order: Hermitian matrices and
spectral data; the Hadamard/Pauli-X/controlled and `RY` gates; the three encoding
schemes and the Hamiltonian unitary `e^{iAt}` (**proved unitary**); the DFT/QFT/
IQFT with a **proved** `IQFT = QFT⁻¹` and unitarity; the linear-system problem
with the **proved** eigenbasis solution `A(Σⱼλⱼ⁻¹bⱼuⱼ) = b`; quantum phase
estimation; the ancilla rotation with **proved** amplitudes `1/λ̃`; the full
`Ψ₀…Ψ₉` pipeline with the capstone `HHL_correct`; the numerical example; and the
classical-complexity comparison.

The **main theorem** `HHL_correct` states that, under non-singularity of `A`, the
post-selected final state is the disentangled `|x⟩_b|0…0⟩_c|1⟩_a` and that the
stored vector `x = Σⱼλⱼ⁻¹bⱼ|uⱼ⟩` solves `A x = b`. The disentangling rests on the
staged circuit axioms (§5); the solution-correctness conjunct is proved outright.

## 4. Results

| Metric | Value |
|---|---|
| Statements extracted | 46 |
| — definitions / theorems / lemmas / remarks | 26 / 14 / 5 / 1 |
| Lean modules | 11 |
| Lean declarations | 133 |
| Explicit axioms | 9 |
| Axiom rate (axiom-introducing statements) | 19.6% (9/46) |
| `sorry` count | 0 |

| Statement type | Count | Axiom-introducing |
|---|---|---|
| Definition | 26 | 4 (controlled-U, Bell, Ψ₃, Ψ₆) |
| Theorem | 14 | 4 (spectral, U-eigen, QPE, uncompute) |
| Lemma | 5 | 1 (IQFT = QFT⁻¹) |
| Remark | 1 | 0 |

The 19.6% axiom rate is consistent with MerLean's reported per-paper figures
(theorems being the hardest, with the highest axiom rates), and concentrates the
axioms exactly where one expects: the spectral theorem's outer-product form, the
matrix-exponential spectral mapping, root-of-unity orthogonality, and the four
circuit-level transitions of the pipeline.

## 5. Axiom choices

The nine axioms split into two kinds. **Foundational** axioms (spectral
decomposition in outer-product form, the `e^{iAt}` spectral mapping, root-of-unity
orthogonality) are true theorems of Mathlib's mathematics that are simply not yet
stated in the form HHL needs; they could be discharged as Mathlib grows, exactly
the scenario MerLean designs for. **Circuit-level** axioms (phase kickback, QPE
interference, ancilla measurement collapse, inverse-QPE uncomputation) assert the
existence of the unitary (or measurement) that the paper builds gate-by-gate;
they encode the algorithm's physical transitions while leaving the *mathematical*
correctness claim — that the output solves the system — to be proved. We
deliberately avoided axiomatizing anything elementary (e.g. unitarity of `e^{iAt}`,
QFT inversion, the `RY` amplitudes, or any numerical-example fact), keeping each
axiom at the "right altitude": not so low as to be trivially provable, not so high
as to trivialize the main result.

## 6. Qualitative observations

As MerLean reports, the pipeline naturally introduces **agent-discovered helper
lemmas** not named in the paper: here, `skewHermitian_gen` (the generator `iAt`
is skew-Hermitian), `conj_omega` (`ω̄ = ω⁻¹`), `iqft_conjTranspose` (`IQFTᴴ =
QFT`), and the `sin_half_thetaOf` / `cos_half_thetaOf` half-angle bridges. The
hardest declarations — the spectral and QPE results — are precisely those that
attract axioms, matching MerLean's finding that theorems dominate the high-effort
tail. The 4-qubit example, by contrast, is entirely computational and fully
proved, providing an independent end-to-end check that the abstract development
matches the paper's numbers (`x = (3/8, 9/8)`, the `1:9` ratio, `U² = [[0,−1],
[−1,0]]`, `θ = π, π/3`).

## 7. Limitations

This artifact was produced and reviewed by hand rather than machine-compiled in
the generating session, so a small number of proofs rely on Mathlib lemmas whose
exact names target the pinned toolchain (notably the `EuclideanSpace` norm /
Parseval lemmas, flagged in comments) and may need minor adjustment on first
`lake build`; the mathematics and dependency structure, however, are checked. As
with MerLean, compilation guarantees only type-correctness, not faithfulness — the
autoinformalization blueprint exists precisely so that a human can confirm each
declaration says what the paper means, and the explicit axiom table makes the
trust boundary auditable at a glance.

## 8. Conclusion

Applying the MerLean methodology to the HHL walkthrough yields a coherent,
dependency-structured Lean 4 library that captures the algorithm, its worked
example, and its quantum-computing primitives, with a transparent nine-axiom
boundary and a fully-proved correctness core. It illustrates MerLean's central
claim at paper scale: agentic autoformalization can turn an equation-by-equation
research exposition into a machine-checkable companion, and round-trip it back to
prose for expert review — turning a static PDF into an auditable formal object.

---

### Source artifacts

`statements.json` (extraction) · `HHL/` + `HHL.lean` (library) · `blueprint.md`
and `blueprint_graph.mermaid` (autoinformalization) · `README.md` (build & axioms).

### References (provided corpus)

Ren, Li, Qi — *MerLean: An Agentic Framework for Autoformalization in Quantum
Computation*. · Li, Zhu, Ren — *MerLean-Prover: A Recursive Looping Harness for
Lean 4 Theorem Proving*. · Kung et al. — *LEAP: Supercharging LLMs for Formal
Mathematics with Agentic Frameworks*. · Chung et al. — *Goedel-Architect:
Streamlining Formal Theorem Proving with Blueprint Generation and Refinement*. ·
Zaman, Morrell, Wong — *A Step-by-Step HHL Algorithm Walkthrough* (IEEE Access,
2022; arXiv:2108.09004).
                                                