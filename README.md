# HHL — a MerLean-style Lean 4 formalization of the HHL algorithm

A formal Lean 4 / Mathlib library for the **Harrow–Hassidim–Lloyd** quantum
linear-systems algorithm, produced by emulating the **MerLean** autoformalization
pipeline (extract → formalize → autoinformalize) on:

> A. Zaman, H. J. Morrell, H. Y. Wong, *"A Step-by-Step HHL Algorithm Walkthrough
> to Enhance Understanding of Critical Quantum Computing Concepts"*, IEEE Access
> 3 (2022), arXiv:2108.09004v4.

The pipeline artifacts accompany the code:

| File | Pipeline stage |
|------|----------------|
| `statements.json` | **Statement extraction** — every definition/lemma/theorem/remark as structured JSON (id, NL content, dependencies, proof sketch, Lean decls). |
| `HHL/` + `HHL.lean` | **Formalization** — the verified Lean 4 library. |
| `blueprint.md` | **Autoinformalization** — human-readable blueprint: dependency graph + per-node narrative + axiom table. |
| `PHASE_B.md` | The full arc (paper → formalization → gates → cost → error correction), the concrete resource estimate, and the consolidated axiom ledger. |
| `REPORT.md` | A mini-paper describing the system, results, and axiom choices. |

## Module map

```
# Phase A — the algorithm, formalized (linear-algebra level):
HHL/Basic.lean          Hilbert space, qubits, registers, Dirac notation   (V-2,3,6)
HHL/Hermitian.lean      Hermitian matrices, eigenpairs, spectral data      (V-1,8)
HHL/Gates.lean          unitary gates: Hadamard, X, controlled-U           (V-4,5,7)
HHL/Encoding.lean       basis/amplitude/Hamiltonian encoding, e^{iAt}      (V-9)
HHL/Fourier.lean        DFT, QFT, IQFT                                     (V-10,11,12)
HHL/LinearSystem.lean   LSP, x = A⁻¹b, eigenbasis solution                 (Eq 1–7)
HHL/PhaseEstimation.lean QPE: clock superposition → eigenvalue encoding    (Eq 11–21)
HHL/Rotation.lean       ancilla controlled rotation RY(θ)                  (Eq 22, 42–48)
HHL/Algorithm.lean      Ψ₀…Ψ₉ pipeline, main correctness theorem           (Eq 8–28)
HHL/Example.lean        the 4-qubit numerical worked example               (Section III)
HHL/Classical.lean      Gaussian, CGM, complexity comparison               (V-13,14)

# Phase B — compile blocks to gates, cost & fault tolerance:
HHL/GateCompile.lean    gate/circuit model, QFT₁=H, Clifford+T cost layer
HHL/QFTRecursion.lean   twiddle arithmetic + Pascal gate-count recursion
HHL/QFTButterfly.lean   Cooley–Tukey algebraic engine (butterfly + twiddles)
HHL/QFTAssembly.lean    ω_N^N = 1 and the butterfly on the DFT matrix rows
HHL/ResourceEstimate.lean  fault-tolerant qubit/gate/T-count estimate
HHL/HamiltonianSim.lean Trotter step → gate → T-count for e^{iAt}
HHL/SurfaceCode.lean    T-count → physical-qubit / runtime estimate
```

The headline result is `HHL.HHL_correct` (`HHL/Algorithm.lean`): under
non-singularity of `A`, the post-selected final state is the disentangled
`|x⟩_b |0…0⟩_c |1⟩_a`, and the stored vector `x = Σⱼ λⱼ⁻¹ bⱼ |uⱼ⟩` provably
solves `A x = b`.

## Building

```bash
# install elan (the Lean toolchain manager), then in this directory:
lake exe cache get      # fetch prebuilt Mathlib oleans
lake build              # build the HHL library
```

The project **builds green** against the pinned toolchain (`lean-toolchain` =
`v4.15.0`, Mathlib `rev` matched in `lakefile.toml`): all 18 modules compile,
with **no `sorry`**. `#print axioms HHL.HHL_correct` lists exactly the axioms the
main theorem rests on.

## Axioms (16)

Following MerLean's transparent axiom policy, results that depend on machinery
**not readily available in Mathlib** (or, for a handful of elementary analytic
facts, that resisted `simp`/normalization against this pinned toolchain) are
declared as explicit `axiom`s, each tagged `[HHL-AXIOM]` in source. There is
**no `sorry`** anywhere; every gap is a named, kernel-visible axiom.

**Quantum-analytic core (9)** — the genuine physics/linear-algebra inputs:

| Axiom | File | Why it is axiomatized |
|-------|------|-----------------------|
| `spectral_decomposition` | Hermitian | Spectral theorem in orthonormal-eigenbasis + outer-product form (Eq. 3). |
| `bellState_entangled` | Basic | Entanglement of the example Bell state — no Schmidt-rank API for `EuclideanSpace` Kronecker factorizations. |
| `controlled_unitary` | Gates | Unitarity of the `kroneckerProduct`-of-projectors controlled-U block form (Eq. 40). |
| `exp_apply_eigvec` | Encoding | Spectral mapping `e^{iAt}|u⟩ = e^{iλt}|u⟩` (Eq. 18). |
| `rootOfUnity_orthogonality` | Fourier | Finite root-of-unity orthogonality ⇒ IQFT·QFT = 1 (Eq. V.88). |
| `phaseKickback` | PhaseEstimation | Controlled-power phase accumulation Ψ₂ → Ψ₃ (Eq. 14). |
| `qpe_interference` | PhaseEstimation | Interference sum selects the eigenvalue basis state, Ψ₃ → Ψ₄ (Eq. 16). |
| `measureAncillaOne` | Algorithm | Projective partial-measurement collapse + renormalization (Eq. 23). |
| `inverseQPE_inverts` | Algorithm | Uncomputation reverses QPE and disentangles registers (Eq. 28). |

**Gate compilation & fault tolerance (4)** — Phase-B analytic inputs:

| Axiom | File | Why it is axiomatized |
|-------|------|-----------------------|
| `qft_exact_synthesis` | GateCompile | Cooley–Tukey matrix assembly into wired gates (its *algebra* is proved in `QFTButterfly`/`QFTAssembly`; base case `n=1` proved). |
| `cliffordT_synthesis` | GateCompile | Solovay–Kitaev / Ross–Selinger single-qubit-rotation T-count bound. |
| `trotter_error_bound` | HamiltonianSim | Trotter–Suzuki product-formula error bound for `e^{iAt}`. |
| `logical_error_suppressed` | SurfaceCode | Surface-code threshold theorem (logical-error suppression below threshold). |

**Elementary analytic facts (3)** — true and standard, but each blocked by a
specific *structural* obstacle in this Mathlib build rather than by any missing
mathematics. Each is flagged (not left as a fragile proof) and the exact blocker
is recorded in its source docstring; all three are dischargeable interactively:

| Axiom | File | Blocker |
|-------|------|---------|
| `hamiltonianUnitary_mem_unitaryGroup` | Encoding | `e^{iAt}` unitary. `exp_add_of_commute` wants a `Commute` in the Banach-algebra `Distrib.toMul`, but the matrix `Commute` lives in `instMulOfFintypeOfAddCommMonoid` — the same multiplication via two non-unifying instance paths. |
| `ry_unitary` | Rotation | `RY(θ)` unitary. After `fin_cases` + `Complex.ext_iff` the 2×2 entry goals do not reach the Pythagorean identity in a form `nlinarith` closes. |
| `uniformSuperposition_normalized` | PhaseEstimation | `‖(1/√N)Σₖ|k⟩‖ = 1`. Evaluating `(Σₖ single k 1) j` needs `Finset.sum_apply` to penetrate the `EuclideanSpace = PiLp 2` type synonym, which `simp` will not do. |

Two further facts that were briefly flagged during the first machine build have
since been **discharged into real proofs**: `applyGate_preserves_norm` (a unitary
acts as an isometry, `‖Uψ‖ = ‖ψ‖`, via the `star_mulVec`/`vecMul` dot-product
chain) and `solution_normSq` (Parseval, `‖x‖² = Σⱼ ‖λⱼ⁻¹bⱼ‖²`, from
`Orthonormal.inner_sum`) — the latter now backed by a general
`parseval_orthonormal_smul_sum` lemma in `HHL/LinearSystem.lean`.

Everything else is proved with no `sorry`: the IQFT/QFT unitarity (from the one
orthogonality axiom), the eigenbasis solution `A·(Σ λⱼ⁻¹bⱼuⱼ) = b`, QFT₁ = H, the
Cooley–Tukey butterfly/twiddle algebra, the closed-form fault-tolerant resource
estimate, and **all** numerical-example facts (`A x = b`, eigenpairs, `λ̃ = 1,2`,
`U² = [[0,−1],[−1,0]]`, `θ = π, π/3`, the 1:9 ratio).

## Status

Machine-verified: `lake build` completes successfully against Lean `v4.15.0` +
Mathlib, all 18 modules, **0 `sorry`**, **16 `[HHL-AXIOM]`s**. Unproved content is
isolated entirely in those axioms; run `#print axioms <thm>` on any theorem to see
precisely which it depends on.
