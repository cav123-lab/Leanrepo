# HHL in Lean — project status & Phase B (gates → cost → error correction)

This document ties the whole project together: from the paper, through the
MerLean-style formalization, to the gate-level compilation and fault-tolerant
resource estimate.

## The arc

```
  HHL paper (Zaman–Morrell–Wong)
        │  extract → formalize → autoinformalize   (MerLean-style)
        ▼
  Phase A: the algorithm, formalized           (Eq 1–28, Section III, App. V)
        │  algorithm → blocks → gates
        ▼
  Phase B: compile a block to gates            (QFT / IQFT)
        │  gates → resource counts → Clifford+T
        ▼
  Cost estimate: qubits · gate count · T-count  (error-corrected currency)
```

- **Phase A** — the linear-algebra-level formalization of HHL: the LSP and its
  eigenbasis solution, QPE, the ancilla rotation, the Ψ₀…Ψ₉ pipeline with the
  main correctness theorem, the fully-proved 4-qubit example, and the classical
  complexity comparison. (Modules `Basic … Classical`.)
- **Phase B** — compiling the Fourier block into gates and costing it. (Modules
  `GateCompile`, `QFTRecursion`, `QFTButterfly`, `ResourceEstimate`.)

## Phase B modules

| module | proves | axioms |
|---|---|---|
| `GateCompile` | gate/circuit model + resources; **QFT₁ = H exactly** (`qftCircuit1_correct`); gate tallies (`qftGateCountL1_two = 4`); the Clifford+T `tSynthCost`/`qftTCount` cost layer | `qft_exact_synthesis`, `cliffordT_synthesis` |
| `QFTRecursion` | the recursive backbone: `omega_sq` (ω₂ₙ²=ωₙ) and the Pascal rotation-count recursion `qftCPhases (n+1) = qftCPhases n + n = C(n,2)` | — |
| `QFTButterfly` | the Cooley–Tukey **algebraic engine**: `omega_pow_half` (ω₂ₙᴺ=−1), the butterfly `ω₂ₙ^{(j+N)k} = (−1)ᵏω₂ₙ^{jk}`, even/odd twiddles | — |
| `ResourceEstimate` | the capstone: closed-form `T = C(n,2)·tSynthCost ε`, general `O(n²)` gate / `O(n² log 1/ε)` T scaling, and the **exact proved estimate for the 4-qubit example** | — |

## The concrete result (capstone)

For the HHL 4-qubit example (`n_b = 1` data qubit, `n = 2` clock qubits, `1`
ancilla — `hhlExampleQubits_eq_four`), the clock-register QFT compiles, and is
costed, as (`hhl_clock_qft_cost`, proved):

| resource | value |
|---|---|
| qubits (whole example) | 4 |
| clock-QFT gates (rotation-level) | 4  (2 H + 1 controlled-phase + 1 SWAP) |
| clock-QFT T-count (Clifford+T, accuracy ε) | `tSynthCost ε`  (one synthesized rotation, since C(2,2)=1) |

and in general (`qft_resource_scaling`): `gates = n + C(n,2) + ⌊n/2⌋`,
`T = C(n,2)·tSynthCost ε`.

## Consolidated axiom ledger

**16 axioms, 0 `sorry`** across the whole project — machine-verified: `lake build`
completes against Lean `v4.15.0` + Mathlib. Every axiom is a transparently-flagged
`[HHL-AXIOM]` marking a place the formalization rests on machinery not yet in
Mathlib. `#print axioms HHL.HHL_correct` (or any theorem) lists exactly which it
depends on.

The 16 break down as: **9** quantum-analytic core (below), **4** gate-compilation /
fault-tolerance (`qft_exact_synthesis`, `cliffordT_synthesis`, `trotter_error_bound`,
`logical_error_suppressed`), and **3** elementary analytic facts
(`hamiltonianUnitary_mem_unitaryGroup`, `ry_unitary`,
`uniformSuperposition_normalized`) — each blocked by a specific structural obstacle
in this Mathlib build (a matrix-exp `Commute` instance diamond; `nlinarith` not
reaching the Pythagorean identity on the 2×2 entries; `Finset.sum_apply` not
penetrating the `PiLp` type synonym), recorded in each source docstring.

Two facts flagged during the first machine build were subsequently **discharged
into real proofs**: `applyGate_preserves_norm` (unitary-as-isometry) and
`solution_normSq` (Parseval, now backed by a general
`parseval_orthonormal_smul_sum` lemma). The full 16-row ledger is in `README.md`.

*Quantum-analytic core (Phase A) — 9:*

| axiom | module | gap |
|---|---|---|
| `spectral_decomposition` | Hermitian | spectral theorem, outer-product form |
| `bellState_entangled` | Basic | entanglement (no Schmidt-rank API) |
| `controlled_unitary` | Gates | unitarity of the controlled-U block |
| `exp_apply_eigvec` | Encoding | spectral mapping `e^{iAt}\|u⟩ = e^{iλt}\|u⟩` |
| `rootOfUnity_orthogonality` | Fourier | finite root-of-unity orthogonality |
| `phaseKickback` | PhaseEstimation | controlled-power phase accumulation |
| `qpe_interference` | PhaseEstimation | interference selects the eigenvalue |
| `measureAncillaOne` | Algorithm | partial-measurement collapse |
| `inverseQPE_inverts` | Algorithm | uncomputation disentangles registers |

*Gate compilation (Phase B) — 2:*

| axiom | module | gap |
|---|---|---|
| `qft_exact_synthesis` | GateCompile | Cooley–Tukey **matrix assembly** (index/normalization shell only — its *algebra* is now proved in `QFTButterfly`/`QFTRecursion`; base case `n=1` proved) |
| `cliffordT_synthesis` | GateCompile | Solovay–Kitaev / Ross–Selinger T-synthesis bound |

## What's proved vs. what's next

**Proved (85 theorems, no `sorry`):** the eigenbasis correctness of HHL's output
(`HHL_correct` part 3), the entire 4-qubit numerical example, QFT/IQFT unitarity,
the exact QFT₁ = H compilation, the general QFT gate-count recursion and its
Cooley–Tukey algebraic engine, and the closed-form fault-tolerant resource
estimate.

**Remaining, in priority order:**

1. **Discharge `qft_exact_synthesis`** — assemble the proved butterfly/twiddle
   identities into the `Fin`-index matrix equation. No new mathematics; pure
   index/`zpow` bookkeeping — the ideal `leanverify` target.
2. **Controlled-`U` / Hamiltonian simulation** block (`e^{iAt}` → gates), where
   the dominant T-count of the *full* algorithm lives (Trotter / qubitization,
   inherently ε-approximate).
3. **Error-correction layer** — encode into a surface/stabilizer code and turn
   the T-count into a physical-qubit / runtime estimate.

Each remaining item is exactly the kind of statement the `leanverify` tool is
built to drive: state it, run the compile-fix loop, and get a proof or an honest
`sorry`.

---

## Pipeline complete — added modules

The remaining research steps are now in the library (built in the project's
established style: provable arithmetic proved, deep physics as one flagged axiom
each). Project total: **18 modules, 16 axioms, 0 `sorry`** — `lake build` green on
Lean `v4.15.0`.

| module | proves | axioms |
|---|---|---|
| `QFTAssembly` | `omega_pow_full` (ω_N^N = 1) and the **butterfly on the matrix** `F_{2N}[j+N,k] = (−1)ᵏ F_{2N}[j,k]` — the row structure of Cooley–Tukey, now a theorem | — |
| `HamiltonianSim` | Trotter step→gate→T-count arithmetic for `e^{iAt}` (the resource-dominant block); QPE clock factor `2ⁿ−1` | `trotter_error_bound` |
| `SurfaceCode` | T-count → physical-qubit estimate; the **4-qubit example's physical footprint** `200 + T·f` (proved) | `logical_error_suppressed` |

The two new axioms are the standard un-formalized physics: the Trotter–Suzuki
product-formula error bound, and the surface-code threshold theorem. The QFT
circuit-lifting shell inside `qft_exact_synthesis` is the one purely-mechanical
item still open — its mathematics is now fully proved (`QFTButterfly`,
`QFTAssembly`).
