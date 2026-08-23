# Roadmap: from "formalized" to "verified"

*What it would actually take to discharge every axiom in `HHL-Lean` and
`QSVT-Lean` — honestly tiered, with effort estimates.*

## ✅ `HHL_correct` IS NOW AXIOM-FREE

```
'HHL.HHL_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Zero domain axioms.** The whole pipeline is proved: Hadamard layer, phase
kickback, interference, uncomputation, measurement, and that the b-register
holds the normalized solution of `Ax = b`.

HHL went **14 → 6 axioms**, and none of the six is in the correctness path:
`qft_exact_synthesis`, `cliffordT_synthesis` (gate-level compilation),
`trotter_error_bound`, and three surface-code axioms (the threshold theorem).

⚠ **What this does not say.** `Sem.Circuit` is a list of arbitrary unitaries, so
this establishes the algorithm's *linear algebra*, not that its layers decompose
into one- and two-qubit gates. That is precisely what the six survivors cover.
"Proved" here means: given that `e^{iAt}` and the QFT are realizable unitaries,
HHL returns `A⁻¹b`.

### How the last five fell — one corrected diagnosis

`exp_apply_eigvec` and `hamiltonianUnitary_mem_unitaryGroup` were both recorded
as blocked on a *"Mathlib matrix-exp instance diamond"*. **There is no diamond.**
Mathlib registers no canonical matrix norm — `normedAddCommGroup`, `frobenius…`,
`linftyOp…` are all reasonable — and its own documentation says an application
should pick one with `attribute [local instance]`. One line:

```lean
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpNormedAlgebra
```

discharged both, and with them all three `kickbackCircuit` axioms, since
`kickbackLayer := ctrlPow (e^{iAt}) 2ⁿ ⊗ᵍ 1` and `ctrlPow_eigen` then apply.

**A false diagnosis blocked five axioms for the life of the project.** That is
failure mode #3 (*an assumption's stated justification can itself be false*) in
its most expensive form: not mislabelling something already proved, but
recording a wrong reason that stopped anyone from trying.

---

Both projects **formalize** their algorithms: every claim is either a
machine-checked proof or a named, documented assumption, with no hidden gaps.
QSVT is not yet a complete verification: 9 axioms remain there.

**Progress so far:** `ry_unitary`, `uniformSuperposition_normalized`,
`measureAncillaOne`, `spectral_decomposition`, `bellState_entangled`,
`controlled_unitary` and `rootOfUnity_orthogonality` are now proved.

**Latest: the IQFT half of QPE is fully discharged.** `iqftCircuit` is now a
*definition* and `iqftCircuit_spec` a *theorem* — two axioms removed, and
`qpe_interference` no longer rests on any domain assumption. Counts below are
**measured** (`grep -c '^axiom'`), not carried forward from an earlier draft.

This document exists so nobody — including future me — can quietly conflate
those two words. The tiers below are ordered by tractability, not importance.

---

## Tier A — elementary, dischargeable now

Ordinary Lean work. Each is hours, not weeks.

| axiom | project | what it needs |
|---|---|---|
| ~~`ry_unitary`~~ | HHL | ✅ **DONE** — `sin² + cos² = 1` pushed to ℂ |
| ~~`uniformSuperposition_normalized`~~ | HHL | ✅ **DONE** — coordinates are all 1, norm is `√2ⁿ` |
| ~~`controlled_unitary`~~ | HHL | ✅ **DONE** — cross terms die via `|0⟩⟨0|·|1⟩⟨1| = 0`; needed a hand-proved `kron_conjTranspose`, which **Mathlib does not have** |
| `exp_apply_eigvec` | HHL | `e^{iAt}u = e^{iλt}u` from the exponential series on an eigenvector |
| ~~`bellState_entangled`~~ | HHL | ✅ **DONE** — rank-one argument on four explicit coordinates: `φ₀χ₁ = 0` and `φ₁χ₁ ≠ 0` force `φ₀ = 0`, contradicting `φ₀χ₀ ≠ 0` |

**Tier A is now one axiom from closed:** only `exp_apply_eigvec` remains.

---

## Tier B — real work, but Mathlib has the ingredients

The mathematics exists in Mathlib; the work is packaging and glue.

| axiom | project | route |
|---|---|---|
| ~~**`spectral_decomposition`**~~ | HHL | ✅ **DISCHARGED** — built from `Matrix.IsHermitian.eigenvectorBasis`, `mulVec_eigenvectorBasis`, `spectral_theorem` and `OrthonormalBasis.sum_repr'`. Note: the old axiom's stated justification ("requires projector calculus not yet bundled in Mathlib") was **simply wrong** — Mathlib had everything; it needed repackaging, not new theory. An axiom's justification is itself a claim, and can be mistaken. |
| ~~**`rootOfUnity_orthogonality`**~~ | HHL | ✅ **PROVED — step 2 of the QPE proof.** `∑ₖ ω^{k(l−j)} = N·δⱼₗ`. Constructive case: exponent `k·0 = 0`, every term 1. Destructive case: geometric sum with ratio `ζ = ω^{l−j}`; `ζ ≠ 1` via `Complex.exp_eq_one_iff` (which forces `l−j = n·N`, impossible for `0 < \|l−j\| < N`), then `geom_sum_eq` and `ζ^N = 1`. **Note:** `IsPrimitiveRoot.geom_sum_eq_zero` turned out *not* to apply — it needs `ζ` primitive of order exactly `N`, which `ω^{l−j}` is not in general. The `geom_sum_eq` + `ζ^N = 1` route works instead. |
| `hamiltonianUnitary_mem_unitaryGroup` | HHL | blocked by a real instance diamond: `NormedSpace.exp_add_of_commute` wants `Distrib.toMul` `Commute` but matrix `Commute` elaborates through `instMulOfFintypeOfAddCommMonoid`. Fixable by working in the right algebra instance |
| `qft_exact_synthesis` | HHL | ⚠ **MIS-TIERED — belongs in C.** I called this "index bookkeeping"; assembling QFTₙ into wired gates with correct index arithmetic is a substantial development, not an afternoon |
| `trotter_error_bound` | HHL | ⚠ **MIS-TIERED — belongs in C.** This is an operator-norm *error bound*, not packaging. "Mathlib has `exp` and norms" was too glib |

**Revised Tier B estimate.** With `spectral_decomposition` done and two entries
re-tiered to C, what genuinely remains in B is `rootOfUnity_orthogonality`
(tractable, geometric sum of roots of unity) and `hamiltonianUnitary_mem_unitaryGroup`
(blocked on a real instance diamond). **Weeks, not months — but only two axioms.**

*Correction noted deliberately: tier estimates are claims too, and two of mine
were wrong in the optimistic direction.*

---

## The QPE proof: decomposition and status

*Adopted goal: prove what the QPE circuit computes, so `HHL_correct` stops
assuming it. SQIR (Coq, PNAS) proved this as part of Shor, so the result is known
to be reachable — but SQIR is Coq and nothing transfers mechanically. Their proof
is a blueprint, not an import.*

| step | status |
|---|---|
| 1. Hadamard layer → uniform clock superposition | ✅ **PROVED** (`hadamardPow_ket_zero`) — *for real this time; see the correction below for what this entry used to claim* |
| 2. Interference sum `∑ₖ ω^{k(l−j)} = N·δⱼₗ` | ✅ **PROVED** (`rootOfUnity_orthogonality`) |
| 3. IQFT extracts the eigenvalue (`qpe_interference`) | ✅ **PROVED** — see chain below; **2 axioms removed** |
| 4. Controlled-`U^{2^r}` phase accumulation (`phaseKickback`) | 🎯 **NEXT** — independent of 2–3; the harder half |
| 5. Compose → `qpeCircuit_forward` becomes a theorem | blocked on 4 only |

### ⚠ Correction: step 1 was never proved

This table previously recorded step 1 as **PROVED**, citing
`uniformSuperposition_normalized`. That citation does not support the claim.
The theorem says `‖uniformSuperposition n‖ = 1` — a statement about a *norm*.
It says nothing about Hadamards. Checking the repo:

- `hadamard` and `hadamard_unitary` exist (one qubit).
- **`H^⊗n` does not exist anywhere.**
- **No theorem states `H^⊗n|0…0⟩ = uniformSuperposition n`.**

`uniformSuperposition` is a *definition*, asserted by its docstring to be what
the Hadamard layer produces. Nothing checks that.

**This is failure mode #3 recurring — "an assumption's stated justification can
itself be false" — but at the level of project documentation rather than code,
and self-inflicted.** A green build and a clean `#print axioms` are consistent
with a roadmap that misreports what has been done, because *status claims are not
machine-checked*. Worth recording alongside the other modes: the artifact was
honest while the document describing it was not.

**✅ Now fixed.** `hadamardPow` is defined by recursion through `kronGate`, and
`hadamardPow_ket_zero : H^⊗n|0…0⟩ = uniformSuperposition n` is proved by
induction on matrix *entries* (every entry of the zeroth column is `1/√2ⁿ`),
which avoids reindexing sums over `Fin 2ⁿ` entirely. This was not feasible before
`applyGate_kronGate` existed.

*Aside worth keeping: the definition had to be written with `Nat.rec` rather than
equation-compiler arms, because this project's own `|k⟩` notation makes a
term-level `| 0 => …` parse as an unterminated ket.*

### ✅ RESOLVED: the two QPE circuits are now one object

`qpeCircuit` (`Algorithm.lean`) and `qpeLayers` (`PhaseEstimation.lean`) were
separate postulated objects — the duplication behind failure mode #6.
`qpeCircuit` is now a **definition**:

```lean
noncomputable def qpeCircuit (D : QPEData N) : Sem.Circuit (N * 2 ^ D.n * 2) :=
  iqftCircuit D ++ kickbackCircuit D ++ hadamardCircuit N D.n
```

and `qpeCircuit_wellFormed`, `qpeCircuit_branch`, `qpeCircuit_forward` and
`qpeWritesBranch` are all **theorems**. The three layers separate cleanly:

| layer | status |
|---|---|
| `H^{⊗n}` prepares the uniform clock | ✅ proved (`hadamardLayer_branch`) |
| kickback loads the eigenphase | ⚠ **assumed** (`kickbackCircuit_branch`) |
| IQFT reads the phase off | ✅ proved (`iqftLayer_branch`) |

### The trust boundary, measured

```
'HHL.HHL_correct' depends on axioms:
  [propext, Classical.choice, Quot.sound,
   HHL.kickbackCircuit, HHL.kickbackCircuit_wellFormed, HHL.kickbackCircuit_branch]
```

**`HHL_correct` now rests on exactly one piece of physics**: that the
controlled-`U` layer loads the eigenphase onto a single eigenvector, for an
arbitrary ancilla. Everything else in the pipeline — superposition, coefficients,
normalization, interference, uncomputation, measurement — is proved.

Repo total: **11 HHL axioms** (was 14), 9 QSVT, measured by `grep -c '^axiom'`.

⚠ **Still not established:** that any of these circuits is implementable from
one- and two-qubit gates. `Sem.Circuit` is a list of arbitrary unitaries and
imposes no such constraint; that is `qft_exact_synthesis` and `cliffordT_synthesis`,
both open. "Proved" throughout this document means *linear algebra*, not hardware.

### Step 3, in full — every link machine-checked

```
rootOfUnity_orthogonality    ∑ₖ ω^{k(l−j)} = N·δⱼₗ           [Fourier.lean]
  → iqft_extracts_phase      U_I·(1/√N)Σₖω^{ek}|k⟩ = |e⟩     [Fourier.lean]
  → phaseReg_eq_omegaForm    exact encoding ⇒ ω-form          [uses henc]
  → iqft_maps_phaseReg       clock register, one branch
  → iqftLayer_branch         joint register, one branch       [⊗ᵍ factorwise]
  → iqftLayer_maps_psi3      Ψ₃ ↦ Ψ₄, all branches            [linearity]
  → iqftCircuit_spec         now a THEOREM (was an axiom)
```

Three pieces of new infrastructure were needed, none of which existed:

- **`kronGate` (`⊗ᵍ`)** — Mathlib's `⊗ₖ` is indexed by `Fin m × Fin n`; our
  registers are flat `Fin (m*n)`. `kronGate` reindexes through the *same*
  `finProdFinEquiv` that `kron` uses on states.
- **`applyGate_kronGate`** — `(A ⊗ B)(φ ⊗ χ) = Aφ ⊗ Bχ`. This is the lemma that
  makes register-local reasoning sound at all; without it no clock-register
  theorem can be lifted to the joint register.
- **`kronGate_unitary`** — via `kronGate_eq_submatrix`, which exhibits `kronGate`
  as `(A ⊗ₖ B).submatrix` so Mathlib's Kronecker algebra transfers verbatim.

**Where `henc` does its work.** `phaseReg_eq_omegaForm` is the only place the
exactness hypothesis is used, and it is essential there: `λ̃ⱼ = 2ⁿφⱼ` exactly is
what turns the analytic phase `e^{2πiφⱼk}` into an *integer* power `ω^{λ̃ⱼk}`.
Without exact encoding the IQFT output is merely **peaked** at `λ̃ⱼ` rather than
equal to it — that is the approximate-QPE analysis, a strictly harder theorem
that this development does **not** cover.

**⚠ What step 3 does *not* establish.** `Sem.Circuit` is a list of unitaries, so
a one-element circuit holding `iqftLayer` is legal. The interference *physics* is
now derived; the *compilation* to one- and two-qubit gates is not, and remains
`qft_exact_synthesis`. Anyone reading "the IQFT step is proved" should read it as
a statement about linear algebra, not about hardware.

**Honest estimate for the rest: months, not weeks.** Step 4 is the harder half —
it needs controlled-`U^{2^r}` as an actual indexed gate family plus
`exp_apply_eigvec`, neither of which is in place. Note the competitive risk
recorded in `PROJECT_DIRECTION_MEMO.md`: the SQIR group (Wu, Tao) has moved to
Lean 4 (Lean-QEC, arXiv:2605.16523) with a stated roadmap toward end-to-end
fault-tolerant verification.

---

## ✅ DONE — the blanket assumption on `HHL_correct` is gone

*Found by `#print axioms` right after step 3: the main theorem did not use
`iqftCircuit_spec` or `kickbackCircuit_spec` at all. It routed through a separate
blanket axiom `qpeCircuit_forward : applyGate (denote (qpeCircuit D)) Ψ₉ = Ψ₆`,
so step 3 — though genuinely proved — did not shrink its trust boundary.*

**Now fixed.** Kernel output, before and after:

```
before:  HHL.qpeCircuit, HHL.qpeCircuit_forward, HHL.qpeCircuit_wellFormed
after:   HHL.qpeCircuit, HHL.qpeCircuit_branch,  HHL.qpeCircuit_wellFormed
```

`qpeCircuit_forward` is now a **theorem**. What replaced it is strictly weaker:

```lean
axiom qpeCircuit_branch (D) (j : Fin N) (a : QState 2) :
    applyGate (denote (qpeCircuit D)) (jointState |uⱼ⟩ |0…0⟩ a)
      = jointState |uⱼ⟩ |λ̃ⱼ⟩ a
```

A claim about **one eigenvector**, for an arbitrary ancilla — not about a
specific composite state. Everything else is derived:

| was bundled into the axiom | now |
|---|---|
| behaviour on the superposition | `jointState_sum` + `applyGate_sum` |
| the coefficients `bⱼ/λ̃ⱼ` | `branchCoeff_eq`, `sum_branch_eq` |
| the normalization `𝒩` | `psi6Norm_eq` |
| b-register = the actual solution | **`normalizedSolution_eq`** |

### The mathematical content: `normalizedSolution_eq`

The circuit computes with `λ̃ⱼ`; the problem is posed in `λⱼ`. They differ by
`c = 2ⁿt/2π` — **the same constant for every `j`**. So it factors out of the sum
(`sum_branch_eq`: `Σⱼ(bⱼ/λ̃ⱼ)uⱼ = c⁻¹·x`) and cancels against the normalization
(`psi6Norm_eq`: `𝒩 = c⁻¹‖x‖`), leaving exactly `x/‖x‖`.

**This is the step where "HHL outputs the solution of `Ax = b`" is checked rather
than assumed.** If the scale varied with `j`, the algorithm would solve a
different system. `t > 0` is now a field of `QPEData` — it is needed only to fix
the *sign*, since otherwise the b-register is `±x/‖x‖`.

### ⚠ Note for the paper: the axiom count did not change

14 before, 14 after — one axiom removed, one added. Yet the assumption is
substantially weaker and `HHL_correct` is substantially better supported. Read
together with failure mode #6 in `PUBLICATION_READINESS.md` (where the count
*improved* while the trust boundary did **not**), the conclusion is that **axiom
count measures neither direction reliably.** The only sound instrument is
`#print axioms` on the theorem you actually care about, read together with the
*statements* of what it depends on.

---

## Tier C — core algorithm analysis

Genuinely hard, but standard mathematics with no missing Mathlib theory.

| axiom | project | why it is hard |
|---|---|---|
| `phaseKickback` | HHL | the central QPE computation — **the remaining half** |
| ~~`qpe_interference`~~ | HHL | ✅ **DISCHARGED** — proved from `rootOfUnity_orthogonality` through the chain above. The only Tier-C entry closed so far, and evidence the tier is not impassable |
| `inverse_poly_exists` | QSVT | Chebyshev truncation error bound for `1/x` (approximation theory) |
| `jacobi_anger_poly` | QSVT | Bessel-function expansion — **Mathlib has no Bessel functions** |
| `sparse_blockEncoding_exists` | QSVT | needs a formal sparse-access oracle model, then an operator-norm bound |

**Estimated Tier C: 6–18 months.** `jacobi_anger_poly` requires building Bessel
functions in Mathlib first — a contribution in its own right.

---

## Tier D — not formalized anywhere, in any proof assistant

These are the research frontier. Each is a publishable formalization project.

| axiom | project | state of the art |
|---|---|---|
| `qsp_characterization` | QSVT | needs **Fejér–Riesz** / polynomial completion. Not in Mathlib. The deepest single result in QSVT |
| `qubitization_lifting` | QSVT | two-projector normal form (Jordan's lemma) + an SVD-indexed direct-sum decomposition. Mathlib's SVD support is fragmentary |
| `cliffordT_synthesis` | both | Ross–Selinger exact synthesis: number theory in `ℤ[1/√2, i]`. Never formalized |
| `logical_error_suppressed` | both | **the fault-tolerance threshold theorem.** Probabilistic, combinatorial, and to my knowledge never formalized in any assistant |

**Estimated Tier D: years, plural, per axiom.** Realistically these are PhD
theses or team efforts, not tasks.

---

## Tier E — not axioms so much as missing semantics

| axiom | project | the actual issue |
|---|---|---|
| ~~`measureAncillaOne`~~ | HHL | ✅ **DISCHARGED** — `HHL/Measurement.lean` supplies projective-measurement semantics (projector laws, Born rule, collapse, tensor-factor measurement, all proved with 0 axioms); `measure_ancilla_one` is now a theorem |
| `inverseQPE_inverts` | HHL | axiomatizes that running the circuit backwards uncomputes it |

These cannot be "proved" as stated, because the projects have **no formal
semantics of quantum measurement or circuit execution** — states are vectors and
gates are matrices, but nothing models measurement as a process. Discharging
them means first building that semantics (a density-matrix / CPTP-map layer, or
a proper circuit calculus), then deriving these as theorems.

**This is a design project before it is a proof project.** The *measurement*
half is now done (`HHL/Measurement.lean`, ~18 theorems, 0 axioms) and it
discharged `measureAncillaOne` — proof that the approach works. The *circuit*
half remains: `inverseQPE_inverts`, `phaseKickback` and `qpe_interference` need a
way to **name a circuit and say what it does**, which measurement semantics does
not provide. That is the piece still standing between this project and a
non-circular `HHL_correct`. It would also be the single biggest structural improvement to HHL-Lean,
because these two are what make the main pipeline "staged" rather than proved.

---

## Honest summary

| tier | axioms | realistic effort |
|---|---|---|
| A — elementary | **1 remaining** (4 done) | days |
| B — Mathlib glue | **2** (1 done, 2 re-tiered to C) | weeks |
| C — hard analysis | 7 | 6–18 months |
| D — research frontier | 4 | years each |
| E — missing semantics | **circuit half remains** (measurement done) | 6–12 months |

*`exp_apply_eigvec` is the last Tier-A entry and is itself arguably mis-tiered:
it needs the exponential **series** (tsum + continuous linear maps), not finite
arithmetic like the other four. Closer to B.*

**A full verification of both algorithms is a multi-year, multi-person program,
and four of the axioms are unsolved formalization problems that no one has
completed in any proof assistant.** That is not a defect of this project — it is
the actual state of formalized quantum computing in 2026.

What *is* achievable in the near term, in priority order:

1. **`spectral_decomposition`** (Tier B) — halves the trust boundary of the main
   HHL theorem. Best value per unit effort in the document.
2. **Finish Tier A** — three elementary axioms, mostly tactical.
3. **`qft_exact_synthesis`** (Tier B) — closes the compile-to-gates story, whose
   hard algebra is already proved.
4. **A measurement semantics** (Tier E) — the biggest structural win, and the
   thing that would let the HHL pipeline be proved rather than staged.

Everything past that is a research programme, and should be planned as one.
