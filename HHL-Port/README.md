# HHL-Port

Rebasing the HHL development onto [Lean-QuantumAlg](https://github.com/QudeLeap/Lean-QuantumAlg)
for upstream contribution.

## Status

| module | state |
|---|---|
| `Smoke` | ✅ setup and API assumptions verified |
| `LinearSystem` | ✅ **no `sorry`** |
| `Encoding` | ✅ **no `sorry`** — both Mathlib-absent results |
| `PhaseEstimation` | ✅ **no `sorry`** — a ~60-line *bridge*, not a port |
| `Approx` | ✅ **no `sorry`** — the `4/π²` bound |
| `ApproxBridge` | ✅ **no `sorry`** — **connects it to their distribution** |
| `Algorithm` | ✅ **no `sorry`** — `normalizedSolution_eq`, the correctness core |
| `Rotation` | ✅ **no `sorry`** — ancilla rotation, normalized |
| `Pipeline` | ✅ **no `sorry`** — joint register, uncomputation, `hhl_correct` |
| `Ladder` | ✅ **no `sorry`** — **fills a hole in their QPE** (see below) |
| `BitPerm` | ✅ **no `sorry`** — qubit addressing, absent upstream |
| `Addressing` | ✅ **no `sorry`** — `controlled` *is* `blockOp`; register casts |
| `Example` | ✅ **no `sorry`** — concrete validation |

### `Ladder` — the missing middle of their QPE

`QuantumAlg.Algorithms.QPE` proves the per-qubit kickbacks, and proves the
inverse QFT reads `phaseState` back as `|j⟩`. It never connects them: no theorem
in the library has the form `_.applyVec _ = phaseState t φ`, so nothing shows
the ladder *produces* the state the readout consumes.

```lean
theorem ladder_produces_phaseState (U : Gate (Qubits n)) (t : ℕ)
    (u : PureState (Qubits n)) (phi : Real)
    (hu : U.applyVec u = Complex.exp (2 * Real.pi * phi * Complex.I) • u) :
    (ctrlPowOp U t).applyVec ((clockHadamard n t).applyVec (tensor (ket 0) u))
      = StateVector.tensor (phaseState t phi) u

theorem ladderOp_eq_ctrlPowOp (U : Gate (Qubits n)) (t : ℕ) :
    ladderOp U t = ctrlPowOp U t          -- an ordered product of `t` rungs
```

`phaseState` is *their* definition, so this plugs into `qpe_readout` on one side
and, through `ApproxBridge`, into the `4/π²` bound on the other. `ctrlPow` is
proved unitary, so it is a `Gate` and hence a `Circuit`.

**Not novel** — SQIR proved the whole chain gate-level in Coq (PNAS 2023);
their `QPE_simplify` is this step. This fills it *in Lean*. Say so in the PR.

### `BitPerm` + `Addressing` — the layer the library skipped

Lean-QuantumAlg builds every gate with `Gate.tensor` on *adjacent* registers, and
`Gate.controlled` always controls the first qubit, so there is no way to say
"apply this to qubits 3 and 7". That is very likely why `Algorithms/` reaches for
`Circuit.abstract` instead of building circuits.

- **`BitPerm`** supplies the missing primitive: a permutation of qubit
  *positions* induces one of basis labels (`Fin.ofBits`), hence a gate via their
  own `Gate.ofPerm`. Quantum-agnostic — pure `Fin (2^N)` bit bookkeeping — so it
  stands alone.
- **`Addressing.controlled_eq_blockOp`** proves
  `Gate.controlled V = blockOp 1 (fun b => if b = 1 then V else 1)`.
  Their `controlledOp` *is* `proj0 ⊗ 1 + proj1 ⊗ V`. So `blockOp` is not an
  abstraction we invented — it is their primitive generalized from one control
  qubit to `t`, which is what lets `Ladder` be read as written in their terms.
- **`Addressing.castGate`** transports across `1 + ((t-1) + n) = t + n`
  (equal, not definitionally: `Nat.add` recurses on its second argument).

**The single-qubit case is fully derived**:

```lean
theorem ctrlBitOp_one (U : Gate (Qubits m)) :
    ctrlBitOp U 1 (0 : Fin 1) = (Gate.controlled U : HilbertOperator (Qubits (1 + m)))
```

No cast, no permutation — at one clock qubit the rung *is* their primitive. This
is the check that `ctrlBitOp` is the right notion and not merely a
self-consistent one: a slip in the exponent or the bit test would leave every
general theorem true of the wrong object, and would fail here.

**Coherence infrastructure, all proved.** The library states
`prodEquiv_testBit_left`/`_right` only forwards (bits of an assembled label);
addressing needs the converse, plus the interaction with qubit permutations:

| lemma | says |
|---|---|
| `prodEquiv_symm_fst_testBit` / `_snd_` | components of a label, read off from its bits |
| `prodEquiv_symm_fst_eq` / `_snd_eq` | components agree when the relevant bits do |
| `bitPermFun_snd` | a permutation fixing positions `< n` leaves the system register alone |
| `bitPermFun_fst` | …and permutes the clock register by the induced `ρ` |
| `blockOp_const` | clock-independent blocks are just `1 ⊗ V` |
| `castGate` | transport across `1 + ((t-1) + n) = t + n` |

**Remaining — general `s`.** Two coherence lemmas plus assembly:

1. **`blockOp` nesting**: `castGate h (blockOp 1 (fun b => blockOp (t-1) (g b)))`
   as a `blockOp t`. This is `prodEquiv` associativity, now tractable bitwise
   with the table above.
2. **`blockOp` under conjugation** by `bitPermGate`, which follows from
   `bitPermFun_fst`/`_snd`.
3. Then `ctrlBitOp U t s = P * castGate h (Gate.controlled (1 ⊗ U ^ 2ˢ)) * P`
   with `P = bitPermGate (t+n) (Equiv.swap ⟨n+s⟩ ⟨n+t-1⟩)`.

Index bookkeeping, not new infrastructure. Nothing else depends on it — the
ladder result and the QPE bridge stand without it.

**The port is complete.** Build iterations: 4, 3, 1, 3, 0, 1, 2, 1, 1.

### Two things their `Core` made much smaller than planned

- **Uncomputation.** The source built an entire `Sem.Circuit` list-of-gates
  semantics with `dagger` to state it. `Circuit.inverse` carries
  `body.matrix.conjTranspose` and `Gate.conjTranspose_applyVec_applyVec` is
  already proved, so `circuit_inverse_undoes` is two lines.
- **Post-selection.** `StateVector.probQubit0` gives the marginal of the *first*
  qubit, so the joint register is ordered `ancilla ⊗ (system ⊗ clock)` and the
  measurement layer is theirs entirely.

### The headline result

```lean
theorem four_div_pi_sq_le_generalOrderDistribution {t s r : ℕ} {j : Fin (2 ^ t)}
    (hδ : |(s : ℝ) / r - (j.val : ℝ) / (2 : ℝ) ^ t| ≤ 1 / (2 * (2 : ℝ) ^ t)) :
    4 / Real.pi ^ 2 ≤ OrderFinding.generalOrderPhaseRegisterDistribution t s r j
```

`generalOrderPhaseRegisterDistribution` is **their** definition. This proves
what `GeneralOrderRunCertificate.successLowerBound_le_goodMass` assumes — and
with `4/π² ≈ 0.405`, stronger than the `1/3` their source bound uses.

**All mathematical content is ported.** What remains is plumbing: the `Ψ₀…Ψ₉`
pipeline over the joint register and the `HHL_correct` capstone, needing the
source's `N * 2^n * 2` index arithmetic redone as their `Qubits (m + n)`. Every
module above deliberately avoids the joint register — which is why they ported
cleanly, and why the remainder is a distinct job.

## Two independent contributions, in priority order

**1. `Approx` — the success bound.** `four_div_pi_sq_le_prob` proves what their
`GeneralOrderRunCertificate.successLowerBound_le_goodMass` assumes. It imports
no `QuantumAlg` at all — pure complex analysis — so it could go to **Mathlib**
instead, with `normSq_exp_sub_one` (the chord identity, also absent) alongside.
Remaining work: connect it to their `goodPhaseRegisterOutcomeMass`.

**2. `Encoding` + `PhaseEstimation` — the Hamiltonian join.** `LSP.qpeInput`
builds a `QPEEigenstateInput` from a Hermitian `A`, which their library cannot
currently do. HHL is the application that needs it.

**3. `LinearSystem` + `Algorithm` — HHL's correctness core.**
`normalizedSolution_eq`: the b-register content is the normalized solution of
`Ax = b`. The circuit only ever sees the encoded `λ̃ⱼ`; that it nonetheless
produces the solution of the *original* system holds because `λ̃ⱼ = c·λⱼ` with
`c` independent of `j`, so the scale cancels against the normalization.

## Suggested submission order

Offer them separately — they have different audiences and different risk.

1. **Mathlib PR**: `normSq_exp_sub_one` and `applyVec_exp_eigvec`
   (as `Matrix.exp` acting on an eigenvector). No quantum content, small,
   self-contained, useful beyond this project.
2. **Lean-QuantumAlg PR**: `Approx`, framed as discharging
   `successLowerBound_le_goodMass`. Needs the connection to
   `goodPhaseRegisterOutcomeMass` written first.
3. **Lean-QuantumAlg PR**: `Encoding` + `PhaseEstimation` + `LinearSystem` +
   `Algorithm`, framed as *Hamiltonian encoding and the HHL linear-systems
   algorithm*.

Do **not** bundle these. (1) can land without either project's review, and (2)
is the one most likely to be wanted.

## What the contribution actually is

Reading their `Algorithms/QPE.lean` before porting collapsed a whole module into
a bridge. They already have `phaseState`, the exact dyadic readout, the
geometric-sum amplitude, and the controlled-power kickback ladder.

What they do **not** have is a way to *obtain* a `QPEEigenstateInput`: its
`eigenstate_eq` field assumes `U|u⟩ = e^{2πiφ}|u⟩`, and nothing in the library
constructs such a `U` from a Hamiltonian. `LSP.qpeInput` does, via
`HHLPort.Encoding`.

So the contribution is best framed not as "HHL in Lean" but as:

> **the missing join between `QuantumAlg`'s phase estimation and physical
> Hamiltonian evolution** — `e^{iAt}` is unitary, its eigenstates are `A`'s
> eigenvectors, and the eigenphase is `λⱼt/2π` — plus HHL as the application
> that needs it.

## ⚠ Checked: their Shor result *assumes* the success bound

Their QPE proves the geometric-sum amplitude but never bounds it, and
`Algorithms/OrderFinding.lean` does not close the gap either. Its own docstring:

> "the source-specific analytic **lower bound is supplied as the certificate's**
> `successLowerBound_le_goodMass` **field**"

and the proof is literally `exact cert.successLowerBound_le_goodMass` — the
bound is a hypothesis carried in a `GeneralOrderRunCertificate` structure. They
prove continued-fraction recovery and the resource counts; the analytic
probability estimate is **assumed**.

**So `four_div_pi_sq_le_prob` fills a hole in their headline result.** The source
project proves it outright, from Jordan's inequality (`Real.mul_le_sin`) and
`Real.sin_sq_le_sq` via the Dirichlet kernel, with the chord identity
`‖e^{iθ}−1‖² = 4sin²(θ/2)` — which is absent from Mathlib too.

This is arguably a **more valuable contribution than HHL**: it discharges an
assumption in their flagship Shor development rather than adding a new
algorithm. Porting `Approx.lean` should be prioritised, and needs its bound
connected to their `goodPhaseRegisterOutcomeMass`.

## Porting lessons (learned the hard way — do not re-derive)

1. **Use `R.Index`, never `Fin (2 ^ n)`, in signatures.** The types are defeq,
   but only `R.Index` lets register-polymorphic definitions (`PureState.ket`,
   `Gate.ofPerm`, …) infer their `Register`.
2. **`Mathlib.Analysis.Matrix.Spectrum`**, not `Mathlib.LinearAlgebra.Matrix.Spectrum`
   — the module moved in v4.31.
3. **`RCLike.real_smul_eq_coe_smul (K := ℂ)`** bridges Mathlib's `ℝ`-scalar
   spectral statements to our `ℂ`-scalar ones.
   `mulVec_eigenvectorBasis` is stated with an `ℝ` action.
4. **`simp only`, not `simp`, when unfolding `Matrix.mulVec` / `dotProduct`.**
   A full `simp` set recursing through the unfolded `dotProduct` blows the
   recursion limit.
5. `OrthonormalBasis.sum_repr'` gives `b_expansion` directly;
   `Orthonormal.inner_right_fintype` + `OrthonormalBasis.repr.norm_map` gives
   Parseval, so the source's hand-rolled `parseval_orthonormal_smul_sum` is not
   needed.

6. **The matrix "instance diamond", finally diagnosed correctly.** The source
   project recorded two axioms as blocked by a *"Mathlib matrix-exp instance
   diamond"*, then discharged them in v4.15 with an `attribute [local instance]`
   line and concluded there was no diamond at all. Porting shows the truth is in
   between:

   * Mathlib genuinely registers **no canonical matrix norm** — v4.31 exposes
     the `l∞` choice as the scoped namespace `Matrix.Norms.Operator`;
   * but with that scope **open file-wide**, `NormedSpace.exp_add_of_commute`'s
     `*` elaborates through the normed ring while a goal from
     `Matrix.mem_unitaryGroup_iff` carries `Matrix.instMul`. They print
     identically, and `rw` reports "did not find an occurrence" of a pattern
     that is visibly present.

   **Fix:** use `Matrix.exp_add_of_commute` (stated in matrix multiplication,
   norm hidden inside its own proof), and `open scoped Matrix.Norms.Operator in`
   per-declaration rather than file-wide.

7. **A missing import does not say "unknown identifier".** `autoImplicit` binds
   the unknown name as a variable of unknown type, so the error becomes
   *"Function expected at `foo`… but this term has type `?m.1`"* — often several
   errors deep in a cascade. Lean's hint at the bottom of the message is the
   part that names the real cause. This cost four separate debugging rounds in
   this project. `Example.lean` sits at the bottom of the DAG and inherits
   nothing automatically: **when it gains a check, check its imports first.**
8. **`rw [h]` rewrites everywhere, including inside the term you are unfolding.**
   `rw [h]` with `h : k.val = ∑ …` also rewrote the `k.val` occurrences *inside*
   `k.val.testBit`, producing an unprovable goal. Use `conv_rhs => rw [h]`.
9. **`rw [if_neg X]` binds `X` against the *first* `if` in the goal.** In a goal
   with two guards, name the hypothesis first and pass `simp only [if_neg h']`,
   which matches on the condition rather than on position.
10. `Summable.tsum_smul_const` is protected and filter-indexed in v4.31: write
   `hsum.tsum_smul_const u`, not `tsum_smul_const hsum u`.
8. `NormedSpace.exp` **no longer takes the field argument** (`exp M`, not
   `exp ℂ M`); `Complex.exp_eq_exp_ℂ : Complex.exp = NormedSpace.exp`. But
   `exp_eq_tsum` and `expSeries_summable'` need `(𝕂 := ℂ)` supplied, since `𝕂`
   appears only on their right-hand sides.
9. The `ᴴ` postfix notation is not in scope by default — write `.conjTranspose`.
10. A `/-- -/` doc comment cannot attach to `open`; use `/-! -/`.

## Carry this into `PhaseEstimation`

Try to **consume their `QuantumAlg.Algorithms.QPE`** rather than porting ours.
Their index also lists phase kickback (generalized) and order finding, so much
of the source's `PhaseEstimation.lean` may be redundant. Check before porting.

## Setup

```bash
elan toolchain install leanprover/lean4:v4.31.0
cd HHL-Port
lake update            # fetches QuantumAlg, Mathlib, CSLib
lake exe cache get     # Mathlib olean cache — do not skip, this saves hours
lake build
```

Expect `lake update` to take a while and `cache get` to download several GB.

## Working order

1. **Get an empty build green first.** Comment out the body of
   `LinearSystem.lean` and confirm `import QuantumAlg.Core` compiles. Do not
   port anything until that works.
2. Port `LinearSystem` — it is nearly pure Mathlib and exercises the API
   surface (`StateVector`, `HilbertOperator.applyVec`, `PureState`,
   `inner ℂ _ _`) without touching tensors, circuits, or the exponential.
3. Then `Encoding`, which needs the matrix-norm `attribute [local instance]`
   line. That line is the entire reason `exp_apply_eigvec` and
   `hamiltonianUnitary_mem_unitaryGroup` are provable; carry it across verbatim.
4. Then the pipeline modules. See `../PORT_PLAN.md` for the full mapping.

## What not to port

Roughly 60% of the source development is already in their `Core`, proved the
same way — `kron`, `kronGate`, `applyGate_kronGate`, the coordinate lemmas,
permutation gates, circuit semantics, measurement. `PORT_PLAN.md` §1 lists them.
Deleting our versions is most of the work.

Their published index also already covers phase kickback (generalized), order
finding (exact and general), and modular-multiplication eigenstructure — so
`Kickback.lean`, `Approx.lean`, the orbit results and `ShorChain.lean` are
likely redundant upstream. **Verify each against their index before offering
it.** Only HHL is a confirmed gap.

## Separate Mathlib PRs

Two results are register-agnostic, absent from Mathlib, and mention no quantum
computing. They belong upstream of Lean-QuantumAlg, not in it:

- `normSq_exp_sub_one` : `‖e^{iθ} − 1‖² = 4 sin²(θ/2)` (the chord identity)
- `applyGate_exp_eigvec` : `M u = μ u  ⟹  e^M u = e^μ u`

Both are small and self-contained.
