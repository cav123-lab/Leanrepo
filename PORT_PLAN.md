# Porting HHL to Lean-QuantumAlg

*Written after reading their `Core` layer. Verdict first.*

## Verdict: much smaller than expected

**Roughly 60% of our development is already in their `Core`, proved the same
way.** The port is therefore not a rewrite of 20 modules — it is a rebase of the
~6 HHL-specific ones onto their abstractions.

Read directly from `QuantumAlg/Core/Base/{Register,State,Gate,Tensor}.lean`.

---

## 1. What we delete, because they already have it

| ours | theirs | notes |
|---|---|---|
| `QState N` | `StateVector R` | `R := Qubits n` gives `Fin (2^n)` |
| `applyGate U ψ` | `HilbertOperator.applyVec U ψ` | |
| our private `coord'`/`applyGate_coord` (×4 copies!) | `applyVec_apply` | **`@[simp]`** — we hand-rolled this four times |
| `applyGate_sum` | `applyVec_sum` | |
| `applyGate_sum_matrix` | `sum_applyVec` | |
| `applyGate_one`, `applyGate_mul`, `applyGate_smul`, `applyGate_add` | `one_applyVec`, `mul_applyVec`, `applyVec_smul`, `applyVec_add` | |
| `IsUnitary U` | `U ∈ Matrix.unitaryGroup R.Index ℂ` | plus bundled `Gate` |
| `ket k` | `PureState.ket x` | bundled with `‖·‖ = 1` |
| **`kron`** | `StateVector.tensor` | + all linearity lemmas |
| `kron_ket` | `PureState.tensor_ket` | |
| **`kronGate`** | `HilbertOperator.tensor` | *same* definition: reindexed `⊗ₖ` |
| **`applyGate_kronGate`** | `tensor_applyVec_tensor` | our central lemma — already proved |
| `kronGate_mul` | `tensor_mul_tensor` | |
| `kronGate_conjTranspose` | `conjTranspose_tensor` | |
| `kronGate_one` | `one_tensor_one` | |
| `kronGate_unitary` | `tensor_mem_unitaryGroup` | |
| **all of `PermGate.lean`'s gate layer** | `Gate.ofPerm` (via `Matrix.permMatrix`) | `ofPerm_apply_ket` included |
| `CircuitSem.lean` | `QuantumAlg.Core.Circuit` | typed circuits |
| `Measurement.lean` | `Core.Base.Measurement` | |

**Modules that disappear entirely:** `Basic`, `Gates`, `CircuitSem`,
`Measurement`, `PermGate` (gate half), and most of `Kickback`.

That is a chastening list. `applyGate_kronGate` in particular — which this
project treated as a hard-won piece of infrastructure — exists there under
another name, proved by the same `reindex`-the-Kronecker-product trick.

---

## 2. What is genuinely ours, and worth contributing

Confirmed absent from their published theorem index:

| result | why it is worth upstreaming |
|---|---|
| **HHL end to end** (`HHL_correct`) | confirmed gap; **zero domain axioms** |
| `normalizedSolution_eq` | the b-register *is* the normalized `A⁻¹b`; the `λ̃ = cλ` scale cancels |
| `psi6Norm_eq`, `branchCoeff_eq`, `sum_branch_eq` | supporting linear algebra |
| `eigenSolution_ne_zero` | needed since the final state divides by `‖x‖` |
| **`applyGate_exp_eigvec`** | `e^M u = e^μ u` — general, reusable, absent from Mathlib too |
| `hamiltonianUnitary_mem_unitaryGroup` | `e^{iAt}` unitary for Hermitian `A` |
| `normSq_exp_sub_one` | `\|e^{iθ}−1\|² = 4sin²(θ/2)` — **Mathlib-worthy on its own** |
| `spectral_decomposition` → `SpectralData` | check against their spectral conventions first |

**Two of these belong in Mathlib, not here:** the chord identity, and the
matrix-exponential spectral mapping. Both are register-agnostic and neither
mentions quantum computing. Consider separate Mathlib PRs — they are small,
self-contained, and reviewers there are used to this shape.

⚠ **Check before claiming:** their index lists *phase kickback*, *phase kickback
(generalized)*, *order finding* (exact **and** general), and *modular-multiplication
eigenstructure*. So `Kickback.lean`, `Approx.lean`, `PermGate`'s orbit results,
and `ShorChain.lean` are all likely redundant upstream. Only HHL is confirmed
open.

---

## 3. Port order

1. **`Hermitian` / `SpectralData`** — check whether their `Core` already exposes
   a spectral interface; if so, rebase rather than port.
2. **`LinearSystem`** — `LSP`, `eigenSolution`, Parseval, `eigenSolution_ne_zero`.
   Nearly pure Mathlib; should port with mechanical changes only.
3. **`Encoding`** — `hamiltonianUnitary`, `applyGate_exp_eigvec`,
   `exp_apply_eigvec`. Carry the `attribute [local instance]` line for the matrix
   norm; it is the whole reason these are provable.
4. **`PhaseEstimation`** — `QPEData`, `Ψ₂…Ψ₄`. **Try to consume their QPE rather
   than porting ours.** Their `Algorithms.QPE` plus `order-finding-exact` may
   supply everything, in which case this module mostly disappears.
5. **`Rotation`, `Algorithm`** — the `Ψ₀…Ψ₉` pipeline and `HHL_correct`. This is
   the actual contribution.

---

## 4. Known v4.15 → v4.31 changes

Observed directly in their source:

- **New module system**: files open with `module`, use `public import`, and wrap
  bodies in `@[expose] public section`.
- `EuclideanSpace.equiv` / `WithLp.equiv` → **`WithLp.toLp 2` / `.ofLp`**.
- `EuclideanSpace.single k 1` → **`PiLp.single 2 x 1`**.
- `inner a b` → **`inner ℂ a b`** (explicit scalar field).
- `Matrix.permMatrix` now exists, with `permMatrix_mulVec`, `conjTranspose_permMatrix`.

Already hit in our own code (so certainly changed):

- `le_div_iff` → `le_div_iff₀`; `div_le_div_iff` → `div_le_div_iff₀`.
- Watch `Finset.sum_ite_eq` / `sum_ite_eq'` primes, `pow_succ` / `pow_succ'`
  orientation, and `Complex.norm_eq_abs`.

---

## 5. Practical setup

```bash
elan toolchain install leanprover/lean4:v4.31.0
lake new HHLPort
# lakefile.toml:
#   [[require]]
#   name = "QuantumAlg"
#   git  = "https://github.com/QudeLeap/Lean-QuantumAlg.git"
#   rev  = "main"
lake exe cache get
lake build
```

Do **not** port file-by-file blind. Get an empty project building against
`QuantumAlg` first, then move one module at a time, smallest first
(`LinearSystem`), keeping the build green.

---

## 6. Honest scope

The mathematics transfers; the scaffolding does not, and does not need to. The
real work is:

- rebasing ~6 modules onto `StateVector`/`HilbertOperator`/`Gate`;
- deciding bundled (`PureState`, `Gate`) versus raw (`StateVector`,
  `HilbertOperator`) at each interface — their code uses raw vectors for linear
  algebra and bundles only at semantic boundaries, which suits our proofs;
- adapting to the new module system.

**Estimate: days, not weeks** — considerably less than feared before reading
their `Core`, and most of the reduction comes from deleting our own
infrastructure rather than porting it.
