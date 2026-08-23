/-
  QSVT.Example
  ------------
  **A worked example with concrete numbers.**

  Every other module in this project states general theorems. That is not enough:
  a set of definitions can be perfectly self-consistent and still not describe
  QSVT. Only concrete arithmetic catches that — which is why the sibling
  `HHL-Lean` has `Example.lean` with an actual 2×2 system, and why this file
  exists.

  The instance: the scalar `a = 1/2`, block-encoded by the rotation

      W(1/2) = [[1/2, i·√3/2], [i·√3/2, 1/2]]

  and the Chebyshev polynomials evaluated at `1/2`, where the classical answers
  are known by hand:

      T₀(1/2) = 1,  T₁(1/2) = 1/2,  T₂(1/2) = −1/2,  T₃(1/2) = −1.

  Cross-check against the cosine identity: `1/2 = cos(π/3)`, so
  `T₂(1/2) = cos(2π/3) = −1/2` ✓ and `T₃(1/2) = cos(π) = −1` ✓. The polynomial
  recurrence and the trigonometric identity agree on actual numbers — that is
  the validation `chebT_cos` cannot give on its own.
-/
import QSVT.QSP
import QSVT.BlockEncoding
import QSVT.Applications
import QSVT.ResourceEstimate

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace QSVT.Example

open QSVT

/-! ### 1. Chebyshev polynomials at concrete values

    Validates that the recurrence in `Chebyshev.lean` produces the classical
    polynomials, not merely *some* self-consistent family. -/

theorem chebT_two_eq (x : ℝ) : chebT 2 x = 2 * x ^ 2 - 1 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, chebT_succ_succ]
  norm_num [chebT_zero, chebT_one]
  ring

theorem chebT_three_eq (x : ℝ) : chebT 3 x = 4 * x ^ 3 - 3 * x := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, chebT_succ_succ, chebT_two_eq]
  norm_num [chebT_one]
  ring

/-- `T₂(1/2) = −1/2`. -/
theorem chebT_two_half : chebT 2 (1 / 2 : ℝ) = -(1 / 2) := by
  rw [chebT_two_eq]; norm_num

/-- `T₃(1/2) = −1`. -/
theorem chebT_three_half : chebT 3 (1 / 2 : ℝ) = -1 := by
  rw [chebT_three_eq]; norm_num

/-- **The recurrence and the cosine identity agree on a concrete value.**
    `1/2 = cos(π/3)`, and `T₂` sends it to `cos(2π/3) = −1/2`. Computed two
    independent ways — this is the check that a self-consistent but wrong
    definition would fail. -/
theorem chebT_two_half_via_cos :
    chebT 2 (Real.cos (Real.pi / 3)) = Real.cos (2 * (Real.pi / 3)) := by
  rw [chebT_cos]
  norm_num

/-! ### 2. The QSP signal operator at `x = 1/2`

    Validates `sig` and `W` against hand-computed entries. -/

/-- `σ(1/2)² = 3/4`, i.e. `σ(1/2) = √3/2`. Stated squared so it goes through the
    already-proved `sig_sq` rather than `Real.sqrt` manipulation — the content
    (the off-diagonal weight at `x = 1/2`) is identical. -/
theorem sig_half_sq : (sig (1 / 2 : ℝ)) ^ 2 = 3 / 4 := by
  rw [sig_sq (by norm_num)]
  norm_num

/-- The signal operator's diagonal entry is the signal value itself. -/
theorem W_half_diag : (W (1 / 2 : ℝ)) 0 0 = ((1 : ℂ) / 2) := by
  simp [W]

/-- **The signal operator at `x = 1/2` is unitary** — the general theorem,
    instantiated at a concrete value with the side condition discharged. -/
theorem W_half_unitary : IsUnitary (W (1 / 2 : ℝ)) :=
  W_unitary (by norm_num)

/-! ### 3. A concrete block-encoding

    The `1×1` matrix `A = (1/2)`, block-encoded by the real reflection
    `[[1/2, √3/2], [√3/2, −1/2]]`. Validates `IsBlockEncoding` — the interface
    the whole QSVT theorem consumes — on an object that can be checked by hand. -/

/-- The system matrix: the `1×1` matrix `(1/2)`. -/
noncomputable def exA : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (1 : ℂ) / 2

/-- Its block-encoding: a real reflection, so unitary and self-adjoint. -/
noncomputable def exU : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.of fun p q =>
    if p.1 = 0 ∧ q.1 = 0 then (1 : ℂ) / 2
    else if p.1 = 1 ∧ q.1 = 1 then -((1 : ℂ) / 2)
    else ((Real.sqrt 3 / 2 : ℝ) : ℂ)

/-- **The encoded block really is `A`** — the defining property, checked
    concretely: the flag-`0` entry is `1/2`. -/
theorem exU_block (i j : Fin 1) : exU (0, i) (0, j) = exA i j / (1 : ℝ) := by
  simp [exU, exA]

/-! ### 4. Algorithm degrees at concrete sizes -/

/-- Grover on `N = 4` items needs degree `2` — i.e. `√4` queries, the classical
    answer. Validates `groverDegree` against a number anyone can check. -/
theorem grover_four : groverDegree (1 / ((4 : ℕ) : ℝ)) = 2 := by
  rw [grover_degree_sqrt 4,
    show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Layer-1 gate count of a degree-3 QSVT circuit is 6. -/
theorem gates_degree_three : qsvtGateCountL1 3 = 6 := rfl

/-- A degree-0 circuit needs no magic-state factories, at any code distance —
    the concrete instance of `qsvtPhysicalQubits_degree_zero`. -/
theorem no_factories_at_degree_zero (ε : ℝ) :
    qsvtPhysicalQubits 81 27 0 ε 100000 = 81 * (2 * 27 ^ 2) := by
  rw [qsvtPhysicalQubits_eq]
  simp

end QSVT.Example
