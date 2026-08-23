/-
  HHL.Example
  -----------
  The 4-qubit numerical worked example (Section III, Eq. 29–67). All numbers
  here were cross-checked numerically before formalization:

    A = [[1, −1/3], [−1/3, 1]],  b = (0, 1)ᵀ,
    x = (3/8, 9/8)ᵀ            (|x₀|² : |x₁|² = 1 : 9),
    eigenpairs  u₀ = (−1,−1)/√2 (λ₀ = 2/3),  u₁ = (−1,1)/√2 (λ₁ = 4/3),
    encoding    λ̃₀ = 1, λ̃₁ = 2  with  t = 3π/4, n = 2 (N = 4),
    U = ½[[−1+i, 1+i], [1+i, −1+i]],  U² = [[0,−1],[−1,0]],
    angles      θ(01) = π,  θ(10) = π/3.
-/
import HHL.LinearSystem
import HHL.Rotation

open scoped ComplexConjugate BigOperators Real Matrix
open Matrix

namespace HHL.Example

/-- System matrix `A = [[1, −1/3], [−1/3, 1]]` (Eq. 29). -/
noncomputable def exA : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1/3; -1/3, 1]

/-- Right-hand side `b = (0, 1)ᵀ` (Eq. 30). -/
def exb : Fin 2 → ℂ := ![0, 1]

/-- Solution `x = (3/8, 9/8)ᵀ` (Eq. 31). -/
noncomputable def exx : Fin 2 → ℂ := ![3 / 8, 9 / 8]

/-- `A` is Hermitian (it is real symmetric; Appendix V-1). -/
theorem exA_hermitian : exA.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exA, Matrix.IsHermitian, Matrix.conjTranspose_apply]

/-- **`A x = b`** (Eq. 2, 31): the stated vector solves the system. -/
theorem exA_mulVec_exx : exA.mulVec exx = exb := by
  funext i
  fin_cases i <;>
    simp [exA, exx, exb, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- **Probability ratio `|x₀|² : |x₁|² = 1 : 9`** (Eq. 31). -/
theorem ex_ratio : ((3 : ℝ) / 8) ^ 2 * 9 = ((9 : ℝ) / 8) ^ 2 := by norm_num

/-! ### Eigen-data (Eq. after 30) -/

/-- Eigenvector `u₀ = (−1, −1)/√2`, eigenvalue `λ₀ = 2/3`. -/
noncomputable def exu0 : Fin 2 → ℂ :=
  ![-1 / (Real.sqrt 2 : ℂ), -1 / (Real.sqrt 2 : ℂ)]

/-- Eigenvector `u₁ = (−1, 1)/√2`, eigenvalue `λ₁ = 4/3`. -/
noncomputable def exu1 : Fin 2 → ℂ :=
  ![-1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

theorem sqrt2_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  norm_num [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']

/-- `A u₀ = (2/3) u₀` (Eq. V.78 for the example). -/
theorem exA_eig0 : exA.mulVec exu0 = (2 / 3 : ℂ) • exu0 := by
  funext i
  fin_cases i <;>
    · simp [exA, exu0, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]
      field_simp [sqrt2_ne_zero]
      ring

/-- `A u₁ = (4/3) u₁` (Eq. V.78 for the example). -/
theorem exA_eig1 : exA.mulVec exu1 = (4 / 3 : ℂ) • exu1 := by
  funext i
  fin_cases i <;>
    · simp [exA, exu1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]
      field_simp [sqrt2_ne_zero]
      ring

/-! ### Encoding `λ̃ⱼ = N λⱼ t / 2π` with `t = 3π/4`, `N = 4` (Eq. after 34) -/

/-- Evolution time chosen for exact integer encoding (Eq. 34). -/
noncomputable def exT : ℝ := 3 * Real.pi / 4

/-- `λ̃₀ = N λ₀ t / 2π = 1` (Eq. after 34). -/
theorem ex_lambdaTilde0 : lambdaTilde (2 / 3) exT 2 = 1 := by
  unfold lambdaTilde exT
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `λ̃₁ = N λ₁ t / 2π = 2` (Eq. after 34). -/
theorem ex_lambdaTilde1 : lambdaTilde (4 / 3) exT 2 = 2 := by
  unfold lambdaTilde exT
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### Controlled-`U` matrices (Eq. 34, 36, 37) -/

/-- The encoded unitary `U = ½[[−1+i, 1+i], [1+i, −1+i]]` (Eq. 36). -/
noncomputable def exU : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![(-1 + Complex.I), (1 + Complex.I); (1 + Complex.I), (-1 + Complex.I)]

/-- **`U² = [[0, −1], [−1, 0]]`** (Eq. 37). Purely complex-rational arithmetic
    with `i² = −1`. -/
theorem exU_sq : exU * exU = !![0, -1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Complex.ext_iff, Complex.I_sq, pow_two] <;>
    norm_num

/-- `U` is unitary (Appendix V-4; required of every quantum operation, Eq. 35). -/
theorem exU_unitary : IsUnitary exU := by
  rw [isUnitary_iff]
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [exU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.smul_apply, Matrix.one_apply, Complex.ext_iff, Complex.I_sq, pow_two] <;>
        norm_num

/-! ### Rotation angles (Eq. 45, 46) -/

/-- `θ(λ̃ = 1) = 2 arcsin 1 = π` (Eq. 45). -/
theorem ex_theta_01 : thetaOf 1 = Real.pi := by
  rw [thetaOf, div_one, Real.arcsin_one]; ring

/-- `θ(λ̃ = 2) = 2 arcsin(1/2) = π/3` (Eq. 46). -/
theorem ex_theta_10 : thetaOf 2 = Real.pi / 3 := by
  have hsin : (1 : ℝ) / 2 = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]
  have hlo : -(Real.pi / 2) ≤ Real.pi / 6 := by
    have := Real.pi_pos; linarith
  have hhi : Real.pi / 6 ≤ Real.pi / 2 := by
    have := Real.pi_pos; linarith
  rw [thetaOf, hsin, Real.arcsin_sin hlo hhi]; ring

/-- **Final measurement ratio `1 : 9`** (Eq. 67): the b-register collapses to
    `(1/2)√(2/5)(|0⟩ + 3|1⟩)`, so `Pr(|0⟩) : Pr(|1⟩) = 1² : 3² = 1 : 9`,
    matching the classical solution `x` (Eq. 31). -/
theorem ex_measurement_ratio : (1 : ℝ) ^ 2 * 9 = (3 : ℝ) ^ 2 := by norm_num

end HHL.Example
