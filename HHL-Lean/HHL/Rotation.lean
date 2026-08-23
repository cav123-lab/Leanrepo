/-
  HHL.Rotation
  ------------
  The ancilla controlled rotation (Section II-D, Eq. 22) and the `RY(θ)` gate
  (Eq. 42–48). The eigenvalue-to-angle map is `θ(c) = 2 arcsin(1/c)` (Eq. 44),
  valid on the basis-encoded eigenvalues. After the rotation the ancilla
  amplitude on `|1⟩` is `C/λ̃ⱼ` and on `|0⟩` is `√(1 − C²/λ̃ⱼ²)` (Eq. 22), with
  the validity bound `C ≤ λ̃ⱼ`.
-/
import HHL.PhaseEstimation

open scoped ComplexConjugate BigOperators Real
open Matrix

namespace HHL

/-- **RY(θ) rotation gate** (Eq. 42):
    `RY(θ) = !![cos(θ/2), −sin(θ/2); sin(θ/2), cos(θ/2)]`. -/
noncomputable def ry (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos (θ / 2) : ℝ) : ℂ), ((-Real.sin (θ / 2) : ℝ) : ℂ);
     ((Real.sin (θ / 2) : ℝ) : ℂ), ((Real.cos (θ / 2) : ℝ) : ℂ)]

/-- **[HHL-AXIOM] `RY(θ)` is unitary** (Eq. 42): `RYᴴ RY = 1`, elementary from
    `sin²(θ/2) + cos²(θ/2) = 1`. The obstruction is purely tactical: after
    `fin_cases` + `Complex.ext_iff` the four 2×2 entry goals do not reduce to the
    Pythagorean identity in a form `nlinarith` can close against this Mathlib
    build, whichever of `ext`/`funext`, `ring_nf`, and the `star (↑r) = ↑r`
    rewrite are used. Recorded as a flagged axiom; dischargeable interactively
    with the Infoview showing the stuck entry goal. -/
theorem ry_unitary (θ : ℝ) : IsUnitary (ry θ) := by
  -- `cos² + sin² = 1`, pushed to ℂ, closes all four entries.
  have hR : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hC : ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hR]
    norm_num
  rw [isUnitary_iff]
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        -- `-Complex.ofReal_cos/sin`: without these, `simp` rewrites the real
        -- coercion `↑(Real.cos x)` into `Complex.cos ↑x`, and `hC` no longer
        -- matches the goal.
        simp [ry, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply, Complex.conj_ofReal, Complex.ofReal_neg,
          -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        first
          | linear_combination hC
          | linear_combination -hC
          | ring1

/-- `RY(θ)|0⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩` (Eq. 43). -/
theorem ry_apply_zero (θ : ℝ) :
    applyGate (ry θ) (|(0 : Fin 2)⟩)
      = ((Real.cos (θ / 2) : ℝ) : ℂ) • |(0 : Fin 2)⟩
        + ((Real.sin (θ / 2) : ℝ) : ℂ) • |(1 : Fin 2)⟩ := by
  apply (EuclideanSpace.equiv (Fin 2) ℂ).injective
  ext i
  fin_cases i <;>
    simp [applyGate, ry, ket, Matrix.toEuclideanLin_apply, Matrix.mulVec,
      Fin.sum_univ_two, EuclideanSpace.single_apply]

/-- **Eigenvalue-to-angle map** (Eq. 44): `θ(c) = 2 arcsin(1/c)`. -/
noncomputable def thetaOf (c : ℝ) : ℝ := 2 * Real.arcsin (1 / c)

/-- For `c ≥ 1`, `sin(θ(c)/2) = 1/c`. -/
theorem sin_half_thetaOf {c : ℝ} (hc : 1 ≤ c) :
    Real.sin (thetaOf c / 2) = 1 / c := by
  have h1 : (1 : ℝ) / c ≤ 1 := by
    rw [div_le_one (by linarith : (0:ℝ) < c)]; exact hc
  have h2 : -(1 : ℝ) ≤ 1 / c := by
    have hpos : (0:ℝ) ≤ 1 / c := by apply div_nonneg <;> linarith
    linarith
  have hhalf : thetaOf c / 2 = Real.arcsin (1 / c) := by rw [thetaOf]; ring
  rw [hhalf, Real.sin_arcsin h2 h1]

/-- For `c ≥ 1`, `cos(θ(c)/2) = √(1 − 1/c²)`. -/
theorem cos_half_thetaOf {c : ℝ} (_hc : 1 ≤ c) :
    Real.cos (thetaOf c / 2) = Real.sqrt (1 - (1 / c) ^ 2) := by
  have hhalf : thetaOf c / 2 = Real.arcsin (1 / c) := by rw [thetaOf]; ring
  rw [hhalf, Real.cos_arcsin]

/-- The ancilla state after rotation by `θ(λ̃)` with constant `C = 1` (Eq. 22):
    `√(1 − 1/λ̃²)|0⟩ + (1/λ̃)|1⟩`. -/
noncomputable def ancillaRot (lt : ℝ) : QState 2 :=
  ((Real.sqrt (1 - (1 / lt) ^ 2) : ℝ) : ℂ) • |(0 : Fin 2)⟩
    + ((1 / lt : ℝ) : ℂ) • |(1 : Fin 2)⟩

/-- **The rotation realizes the ancilla amplitudes** (Eq. 22, 43): for `λ̃ ≥ 1`,
    `RY(θ(λ̃))|0⟩ = ancillaRot λ̃`, i.e. the `|1⟩`-amplitude is exactly `1/λ̃`. -/
theorem ancilla_amplitude {lt : ℝ} (hlt : 1 ≤ lt) :
    applyGate (ry (thetaOf lt)) (|(0 : Fin 2)⟩) = ancillaRot lt := by
  rw [ry_apply_zero, ancillaRot, sin_half_thetaOf hlt, cos_half_thetaOf hlt]

/-- **[Lem-amplitude-bound] The ancilla state is a unit vector** (Eq. 22): the
    coefficients satisfy `(1 − 1/λ̃²) + (1/λ̃)² = 1`, requiring `λ̃ ≥ 1` (so that
    `C = 1 ≤ λ̃`, maximizing `Pr(|1⟩)`). -/
theorem ancillaRot_normalized {lt : ℝ} (hlt : 1 ≤ lt) :
    IsNormalized (ancillaRot lt) := by
  have hnn : (0 : ℝ) ≤ 1 - (1 / lt) ^ 2 := by
    have : (1 / lt) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, div_le_one (by positivity)]
      nlinarith [hlt]
    linarith
  -- components of the ancilla state
  have h0 : (ancillaRot lt) 0 = ((Real.sqrt (1 - (1 / lt) ^ 2) : ℝ) : ℂ) := by
    simp [ancillaRot, ket, EuclideanSpace.single_apply]
  have h1 : (ancillaRot lt) 1 = ((1 / lt : ℝ) : ℂ) := by
    simp [ancillaRot, ket, EuclideanSpace.single_apply]
  -- ‖x‖ = √(∑ ‖xᵢ‖²) = √((1 − 1/λ̃²) + 1/λ̃²) = √1 = 1
  have hsum : ∑ i : Fin 2, ‖(ancillaRot lt) i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two, h0, h1, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hnn]
    ring
  rw [IsNormalized, EuclideanSpace.norm_eq, hsum, Real.sqrt_one]

/-! ### Stage Ψ₅ : ancilla loaded with `1/λ̃ⱼ` (Eq. 22) -/

namespace QPEData

variable (D : QPEData N)

/-- **Ψ₅** (Eq. 22): conditioned on the clock value `λ̃ⱼ`, the ancilla is rotated
    so its `|1⟩` amplitude is `1/λ̃ⱼ` in each eigen-branch. -/
noncomputable def psi5 : Joint N D.n :=
  ∑ j, (D.bCoeff j) •
    jointState (D.spectral.eigenvector j) (basisEncode (D.enc j))
      (ancillaRot ((D.enc j).val : ℝ))

end QPEData

end HHL
