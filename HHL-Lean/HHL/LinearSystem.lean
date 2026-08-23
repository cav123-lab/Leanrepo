/-
  HHL.LinearSystem
  ----------------
  The Linear System Problem (Eq. 1–2), the inverse in the eigenbasis
  (Eq. 3, text), the eigenbasis expansion of `b` (Eq. 4), the closed-form
  solution `x = A⁻¹b = Σⱼ λⱼ⁻¹ bⱼ |uⱼ⟩` (Eq. 5), and the normalization
  conditions (Eq. 6–7).
-/
import HHL.Hermitian
import HHL.Encoding

open scoped ComplexConjugate BigOperators
open Matrix

namespace HHL

variable {N : ℕ}

/-- **Linear System Problem** (Eq. 1): a Hermitian matrix `A` and a target
    vector `b`; solve `A x = b`, i.e. `x = A⁻¹ b` (Eq. 2). -/
structure LSP (N : ℕ) where
  /-- The system matrix. -/
  A : Matrix (Fin N) (Fin N) ℂ
  /-- `A` is Hermitian (Appendix V-1; the paper's standing assumption). -/
  hHerm : A.IsHermitian
  /-- The right-hand side, a unit vector (amplitude-encoded, Eq. 6). -/
  b : QState N
  /-- `b` is normalized (Eq. 6). -/
  hb : IsNormalized b

namespace LSP

/-- `x` solves the system when `A x = b`. -/
def IsSolution (P : LSP N) (x : QState N) : Prop := applyGate P.A x = P.b

/-- Spectral data of the system matrix (from the spectral-theorem axiom). -/
noncomputable def spectral (P : LSP N) : SpectralData P.A :=
  spectral_decomposition P.hHerm

/-- The eigenbasis coefficient `bⱼ = ⟨uⱼ | b⟩` (Eq. 4). -/
noncomputable def bCoeff (P : LSP N) (j : Fin N) : ℂ :=
  inner (P.spectral.eigenvector j) P.b

/-- **Eigenbasis expansion of `b`** (Eq. 4): `|b⟩ = Σⱼ bⱼ |uⱼ⟩`. -/
theorem b_expansion (P : LSP N) :
    P.b = ∑ j, (P.bCoeff j) • P.spectral.eigenvector j :=
  P.spectral.complete P.b

/-- **Closed-form solution** (Eq. 5): `|x⟩ = Σⱼ λⱼ⁻¹ bⱼ |uⱼ⟩`. -/
noncomputable def eigenSolution (P : LSP N) : QState N :=
  ∑ j, ((P.spectral.eigenvalue j : ℂ)⁻¹ * P.bCoeff j) • P.spectral.eigenvector j

end LSP

/-- **The eigenbasis formula solves the LSP** (Eq. 2 & 5): if every eigenvalue is
    nonzero (so `A` is invertible) then `A · (Σⱼ λⱼ⁻¹ bⱼ uⱼ) = b`.

    `A (Σ λⱼ⁻¹ bⱼ uⱼ) = Σ λⱼ⁻¹ bⱼ (A uⱼ) = Σ λⱼ⁻¹ bⱼ λⱼ uⱼ = Σ bⱼ uⱼ = b`. -/
theorem solution_eigenbasis (P : LSP N)
    (hlam : ∀ j, P.spectral.eigenvalue j ≠ 0) :
    P.IsSolution P.eigenSolution := by
  unfold LSP.IsSolution LSP.eigenSolution
  rw [applyGate_sum]
  have hstep : ∀ j,
      applyGate P.A (((P.spectral.eigenvalue j : ℂ)⁻¹ * P.bCoeff j) •
        P.spectral.eigenvector j)
        = (P.bCoeff j) • P.spectral.eigenvector j := by
    intro j
    rw [applyGate_smul, P.spectral.apply_eigvec, smul_smul]
    have hne : (P.spectral.eigenvalue j : ℂ) ≠ 0 := by
      exact_mod_cast hlam j
    congr 1
    rw [mul_right_comm, inv_mul_cancel₀ hne, one_mul]
  rw [Finset.sum_congr rfl (fun j _ => hstep j)]
  exact (P.b_expansion).symm

/-- **Inverse in the eigenbasis** (Eq. 3, text): the action of `A⁻¹` on an
    eigenvector is `λⱼ⁻¹`-scaling. This is the operational content of
    `A⁻¹ = Σᵢ λᵢ⁻¹ |uᵢ⟩⟨uᵢ|` used by the algorithm. -/
theorem inverse_spectral (P : LSP N) (j : Fin N)
    (hlam : P.spectral.eigenvalue j ≠ 0) :
    applyGate P.A (((P.spectral.eigenvalue j : ℂ)⁻¹) • P.spectral.eigenvector j)
      = P.spectral.eigenvector j := by
  rw [applyGate_smul, P.spectral.apply_eigvec, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hlam : (P.spectral.eigenvalue j : ℂ) ≠ 0),
      one_smul]

/-! ### Normalization (Eq. 6–7) -/

/-- A solution candidate is normalized when it is a unit vector (Eq. 7). By
    Parseval over the orthonormal eigenbasis this is equivalent to
    `Σⱼ |λⱼ⁻¹ bⱼ|² = 1`. -/
def Normalized (v : QState N) : Prop := IsNormalized v

/-- **Parseval for a finite orthonormal family**: `‖∑ⱼ cⱼ • eⱼ‖² = ∑ⱼ ‖cⱼ‖²`.
    Discharged via the `leanverify` compile-fix loop (`Orthonormal.inner_sum` +
    `‖·‖² = re⟪·,·⟫` + `Complex.mul_conj`). -/
theorem parseval_orthonormal_smul_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : ℕ} {e : Fin M → E} (he : Orthonormal ℂ e) (c : Fin M → ℂ) :
    ‖∑ j, c j • e j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, he.inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj]
  simp [Complex.normSq_eq_abs, ← Complex.ofReal_pow]

/-- **The closed-form solution is nonzero** when `A` is nonsingular.

    If `x = 0` then `A·0 = 0 = b`, contradicting `‖b‖ = 1`. Needed because the
    final HHL state divides by `‖x‖`. -/
theorem eigenSolution_ne_zero (P : LSP N)
    (hlam : ∀ j, P.spectral.eigenvalue j ≠ 0) : P.eigenSolution ≠ 0 := by
  intro h
  have hsol : applyGate P.A P.eigenSolution = P.b := solution_eigenbasis P hlam
  have hz : applyGate P.A (0 : QState N) = 0 := by simp [applyGate]
  rw [h, hz] at hsol
  have hb : ‖P.b‖ = 1 := P.hb
  rw [← hsol, norm_zero] at hb
  exact zero_ne_one hb

/-- **Parseval for the solution** (Eq. 7): `‖x‖² = Σⱼ |λⱼ⁻¹ bⱼ|²`, since the
    eigenvectors are orthonormal — a direct instance of
    `parseval_orthonormal_smul_sum`. -/
theorem solution_normSq (P : LSP N) :
    ‖P.eigenSolution‖ ^ 2
      = ∑ j, ‖(P.spectral.eigenvalue j : ℂ)⁻¹ * P.bCoeff j‖ ^ 2 := by
  rw [LSP.eigenSolution]
  exact parseval_orthonormal_smul_sum P.spectral.orthonormal
    (fun j => (P.spectral.eigenvalue j : ℂ)⁻¹ * P.bCoeff j)

end HHL
