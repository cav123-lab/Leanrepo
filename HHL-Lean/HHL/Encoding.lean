/-
  HHL.Encoding
  ------------
  The three encoding schemes (Appendix V-9): basis encoding (Eq. V.80),
  amplitude encoding (Eq. V.81–V.82, used for `|b⟩`, Eq. 9), and Hamiltonian
  encoding `U = e^{iAt}` (Eq. 17). We prove that `e^{iAt}` is unitary when `A`
  is Hermitian, and record the spectral-mapping fact `U|uⱼ⟩ = e^{iλⱼt}|uⱼ⟩`
  (Eq. 18) as an axiom.
-/
import HHL.Basic
import HHL.Hermitian
import HHL.Gates
import Mathlib

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace HHL

variable {N : ℕ}

/-- **Basis encoding** (Appendix V-9, Eq. V.80): a classical number `k` is
    stored as the computational-basis ket `|k⟩`. -/
noncomputable def basisEncode (k : Fin N) : QState N := ket k

/-- **Amplitude encoding** (Appendix V-9, Eq. V.81–V.82): the (normalized)
    components of a vector become the amplitudes of a state. Since our states
    already live in `EuclideanSpace`, this is the identity on unit vectors;
    the hypothesis records the physical normalization requirement (Eq. 6). -/
def amplitudeEncode (v : QState N) (_hv : IsNormalized v) : QState N := v

theorem amplitudeEncode_normalized (v : QState N) (hv : IsNormalized v) :
    IsNormalized (amplitudeEncode v hv) := hv

/-! ### Hamiltonian encoding `U = e^{iAt}` (Eq. 17) -/

/-- **Hamiltonian encoding** (Appendix V-9, Eq. 17): a Hermitian matrix `A` is
    encoded as the unitary `U = exp(iAt)` for evolution time `t`. -/
noncomputable def hamiltonianUnitary (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp ℂ ((Complex.I * (t : ℂ)) • A)

/-! **Choosing a matrix norm.** Mathlib deliberately provides *no* canonical norm
    on matrices — `Matrix.normedAddCommGroup`, `frobenius…` and `linftyOp…` are
    all reasonable and none is registered as an instance. Lemmas like
    `expSeries_summable'` and `exp_add_of_commute` need one, so we fix the
    `l∞`-operator norm locally. The norm is used only to certify *summability*;
    the exponential's value does not depend on the choice.

    ⚠ **This corrects a recorded diagnosis.** Both axioms below were blamed on a
    "Mathlib matrix-exp instance diamond". There is no diamond: Mathlib says
    explicitly that no matrix norm is canonical and that an application should
    pick one with `attribute [local instance]`. The obstruction was a deliberate
    absence, and the fix is one line. Two axioms fell to it. -/
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpNormedAlgebra

/-- **`e^{iAt}` is unitary** when `A` is Hermitian (Eq. 17) — now a THEOREM.

    The generator `M = iAt` is skew-Hermitian, so `Mᴴ = −M`, hence
    `(e^M)ᴴ = e^{Mᴴ} = e^{−M}` and `e^{−M}e^{M} = e^{−M+M} = e^0 = 1`. -/
theorem hamiltonianUnitary_mem_unitaryGroup {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t : ℝ) : IsUnitary (hamiltonianUnitary A t) := by
  set M : Matrix (Fin N) (Fin N) ℂ := (Complex.I * (t : ℂ)) • A with hMdef
  have hstar : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [Complex.conj_I]
  have hMH : Mᴴ = -M := by
    rw [hMdef, Matrix.conjTranspose_smul, hA.eq, hstar, neg_smul]
  have hconj : (hamiltonianUnitary A t)ᴴ = NormedSpace.exp ℂ (-M) := by
    rw [hamiltonianUnitary, ← hMdef, ← Matrix.exp_conjTranspose, hMH]
  have hcomm : Commute (-M) M := (Commute.refl M).neg_left
  rw [isUnitary_iff, hconj, hamiltonianUnitary, ← hMdef]
  constructor
  · rw [← NormedSpace.exp_add_of_commute hcomm, neg_add_cancel, NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute hcomm.symm, add_neg_cancel, NormedSpace.exp_zero]

/-! ### Spectral mapping for the matrix exponential — PROVED

    `e^{M} u = e^{μ} u` when `M u = μ u`. This was an axiom, described as "the
    central analytic input that lets QPE read the eigenvalue". It is neither
    central nor an input: it is the exponential *series*, term by term. -/

/-- Gate action is additive in the **matrix**. -/
private theorem applyGate_add_mat (A B : Matrix (Fin N) (Fin N) ℂ) (u : QState N) :
    applyGate (A + B) u = applyGate A u + applyGate B u := by
  funext i
  show (Matrix.toEuclideanLin (A + B) u) i = _
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Gate action is homogeneous in the **matrix**. -/
private theorem applyGate_smul_mat (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (u : QState N) : applyGate (c • A) u = c • applyGate A u := by
  funext i
  show (Matrix.toEuclideanLin (c • A) u) i = _
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, mul_assoc, Finset.mul_sum]

/-- `M u = μ u` implies `M^n u = μ^n u`. -/
private theorem pow_apply_eig {M : Matrix (Fin N) (Fin N) ℂ} {μ : ℂ} {u : QState N}
    (h : applyGate M u = μ • u) : ∀ n : ℕ, applyGate (M ^ n) u = μ ^ n • u := by
  intro n
  induction n with
  | zero => simp [applyGate_one]
  | succ n ih =>
      have hM : (M : Matrix (Fin N) (Fin N) ℂ) ^ (n + 1) = M * M ^ n := pow_succ' M n
      rw [hM, applyGate_mul, ih, applyGate_smul, h, smul_smul, pow_succ]

/-- `M ↦ M u`, as a **continuous** linear map. Continuity is automatic: the
    space of matrices is finite-dimensional. -/
private noncomputable def applyCLM (u : QState N) :
    Matrix (Fin N) (Fin N) ℂ →L[ℂ] QState N :=
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] QState N :=
    { toFun := fun M => applyGate M u
      map_add' := fun A B => applyGate_add_mat A B u
      map_smul' := fun c A => applyGate_smul_mat c A u }
  ⟨L, L.continuous_of_finiteDimensional⟩

set_option maxHeartbeats 1000000 in
/-- **Spectral mapping for the matrix exponential — PROVED.**
    `M u = μ u  ⟹  e^M u = e^μ u`.

    Apply the (continuous, hence `tsum`-commuting) map `M ↦ M u` to the
    exponential series `Σ (n!)⁻¹ Mⁿ`; each term contributes `(n!)⁻¹ μⁿ u`, and
    the scalar series is `e^μ`. -/
theorem applyGate_exp_eigvec {M : Matrix (Fin N) (Fin N) ℂ} {μ : ℂ} {u : QState N}
    (h : applyGate M u = μ • u) :
    applyGate (NormedSpace.exp ℂ M) u = Complex.exp μ • u := by
  have hsumM : Summable (fun n : ℕ => ((Nat.factorial n : ℂ))⁻¹ • M ^ n) :=
    NormedSpace.expSeries_summable' M
  have hsumμ' : Summable (fun n : ℕ => ((Nat.factorial n : ℂ))⁻¹ • μ ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) μ
  have hsumμ : Summable (fun n : ℕ => ((Nat.factorial n : ℂ))⁻¹ * μ ^ n) := by
    simpa only [smul_eq_mul] using hsumμ'
  have hexpμ : Complex.exp μ = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹ * μ ^ n := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum]
    simp only [smul_eq_mul]
  have hstep : applyGate (NormedSpace.exp ℂ M) u
      = ∑' n : ℕ, applyGate (((Nat.factorial n : ℂ))⁻¹ • M ^ n) u := by
    show applyCLM u (NormedSpace.exp ℂ M) = _
    rw [NormedSpace.exp_eq_tsum]
    exact ContinuousLinearMap.map_tsum _ hsumM
  rw [hstep]
  have hterm : ∀ n : ℕ, applyGate (((Nat.factorial n : ℂ))⁻¹ • M ^ n) u
      = (((Nat.factorial n : ℂ))⁻¹ * μ ^ n) • u := by
    intro n
    rw [applyGate_smul_mat, pow_apply_eig h, smul_smul]
  rw [tsum_congr hterm, tsum_smul_const hsumμ u, hexpμ]

/-- **Spectral mapping for `e^{iAt}` (Eq. 18) — now a THEOREM.** -/
theorem exp_apply_eigvec {A : Matrix (Fin N) (Fin N) ℂ} {lam : ℝ} {u : QState N}
    (h : applyGate A u = (lam : ℂ) • u) (t : ℝ) :
    applyGate (hamiltonianUnitary A t) u = Complex.exp (Complex.I * lam * t) • u := by
  have hM : applyGate ((Complex.I * (t : ℂ)) • A) u
      = (Complex.I * lam * t) • u := by
    rw [applyGate_smul_mat, h, smul_smul]
    congr 1
    ring
  rw [hamiltonianUnitary, applyGate_exp_eigvec hM]

/-- Specialization to the spectral basis (Eq. 18): `U |uⱼ⟩ = e^{iλⱼt} |uⱼ⟩`. -/
theorem hamiltonianUnitary_apply_eigvec {A : Matrix (Fin N) (Fin N) ℂ}
    (sd : SpectralData A) (t : ℝ) (j : Fin N) :
    applyGate (hamiltonianUnitary A t) (sd.eigenvector j)
      = Complex.exp (Complex.I * (sd.eigenvalue j) * t) • sd.eigenvector j :=
  exp_apply_eigvec (sd.apply_eigvec j) t

end HHL
