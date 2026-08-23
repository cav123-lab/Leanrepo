/-
  HHLPort.Encoding
  ----------------
  Hamiltonian encoding `U = e^{iAt}`, and the spectral mapping that lets phase
  estimation read an eigenvalue.

  Source: `HHL-Lean/HHL/Encoding.lean`.

  **These two results are the reason the port is worth doing.** Neither is in
  Mathlib, and neither appears in Lean-QuantumAlg's published theorem index:

  * `applyVec_exp_eigvec` — `M u = μ u ⟹ e^M u = e^μ u`, general;
  * `hamiltonianUnitary_mem_unitaryGroup` — `e^{iAt}` is unitary for Hermitian `A`.

  Both were axioms in the source project for its whole life, recorded as blocked
  on a "Mathlib matrix-exp instance diamond". There is no diamond: Mathlib
  registers no *canonical* matrix norm, and v4.31 exposes the choice as a scoped
  instance namespace. One `open scoped` line and both fall out.
-/

module

public import QuantumAlg.Core
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace HHLPort

open QuantumAlg

/-! **Choosing a matrix norm.** Mathlib provides no canonical norm on matrices —
    `linftyOp`, `frobenius` and the elementwise sup norm are all reasonable and
    none is a global instance. v4.31 exposes the `l∞`-operator choice as the
    scoped namespace `Matrix.Norms.Operator`.

    ⚠ **Open it per-declaration, not file-wide.** With it open, the `*` in
    `NormedSpace.exp_add_of_commute` elaborates through the normed ring while
    the `*` in a goal from `Matrix.mem_unitaryGroup_iff` comes from
    `Matrix.instMul` — they print identically and `rw` fails to match. *This is
    the real content of the "instance diamond" the source project recorded.*
    Mathlib's own answer is `Matrix.exp_add_of_commute`, which is stated in
    matrix multiplication and hides the norm inside its proof. -/

variable {n : ℕ}

/-- **Hamiltonian encoding** (Eq. 17): a Hermitian `A` is encoded as the unitary
    `U = e^{iAt}` for evolution time `t`. -/
noncomputable def hamiltonianUnitary (A : HilbertOperator (Qubits n)) (t : ℝ) :
    HilbertOperator (Qubits n) :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • A)

/-- **`e^{iAt}` is unitary** when `A` is Hermitian (Eq. 17).

    The generator `M = iAt` is skew-Hermitian, so `Mᴴ = −M`, hence
    `(e^M)ᴴ = e^{Mᴴ} = e^{−M}` and `e^{M}e^{−M} = e^{M−M} = e^0 = 1`. -/
theorem hamiltonianUnitary_mem_unitaryGroup {A : HilbertOperator (Qubits n)}
    (hA : A.IsHermitian) (t : ℝ) :
    hamiltonianUnitary A t ∈ Matrix.unitaryGroup (Qubits n).Index ℂ := by
  set M := (Complex.I * (t : ℂ)) • A with hMdef
  have hstar : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [Complex.conj_I]
  have hMH : M.conjTranspose = -M := by
    rw [hMdef, Matrix.conjTranspose_smul, hA.eq, hstar, neg_smul]
  have hconj : (hamiltonianUnitary A t).conjTranspose = NormedSpace.exp (-M) := by
    rw [hamiltonianUnitary, ← hMdef, ← Matrix.exp_conjTranspose, hMH]
  have hcomm : Commute M (-M) := (Commute.refl M).neg_right
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hconj,
    hamiltonianUnitary, ← hMdef, ← Matrix.exp_add_of_commute M (-M) hcomm,
    add_neg_cancel, NormedSpace.exp_zero]

/-- `M u = μ u` implies `M^k u = μ^k u`. -/
private theorem pow_apply_eig {M : HilbertOperator (Qubits n)} {μ : ℂ}
    {u : StateVector (Qubits n)} (h : HilbertOperator.applyVec M u = μ • u) :
    ∀ k : ℕ, HilbertOperator.applyVec (M ^ k) u = μ ^ k • u := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hM : (M : HilbertOperator (Qubits n)) ^ (k + 1) = M * M ^ k := pow_succ' M k
      rw [hM, HilbertOperator.mul_applyVec, ih, HilbertOperator.applyVec_smul, h,
        smul_smul, pow_succ]

/-- `M ↦ M u` as a **continuous** linear map — continuity is automatic, since the
    space of matrices is finite-dimensional. This is what lets the action pass
    through the exponential series. -/
private noncomputable def applyCLM (u : StateVector (Qubits n)) :
    HilbertOperator (Qubits n) →L[ℂ] StateVector (Qubits n) :=
  let L : HilbertOperator (Qubits n) →ₗ[ℂ] StateVector (Qubits n) :=
    { toFun := fun M => HilbertOperator.applyVec M u
      map_add' := fun A B => HilbertOperator.add_applyVec A B u
      map_smul' := fun c A => HilbertOperator.smul_applyVec c A u }
  ⟨L, L.continuous_of_finiteDimensional⟩

set_option maxHeartbeats 1000000 in
open scoped Matrix.Norms.Operator in
/-- **Spectral mapping for the matrix exponential**: `M u = μ u ⟹ e^M u = e^μ u`.

    Apply the continuous map `M ↦ M u` to the series `Σ (k!)⁻¹Mᵏ`; each term
    contributes `(k!)⁻¹μᵏ u`, and the scalar series is `e^μ`. -/
theorem applyVec_exp_eigvec {M : HilbertOperator (Qubits n)} {μ : ℂ}
    {u : StateVector (Qubits n)} (h : HilbertOperator.applyVec M u = μ • u) :
    HilbertOperator.applyVec (NormedSpace.exp M) u = Complex.exp μ • u := by
  have hsumM : Summable (fun k : ℕ => ((Nat.factorial k : ℂ))⁻¹ • M ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) M
  have hsumμ' : Summable (fun k : ℕ => ((Nat.factorial k : ℂ))⁻¹ • μ ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) μ
  have hsumμ : Summable (fun k : ℕ => ((Nat.factorial k : ℂ))⁻¹ * μ ^ k) := by
    simpa only [smul_eq_mul] using hsumμ'
  have hexpμ : Complex.exp μ = ∑' k : ℕ, ((Nat.factorial k : ℂ))⁻¹ * μ ^ k := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simp only [smul_eq_mul]
  have hstep : HilbertOperator.applyVec (NormedSpace.exp M) u
      = ∑' k : ℕ, HilbertOperator.applyVec (((Nat.factorial k : ℂ))⁻¹ • M ^ k) u := by
    show applyCLM u (NormedSpace.exp M) = _
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact ContinuousLinearMap.map_tsum _ hsumM
  rw [hstep]
  have hterm : ∀ k : ℕ,
      HilbertOperator.applyVec (((Nat.factorial k : ℂ))⁻¹ • M ^ k) u
        = (((Nat.factorial k : ℂ))⁻¹ * μ ^ k) • u := by
    intro k
    rw [HilbertOperator.smul_applyVec, pow_apply_eig h, smul_smul]
  rw [tsum_congr hterm, hsumμ.tsum_smul_const u, hexpμ]

/-- **Spectral mapping for `e^{iAt}`** (Eq. 18): if `A uⱼ = λⱼ uⱼ` then
    `e^{iAt} uⱼ = e^{iλⱼt} uⱼ`. This is what lets QPE read the eigenvalue. -/
theorem exp_apply_eigvec {A : HilbertOperator (Qubits n)} {lam : ℝ}
    {u : StateVector (Qubits n)}
    (h : HilbertOperator.applyVec A u = (lam : ℂ) • u) (t : ℝ) :
    HilbertOperator.applyVec (hamiltonianUnitary A t) u
      = Complex.exp (Complex.I * lam * t) • u := by
  have hM : HilbertOperator.applyVec ((Complex.I * (t : ℂ)) • A) u
      = (Complex.I * lam * t) • u := by
    rw [HilbertOperator.smul_applyVec, h, smul_smul]
    congr 1
    ring
  rw [hamiltonianUnitary, applyVec_exp_eigvec hM]

end HHLPort
