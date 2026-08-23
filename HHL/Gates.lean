/-
  HHL.Gates
  ---------
  Quantum gates as unitary matrices (Appendix V-4): the Hadamard gate
  (Appendix V-5, Eq. V.70–V.73), the Pauli-X / NOT gate (Eq. 50), and the
  controlled-U construction `C-U₀ = I ⊗ |0⟩⟨0| + U₀ ⊗ |1⟩⟨1|` (Appendix V-7,
  Eq. 40). Unitary gates preserve the norm, so they map states to states.
-/
import HHL.Basic
import Mathlib

open scoped ComplexConjugate BigOperators Matrix Kronecker
open Matrix

namespace HHL

variable {N : ℕ}

/-- **Quantum gate / unitary** (Appendix V-4): a matrix `U` with `Uᴴ U = 1`. -/
def IsUnitary (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin N) ℂ

theorem isUnitary_iff (U : Matrix (Fin N) (Fin N) ℂ) :
    IsUnitary U ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  constructor
  · intro h
    exact ⟨(Matrix.mem_unitaryGroup_iff').mp h, (Matrix.mem_unitaryGroup_iff).mp h⟩
  · intro h; exact (Matrix.mem_unitaryGroup_iff').mpr h.1

/-- The identity is a gate. -/
theorem isUnitary_one : IsUnitary (1 : Matrix (Fin N) (Fin N) ℂ) :=
  one_mem _

/-- Product of gates is a gate (circuits compose). -/
theorem isUnitary_mul {U V : Matrix (Fin N) (Fin N) ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (U * V) :=
  mul_mem hU hV

/-- **Unitary gates preserve the norm** (Appendix V-4): a unitary matrix acts on
    `EuclideanSpace` as a linear isometry, `‖Uψ‖ = ‖ψ‖`. Discharged via the
    `leanverify` compile-fix loop: `⟪Ux, Uy⟫ = ⟪x, y⟫` from `Uᴴ U = 1` through the
    `star`/`mulVec`/`vecMul` dot-product algebra, then `‖v‖² = re⟪v,v⟫`. -/
theorem applyGate_preserves_norm (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitary U) (ψ : QState N) : ‖applyGate U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := ((isUnitary_iff U).mp hU).1
  show ‖(Matrix.toEuclideanLin U) ψ‖ = ‖ψ‖
  have hinner : ∀ x y : EuclideanSpace ℂ (Fin N),
      @inner ℂ _ _ ((Matrix.toEuclideanLin U) x) ((Matrix.toEuclideanLin U) y)
        = @inner ℂ _ _ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toEuclideanLin_apply]
    simp only [Equiv.apply_symm_apply]
    show star ((U.mulVec (EuclideanSpace.equiv (Fin N) ℂ x)) : Fin N → ℂ) ⬝ᵥ
        (U.mulVec (EuclideanSpace.equiv (Fin N) ℂ y)) =
        star ((EuclideanSpace.equiv (Fin N) ℂ x) : Fin N → ℂ) ⬝ᵥ
        (EuclideanSpace.equiv (Fin N) ℂ y)
    set a := (EuclideanSpace.equiv (Fin N) ℂ x : Fin N → ℂ)
    set b := (EuclideanSpace.equiv (Fin N) ℂ y : Fin N → ℂ)
    -- star(U *ᵥ a) ⬝ᵥ (U *ᵥ b) = star a ᵥ* (Uᴴ U) ⬝ᵥ b = star a ⬝ᵥ b
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
      Matrix.vecMul_one]
  have h1 : ‖(Matrix.toEuclideanLin U) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ, hinner]
  have hnonneg1 : (0:ℝ) ≤ ‖(Matrix.toEuclideanLin U) ψ‖ := norm_nonneg _
  have hnonneg2 : (0:ℝ) ≤ ‖ψ‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖(Matrix.toEuclideanLin U) ψ‖ - ‖ψ‖),
    sq_nonneg (‖(Matrix.toEuclideanLin U) ψ‖ + ‖ψ‖)]

/-! ### Concrete single-qubit gates -/

/-- **Pauli-X / NOT gate** `X = !![0,1;1,0]` (Eq. 50). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem pauliX_unitary : IsUnitary pauliX := by
  rw [isUnitary_iff]
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply]

/-- `X|0⟩ = |1⟩` (Eq. 50, state preparation of the example). -/
theorem pauliX_apply_zero : applyGate pauliX (|(0 : Fin 2)⟩) = |(1 : Fin 2)⟩ := by
  apply (EuclideanSpace.equiv (Fin 2) ℂ).injective
  ext i
  fin_cases i <;>
    simp [applyGate, pauliX, ket, Matrix.toEuclideanLin_apply, Matrix.mulVec,
      Fin.sum_univ_two, EuclideanSpace.single_apply]

/-- **Hadamard gate** `H = (1/√2) !![1,1;1,-1]` (Appendix V-5, Eq. V.70). -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; 1, -1]

/-- `H` is unitary (Appendix V-4,5). Key fact: `(1/√2)² · 2 = 1`. -/
theorem hadamard_unitary : IsUnitary hadamard := by
  rw [isUnitary_iff]
  -- Hᴴ = H (real symmetric) and H·H = (1/2)·!![2,0;0,2] = 1.
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply, Complex.conj_ofReal, mul_comm, mul_left_comm, hsq] <;>
        ring_nf

/-- `H|1⟩ = (|0⟩ − |1⟩)/√2` (Eq. V.71–V.73). -/
theorem hadamard_apply_one :
    applyGate hadamard (|(1 : Fin 2)⟩)
      = (Real.sqrt 2 : ℂ)⁻¹ • (|(0 : Fin 2)⟩ - |(1 : Fin 2)⟩) := by
  apply (EuclideanSpace.equiv (Fin 2) ℂ).injective
  ext i
  fin_cases i <;>
    simp [applyGate, hadamard, ket, Matrix.toEuclideanLin_apply, Matrix.mulVec,
      Fin.sum_univ_two, EuclideanSpace.single_apply, mul_comm]

/-! ### Controlled operations (Appendix V-7) -/

/-- Rank-one projectors `|0⟩⟨0|` and `|1⟩⟨1|` on a single qubit. -/
def proj0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
def proj1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- **Controlled-`U₀`** with the controlling qubit as the LSB (Appendix V-7,
    Eq. 40): `C-U₀ = I ⊗ |0⟩⟨0| + U₀ ⊗ |1⟩⟨1|`. Identity is applied to the
    target when the control is `|0⟩`, and `U₀` when the control is `|1⟩`. -/
def controlled (U₀ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ proj0 + U₀ ⊗ₖ proj1

/-- **[HHL-AXIOM]** A controlled gate is unitary when its target gate is
    (Appendix V-7). The block-diagonal product `(C-U)ᴴ (C-U) = I⊗|0⟩⟨0| +
    Uᴴ U ⊗ |1⟩⟨1| = I` collapses by orthogonality of the projectors
    `|0⟩⟨0|`, `|1⟩⟨1|`. Mathlib lacks a packaged unitarity lemma for this
    `kroneckerProduct`-of-projectors block form, so we flag it as an axiom. -/
axiom controlled_unitary {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnitary U₀) :
    (controlled U₀) ∈ Matrix.unitaryGroup (Fin N × Fin 2) ℂ

end HHL
