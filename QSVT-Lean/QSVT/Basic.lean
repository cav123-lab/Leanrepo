/-
  QSVT.Basic
  ----------
  The shared spine: quantum states as vectors in a finite-dimensional complex
  Hilbert space, gate action, and unitarity. Deliberately mirrors `HHL.Basic`
  from the sibling project, with one generalization: `IsUnitary` is stated for an
  arbitrary finite index type, because block-encodings index by `Fin 2 × Fin n`
  (flag qubit × system) rather than a flat `Fin N`.
-/
import Mathlib

open scoped ComplexConjugate BigOperators
open Matrix

namespace QSVT

/-- An `N`-dimensional pure quantum state: a vector in ℂ^N, with the ℓ² norm and
    Hermitian inner product inherited from `EuclideanSpace`. -/
abbrev QState (N : ℕ) : Type := EuclideanSpace ℂ (Fin N)

/-- An `n`-qubit register lives in ℂ^(2ⁿ). -/
abbrev QReg (n : ℕ) : Type := QState (2 ^ n)

/-- The computational-basis ket `|k⟩`. -/
noncomputable def ket {N : ℕ} (k : Fin N) : QState N :=
  EuclideanSpace.single k (1 : ℂ)

/-- **Unitary matrix**, over an arbitrary finite index type: `Uᴴ U = 1`.
    Generalized from `HHL.IsUnitary` so it applies to block-encoding matrices
    indexed by `Fin 2 × Fin n`. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup ι ℂ

theorem isUnitary_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) :
    IsUnitary U ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  constructor
  · intro h
    exact ⟨(Matrix.mem_unitaryGroup_iff').mp h, (Matrix.mem_unitaryGroup_iff).mp h⟩
  · intro h; exact (Matrix.mem_unitaryGroup_iff').mpr h.1

/-- The identity is unitary. -/
theorem isUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsUnitary (1 : Matrix ι ι ℂ) := one_mem _

/-- A product of unitaries is unitary — circuits compose. -/
theorem isUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := mul_mem hU hV

/-- A gate acts on a state by matrix–vector multiplication. -/
noncomputable def applyGate {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (ψ : QState N) : QState N :=
  Matrix.toEuclideanLin U ψ

@[simp] theorem applyGate_smul {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (c : ℂ) (v : QState N) : applyGate U (c • v) = c • applyGate U v :=
  map_smul _ _ _

@[simp] theorem applyGate_add {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (v w : QState N) : applyGate U (v + w) = applyGate U v + applyGate U w :=
  map_add _ _ _

/-- **Unitary gates preserve the norm.** Ported from the sibling HHL project,
    where this proof is already machine-checked. -/
theorem applyGate_preserves_norm {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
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
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
      Matrix.vecMul_one]
  have h1 : ‖(Matrix.toEuclideanLin U) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ, hinner]
  nlinarith [sq_nonneg (‖(Matrix.toEuclideanLin U) ψ‖ - ‖ψ‖),
    sq_nonneg (‖(Matrix.toEuclideanLin U) ψ‖ + ‖ψ‖),
    norm_nonneg ((Matrix.toEuclideanLin U) ψ), norm_nonneg ψ]

/-! ### Projectors and reflections (the geometric core of QSVT) -/

/-- An orthogonal projector: `Π² = Π` and `Πᴴ = Π`. -/
structure IsProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : Prop where
  idem : P * P = P
  herm : Pᴴ = P

/-- The reflection about a projector's image, `R = 2Π − I`. Written `P + P - 1`
    rather than `(2 : ℂ) • P - 1` so that the algebra stays inside the matrix
    *ring* — `noncomm_ring` and `abel` then handle it, with no scalar-action
    bookkeeping. QSVT is built entirely from products of such reflections. -/
def reflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : Matrix ι ι ℂ := P + P - 1

/-- **A reflection squares to the identity** — proved, no axiom.
    `(2Π−I)² = 4Π² − 4Π + I = I` using idempotence. -/
theorem reflection_involutive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) :
    reflection P * reflection P = 1 := by
  have hidem := hP.idem
  have hexp : (P + P - 1) * (P + P - 1)
      = P * P + P * P + P * P + P * P - P - P - P - P + 1 := by
    noncomm_ring
  simp only [reflection]
  rw [hexp, hidem]
  abel

/-- **A reflection is unitary** — proved. It is Hermitian and squares to `1`. -/
theorem reflection_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) : IsUnitary (reflection P) := by
  have hherm : (reflection P)ᴴ = reflection P := by
    simp only [reflection, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hP.herm]
  rw [isUnitary_iff, hherm]
  exact ⟨reflection_involutive hP, reflection_involutive hP⟩

end QSVT
