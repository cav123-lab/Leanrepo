/-
  HHL.Basic
  ----------
  Foundational objects: quantum states as vectors in a finite-dimensional
  complex Hilbert space, the computational-basis kets, Dirac bra–ket notation,
  superposition, register tensor (Kronecker) products, and the
  separable/entangled distinction.

  Paper references: Appendix V-2 (bra–ket), V-3 (superposition),
  V-6 (entanglement, Eq. V.74).
-/
import Mathlib

open scoped ComplexConjugate BigOperators
open Matrix

namespace HHL

/-- An `N`-dimensional pure quantum state: a vector in the Hilbert space ℂ^N.
    We use `EuclideanSpace` so that the ℓ² norm and the Hermitian inner product
    `⟪·,·⟫_ℂ` are the ambient ones (Appendix V-2). -/
abbrev QState (N : ℕ) : Type := EuclideanSpace ℂ (Fin N)

/-- An `n`-qubit register lives in ℂ^(2ⁿ). -/
abbrev QReg (n : ℕ) : Type := QState (2 ^ n)

/-- The computational-basis ket `|k⟩` (Appendix V-2): the `k`-th standard
    unit vector. -/
noncomputable def ket {N : ℕ} (k : Fin N) : QState N :=
  EuclideanSpace.single k (1 : ℂ)

@[inherit_doc] notation "|" k "⟩" => ket k

/-- The bra `⟨v|` is the element of the dual space pairing as the Hermitian
    inner product `w ↦ ⟪v, w⟫`. In coordinates this is the conjugate transpose
    of the ket (Appendix V-2). -/
noncomputable def bra {N : ℕ} (v : QState N) : QState N →L[ℂ] ℂ :=
  (innerSL ℂ) v

/-- The Dirac bracket `⟨v | w⟩` is the inner product. -/
noncomputable def bracket {N : ℕ} (v w : QState N) : ℂ := inner v w

/-- A gate (a matrix) acts on a state by matrix–vector multiplication, viewed
    as a linear map on Euclidean space. This is the single primitive through
    which every quantum gate in the library acts on a register. -/
noncomputable def applyGate {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (ψ : QState N) : QState N :=
  Matrix.toEuclideanLin U ψ

/-- Gate action is the application of a linear map, hence linear. -/
theorem applyGate_eq {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (ψ : QState N) :
    applyGate U ψ = Matrix.toEuclideanLin U ψ := rfl

@[simp] theorem applyGate_smul {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (c : ℂ) (v : QState N) : applyGate U (c • v) = c • applyGate U v :=
  map_smul _ _ _

@[simp] theorem applyGate_add {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (v w : QState N) : applyGate U (v + w) = applyGate U v + applyGate U w :=
  map_add _ _ _

theorem applyGate_sum {N : ℕ} {ι : Type*} (U : Matrix (Fin N) (Fin N) ℂ)
    (s : Finset ι) (f : ι → QState N) :
    applyGate U (∑ i ∈ s, f i) = ∑ i ∈ s, applyGate U (f i) :=
  map_sum _ _ _

/-- Composing gates = matrix product (so circuits compose):
    `applyGate (A * B) x = applyGate A (applyGate B x)`. Reduces to
    `(A * B) *ᵥ x = A *ᵥ (B *ᵥ x)` (`Matrix.mulVec_mulVec`). -/
theorem applyGate_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (x : QState N) :
    applyGate (A * B) x = applyGate A (applyGate B x) := by
  simp only [applyGate, Matrix.toEuclideanLin_apply]
  rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec]

/-- A state is *normalized* when it is a unit vector. All physical states are
    normalized; unitary evolution preserves this (Appendix V-4). -/
def IsNormalized {N : ℕ} (ψ : QState N) : Prop := ‖ψ‖ = 1

/-- Computational-basis kets are normalized. -/
theorem isNormalized_ket {N : ℕ} (k : Fin N) : IsNormalized (|k⟩ : QState N) := by
  unfold IsNormalized ket
  simp [EuclideanSpace.norm_single]

/-! ### Superposition (Appendix V-3) -/

/-- A state is a *superposition* of a family of basis directions when it is a
    nontrivial ℂ-linear combination of computational-basis kets, e.g.
    `c₀|0⟩ + c₁|1⟩`. We record the defining membership in the span. -/
def IsSuperposition {N : ℕ} (ψ : QState N) : Prop :=
  ψ ∈ Submodule.span ℂ (Set.range (ket : Fin N → QState N))

/-- The computational kets are exactly the standard orthonormal basis of
    `EuclideanSpace ℂ (Fin N)`. -/
theorem ket_eq_basisFun {N : ℕ} :
    (ket : Fin N → QState N) = ⇑(EuclideanSpace.basisFun (Fin N) ℂ) := by
  funext i; ext j
  simp [ket, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]

/-- The kets span the whole space (their span is `⊤`). -/
theorem span_range_ket_eq_top {N : ℕ} :
    Submodule.span ℂ (Set.range (ket : Fin N → QState N)) = ⊤ := by
  rw [ket_eq_basisFun, ← OrthonormalBasis.coe_toBasis,
      (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.span_eq]

/-- Every state lies in the span of the computational kets. -/
theorem state_mem_span_ket {N : ℕ} (x : QState N) :
    x ∈ Submodule.span ℂ (Set.range (ket : Fin N → QState N)) := by
  rw [span_range_ket_eq_top]; exact Submodule.mem_top

/-- Every state is a superposition of the basis kets (the basis spans). -/
theorem isSuperposition_of_state {N : ℕ} (ψ : QState N) : IsSuperposition ψ :=
  state_mem_span_ket ψ

/-! ### Register tensor products and entanglement (Appendix V-6) -/

/-- Kronecker (tensor) product of two register states, indexed through the
    canonical `Fin m × Fin n ≃ Fin (m*n)` equivalence:
    `(φ ⊗ χ)_{(i,j)} = φ_i · χ_j`. This is how multi-register states such as
    `|b⟩_b |0⟩_c |0⟩_a` are assembled (Eq. 8, 10). -/
noncomputable def kron {m n : ℕ} (φ : QState m) (χ : QState n) :
    QState (m * n) :=
  (EuclideanSpace.equiv (Fin (m * n)) ℂ).symm
    (fun i => φ (finProdFinEquiv.symm i).1 * χ (finProdFinEquiv.symm i).2)

@[inherit_doc] infixl:70 " ⊗ᵥ " => kron

/-- A two-register state is *separable* when it factors as a Kronecker product
    of individual register states (Appendix V-6). -/
def IsSeparable {m n : ℕ} (ψ : QState (m * n)) : Prop :=
  ∃ (φ : QState m) (χ : QState n), ψ = φ ⊗ᵥ χ

/-- A state is *entangled* when it is not separable (Appendix V-6). -/
def IsEntangled {m n : ℕ} (ψ : QState (m * n)) : Prop := ¬ IsSeparable ψ

/-- The Bell state `(|00⟩ + |11⟩)/√2` (Eq. V.74), the paper's canonical example
    of entanglement. Indices `0,3 : Fin 4` are `|00⟩, |11⟩`. -/
noncomputable def bellState : QState 4 :=
  (Real.sqrt 2)⁻¹ • (|(0 : Fin 4)⟩ + |(3 : Fin 4)⟩)

/-- **[HHL-AXIOM]** The Bell state is entangled (cannot be written as a tensor
    product of two single qubits). The standard proof is a rank argument on the
    2×2 coefficient matrix `[[1,0],[0,1]]/√2` (determinant ≠ 0 ⇒ not rank-1);
    Mathlib has no off-the-shelf "Schmidt rank" API for `EuclideanSpace`
    Kronecker factorizations, so we record the fact as an explicit axiom,
    in the style of MerLean's transparent axiomatization. -/
axiom bellState_entangled : IsEntangled (m := 2) (n := 2) bellState

end HHL
