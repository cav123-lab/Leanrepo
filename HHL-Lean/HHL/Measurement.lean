/-
  HHL.Measurement
  ---------------
  **Tier-E step 1: a semantics of projective measurement.**

  Until now this project modelled states (vectors) and gates (matrices) but had no
  notion of *measurement*. That forced the algorithm's measurement step to be an
  axiom of the shape "∃ some map sending Ψ₅ to Ψ₆" — which asserts almost nothing,
  since such a map trivially exists between any two states.

  This module supplies the missing vocabulary, and proves its basic laws:

    * `basisProj p` — the orthogonal projector onto the span of the basis states
      satisfying `p`;
    * `prob p ψ` — the Born-rule probability of outcome `p`;
    * `postMeasure p ψ` — the renormalized post-measurement state.

  Everything here is **proved, with no axiom**: the projector laws, the Born rule
  as a norm, conservation of total probability, idempotence of measurement, and
  normalization of the collapsed state. With these, the HHL ancilla measurement
  can be stated about a *named* projector rather than an anonymous one.
-/
import HHL.Basic
import Mathlib

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace HHL

variable {N : ℕ}

/-! ### 1. Coordinates of a gate action

    A small bridge lemma: applying a matrix to a state, read coordinatewise. -/

theorem applyGate_apply (U : Matrix (Fin N) (Fin N) ℂ) (ψ : QState N) (i : Fin N) :
    (applyGate U ψ) i = ∑ j, U i j * ψ j := by
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

/-- The squared norm of a state is the sum of its squared coordinate moduli. -/
theorem normSq_eq_sum (ψ : QState N) : ‖ψ‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]

/-! ### 2. The measurement projector -/

/-- **The projector onto the outcome `p`**: the orthogonal projection onto the
    span of the computational-basis states `|i⟩` with `p i`. It is diagonal, which
    makes every law below a finite computation. -/
def basisProj (p : Fin N → Prop) [DecidablePred p] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i => if p i then 1 else 0)

variable (p : Fin N → Prop) [DecidablePred p]

/-- **Idempotence: `P² = P`** — proved. Measuring the same thing twice changes
    nothing, the defining property of a projective measurement. -/
theorem basisProj_idem : basisProj p * basisProj p = basisProj p := by
  -- prove the diagonal *function* equality first; `congr` will not peel `diagonal`
  have hf : (fun i => (if p i then (1 : ℂ) else 0) * (if p i then (1 : ℂ) else 0))
      = fun i => if p i then (1 : ℂ) else 0 := by
    funext i; by_cases h : p i <;> simp [h]
  rw [basisProj, Matrix.diagonal_mul_diagonal, hf]

/-- **Self-adjointness: `Pᴴ = P`** — proved. The projection is orthogonal, not
    merely idempotent; this is what makes the Born rule a norm. -/
theorem basisProj_herm : (basisProj p)ᴴ = basisProj p := by
  have hg : (star fun i => (if p i then (1 : ℂ) else 0))
      = fun i => if p i then (1 : ℂ) else 0 := by
    funext i; by_cases h : p i <;> simp [h]
  rw [basisProj, Matrix.diagonal_conjTranspose, hg]

/-- Coordinates of the projected state: keep `ψ i` where `p i`, else zero. -/
theorem basisProj_apply (ψ : QState N) (i : Fin N) :
    (applyGate (basisProj p) ψ) i = if p i then ψ i else 0 := by
  rw [applyGate_apply]
  simp only [basisProj, Matrix.diagonal_apply]
  by_cases h : p i <;>
    simp [h, Finset.sum_ite_eq', Finset.mem_univ]

/-! ### 3. The Born rule -/

/-- **Born-rule probability** of outcome `p` in state `ψ`: `Σ_{p i} |ψ i|²`. -/
noncomputable def prob (ψ : QState N) : ℝ :=
  ∑ i : Fin N, if p i then ‖ψ i‖ ^ 2 else 0

/-- **The Born rule is the squared norm of the projection** — proved.
    `prob p ψ = ‖P ψ‖²`. This is the statement that measurement probabilities
    *are* geometry, not a separate postulate bolted on. -/
theorem prob_eq_normSq_proj (ψ : QState N) :
    prob p ψ = ‖applyGate (basisProj p) ψ‖ ^ 2 := by
  rw [normSq_eq_sum, prob]
  congr 1
  funext i
  rw [basisProj_apply]
  by_cases h : p i <;> simp [h]

/-- Probabilities are non-negative — proved. -/
theorem prob_nonneg (ψ : QState N) : 0 ≤ prob p ψ := by
  rw [prob]
  apply Finset.sum_nonneg
  intro i _
  by_cases h : p i
  · simp only [h, if_true]; positivity
  · simp [h]

/-- **Total probability is conserved** — proved: an outcome and its complement
    exhaust the squared norm. For a normalized state this is `P(p) + P(¬p) = 1`,
    i.e. the measurement outcomes form a genuine probability distribution. -/
theorem prob_add_compl (ψ : QState N) :
    prob p ψ + prob (fun i => ¬ p i) ψ = ‖ψ‖ ^ 2 := by
  rw [normSq_eq_sum, prob, prob, ← Finset.sum_add_distrib]
  congr 1
  funext i
  by_cases h : p i <;> simp [h]

/-- On a unit state the two outcomes have probabilities summing to `1` — proved. -/
theorem prob_add_compl_normalized {ψ : QState N} (hψ : IsNormalized ψ) :
    prob p ψ + prob (fun i => ¬ p i) ψ = 1 := by
  rw [prob_add_compl]
  rw [IsNormalized] at hψ
  rw [hψ]
  norm_num

/-! ### 4. Collapse -/

/-- **The post-measurement state**: project, then renormalize (Born's rule for
    the collapsed state). Defined for any `ψ`; meaningful when `prob p ψ ≠ 0`. -/
noncomputable def postMeasure (ψ : QState N) : QState N :=
  (Real.sqrt (prob p ψ) : ℂ)⁻¹ • applyGate (basisProj p) ψ

/-- **The collapsed state is a unit vector** — proved, whenever the outcome has
    nonzero probability. This is what makes post-selection well defined, and it
    is exactly the fact the old `measureAncillaOne` axiom had to assume. -/
theorem postMeasure_normalized {ψ : QState N} (h : 0 < prob p ψ) :
    IsNormalized (postMeasure p ψ) := by
  have hsq : 0 < Real.sqrt (prob p ψ) := Real.sqrt_pos.mpr h
  have hnorm : ‖applyGate (basisProj p) ψ‖ = Real.sqrt (prob p ψ) := by
    rw [prob_eq_normSq_proj, Real.sqrt_sq (norm_nonneg _)]
  rw [IsNormalized, postMeasure, norm_smul, hnorm]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq]
  exact inv_mul_cancel₀ (ne_of_gt hsq)

/-- **Measuring the collapsed state again gives the same outcome with certainty**
    — proved: the projector acts as the identity on its own image. This is the
    repeatability of projective measurement, and it is the property that makes
    "post-select on `|1⟩`, then continue" a legitimate operation. -/
theorem basisProj_idempotent_on_image (ψ : QState N) :
    applyGate (basisProj p) (applyGate (basisProj p) ψ)
      = applyGate (basisProj p) ψ := by
  rw [← applyGate_mul, basisProj_idem]

/-! ### 5. The HHL ancilla measurement, concretely

    The joint register is `(b ⊗ c) ⊗ a` with the ancilla last, so basis index `i`
    has ancilla bit `i % 2`. Post-selecting on `|1⟩` is therefore the outcome
    `i % 2 = 1` — a *named* projector, which is what the old axiom lacked. -/

/-- The ancilla-is-`|1⟩` outcome on a joint register. -/
def ancillaOne (M : ℕ) : Fin M → Prop := fun i => i.val % 2 = 1

instance (M : ℕ) : DecidablePred (ancillaOne M) := fun i => by
  unfold ancillaOne; infer_instance

/-- **The ancilla measurement is a genuine orthogonal projector** — proved.
    Together with `postMeasure_normalized`, this supplies concretely what
    `Algorithm.measureAncillaOne` previously had to assume: a real projector, and
    a normalized collapsed state. -/
theorem ancillaOne_isProjector (M : ℕ) :
    basisProj (ancillaOne M) * basisProj (ancillaOne M) = basisProj (ancillaOne M)
    ∧ (basisProj (ancillaOne M))ᴴ = basisProj (ancillaOne M) :=
  ⟨basisProj_idem _, basisProj_herm _⟩

/-! ### 6. Measuring the last tensor factor

    The joint register is `(b ⊗ c) ⊗ a`, so a basis index `i` splits as
    `(i / 2, i % 2)` with the ancilla bit last. These lemmas let the ancilla
    projector be pushed through a Kronecker product — the computational content
    needed to turn `measureAncillaOne` into a theorem. -/

section Tensor

variable {m : ℕ}

-- (`kron_apply` now lives in `HHL.Basic`, where `bellState_entangled` needs it.)

/-- The second component of the index split is the ancilla bit `i % 2`. -/
theorem ancilla_component (i : Fin (m * 2)) :
    ((finProdFinEquiv.symm i).2 : ℕ) = i.val % 2 := by
  simp [finProdFinEquiv]

/-- **Projecting a `|1⟩`-ancilla branch leaves it unchanged** — proved. -/
theorem proj_kron_ket_one (φ : QState m) :
    applyGate (basisProj (ancillaOne (m * 2))) (φ ⊗ᵥ (ket (1 : Fin 2)))
      = φ ⊗ᵥ (ket (1 : Fin 2)) := by
  funext i
  rw [basisProj_apply]
  by_cases h : ancillaOne (m * 2) i
  · simp [h]
  · -- ancilla bit is 0, so the `|1⟩` factor already vanishes there
    have h2 : ((finProdFinEquiv.symm i).2 : ℕ) ≠ 1 := by
      rw [ancilla_component]; exact h
    have hne : (finProdFinEquiv.symm i).2 ≠ (1 : Fin 2) := by
      intro hEq; apply h2; rw [hEq]; simp
    simp only [h, if_false]
    rw [kron_apply, ket, EuclideanSpace.single_apply, if_neg hne]
    ring

/-- **Projecting a `|0⟩`-ancilla branch annihilates it** — proved. -/
theorem proj_kron_ket_zero (φ : QState m) :
    applyGate (basisProj (ancillaOne (m * 2))) (φ ⊗ᵥ (ket (0 : Fin 2))) = 0 := by
  funext i
  rw [basisProj_apply]
  by_cases h : ancillaOne (m * 2) i
  · -- ancilla bit is 1, so the `|0⟩` factor vanishes there
    have h2 : ((finProdFinEquiv.symm i).2 : ℕ) = 1 := by
      rw [ancilla_component]; exact h
    have hne : (finProdFinEquiv.symm i).2 ≠ (0 : Fin 2) := by
      intro hEq; rw [hEq] at h2; simp at h2
    simp only [h, if_true]
    rw [kron_apply, ket, EuclideanSpace.single_apply, if_neg hne]
    simp
  · simp [h]

/-- Kronecker product is additive in its second argument. -/
theorem kron_add_right (φ : QState m) (a b : QState 2) :
    φ ⊗ᵥ (a + b) = φ ⊗ᵥ a + φ ⊗ᵥ b := by
  funext i
  simp only [kron_apply]
  show _ = (φ ⊗ᵥ a) i + (φ ⊗ᵥ b) i
  rw [kron_apply, kron_apply]
  show φ _ * (a _ + b _) = _
  ring

/-- Kronecker product is homogeneous in its second argument. -/
theorem kron_smul_right (φ : QState m) (z : ℂ) (a : QState 2) :
    φ ⊗ᵥ (z • a) = z • (φ ⊗ᵥ a) := by
  funext i
  simp only [kron_apply]
  show φ _ * (z * a _) = z * (φ ⊗ᵥ a) i
  rw [kron_apply]
  ring

end Tensor

end HHL
