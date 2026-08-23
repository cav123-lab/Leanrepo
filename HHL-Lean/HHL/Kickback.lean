/-
  HHL.Kickback
  ------------
  **The controlled-`U^k` layer, defined and proved.**

  `kickbackCircuit_branch` is the last remaining physics assumption in the HHL
  pipeline. This module shows it need not be assumed at all: the layer has a
  concrete definition,

      ctrlPow U M  =  Σ_{k<M}  U^k ⊗ |k⟩⟨k|

  (controlled-`U^k`, block-diagonal in the clock basis — exactly what a product
  of controlled-`U^{2^r}` gates composes to), and on an *eigenvector* of `U` it
  provably writes `λ^k` onto clock basis state `|k⟩`.

  **The consequence is worth stating plainly.** What looked like a physical
  postulate about phase kickback reduces to two facts, neither of them physics:

    1. `U^k u = λ^k u` when `U u = λ u` — an induction;
    2. `e^{iAt} u = e^{iλt} u` when `A u = λ u` — the exponential *series*,
       i.e. `exp_apply_eigvec`, a matrix-analysis fact about `Matrix.exp`.

  Phase kickback is not an assumption about nature. It is linear algebra.
-/
import HHL.Gates
import HHL.Fourier

open scoped BigOperators
open Matrix

namespace HHL

variable {N M : ℕ}

/-- Coordinates of a gate action (local helper). -/
private theorem coord' (U : Matrix (Fin M) (Fin M) ℂ) (ψ : QState M) (r : Fin M) :
    (applyGate U ψ) r = ∑ s, U r s * ψ s := by
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

/-! ### Kronecker linearity in the second factor -/

theorem kron_smul_snd {m n : ℕ} (φ : QState m) (z : ℂ) (χ : QState n) :
    φ ⊗ᵥ (z • χ) = z • (φ ⊗ᵥ χ) := by
  funext i
  simp only [kron_apply]
  show φ _ * (z * χ _) = z * (φ ⊗ᵥ χ) i
  rw [kron_apply]
  ring

theorem kron_sum_snd {m n : ℕ} {ι : Type*} (s : Finset ι) (φ : QState m)
    (f : ι → QState n) : φ ⊗ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, (φ ⊗ᵥ f i) := by
  funext k
  rw [Finset.sum_apply, kron_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (kron_apply φ (f i) k).symm

/-- Gate action is linear in the **matrix**, over finite sums. -/
theorem applyGate_sum_matrix {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin M) (Fin M) ℂ) (ψ : QState M) :
    applyGate (∑ i ∈ s, f i) ψ = ∑ i ∈ s, applyGate (f i) ψ := by
  funext r
  calc applyGate (∑ i ∈ s, f i) ψ r
      = ∑ s', (∑ i ∈ s, f i) r s' * ψ s' := coord' _ _ _
    _ = ∑ s', ∑ i ∈ s, (f i) r s' * ψ s' := by
        refine Finset.sum_congr rfl (fun s' _ => ?_)
        rw [Matrix.sum_apply, Finset.sum_mul]
    _ = ∑ i ∈ s, ∑ s', (f i) r s' * ψ s' := Finset.sum_comm
    _ = ∑ i ∈ s, applyGate (f i) ψ r :=
        Finset.sum_congr rfl (fun i _ => (coord' (f i) ψ r).symm)
    _ = (∑ i ∈ s, applyGate (f i) ψ) r := (Finset.sum_apply _ _ _).symm

/-! ### The rank-one projector `|k⟩⟨k|` -/

/-- `|k⟩⟨k|`. -/
noncomputable def projK (k : Fin M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => if i = k then (if j = k then 1 else 0) else 0

theorem projK_apply (k : Fin M) (i j : Fin M) :
    projK k i j = if i = k then (if j = k then 1 else 0) else 0 := rfl

/-- **The projector reads off one amplitude**: `|k⟩⟨k| χ = χₖ |k⟩`. -/
theorem projK_action (k : Fin M) (χ : QState M) :
    applyGate (projK k) χ = (χ k) • ket k := by
  funext i
  rw [coord']
  have hterm : ∀ j : Fin M, projK k i j * χ j
      = if i = k then (if j = k then χ j else 0) else 0 := by
    intro j
    rw [projK_apply]
    by_cases h : i = k
    · by_cases h2 : j = k <;> simp [h, h2]
    · simp [h]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  by_cases h : i = k
  · subst h
    simp [Finset.sum_ite_eq', ket, EuclideanSpace.single_apply]
  · simp [h, ket, EuclideanSpace.single_apply]

/-! ### Powers act on eigenvectors -/

/-- `U u = λ u` implies `U^k u = λ^k u`. An induction — no physics. -/
theorem pow_apply_eigen {U : Matrix (Fin N) (Fin N) ℂ} {u : QState N} {lam : ℂ}
    (hu : applyGate U u = lam • u) : ∀ k : ℕ, applyGate (U ^ k) u = lam ^ k • u := by
  intro k
  induction k with
  | zero => simp [applyGate_one]
  | succ k ih =>
      have hU : (U : Matrix (Fin N) (Fin N) ℂ) ^ (k + 1) = U * U ^ k := pow_succ' U k
      rw [hU, applyGate_mul, ih, applyGate_smul, hu, smul_smul, pow_succ]

/-! ### The controlled-`U^k` layer -/

/-- **Controlled-`U^k`**: `Σ_k U^k ⊗ |k⟩⟨k|`, block-diagonal in the clock basis.

    This is what a product of controlled-`U^{2^r}` gates over the `n` clock
    qubits composes to, written directly. -/
noncomputable def ctrlPow (U : Matrix (Fin N) (Fin N) ℂ) (M : ℕ) :
    Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
  ∑ k : Fin M, (U ^ k.val) ⊗ᵍ (projK k)

/-- **PHASE KICKBACK — PROVED.**

    On an eigenvector `u` of `U` with eigenvalue `λ`, the controlled-`U^k` layer
    multiplies clock basis state `|k⟩` by `λ^k`, leaving the system register
    untouched:

    `ctrlPow U M (u ⊗ χ) = u ⊗ (Σₖ λ^k χₖ |k⟩)`.

    Taking `χ` the uniform superposition and `λ = e^{2πiφ}` gives exactly the
    phase-loaded clock `(1/√M) Σₖ e^{2πiφk}|k⟩` — the content of
    `kickbackCircuit_branch`. -/
theorem ctrlPow_eigen {U : Matrix (Fin N) (Fin N) ℂ} {u : QState N} {lam : ℂ}
    (hu : applyGate U u = lam • u) (M : ℕ) (χ : QState M) :
    applyGate (ctrlPow U M) (u ⊗ᵥ χ)
      = u ⊗ᵥ (∑ k : Fin M, (lam ^ k.val * χ k) • ket k) := by
  rw [ctrlPow, applyGate_sum_matrix]
  have hterm : ∀ k : Fin M,
      applyGate ((U ^ k.val) ⊗ᵍ (projK k)) (u ⊗ᵥ χ)
        = u ⊗ᵥ ((lam ^ k.val * χ k) • ket k) := by
    intro k
    rw [applyGate_kronGate, pow_apply_eigen hu, projK_action, kron_smul_left,
      kron_smul_snd, smul_smul]
    exact (kron_smul_snd u (lam ^ k.val * χ k) (ket k)).symm
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← kron_sum_snd]

/-! ### `ctrlPow` is a legal gate

    Block-diagonal with unitary blocks. The projectors are orthogonal and sum to
    `1`, so the cross terms vanish and the diagonal ones collapse to `UᵏᴴUᵏ = 1`. -/

theorem kronGate_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i ∈ s, A i) ⊗ᵍ B = ∑ i ∈ s, (A i ⊗ᵍ B) := by
  ext p q
  simp [kronGate, Matrix.sum_apply, Finset.sum_mul]

theorem kronGate_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ) :
    A ⊗ᵍ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ᵍ B i) := by
  ext p q
  simp [kronGate, Matrix.sum_apply, Finset.mul_sum]

theorem kronGate_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    A ⊗ᵍ (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  ext p q; simp [kronGate]

theorem projK_herm (k : Fin M) : (projK k)ᴴ = projK k := by
  ext i j
  rw [Matrix.conjTranspose_apply, projK_apply, projK_apply]
  by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]

/-- Orthogonality of the basis projectors. -/
theorem projK_mul (k l : Fin M) :
    projK k * projK l = if k = l then projK k else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  have hterm : ∀ m : Fin M, projK k i m * projK l m j
      = if m = k then (projK k i m * projK l m j) else 0 := by
    intro m
    by_cases h : m = k
    · rw [if_pos h]
    · rw [if_neg h, projK_apply]
      by_cases hi : i = k
      · simp [hi, h]
      · simp [hi]
  rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_ite_eq']
  by_cases h : k = l
  · subst h
    simp only [projK_apply, Finset.mem_univ, if_true]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · rw [if_neg h]
    simp [projK_apply, h, Ne.symm h]

theorem sum_projK (M : ℕ) :
    (∑ k : Fin M, projK k) = (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin M, projK k i j = if k = i then (if i = j then (1:ℂ) else 0) else 0 := by
    intro k
    rw [projK_apply]
    by_cases h : i = k
    · subst h; simp [eq_comm]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq']
  simp

theorem pow_unitary {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnitary U) :
    ∀ k : ℕ, IsUnitary (U ^ k) := by
  intro k
  induction k with
  | zero => simpa using isUnitary_one
  | succ k ih => rw [pow_succ]; exact isUnitary_mul ih hU

/-- **Controlled-`U^k` is unitary** — so the kickback layer is a legal gate,
    not merely a matrix. -/
theorem ctrlPow_unitary {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnitary U) (M : ℕ) :
    IsUnitary (ctrlPow U M) := by
  have hH : (ctrlPow U M)ᴴ = ∑ k : Fin M, ((U ^ k.val)ᴴ) ⊗ᵍ (projK k) := by
    rw [ctrlPow, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [kronGate_conjTranspose, projK_herm])
  have key : ∀ (A B : ℕ → Matrix (Fin N) (Fin N) ℂ),
      (∀ k, A k * B k = 1) →
      (∑ k : Fin M, (A k.val) ⊗ᵍ (projK k)) * (∑ l : Fin M, (B l.val) ⊗ᵍ (projK l)) = 1 := by
    intro A B hAB
    rw [Finset.sum_mul_sum]
    have hterm : ∀ k l : Fin M,
        ((A k.val) ⊗ᵍ (projK k)) * ((B l.val) ⊗ᵍ (projK l))
          = if k = l then ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ᵍ projK k) else 0 := by
      intro k l
      rw [kronGate_mul, projK_mul]
      by_cases h : k = l
      · subst h; rw [if_pos rfl, if_pos rfl, hAB]
      · rw [if_neg h, if_neg h, kronGate_zero_right]
    rw [Finset.sum_congr rfl (fun k _ =>
      Finset.sum_congr rfl (fun l _ => hterm k l))]
    rw [Finset.sum_congr rfl (fun k _ => by
      rw [Finset.sum_ite_eq (Finset.univ : Finset (Fin M)) k
        (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ᵍ projK k), if_pos (Finset.mem_univ k)])]
    rw [← kronGate_sum_right, sum_projK, kronGate_one]
  rw [isUnitary_iff]
  refine ⟨?_, ?_⟩
  · rw [hH, ctrlPow]
    exact key (fun k => (U ^ k)ᴴ) (fun k => U ^ k)
      (fun k => ((isUnitary_iff _).mp (pow_unitary hU k)).1)
  · rw [hH, ctrlPow]
    exact key (fun k => U ^ k) (fun k => (U ^ k)ᴴ)
      (fun k => ((isUnitary_iff _).mp (pow_unitary hU k)).2)

end HHL
