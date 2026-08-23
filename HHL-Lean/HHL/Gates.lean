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

/-- **Conjugate transpose distributes over the Kronecker product.** Mathlib has
    no such lemma, so it is proved here entrywise: both sides at `((i,j),(k,l))`
    are `conj (A k i) * conj (B l j)`. -/
theorem kron_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

/-! ### Tensor-product gates on the *flat* register

    `Matrix.kroneckerMap` (`⊗ₖ`) is indexed by `Fin m × Fin n`, but registers in
    this development are flat: `QState (m*n)` is indexed by `Fin (m*n)`.
    `kronGate` reindexes through the **same** `finProdFinEquiv` that `kron` uses
    on states — which is exactly what makes `applyGate_kronGate` true. -/

/-- The identity gate acts trivially. -/
theorem applyGate_one {N : ℕ} (ψ : QState N) :
    applyGate (1 : Matrix (Fin N) (Fin N) ℂ) ψ = ψ := by
  simp [applyGate, Matrix.toEuclideanLin_apply]

/-- `A ⊗ B` as a gate on the flat register `Fin (m*n)`. -/
noncomputable def kronGate {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  Matrix.of fun i j =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      * B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

@[inherit_doc] infixl:70 " ⊗ᵍ " => kronGate

/-- **A tensor-product gate acts factor by factor:** `(A ⊗ B)(φ ⊗ χ) = Aφ ⊗ Bχ`.

    This is the compatibility that makes *register-local* reasoning sound: it is
    what lets a theorem about one register alone be lifted to the full joint
    register. Proved by reindexing the flat sum `∑ j : Fin (m*n)` as a double sum
    over `Fin m × Fin n` and factoring it. -/
theorem applyGate_kronGate {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (φ : QState m) (χ : QState n) :
    applyGate (A ⊗ᵍ B) (φ ⊗ᵥ χ) = (applyGate A φ) ⊗ᵥ (applyGate B χ) := by
  have hco : ∀ (K : ℕ) (U : Matrix (Fin K) (Fin K) ℂ) (ψ : QState K) (r : Fin K),
      (applyGate U ψ) r = ∑ s, U r s * ψ s := by
    intro K U ψ r
    simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  funext i
  -- both sides equal the same double sum over `Fin m × Fin n`
  have hL : (applyGate (A ⊗ᵍ B) (φ ⊗ᵥ χ)) i
      = ∑ p : Fin m, ∑ q : Fin n,
          (A (finProdFinEquiv.symm i).1 p * φ p)
            * (B (finProdFinEquiv.symm i).2 q * χ q) := by
    -- Reindex from the `Fin (m*n)` side, so that only `symm j` ever appears.
    -- (Going the other way leaves `symm (finProdFinEquiv (p,q))` buried under
    -- `.1`/`.2` projections, which `simp` will not reduce.)
    have hsplit : (∑ j : Fin (m * n), (A ⊗ᵍ B) i j * (φ ⊗ᵥ χ) j)
        = ∑ pq : Fin m × Fin n,
            (A (finProdFinEquiv.symm i).1 pq.1 * φ pq.1)
              * (B (finProdFinEquiv.symm i).2 pq.2 * χ pq.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun j => by
        simp only [kronGate, Matrix.of_apply, kron_apply]
        ring)
    rw [hco, hsplit, Fintype.sum_prod_type]
  have hR : ((applyGate A φ) ⊗ᵥ (applyGate B χ)) i
      = ∑ p : Fin m, ∑ q : Fin n,
          (A (finProdFinEquiv.symm i).1 p * φ p)
            * (B (finProdFinEquiv.symm i).2 q * χ q) := by
    rw [kron_apply, hco, hco, Finset.sum_mul_sum]
  rw [hL, hR]

/-- `kronGate` **is** the Kronecker product, reindexed onto the flat register.
    Stating it this way lets Mathlib's Kronecker algebra transfer verbatim
    instead of being re-proved entrywise. -/
theorem kronGate_eq_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    A ⊗ᵍ B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i j
  rfl

theorem kronGate_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : (A ⊗ᵍ B)ᴴ = Aᴴ ⊗ᵍ Bᴴ := by
  rw [kronGate_eq_submatrix, kronGate_eq_submatrix,
    Matrix.conjTranspose_submatrix, kron_conjTranspose]

theorem kronGate_mul {m n : ℕ} (A C : Matrix (Fin m) (Fin m) ℂ)
    (B D : Matrix (Fin n) (Fin n) ℂ) :
    (A ⊗ᵍ B) * (C ⊗ᵍ D) = (A * C) ⊗ᵍ (B * D) := by
  rw [kronGate_eq_submatrix, kronGate_eq_submatrix, kronGate_eq_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

theorem kronGate_one {m n : ℕ} :
    (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ᵍ (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [kronGate_eq_submatrix, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **A tensor product of gates is a gate.** Needed to know that acting on one
    register while leaving the others alone is a legal quantum operation. -/
theorem kronGate_unitary {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnitary A) (hB : IsUnitary B) :
    IsUnitary (A ⊗ᵍ B) := by
  rw [isUnitary_iff] at hA hB ⊢
  rw [kronGate_conjTranspose]
  constructor
  · rw [kronGate_mul, hA.1, hB.1, kronGate_one]
  · rw [kronGate_mul, hA.2, hB.2, kronGate_one]

/-! ### The Hadamard layer `H^{⊗n}`

    `uniformSuperposition` is *defined* as `(1/√2ⁿ)∑ₖ|k⟩` and its docstring
    asserts that this is what the Hadamard layer produces. Nothing checked that.
    This section supplies `H^{⊗n}` and proves it. -/

/-- The zeroth **column** of `H` is `(1/√2, 1/√2)` — both entries equal. -/
theorem hadamard_col_zero (k : Fin 2) : hadamard k 0 = ((Real.sqrt 2 : ℂ))⁻¹ := by
  fin_cases k <;> simp [hadamard]

/-- `H^{⊗n}`, on the flat `2ⁿ`-dimensional register. Well-typed because
    `2^(n+1)` reduces definitionally to `2^n * 2`.

    Written with `Nat.rec` rather than equation-compiler arms: this project's own
    `|k⟩` notation makes a term-level `| 0 => …` parse as an unterminated ket. -/
noncomputable def hadamardPow (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Nat.rec (motive := fun k => Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
    (fun _ H => H ⊗ᵍ hadamard) n

theorem hadamardPow_zero : hadamardPow 0 = 1 := rfl

theorem hadamardPow_succ (n : ℕ) :
    hadamardPow (n + 1) = hadamardPow n ⊗ᵍ hadamard := rfl

theorem hadamardPow_unitary (n : ℕ) : IsUnitary (hadamardPow n) := by
  induction n with
  | zero => rw [hadamardPow_zero]; exact isUnitary_one
  | succ n ih => rw [hadamardPow_succ]; exact kronGate_unitary ih hadamard_unitary

/-- The index split sends `0` to `(0,0)`. -/
private theorem symm_zero_fst {m n : ℕ} [NeZero (m * n)] :
    ((finProdFinEquiv.symm (0 : Fin (m * n))).1 : ℕ) = 0 := by
  simp [finProdFinEquiv, Fin.divNat]

private theorem symm_zero_snd {m n : ℕ} [NeZero (m * n)] :
    ((finProdFinEquiv.symm (0 : Fin (m * n))).2 : ℕ) = 0 := by
  simp [finProdFinEquiv, Fin.modNat]

/-- **Every entry of the zeroth column of `H^{⊗n}` is `1/√2ⁿ`.**

    This is the whole content of "the Hadamard layer makes a uniform
    superposition", stated at the level of matrix entries — which avoids any
    reindexing of sums over `Fin (2ⁿ)`. -/
theorem hadamardPow_col_zero (n : ℕ) : ∀ (i : Fin (2 ^ n)),
    hadamardPow n i 0 = ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ := by
  induction n with
  | zero =>
      intro i
      fin_cases i
      simp [hadamardPow_zero, Matrix.one_apply]
  | succ n ih =>
      intro i
      have h1 : (finProdFinEquiv.symm (0 : Fin (2 ^ n * 2))).1 = (0 : Fin (2 ^ n)) :=
        Fin.ext (by rw [symm_zero_fst]; rfl)
      have h2 : (finProdFinEquiv.symm (0 : Fin (2 ^ n * 2))).2 = (0 : Fin 2) :=
        Fin.ext (by rw [symm_zero_snd]; rfl)
      rw [hadamardPow_succ, kronGate, Matrix.of_apply, h1, h2, ih, hadamard_col_zero,
        show ((2 : ℝ)) ^ (n + 1) = (2 : ℝ) ^ n * 2 by ring,
        Real.sqrt_mul (by positivity)]
      push_cast
      rw [mul_inv]

theorem proj0_idem : proj0 * proj0 = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj1_idem : proj1 * proj1 = proj1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj0_mul_proj1 : proj0 * proj1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj1_mul_proj0 : proj1 * proj0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj0_add_proj1 : proj0 + proj1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, Matrix.one_apply]

theorem proj0_herm : proj0ᴴ = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]

theorem proj1_herm : proj1ᴴ = proj1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]

/-- **A controlled gate is unitary when its target gate is** (Appendix V-7) —
    PROVED, no longer an axiom.

    `(C-U)ᴴ (C-U) = I⊗|0⟩⟨0| + UᴴU⊗|1⟩⟨1|`, because the cross terms carry
    `|0⟩⟨0|·|1⟩⟨1| = 0`. With `UᴴU = I` and `|0⟩⟨0| + |1⟩⟨1| = I` this collapses
    to `I⊗I = 1`. The Kronecker step is Mathlib's `mul_kronecker_mul`. -/
theorem controlled_unitary {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnitary U₀) :
    (controlled U₀) ∈ Matrix.unitaryGroup (Fin N × Fin 2) ℂ := by
  obtain ⟨hUU, hUU'⟩ := (isUnitary_iff U₀).mp hU
  rw [Matrix.mem_unitaryGroup_iff']
  show (controlled U₀)ᴴ * (controlled U₀) = 1
  rw [controlled]
  rw [Matrix.conjTranspose_add, kron_conjTranspose, kron_conjTranspose,
    Matrix.conjTranspose_one, proj0_herm, proj1_herm]
  -- `mul_kronecker_mul : (A*B) ⊗ₖ (A'*B') = (A ⊗ₖ A') * (B ⊗ₖ B')`, so the
  -- rewrite that turns products-of-kroneckers into kroneckers-of-products is `←`.
  rw [add_mul, mul_add, mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    proj0_idem, proj1_idem, proj0_mul_proj1, proj1_mul_proj0, hUU]
  -- the cross terms are `_ ⊗ₖ 0`; clear them and the leftover `1 * _`
  have hz : ∀ (A : Matrix (Fin N) (Fin N) ℂ),
      A ⊗ₖ (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    intro A; ext p q; simp [Matrix.kroneckerMap_apply]
  simp only [one_mul, mul_one, hz, add_zero, zero_add]
  -- remaining: `1 ⊗ₖ |0⟩⟨0| + 1 ⊗ₖ |1⟩⟨1| = 1`, i.e. the projectors resolve
  -- the identity on the control qubit.
  rw [← Matrix.kronecker_add, proj0_add_proj1, Matrix.one_kronecker_one]

end HHL
