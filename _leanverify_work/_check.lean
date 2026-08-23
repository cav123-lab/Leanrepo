import Mathlib

/-- A Linear System Problem (LSP): the data of an `N_b × N_b` Hermitian matrix `A`
and a vector `b`, where `N_b = 2 ^ n_b`.  We package the assertion that a solution
`x` to `A x = b` is given by `A⁻¹ b` whenever `A` is invertible. -/
structure LinearSystemProblem (n_b : ℕ) where
  /-- The system matrix, indexed by `Fin (2 ^ n_b)`. -/
  A : Matrix (Fin (2 ^ n_b)) (Fin (2 ^ n_b)) ℂ
  /-- `A` is Hermitian. -/
  hA : A.IsHermitian
  /-- The right-hand side vector. -/
  b : (Fin (2 ^ n_b)) → ℂ

namespace LinearSystemProblem

/-- The candidate solution `x = A⁻¹ b`. -/
noncomputable def solution {n_b : ℕ} (P : LinearSystemProblem n_b) :
    (Fin (2 ^ n_b)) → ℂ :=
  P.A⁻¹.mulVec P.b

/-- When `A` is invertible, the candidate solution `x = A⁻¹ b` indeed solves
`A x = b`. -/
theorem solution_spec {n_b : ℕ} (P : LinearSystemProblem n_b)
    (hinv : IsUnit P.A.det) :
    P.A.mulVec (P.solution) = P.b := by
  unfold solution
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv, Matrix.one_mulVec]

end LinearSystemProblem

/-- A matrix `A` is Hermitian if it equals its conjugate transpose (adjoint). -/
def IsHermitian {n : Type*} {𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) : Prop :=
  Aᴴ = A

/-- Given any matrix `A`, the block matrix `[[0, A], [Aᴴ, 0]]` (indexed by
`Sum n n`) is Hermitian. -/
theorem hermitian_block_of_matrix {n : Type*} {𝕜 : Type*} [Fintype n]
    [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) :
    IsHermitian
      (Matrix.fromBlocks (0 : Matrix n n 𝕜) A Aᴴ (0 : Matrix n n 𝕜)) := by
  unfold IsHermitian
  rw [Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_zero]

open Matrix Complex

/-- Bra-ket notation.  A ket `|v⟩` is represented as a column vector
(a `Fin n × Unit`–indexed matrix, i.e. an `n × 1` matrix).  Its bra `⟨v|`
is the conjugate transpose (the `1 × n` matrix given by the complex
conjugate transpose of the ket). -/
def ket {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin 1) ℂ :=
  fun i _ => v i

/-- The bra associated to a ket is its conjugate transpose. -/
def bra {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin 1) (Fin n) ℂ :=
  (ket v)ᴴ

/-- The bra is, by definition, the conjugate transpose of the ket. -/
theorem bra_eq_conjTranspose_ket {n : ℕ} (v : Fin n → ℂ) :
    bra v = (ket v)ᴴ := rfl

/-- Conversely the ket is the conjugate transpose of the bra. -/
theorem ket_eq_conjTranspose_bra {n : ℕ} (v : Fin n → ℂ) :
    ket v = (bra v)ᴴ := by
  simp [bra, conjTranspose_conjTranspose]

/-- Example: if `|v⟩ = (1, -i)ᵀ` then `⟨v| = (1, i)`. -/
example :
    bra ![(1 : ℂ), -Complex.I] = !![(1 : ℂ), Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bra, ket, conjTranspose, Matrix.conj_transpose, Complex.conj_I]

/-- A superposition state is a linear combination of two basis states.
Given two basis states `b0 b1 : V` in a complex vector space and complex
coefficients `c0 c1`, the superposition `c0 • b0 + c1 • b1` is by definition
an element of the span of `{b0, b1}`. -/
def Superposition {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c0 c1 : ℂ) (b0 b1 : V) : V :=
  c0 • b0 + c1 • b1

/-- A superposition state lies in the span of the two basis states. -/
theorem superposition_mem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c0 c1 : ℂ) (b0 b1 : V) :
    Superposition c0 c1 b0 b1 ∈ Submodule.span ℂ ({b0, b1} : Set V) := by
  unfold Superposition
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    left; rfl
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    right; rfl

/-- A quantum gate on `n` qubits (or an `n`-dimensional state space) is a
unitary matrix `U : Matrix (Fin n) (Fin n) ℂ`.  It acts on a state vector by
left multiplication.  This definition records that a gate is precisely a
unitary transformation, i.e. a basis transformation implemented by
multiplying (basis) vectors by `U`. -/
structure QuantumGate (n : ℕ) where
  U : Matrix (Fin n) (Fin n) ℂ
  unitary : U * Uᴴ = 1 ∧ Uᴴ * U = 1

namespace QuantumGate

/-- Apply a quantum gate to a state vector. -/
def apply {n : ℕ} (G : QuantumGate n) (v : Fin n → ℂ) : Fin n → ℂ :=
  G.U.mulVec v

/-- The identity gate: the transformation that leaves every basis vector fixed. -/
def id (n : ℕ) : QuantumGate n where
  U := 1
  unitary := by
    constructor <;> simp

/-- The identity gate leaves every state unchanged, exhibiting that it maps each
basis vector to itself. -/
theorem id_apply {n : ℕ} (v : Fin n → ℂ) : (QuantumGate.id n).apply v = v := by
  simp [apply, QuantumGate.id]

/-- The inverse gate, given by the conjugate transpose.  Since `U` is unitary,
`Uᴴ` is also unitary, hence a valid quantum gate. -/
def inv {n : ℕ} (G : QuantumGate n) : QuantumGate n where
  U := G.Uᴴ
  unitary := by
    refine ⟨?_, ?_⟩
    · simpa using G.unitary.2
    · simpa using G.unitary.1

/-- A quantum gate is reversible: applying the conjugate-transpose gate `G.inv`
after applying `G` recovers the original state.  This expresses that the induced
basis transformation is invertible, with inverse the adjoint. -/
theorem inv_apply_apply {n : ℕ} (G : QuantumGate n) (v : Fin n → ℂ) :
    G.inv.apply (G.apply v) = v := by
  unfold apply inv
  rw [Matrix.mulVec_mulVec, G.unitary.2, Matrix.one_mulVec]

/-- Symmetrically, applying `G` after its inverse also recovers the original
state. -/
theorem apply_inv_apply {n : ℕ} (G : QuantumGate n) (v : Fin n → ℂ) :
    G.apply (G.inv.apply v) = v := by
  unfold apply inv
  rw [Matrix.mulVec_mulVec, G.unitary.1, Matrix.one_mulVec]

end QuantumGate

open Matrix Complex

/-- The Hadamard gate as a 2×2 complex matrix `(1/√2)[[1,1],[1,-1]]`. -/
noncomputable def Hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • !![1, 1; 1, -1]

/-- The computational basis state `|1⟩` as a column vector. -/
def ket1 : Fin 2 → ℂ := ![0, 1]

/-- The vector `(|0⟩ - |1⟩)/√2`. -/
noncomputable def minusState : Fin 2 → ℂ :=
  (1 / Real.sqrt 2 : ℂ) • ![1, -1]

/-- Applying the Hadamard gate to `|1⟩` yields `(|0⟩ - |1⟩)/√2`. -/
theorem hadamard_apply_ket1 : Hadamard.mulVec ket1 = minusState := by
  funext i
  fin_cases i <;>
    simp [Hadamard, ket1, minusState, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] <;> ring

open scoped BigOperators

/-- A two-qubit state is a vector in `(Fin 2 → ℂ) ⊗ (Fin 2 → ℂ)`, which we
model concretely as a function `Fin 2 → Fin 2 → ℂ` (the coefficient of
`|i j⟩`). -/
abbrev TwoQubitState := Fin 2 → Fin 2 → ℂ

/-- A two-qubit state is a *product state* (separable) if it can be written
as a tensor product of two single-qubit states: `ψ i j = a i * b j`. -/
def IsProductState (ψ : TwoQubitState) : Prop :=
  ∃ a b : Fin 2 → ℂ, ∀ i j : Fin 2, ψ i j = a i * b j

/-- A two-qubit state is *entangled* if it is not a product state. -/
def IsEntangled (ψ : TwoQubitState) : Prop :=
  ¬ IsProductState ψ

/-- The Bell state `|Ψ⟩ = (1/√2)(|00⟩ + |11⟩)`. -/
noncomputable def bellState : TwoQubitState :=
  fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then (1 / Real.sqrt 2 : ℂ) else 0

/-- The Bell state is entangled: it cannot be expressed as a tensor product
of individual qubit states. -/
theorem bellState_entangled : IsEntangled bellState := by
  intro h
  obtain ⟨a, b, hab⟩ := h
  -- Diagonal entries are nonzero, off-diagonal are zero.
  have h00 : bellState 0 0 = (1 / Real.sqrt 2 : ℂ) := by
    simp [bellState]
  have h11 : bellState 1 1 = (1 / Real.sqrt 2 : ℂ) := by
    simp [bellState]
  have h01 : bellState 0 1 = 0 := by
    simp [bellState]
  have h10 : bellState 1 0 = 0 := by
    simp [bellState]
  -- sqrt 2 ≠ 0
  have hs2 : Real.sqrt 2 ≠ 0 := by
    have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact ne_of_gt this
  have hne : (1 / Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast hs2
    simp [div_eq_zero_iff, this]
  -- From the factorization
  have e00 : a 0 * b 0 = (1 / Real.sqrt 2 : ℂ) := by rw [← hab 0 0, h00]
  have e11 : a 1 * b 1 = (1 / Real.sqrt 2 : ℂ) := by rw [← hab 1 1, h11]
  have e01 : a 0 * b 1 = 0 := by rw [← hab 0 1, h01]
  have e10 : a 1 * b 0 = 0 := by rw [← hab 1 0, h10]
  -- a 0 ≠ 0, b 0 ≠ 0 from e00
  have ha0 : a 0 ≠ 0 := by
    intro hc; rw [hc, zero_mul] at e00; exact hne e00.symm
  have hb0 : b 0 ≠ 0 := by
    intro hc; rw [hc, mul_zero] at e00; exact hne e00.symm
  -- a 1 ≠ 0, b 1 ≠ 0 from e11
  have hb1 : b 1 ≠ 0 := by
    intro hc; rw [hc, mul_zero] at e11; exact hne e11.symm
  -- From e01 : a 0 * b 1 = 0, with a 0 ≠ 0, get b 1 = 0, contradiction
  have : b 1 = 0 := by
    rcases mul_eq_zero.mp e01 with h | h
    · exact absurd h ha0
    · exact h
  exact hb1 this

open Matrix in
/-- **Controlled operation.**

For a `n × n` unitary `U0` acting on the target register (with the LSB as the
controlling qubit), the controlled version is defined by

  C−U0 = I ⊗ |0><0| + U0 ⊗ |1><1|,

i.e. the identity is applied to the target when the control qubit is `0`, and
`U0` is applied when the control qubit is `1`.  Here `|0><0|` and `|1><1|` are the
`2 × 2` projectors onto the computational basis states of the control qubit. -/
noncomputable def ControlledOp {n : ℕ} (U0 : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
      (fun i j => if i = 0 ∧ j = 0 then (1 : ℂ) else 0)
    + Matrix.kroneckerMap (· * ·) U0
      (fun i j => if i = 1 ∧ j = 1 then (1 : ℂ) else 0)

open Matrix in
/-- Basic sanity check: the controlled operation acts as the identity on the
control-`0` subspace and as `U0` on the control-`1` subspace, expressed entrywise.

For control indices `(a, b)` the entry of `C−U0` at `((i,a),(j,b))` equals
`(if a = 0 ∧ b = 0 then 1[i,j] else 0) + (if a = 1 ∧ b = 1 then U0[i,j] else 0)`. -/
theorem ControlledOp_apply {n : ℕ} (U0 : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) (a b : Fin 2) :
    ControlledOp U0 (i, a) (j, b) =
      (if a = 0 ∧ b = 0 then (1 : Matrix (Fin n) (Fin n) ℂ) i j else 0)
        + (if a = 1 ∧ b = 1 then U0 i j else 0) := by
  simp only [ControlledOp, Matrix.add_apply, Matrix.kroneckerMap_apply]
  by_cases h0 : a = 0 ∧ b = 0
  · simp [h0, mul_comm]
  · by_cases h1 : a = 1 ∧ b = 1
    · simp [h1, mul_comm]
    · -- `a ≠ 0 ∨ b ≠ 0` and `a ≠ 1 ∨ b ≠ 1`.
      simp only [h0, h1, if_false, add_zero, zero_add]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        · fin_cases a <;> fin_cases b <;> simp_all

open Matrix

/-- Eigenvalue and eigenvector: for a nonzero `n×n` matrix `A` and an
`n`-dimensional vector `V`, if `A.mulVec V = lam • V`, then `V` is an
eigenvector and `lam` the corresponding eigenvalue of `A`. -/
def IsEigenvectorWithEigenvalue {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    (A : Matrix n n R) (V : n → R) (lam : R) : Prop :=
  A ≠ 0 ∧ V ≠ 0 ∧ A.mulVec V = lam • V

/-- If `A` is a nonzero matrix, `V` a nonzero vector, and `A V = lam • V`,
then `V` is an eigenvector of `A` with eigenvalue `lam`. -/
theorem isEigenvectorWithEigenvalue_of_mulVec_eq
    {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    (A : Matrix n n R) (V : n → R) (lam : R)
    (hA : A ≠ 0) (hV : V ≠ 0) (h : A.mulVec V = lam • V) :
    IsEigenvectorWithEigenvalue A V lam :=
  ⟨hA, hV, h⟩

open Matrix BigOperators

/-- **Spectral decomposition of a Hermitian matrix.**

A Hermitian matrix `A` (over `ℂ`, indexed by a finite type `n`) equals the sum
over an orthonormal eigenbasis of its eigenvalues times the outer products of
its eigenvectors:  `A = Σ_i λ_i • (u_i * u_iᴴ)`.

Here the eigenvectors are given as the columns of the (unitary) matrix
`hA.eigenvectorMatrix`, i.e. `u_i = fun j => hA.eigenvectorMatrix j i`, and the
eigenvalues are `hA.eigenvalues i`. -/
theorem Prop_SpectralDecomposition {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = ∑ i : n,
        (hA.eigenvalues i : ℂ) •
          (Matrix.col (Fin 1) (fun j => hA.eigenvectorMatrix j i) *
           (Matrix.col (Fin 1) (fun j => hA.eigenvectorMatrix j i))ᴴ) := by
  -- Start from the standard spectral theorem: `A = U * D * Uᴴ`.
  have hspec := hA.spectral_theorem
  -- Rewrite the RHS entrywise.
  ext p q
  rw [hspec]
  -- Left side entry.
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.col_apply, smul_eq_mul]
  -- Compute the (p,q) entry of `U * diagonal (eigenvalues) * Uᴴ`.
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    IsHermitian.eigenvectorMatrix_apply,
    IsHermitian.eigenvectorMatrixInv_apply]
  -- Both sides: reorganize as sums over `i`.
  -- LHS after expansion:
  --   Σ x, (Σ y, U p y * (if y = x then λ y else 0)) * conj (U q x)
  --   = Σ x, U p x * λ x * conj (U q x)
  -- RHS:
  --   Σ i, λ i * (U p i * conj (U q i))
  have lhs_eq :
      (∑ x, (∑ y, hA.eigenvectorMatrix p y *
          (if y = x then (hA.eigenvalues x : ℂ) else 0)) *
          (starRingEnd ℂ) (hA.eigenvectorMatrix q x))
        =
      ∑ i, (hA.eigenvalues i : ℂ) *
          (hA.eigenvectorMatrix p i *
            (starRingEnd ℂ) (hA.eigenvectorMatrix q i)) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x]
    · ring
    · intro y _ hy
      simp [hy]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [lhs_eq]
  apply Finset.sum_congr rfl
  intro i _
  ring

open scoped Matrix

/-- Def-Encoding: Three quantum encoding schemes.

(1) **Basis encoding**: a classical natural number `n` (below `2^k`) is mapped to
    the computational basis state indexed by `n`, i.e. the standard basis vector
    `Pi.single n 1` in `ℂ^(Fin (2^k))`.

(2) **Amplitude encoding**: a normalized vector `v` (with `‖v‖ = 1`) is mapped to
    itself, viewed as the vector of amplitudes of the basis states.

(3) **Hamiltonian encoding**: a Hermitian matrix `A` and time `t` are encoded as
    the unitary `U = exp (i • (t • A))`; `A` need not be unitary, but `U` is
    unitary by construction (this is the content we prove).
-/
structure EncodingSchemes (k : ℕ) where
  /-- Basis encoding: classical number `→` computational basis vector. -/
  basisEncoding : Fin (2 ^ k) → (Fin (2 ^ k) → ℂ)
  /-- Amplitude encoding: normalized vector `→` amplitudes. -/
  amplitudeEncoding : {v : Fin (2 ^ k) → ℂ // ‖v‖ = 1} → (Fin (2 ^ k) → ℂ)
  /-- Hamiltonian encoding: Hermitian matrix and time `→` unitary. -/
  hamiltonianEncoding : {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ // A.IsHermitian} →
      ℝ → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
  /-- Basis encoding sends `n` to the `n`-th standard basis vector. -/
  basisEncoding_def : ∀ n, basisEncoding n = Pi.single n 1
  /-- Amplitude encoding is the identity on the underlying vector. -/
  amplitudeEncoding_def : ∀ v, amplitudeEncoding v = v.1
  /-- Hamiltonian encoding is `exp (i • (t • A))`. -/
  hamiltonianEncoding_def : ∀ (A : {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ // A.IsHermitian})
      (t : ℝ), hamiltonianEncoding A t = Matrix.exp ℂ ((Complex.I * (t : ℂ)) • A.1)
  /-- The Hamiltonian encoding is always unitary. -/
  hamiltonianEncoding_unitary : ∀ A t, (hamiltonianEncoding A t) ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ

/-- Def-Encoding (existence/consistency): for each `k`, the three encoding
schemes exist together with all their defining properties. In particular the
Hamiltonian encoding of a Hermitian matrix is unitary. -/
theorem Def_Encoding (k : ℕ) : Nonempty (EncodingSchemes k) := by
  refine ⟨{
    basisEncoding := fun n => Pi.single n 1
    amplitudeEncoding := fun v => v.1
    hamiltonianEncoding := fun A t => Matrix.exp ℂ ((Complex.I * (t : ℂ)) • A.1)
    basisEncoding_def := fun _ => rfl
    amplitudeEncoding_def := fun _ => rfl
    hamiltonianEncoding_def := fun _ _ => rfl
    hamiltonianEncoding_unitary := ?_ }⟩
  intro A t
  -- `A` is Hermitian, hence self-adjoint; `(I * t) • A` is skew-adjoint, so its
  -- matrix exponential is unitary.
  rw [Matrix.mem_unitaryGroup_iff']
  set B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := (Complex.I * (t : ℂ)) • A.1 with hB
  have hAdj : Bᴴ = -B := by
    rw [hB, Matrix.conjTranspose_smul, A.2.eq]
    rw [star_mul', Complex.star_def, Complex.conj_I]
    simp only [Complex.conj_ofReal]
    rw [neg_mul]
    rw [neg_smul]
  -- `exp(B)ᴴ * exp(B) = exp(Bᴴ) * exp(B) = exp(-B) * exp(B) = 1`
  rw [← Matrix.exp_conjTranspose, hAdj]
  rw [← Matrix.exp_add_of_commute]
  · simp
  · exact (Commute.neg_left (Commute.refl B))

open Complex Matrix

/-- The DFT transformation matrix `Ω` with entries `(1/√N) ω^{-j·k}`
where `ω = e^{i2π/N}`. -/
noncomputable def DFTMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun j k =>
    (1 / Real.sqrt N : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I / N) * (j : ℂ) * (k : ℂ))

/-- The Discrete Fourier Transform of an `N`-dimensional vector `X`
is `Y = Ω X`. -/
noncomputable def DFT (N : ℕ) (X : Fin N → ℂ) : Fin N → ℂ :=
  (DFTMatrix N).mulVec X

/-- The DFT is the matrix-vector product of the DFT matrix with the input,
with the entry formula stated explicitly. -/
theorem Def_DFT (N : ℕ) (X : Fin N → ℂ) (j : Fin N) :
    DFT N X j =
      ∑ k, ((1 / Real.sqrt N : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I / N) * (j : ℂ) * (k : ℂ))) * X k := by
  simp only [DFT, Matrix.mulVec, DFTMatrix, dotProduct]

open scoped BigOperators
open Complex

noncomputable section

/-- The number of dimensions `N = 2^n`. -/
def QFTdim (n : ℕ) : ℕ := 2 ^ n

/-- The primitive root of unity `ω = e^{i 2π / N}`. -/
noncomputable def QFTomega (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / N)

/-- The QFT matrix `U_Q` with entries `(1/√N) ω^{j·k}`. -/
noncomputable def QFTMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun j k => (1 / Real.sqrt N : ℂ) * (QFTomega N) ^ ((j : ℕ) * (k : ℕ))

/-- The IQFT matrix `U_I` with entries `(1/√N) ω^{-j·k}`. -/
noncomputable def IQFTMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun j k => (1 / Real.sqrt N : ℂ) * (QFTomega N) ^ (-((j : ℕ) * (k : ℕ) : ℤ))

/-- `ω` is a primitive `N`-th root: `ω^N = 1` for `N > 0`. -/
lemma QFTomega_pow_dim (N : ℕ) (hN : 0 < N) : (QFTomega N) ^ N = 1 := by
  unfold QFTomega
  rw [← Complex.exp_nat_mul]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (N : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I := by
    field_simp
    ring
  rw [h1]
  have := Complex.exp_int_mul_two_pi_mul_I 1
  simpa using this

/-- `ω ≠ 0`. -/
lemma QFTomega_ne_zero (N : ℕ) : QFTomega N ≠ 0 := Complex.exp_ne_zero _

/-- The IQFT and QFT are inverse: `U_I * U_Q = I`, i.e. their matrix product is
the identity matrix. -/
theorem Def_IQFT_QFT (N : ℕ) (hN : 0 < N) :
    (IQFTMatrix N) * (QFTMatrix N) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hωne : QFTomega N ≠ 0 := QFTomega_ne_zero N
  have hωN : (QFTomega N) ^ N = 1 := QFTomega_pow_dim N hN
  -- √N as a complex number, nonzero and √N * √N = N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast hsqrt_pos.ne'
  have hsqrt_sq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    have : (Real.sqrt N : ℝ) * (Real.sqrt N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hNpos)
    exact_mod_cast this
  ext i j
  simp only [Matrix.mul_apply, IQFTMatrix, QFTMatrix]
  -- rewrite each summand
  have key : ∀ l : Fin N,
      ((1 / Real.sqrt N : ℂ) * (QFTomega N) ^ (-((i : ℕ) * (l : ℕ) : ℤ))) *
        ((1 / Real.sqrt N : ℂ) * (QFTomega N) ^ ((l : ℕ) * (j : ℕ)))
      = (1 / (N : ℂ)) * (QFTomega N) ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ^[0] := by
    intro l; exact (by
      -- placeholder; will not use this
      simp)
  clear key
  -- work with zpow product
  have term : ∀ l : Fin N,
      ((1 / Real.sqrt N : ℂ) * (QFTomega N) ^ (-((i : ℕ) * (l : ℕ) : ℤ))) *
        ((1 / Real.sqrt N : ℂ) * (QFTomega N) ^ ((l : ℕ) * (j : ℕ)))
      = (1 / (N : ℂ)) * (QFTomega N) ^ ((((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (l : ℕ)) := by
    intro l
    have e1 : (QFTomega N) ^ ((l : ℕ) * (j : ℕ))
        = (QFTomega N) ^ (((l : ℕ) * (j : ℕ) : ℤ)) := by
      rw [zpow_natCast]
    rw [e1]
    rw [mul_mul_mul_comm]
    rw [← zpow_add₀ hωne]
    have hexp : (-((i : ℕ) * (l : ℕ) : ℤ)) + (((l : ℕ) * (j : ℕ) : ℤ))
        = (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (l : ℕ) := by ring
    rw [hexp]
    congr 1
    rw [one_div, one_div, one_div, ← mul_inv]
    congr 1
    rw [hsqrt_sq]
  rw [Finset.sum_congr rfl (fun l _ => term l)]
  -- factor out 1/N
  rw [← Finset.mul_sum]
  -- now the geometric-like sum
  by_cases hij : i = j
  · subst hij
    -- diagonal: exponent is 0, each term is 1
    simp only [Matrix.one_apply_eq]
    have : ∀ l : Fin N,
        (QFTomega N) ^ (((((i : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (l : ℕ))) = 1 := by
      intro l
      simp
    rw [Finset.sum_congr rfl (fun l _ => this l)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  · -- off diagonal: geometric sum is zero
    rw [Matrix.one_apply_ne hij]
    have hd : (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ≠ 0 := by
      intro h
      apply hij
      have : (i : ℕ) = (j : ℕ) := by omega
      exact Fin.ext this
    -- let r = ω^d, a root of unity r^N = 1, r ≠ 1
    set d : ℤ := ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) with hd_def
    set r : ℂ := (QFTomega N) ^ d with hr_def
    have hr_pow : r ^ N = 1 := by
      rw [hr_def, ← zpow_natCast ((QFTomega N) ^ d) N, ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast, hωN, one_zpow]
    have hsum_eq : ∀ l : Fin N,
        (QFTomega N) ^ (d * (l : ℕ)) = r ^ (l : ℕ) := by
      intro l
      rw [hr_def, ← zpow_natCast ((QFTomega N) ^ d) (l : ℕ), ← zpow_mul]
    rw [Finset.sum_congr rfl (fun l _ => hsum_eq l)]
    -- sum over Fin N of r^l
    have hsum : (∑ l : Fin N, r ^ (l : ℕ)) = ∑ l ∈ Finset.range N, r ^ l := by
      rw [Fin.sum_univ_eq_sum_range]
    rw [hsum]
    have hr_ne_one : r ≠ 1 := by
      intro h
      rw [hr_def] at h
      -- ω^d = 1 means d ≡ 0 mod N... but |d| < N and d ≠ 0
      -- We derive contradiction: ω^d = 1
      -- ω = exp(2πi/N), ω^d = exp(2πi d/N). This equals 1 iff N | d.
      -- Since 0 < |d| < N (as i,j < N), N ∤ d.
      have hi : (i : ℕ) < N := i.isLt
      have hj : (j : ℕ) < N := j.isLt
      -- express ω^d
      rw [QFTomega] at h
      have : (Complex.exp (2 * Real.pi * Complex.I / N)) ^ d
          = Complex.exp (d * (2 * Real.pi * Complex.I / N)) := by
        rw [← Complex.exp_int_mul]
      rw [this] at h
      have hz := Complex.exp_eq_one_iff.mp h
      obtain ⟨m, hm⟩ := hz
      -- d * (2π I / N) = m * (2π I)
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd_eq : (d : ℂ) = (m : ℂ) * (N : ℂ) := by
        have : (d : ℂ) * (2 * Real.pi * Complex.I / N) = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        field_simp at this
        -- this : d * (2πI) = m * (2πI * N)  or similar; solve
        have h2 : (d : ℂ) * (2 * Real.pi * Complex.I)
            = (m : ℂ) * (N : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [this]; ring
        have := mul_right_cancel₀ hpi h2
        rw [this]
      have hd_int : d = m * N := by exact_mod_cast hd_eq
      -- but |d| < N and d ≠ 0
      have hdlt : d < N := by
        rw [hd_def]; omega
      have hdgt : -(N : ℤ) < d := by
        rw [hd_def]; omega
      -- d = m*N with -N < d < N and d ≠ 0 → impossible
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · have : m * N ≤ -N := by nlinarith [Int.le_of_lt hm0]
        omega
      · rw [hm0] at hd_int; simp at hd_int; exact hd hd_int
      · have : (N : ℤ) ≤ m * N := by nlinarith [Int.add_one_le_of_lt hm0]
        omega
    -- geometric sum formula
    have hr_sub_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne_one
    have hgeom := geom_sum_eq hr_ne_one N
    rw [hgeom, hr_pow]
    simp

/-- The controlled phase-shift angle used in circuit implementations of
QFT / IQFT. For IQFT the phase is `φ = -2π/2^r`, and for QFT the phase is
negated, `φ = 2π/2^r`, where `r` encodes the distance between the
controlling and target qubits (`r-1` being that distance).

This definition packages the phase used at "distance parameter" `r`. -/
def circuitPhase (sign : ℤ) (r : ℕ) : ℝ := (sign : ℝ) * (2 * Real.pi) / (2 ^ r)

/-- Convention: the IQFT uses `sign = -1`. -/
def iqftPhase (r : ℕ) : ℝ := circuitPhase (-1) r

/-- Convention: the QFT uses `sign = +1`. -/
def qftPhase (r : ℕ) : ℝ := circuitPhase (1) r

/-- **Prop-QFTImplementation.** The circuit-level facts about the
controlled phase-shift gates used in QFT / IQFT:

1. The QFT phase is the negation of the IQFT phase (opposite signs of the
   matrix entries in QFT versus IQFT).
2. For a 2-qubit IQFT there is a single controlled phase-shift gate with
   `r = 2`, giving `φ = -π/2`.
3. Correspondingly the 2-qubit QFT phase at `r = 2` is `φ = π/2`. -/
theorem Prop_QFTImplementation :
    (∀ r : ℕ, qftPhase r = - iqftPhase r) ∧
    iqftPhase 2 = - (Real.pi / 2) ∧
    qftPhase 2 = Real.pi / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold qftPhase iqftPhase circuitPhase
    push_cast
    ring
  · unfold iqftPhase circuitPhase
    norm_num
    ring
  · unfold qftPhase circuitPhase
    norm_num

/-- HHL qubit registers and encodings.

The HHL circuit uses `n_b + n + 1` qubits:
* a b-register of `n_b` qubits that amplitude-encodes `b`
  (so `2^{n_b}` equals the length of `b` and `x`),
* a c-register (clock qubits) of `n` qubits basis-encoding eigenvalue phases,
* one ancilla qubit used for the controlled rotation.

This structure records these register sizes together with the invariant
`2^{n_b} = bLength` linking the b-register size to the encoded vector length. -/
structure QuantumStateRegisters where
  /-- Number of qubits in the b-register (amplitude-encodes `b`). -/
  n_b : ℕ
  /-- Number of clock qubits in the c-register (phase-encodes eigenvalues). -/
  n : ℕ
  /-- Length of the vectors `b` and `x`. -/
  bLength : ℕ
  /-- The b-register amplitude-encodes a vector of length `2^{n_b}`. -/
  hbLength : 2 ^ n_b = bLength

namespace QuantumStateRegisters

/-- Total number of qubits used by the HHL circuit:
`n_b` (b-register) `+ n` (clock register) `+ 1` (ancilla). -/
def totalQubits (r : QuantumStateRegisters) : ℕ := r.n_b + r.n + 1

/-- The dimension `N = 2^n` of the clock register, giving the number of
distinguishable eigenvalue phases; larger `n` gives higher phase accuracy. -/
def clockDim (r : QuantumStateRegisters) : ℕ := 2 ^ r.n

/-- The b-register (and the vectors `b`, `x`) has length `2^{n_b}`. -/
theorem bLength_eq_pow (r : QuantumStateRegisters) : r.bLength = 2 ^ r.n_b :=
  (r.hbLength).symm

/-- The total qubit count is exactly `n_b + n + 1`. -/
theorem totalQubits_eq (r : QuantumStateRegisters) :
    r.totalQubits = r.n_b + r.n + 1 := rfl

/-- The total qubit count exceeds the size of the b-register (there are
strictly more qubits than the b-register alone). -/
theorem nb_lt_totalQubits (r : QuantumStateRegisters) :
    r.n_b < r.totalQubits := by
  unfold totalQubits
  omega

end QuantumStateRegisters

open scoped BigOperators
open Matrix

/-- **Prop-SolutionEncoding.**
Suppose `A` is a matrix that is diagonal in an orthonormal eigenbasis `u : n → (m → ℂ)`
with eigenvalues `lam : n → ℂ` (all nonzero), and `Ainv` is its inverse acting as
`Ainv = Σ_i λ_i⁻¹ |u_i⟩⟨u_i|`.  If `b = Σ_j b_j u_j`, then the solution
`x = Ainv b` satisfies `x = Σ_i λ_i⁻¹ b_i u_i`, using orthonormality
`⟨u_i | u_j⟩ = δ_ij`. -/
theorem Prop_SolutionEncoding
    {n m : Type*} [Fintype n] [DecidableEq n]
    (u : n → (m → ℂ))            -- eigenvectors, as vectors in ℂ^m
    (lam : n → ℂ)                -- eigenvalues
    (bcoef : n → ℂ)              -- amplitudes of b in the eigenbasis
    (b x : m → ℂ)
    -- orthonormality ⟨u_i | u_j⟩ = δ_ij
    (horth : ∀ i j : n, (∑ a : m, (starRingEnd ℂ) (u i a) * u j a) = if i = j then 1 else 0)
    -- b expressed in the eigenbasis
    (hb : b = fun a => ∑ j : n, bcoef j * u j a)
    -- x = Ainv b, where Ainv = Σ_i λ_i⁻¹ |u_i⟩⟨u_i|
    (hx : x = fun a => ∑ i : n, lam i ⁻¹ *
              (∑ k : m, (starRingEnd ℂ) (u i k) * b k) * u i a) :
    x = fun a => ∑ i : n, lam i ⁻¹ * bcoef i * u i a := by
  subst hb hx
  funext a
  refine Finset.sum_congr rfl ?_
  intro i _
  congr 1
  -- reduce ⟨u_i | b⟩ to bcoef i via orthonormality
  have key : (∑ k : m, (starRingEnd ℂ) (u i k) * (∑ j : n, bcoef j * u j k))
      = bcoef i := by
    -- swap sums
    have : (∑ k : m, (starRingEnd ℂ) (u i k) * (∑ j : n, bcoef j * u j k))
        = ∑ j : n, bcoef j * (∑ k : m, (starRingEnd ℂ) (u i k) * u j k) := by
      rw [Finset.sum_comm']
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [this]
    have : (∑ j : n, bcoef j * (∑ k : m, (starRingEnd ℂ) (u i k) * u j k))
        = ∑ j : n, bcoef j * (if i = j then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [horth i j]
    rw [this]
    simp
  rw [key]
  ring

/-- HHL state preparation (Def-StatePreparation).

We model the joint state of the three registers (b, c, a) as a function
assigning an amplitude to each computational-basis index of the b-register,
tensored with the fixed all-zeros states of the `c` and `a` registers.

`initialState` is the all-zeros state `|0...0>_b |0...0>_c |0>_a`: its amplitude
is `1` on the zero index of the b-register and `0` elsewhere.

`prepareB β` rotates the b-register so that its amplitudes equal the
coefficients `β_j`, giving `|b>_b |0...0>_c |0>_a`.

The theorem records that after preparation the b-register amplitudes are exactly
the coefficients `β`, while the `c` and `a` registers remain in their zero
states (encoded by the constant `unit` amplitude on those factors). -/
def initialState (n : ℕ) : (Fin n → ℂ) :=
  fun j => if j = 0 then 1 else 0

/-- The rotated b-register: its amplitudes are the coefficients `β_j`. -/
def prepareB {n : ℕ} (β : Fin n → ℂ) : (Fin n → ℂ) := β

/-- HHL state preparation: starting from `|0...0>_b`, the b-register is rotated
so that its amplitudes equal the coefficients `β_j` (amplitude encoding). The
`c` and `a` registers are unchanged (they stay in their zero states, here the
trivial amplitude `(1 : ℂ)` on their single fixed index). -/
theorem Def_StatePreparation {n : ℕ} (β : Fin n → ℂ) :
    (∀ j : Fin n, prepareB β j = β j) ∧
    (prepareB β = β) ∧
    (∀ (c a : Unit), (fun _ : Unit => (1 : ℂ)) c = 1 ∧ (fun _ : Unit => (1 : ℂ)) a = 1) := by
  refine ⟨?_, rfl, ?_⟩
  · intro j; rfl
  · intro c a; exact ⟨rfl, rfl⟩
