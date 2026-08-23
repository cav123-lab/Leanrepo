/-
  QSVT.SingularValues
  -------------------
  **Singular values, which Mathlib does not have.**

  A search of Mathlib for "singular value" returns nothing: there is no SVD, no
  polar decomposition, and no `singularValues`. This is the obstacle behind
  `qubitization_lifting`, whose conclusion is supposed to speak of the singular
  values of `A` but currently quantifies over an unconstrained `σs : Fin n → ℝ`
  (see `CORRECTNESS_AUDIT.md`). An existential with no defining property is
  exactly what let that axiom be wrong three times.

  What Mathlib *does* have is everything needed to define singular values
  directly, without building an SVD first:

  * `Matrix.isHermitian_transpose_mul_self A : (Aᴴ * A).IsHermitian`
  * `Matrix.IsHermitian.eigenvalues` — the spectral theorem for matrices
  * `Matrix.eigenvalues_conjTranspose_mul_self_nonneg` — those eigenvalues are `≥ 0`

  So `σⱼ(A) := √(λⱼ(AᴴA))` is well defined, and that is the definition below.
  This is the textbook definition; SVD is a *consequence* of it, not a
  prerequisite for it. Building the factorisation `A = UΣVᴴ` would be a far
  larger undertaking and is not needed to state what qubitization needs.

  ## Status

  This file gives the definition and its basic API. It does **not** yet connect
  to `qubitization_lifting` — see `Jordan.lean` and
  `CORRECTNESS_AUDIT.md` for the same warning. The missing step is the bridge
  identifying the principal angles of `Jordan.jordanOp` with the singular angles
  defined here, and until that exists this file stands alone.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import QSVT.BlockEncoding

namespace QSVT

open Matrix

-- `Matrix.PosSemidef` asks for `0 ≤ star x ⬝ᵥ M *ᵥ x`, a complex inequality.
-- ℂ's order is deliberately scoped so that it is not ambient; open it here.
open scoped ComplexOrder

variable {n : ℕ}

/-- **The singular values of a square complex matrix**, `σⱼ(A) = √(λⱼ(AᴴA))`.

    `AᴴA` is Hermitian and positive semidefinite, so its eigenvalues are real and
    nonnegative and the square root is honest. Indexed by the same type as the
    matrix, matching `Matrix.IsHermitian.eigenvalues`.

    No ordering is imposed. The textbook convention lists singular values in
    decreasing order; that is a presentational choice and imposing it here would
    require a sort, which nothing downstream needs. -/
noncomputable def singularValues (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_transpose_mul_self A).eigenvalues j)

/-- Singular values are nonnegative — immediate, since they are square roots. -/
theorem singularValues_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    0 ≤ singularValues A j :=
  Real.sqrt_nonneg _

/-- **The defining property**: `σⱼ² = λⱼ(AᴴA)`. This is the form the spectral
    theorem consumes, and it is where nonnegativity of the eigenvalues is used —
    without it `√` would not be a right inverse of squaring. -/
theorem singularValues_sq (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (singularValues A j) ^ 2
      = (Matrix.isHermitian_transpose_mul_self A).eigenvalues j :=
  Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A j)

/-- **The eigenvector equation, in terms of singular values.**

    `AᴴA` acts on its `j`-th spectral eigenvector by `σⱼ²`. This is the form a
    qubitization bridge would consume: it ties the scalar `σⱼ` to a concrete
    vector, which is precisely what the existential `σs` in
    `qubitization_lifting` fails to do. -/
theorem conjTranspose_mul_self_mulVec_eigenvectorBasis
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (Aᴴ * A).mulVec ⇑((Matrix.isHermitian_transpose_mul_self A).eigenvectorBasis j)
      = ((singularValues A j ^ 2 : ℝ) : ℂ)
          • ⇑((Matrix.isHermitian_transpose_mul_self A).eigenvectorBasis j) := by
  rw [singularValues_sq]
  simpa [RCLike.real_smul_eq_coe_smul] using
    (Matrix.isHermitian_transpose_mul_self A).mulVec_eigenvectorBasis j

/-- A singular value vanishes exactly when the corresponding eigenvalue does. -/
theorem singularValues_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    singularValues A j = 0
      ↔ (Matrix.isHermitian_transpose_mul_self A).eigenvalues j = 0 := by
  rw [singularValues, Real.sqrt_eq_zero']
  exact ⟨fun h => le_antisymm h (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A j),
         fun h => le_of_eq h⟩

/-! ### The bound: a block of a unitary is a contraction

    For `qubitization_lifting` the relevant matrix is the flag-`0` block of a
    block-encoding, and what is needed is that its singular values are at most
    one.

    The usual argument runs through norms: `‖Bx‖ ≤ ‖Ux'‖ = ‖x‖` for `x'` the
    embedding of `x` into the flag-`0` sector. That requires summing over a
    subset of the index type and comparing with the full sum. There is a shorter
    route that stays inside matrix algebra: unitarity of `U` says the flag-`0`
    diagonal block of `UᴴU` is the identity, and that block is exactly
    `BᴴB + CᴴC` where `C` is the block below `B`. So `I − BᴴB = CᴴC`, which is
    positive semidefinite for free. No norms, no subset sums. -/

/-- The flag-`0` diagonal block of `U`. For a block-encoding this is `A/α`
    (`flagBlock_eq_of_blockEncoding`). -/
def flagBlock (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => U (0, i) (0, j)

/-- The block directly below `flagBlock`: flag-`1` rows, flag-`0` columns.
    It is the "leakage" out of the encoded sector, and it is exactly what
    accounts for the deficit `I − BᴴB`. -/
def offBlock (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => U (1, i) (0, j)

/-- For a block-encoding, the flag-`0` block really is `A/α`. This is what makes
    the bound below a statement about `A`, and not merely about `U`. -/
theorem flagBlock_eq_of_blockEncoding {α : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hbe : IsBlockEncoding α A U) :
    flagBlock U = Matrix.of fun i j => A i j / (α : ℂ) := by
  ext i j
  exact hbe.block i j

/-- **The column-isometry identity** `BᴴB + CᴴC = I`.

    This is the whole content of the bound. It is the flag-`0` diagonal block of
    `UᴴU = I`, with the sum over `Fin 2 × Fin n` split into its two flag
    sectors. -/
theorem flagBlock_add_offBlock {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : Uᴴ * U = 1) :
    (flagBlock U)ᴴ * flagBlock U + (offBlock U)ᴴ * offBlock U = 1 := by
  ext i j
  have h := congrFun (congrFun hU (0, i)) (0, j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq, true_and] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flagBlock, offBlock, Matrix.of_apply, Matrix.one_apply]
  exact h

/-- **`I − BᴴB` is positive semidefinite**: it equals `CᴴC`. -/
theorem one_sub_flagBlock_posSemidef {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : Uᴴ * U = 1) :
    (1 - (flagBlock U)ᴴ * flagBlock U).PosSemidef := by
  have hEq : (1 : Matrix (Fin n) (Fin n) ℂ) - (flagBlock U)ᴴ * flagBlock U
      = (offBlock U)ᴴ * offBlock U := by
    rw [← flagBlock_add_offBlock hU]; abel
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Every eigenvalue of `BᴴB` is at most one.**

    Evaluate `I − BᴴB ⪰ 0` at the `j`-th eigenvector `e`. Since `e` is a unit
    vector, `⟪e, e⟫ = 1`, and `Re ⟪e, BᴴB e⟫` is the eigenvalue by
    `Matrix.IsHermitian.eigenvalues_eq`. So `0 ≤ 1 − λⱼ`. -/
theorem eigenvalues_le_one_of_posSemidef_sub {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian)
    (hsub : ((1 : Matrix (Fin n) (Fin n) ℂ) - M).PosSemidef) (j : Fin n) :
    hM.eigenvalues j ≤ 1 := by
  have hnorm :
      dotProduct (star ⇑(hM.eigenvectorBasis j)) ⇑(hM.eigenvectorBasis j) = 1 := by
    have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal j j
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using h
  have key : dotProduct (star ⇑(hM.eigenvectorBasis j))
      (M *ᵥ ⇑(hM.eigenvectorBasis j)) = ((hM.eigenvalues j : ℝ) : ℂ) := by
    -- `Complex.real_smul`, not `RCLike.real_smul_eq_coe_smul`: the latter
    -- produces `RCLike.ofReal`, which is a different coercion path from the
    -- `Complex.ofReal` in the statement, and the two do not close by `rfl`.
    rw [hM.mulVec_eigenvectorBasis j, dotProduct_smul, hnorm,
      Complex.real_smul, mul_one]
  have hps := hsub.2 ⇑(hM.eigenvectorBasis j)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm, key,
    Complex.nonneg_iff] at hps
  have hre := hps.1
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith

theorem eigenvalues_flagBlock_le_one {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : Uᴴ * U = 1) (j : Fin n) :
    (Matrix.isHermitian_transpose_mul_self (flagBlock U)).eigenvalues j ≤ 1 :=
  eigenvalues_le_one_of_posSemidef_sub _ (one_sub_flagBlock_posSemidef hU) j

/-- **The bound.** Singular values of the flag-`0` block of a unitary are at
    most one. -/
theorem singularValues_flagBlock_le_one
    {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hU : Uᴴ * U = 1) (j : Fin n) :
    singularValues (flagBlock U) j ≤ 1 := by
  rw [singularValues, Real.sqrt_le_one]
  exact eigenvalues_flagBlock_le_one hU j

/-- **The bound, for a block-encoding.** Combined with
    `flagBlock_eq_of_blockEncoding`, this says the singular values of `A/α` lie
    in `[0, 1]` — which is exactly the range `qubitization_lifting` needs, and
    the reason a block-encoding must subnormalize. -/
theorem singularValues_le_one_of_blockEncoding {α : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hbe : IsBlockEncoding α A U) (j : Fin n) :
    singularValues (flagBlock U) j ≤ 1 :=
  singularValues_flagBlock_le_one (((isUnitary_iff U).mp hbe.unitary).1) j

/-- Packaged: the singular values of a block-encoded matrix lie in `[0,1]`. -/
theorem singularValues_mem_unitInterval_of_blockEncoding {α : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hbe : IsBlockEncoding α A U) (j : Fin n) :
    0 ≤ singularValues (flagBlock U) j ∧ singularValues (flagBlock U) j ≤ 1 :=
  ⟨singularValues_nonneg _ j, singularValues_le_one_of_blockEncoding hbe j⟩

/-! ## The Hermitian case, and the signed spectrum

    `qubitization_lifting` carries the hypothesis `Uᴴ = U`. That hypothesis does
    more than make the walk operator a rotation: it forces the encoded block `B`
    to be Hermitian, and a Hermitian `B` has a *real, signed* spectrum
    `λⱼ ∈ [−1,1]` whose absolute values are the singular values.

    This is the missing vocabulary. The refutation in `Bridge.lean` showed that
    the quantity the axiom needs is signed, so it cannot be `singularValues`
    (nonnegative by construction). It is `hB.eigenvalues` — signed, defined, and
    equal in magnitude to the singular values. -/

/-- **`Uᴴ = U` forces the encoded block to be Hermitian.**

    Immediate from the definitions, but load-bearing: it is what supplies a real
    spectrum for `B`, and hence a *defined* replacement for the existentially
    quantified `σs` of the old axiom. -/
theorem flagBlock_isHermitian {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hHerm : Uᴴ = U) : (flagBlock U).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hHerm ((0 : Fin 2), i)) ((0 : Fin 2), j)
  simpa [flagBlock, Matrix.conjTranspose_apply] using h

/-- **The Gram matrix acts as `λ²` on `B`'s own eigenvectors.**

    If `B` is Hermitian and `B e = λ e`, then
    `BᴴB e = Bᴴ(λ e) = λ B e = λ² e`. So the singular value attached to the
    singular vector `e` is `|λ|`.

    We state this as a Rayleigh quotient rather than as an equation between
    `singularValues B j` and `|hB.eigenvalues j|`, and the reason is worth
    recording: `hB.eigenvectorBasis` and
    `(isHermitian_transpose_mul_self B).eigenvectorBasis` come from two
    *independent* applications of the spectral theorem. Mathlib fixes no common
    ordering, so the two `j` indices need not name the same vector. Claiming
    `singularValues B j = |hB.eigenvalues j|` would be asserting an index
    coincidence we have no right to. The Rayleigh form says exactly what is
    true and no more. -/
theorem rayleigh_gram_eq_sq_eigenvalue {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (j : Fin n) :
    dotProduct (star ⇑(hB.eigenvectorBasis j))
        ((Bᴴ * B) *ᵥ ⇑(hB.eigenvectorBasis j))
      = ((hB.eigenvalues j ^ 2 : ℝ) : ℂ) := by
  have hnorm :
      dotProduct (star ⇑(hB.eigenvectorBasis j)) ⇑(hB.eigenvectorBasis j) = 1 := by
    have h := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal j j
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using h
  rw [← Matrix.mulVec_mulVec, hB.mulVec_eigenvectorBasis j, Matrix.mulVec_smul,
    hB.eq, hB.mulVec_eigenvectorBasis j, smul_smul, dotProduct_smul, hnorm,
    Complex.real_smul, mul_one]
  norm_num [sq]

/-- **The signed spectrum of a Hermitian contraction lies in `[−1,1]`.**

    Evaluate `1 − BᴴB ⪰ 0` at `B`'s own `j`-th eigenvector. By
    `rayleigh_gram_eq_sq_eigenvalue` the quadratic form there is `λⱼ²`, so
    `λⱼ² ≤ 1`.

    Note this is a *different* evaluation point from
    `eigenvalues_le_one_of_posSemidef_sub`, which tests the same PSD matrix at
    the eigenvectors of `BᴴB`. Same inequality, different basis, different
    conclusion: that one bounds `σⱼ²`, this one bounds `λⱼ²`. -/
theorem abs_eigenvalues_le_one_of_isHermitian {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian)
    (hsub : ((1 : Matrix (Fin n) (Fin n) ℂ) - Bᴴ * B).PosSemidef) (j : Fin n) :
    |hB.eigenvalues j| ≤ 1 := by
  have hnorm :
      dotProduct (star ⇑(hB.eigenvectorBasis j)) ⇑(hB.eigenvectorBasis j) = 1 := by
    have h := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal j j
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using h
  have hps := hsub.2 ⇑(hB.eigenvectorBasis j)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm,
    rayleigh_gram_eq_sq_eigenvalue hB j, Complex.nonneg_iff] at hps
  have hre := hps.1
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
  have hsq : hB.eigenvalues j ^ 2 ≤ 1 := by linarith
  rw [abs_le]
  constructor <;> nlinarith [hsq, sq_nonneg (hB.eigenvalues j)]

/-- **The eigenvalues of a block-encoded Hermitian block lie in `[−1,1]`.**

    This is the bound `qubitization_lifting` actually needs, and unlike the old
    `|σⱼ| ≤ 1` it is now a statement about a *defined* quantity rather than an
    existentially chosen one. It is also exactly what `qsp_characterization`
    consumes downstream. -/
theorem abs_eigenvalues_flagBlock_le_one
    {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hU : Uᴴ * U = 1)
    (hHerm : Uᴴ = U) (j : Fin n) :
    |(flagBlock_isHermitian hHerm).eigenvalues j| ≤ 1 :=
  abs_eigenvalues_le_one_of_isHermitian _ (one_sub_flagBlock_posSemidef hU) j

end QSVT
