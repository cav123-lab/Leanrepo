/-
  QSVT.Bridge
  -----------
  **Connecting Jordan's lemma to singular values.**

  `Jordan.lean` proves Jordan's lemma for an arbitrary pair of projectors.
  `SingularValues.lean` defines singular values and bounds them for a
  block-encoding. Until now neither referenced the other, and neither
  referenced the QSVT development — three correct, disconnected components.
  This file is the first edge between them.

  ## The identification

  Qubitization concerns two projectors: the flag projector `Π = flagProj n`, and
  its pullback `Q = UᴴΠU` along the block-encoding. The claim is that the
  principal angles between their ranges are the singular angles of the encoded
  block. Concretely, the Jordan operator of that pair,

      jordanOp Π Q = Π · UᴴΠU · Π,

  has flag-`0` block exactly `BᴴB`, where `B = flagBlock U = A/α`:

  * the outer `Π`s are diagonal, so they merely select the flag-`0` block;
  * the inner `Π` kills the flag-`1` half of the sum defining `(UᴴΠU)₀₀`,
    leaving `∑ₘ conj(U₍₀,ₘ₎₍₀,ᵢ₎) · U₍₀,ₘ₎₍₀,ⱼ₎`, which is `(BᴴB)ᵢⱼ`.

  Since `σⱼ(B)² = λⱼ(BᴴB)` by definition (`singularValues_sq`), the eigenvalues
  of the Jordan operator on the encoded sector are the *squared singular values*
  of `A/α`. That is the bridge.

  ## Status

  Proved here: the matrix identity at the level of entries; that the pullback is
  a genuine projector, so every result in `Jordan.lean` applies to the pair; and
  that the Jordan operator vanishes off the flag-`0` block, which together with
  the entry identity determines it completely — `BᴴB` on the encoded sector,
  `0` elsewhere.

  Not proved: that the circuit *acts* the way qubitization says it does. That is
  the geometric content of GSLW Thm 17 and remains `qubitization_lifting`. What
  the bridge did accomplish is to fix the axiom's *statement*: it showed the
  quantity in the `σ` slot must be signed (below), which combined with
  `flagBlock_isHermitian` identifies it as an eigenvalue of the encoded block
  rather than a singular value. The axiom is no longer existentially quantified.
-/
import QSVT.Jordan
import QSVT.SingularValues
-- Needed for `qsvtCircuit`, `projPhase`, `walkOp`, `qspPoly`. Without it those
-- names are silently captured by `autoImplicit` and every use fails with
-- "function expected at ... : ?m", which is the usual disguise of a missing
-- import in this development.
import QSVT.QSVT

namespace QSVT

open Matrix

variable {n : ℕ}

/-- **The pulled-back flag projector** `Q = UᴴΠU`.

    Qubitization is about the pair `(Π, UᴴΠU)`: the encoded sector, and its
    preimage under the block-encoding. -/
noncomputable def pullbackProj (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  Uᴴ * flagProj n * U

/-- The pullback is a projector: Hermitian because `Π` is, idempotent because
    `UUᴴ = 1` collapses the middle. This is what lets every result in
    `Jordan.lean` be applied to the pair `(Π, UᴴΠU)`. -/
theorem pullbackProj_isProjector {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : IsUnitary U) : IsProjector (pullbackProj U) where
  idem := by
    have hUUH : U * Uᴴ = 1 := ((isUnitary_iff U).mp hU).2
    show (Uᴴ * flagProj n * U) * (Uᴴ * flagProj n * U) = Uᴴ * flagProj n * U
    calc (Uᴴ * flagProj n * U) * (Uᴴ * flagProj n * U)
        = Uᴴ * flagProj n * (U * Uᴴ) * flagProj n * U := by noncomm_ring
      _ = Uᴴ * (flagProj n * flagProj n) * U := by
          rw [hUUH]; noncomm_ring
      _ = Uᴴ * flagProj n * U := by
          rw [(flagProj_isProjector n).idem]
  herm := by
    show (Uᴴ * flagProj n * U)ᴴ = Uᴴ * flagProj n * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (flagProj_isProjector n).herm,
      Matrix.mul_assoc]

/-- **The outer projectors only select the flag-`0` block.**
    `Π` is diagonal with a `1` at every flag-`0` index, so conjugating by it
    leaves that block untouched. -/
theorem jordanOp_flagProj_apply
    (Q : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (i j : Fin n) :
    Jordan.jordanOp (flagProj n) Q (0, i) (0, j) = Q (0, i) (0, j) := by
  simp [Jordan.jordanOp, flagProj, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- **THE BRIDGE.**

    The Jordan operator of the pair `(Π, UᴴΠU)` has flag-`0` block exactly the
    Gram matrix `BᴴB` of the block-encoded matrix. Combined with
    `singularValues_sq`, its eigenvalues on that block are `σⱼ(A/α)²`: Jordan's
    principal angles are the singular angles. -/
theorem jordanOp_pullback_eq_gram
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (i j : Fin n) :
    Jordan.jordanOp (flagProj n) (pullbackProj U) (0, i) (0, j)
      = ((flagBlock U)ᴴ * flagBlock U) i j := by
  rw [jordanOp_flagProj_apply]
  simp only [pullbackProj, flagProj, flagBlock, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

/-- The same statement as a matrix equation on the flag-`0` block. -/
theorem jordanOp_pullback_submatrix
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    (Jordan.jordanOp (flagProj n) (pullbackProj U)).submatrix
        (fun i => ((0 : Fin 2), i)) (fun j => ((0 : Fin 2), j))
      = (flagBlock U)ᴴ * flagBlock U := by
  ext i j
  exact jordanOp_pullback_eq_gram U i j

/-- **The Jordan operator vanishes off the flag-`0` block.**
    `Π` is diagonal with a zero at every flag-`1` index, so conjugating by it
    annihilates everything outside the encoded sector. With
    `jordanOp_pullback_submatrix` this determines the operator completely: it is
    `BᴴB` on the encoded sector and `0` elsewhere. -/
theorem jordanOp_flagProj_eq_zero
    (Q : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (a b : Fin 2 × Fin n) (h : a.1 ≠ 0 ∨ b.1 ≠ 0) :
    Jordan.jordanOp (flagProj n) Q a b = 0 := by
  simp only [Jordan.jordanOp, flagProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases h with h | h <;> simp [h]

/-! ### Why `singularValues` is the wrong replacement — and what the right one is

    The obvious move, once the bridge exists, is to replace the existentially
    quantified `σs` of the old `qubitization_lifting` with the *defined*
    `singularValues (flagBlock U)`. An axiom whose witness is defined cannot
    absorb errors the way an existential one can, and absorbing errors is
    exactly what let that axiom be wrong repeatedly.

    That move is **wrong**, and the development contains the witness. Take
    `n = 1`, `A = −1`, `α = 1`, `U = −1` — Hermitian, so it satisfies `hHerm`,
    and an exact block-encoding by `UnsoundQubitization.negOne_blockEncoding`.
    Then `flagBlock U = (−1)`, so `BᴴB = (1)` and `σ₀ = √1 = +1`. But at
    `φs = [0,0]` the circuit is `walkOp (−1) = diag(−1, 1)`, whose `(0,0)` entry
    is `−1`. Singular values are nonnegative by construction
    (`singularValues_nonneg`); the quantity in that slot is not.

    `singularValues_cannot_replace_sigma` below records this. It remains true and
    is worth keeping, because it is what identified the *sign* as the obstruction
    and so pointed at the fix.

    **The right replacement.** `hHerm` forces the encoded block `B` to be
    Hermitian (`flagBlock_isHermitian`), and a Hermitian `B` has a real, signed
    spectrum whose absolute values are its singular values. So the defined
    quantity the axiom needs is `hB.eigenvalues` — signed, unlike
    `singularValues`, and determined by `U`, unlike the old `∃ σs`.

    That fix alone is not sufficient, because the *entry* was also wrong: see
    `UnsoundQubitization.mixture_refutes_entrywise_lifting`. Both changes were
    needed, and `qubitization_lifting` now carries them. -/

/-- Zero phase collapses the projector-controlled phase to the identity. -/
private theorem projPhase_zero' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : projPhase 0 P = 1 := by
  simp only [projPhase, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
    one_smul]
  abel

/-- At the witness, the circuit's flag-`0` diagonal entry is `−1`. -/
theorem qsvtCircuit_negOne_pair_entry :
    (qsvtCircuit (-1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) [0, 0]) (0, 0) (0, 0)
      = -1 := by
  rw [qsvtCircuit_cons_cons, qsvtCircuit_singleton, projPhase_zero', one_mul,
    mul_one]
  simp [walkOp, reflection, flagProj, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Matrix.neg_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one]

/-- **The strengthening is refuted.** No statement of the form
    "circuit entry `= qspPoly φs (singularValues …)`" can hold, because at the
    witness it forces a singular value to be `−1`. -/
theorem singularValues_cannot_replace_sigma :
    ¬ (∀ (φs : List ℝ) (j : Fin 1),
        (qsvtCircuit (-1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) φs) (0, j) (0, j)
          = qspPoly φs (singularValues (flagBlock (-1)) j)) := by
  intro h
  have h0 := h [0, 0] 0
  rw [qsvtCircuit_negOne_pair_entry] at h0
  -- The scalar side at `[0,0]` is `W σ`, whose `(0,0)` entry is `σ`.
  rw [qspPoly, qspSequence_cons_cons, qspSequence_singleton, phaseOp_zero,
    one_mul, mul_one] at h0
  -- `h0 : (-1 : ℂ) = (σ : ℂ)`; compare real parts.
  have hre := congrArg Complex.re h0
  simp [W] at hre
  linarith [singularValues_nonneg
    (flagBlock (-1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)) 0]

/-! ## The corrected pair: `(Π, P_U)`

    The bridge above uses the pair `(Π, UᴴΠU)`, whose Jordan operator is `BᴴB`.
    That is the right object for *singular* values, and it is the wrong object
    for `qubitization_lifting`, because squaring destroys the sign — the very
    defect `singularValues_cannot_replace_sigma` exhibits.

    `hHerm` supplies a better pair. A Hermitian unitary satisfies `U² = 1`, so
    `U` is itself a *reflection*, and

        walkOp U = (2Π − I)·U

    is a product of two reflections. The projector belonging to the second one is
    `P_U = (I + U)/2`, the `+1` eigenprojector of `U`, and the Jordan operator of
    `(Π, P_U)` has flag-`0` block `(I + B)/2` — an *affine* function of `B`, so
    the spectrum is recovered with its signs intact:

        λⱼ  =  2·⟪vⱼ, ((I+B)/2) vⱼ⟫ − 1.

    Contrast `rayleigh_gram_eq_sq_eigenvalue`, which yields `λⱼ²`.

    This is also the pair whose Jordan blocks are invariant under `walkOp U`
    itself, not merely under `(walkOp U)² = R_Π R_Q`. That is what a proof of
    `qubitization_lifting` needs, and it is why the pair matters beyond
    bookkeeping. -/

/-- **A Hermitian unitary is an involution.** `U·U = Uᴴ·U = 1`.
    This is the fact that makes `U` a reflection, and it is the only place
    `hHerm` and unitarity are used together here. -/
theorem sq_eq_one_of_herm_unitary {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : IsUnitary U) (hHerm : Uᴴ = U) : U * U = 1 := by
  have h := ((isUnitary_iff U).mp hU).1
  rwa [hHerm] at h

/-- **The `+1` eigenprojector of the reflection `U`**, i.e. `P_U = (I + U)/2`. -/
noncomputable def plusProj (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  (2⁻¹ : ℂ) • (1 + U)

/-- `P_U` is a projector: Hermitian because `U` is, idempotent because `U² = 1`
    collapses `(1+U)² = 2(1+U)`. Jordan's lemma therefore applies to the pair
    `(Π, P_U)`. -/
theorem plusProj_isProjector {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : IsUnitary U) (hHerm : Uᴴ = U) : IsProjector (plusProj U) where
  idem := by
    have hsq := sq_eq_one_of_herm_unitary hU hHerm
    show ((2⁻¹ : ℂ) • (1 + U)) * ((2⁻¹ : ℂ) • (1 + U)) = (2⁻¹ : ℂ) • (1 + U)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : (1 + U) * (1 + U) = 1 + U + U + U * U := by noncomm_ring
    rw [h1, hsq]
    have h2 : (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) + U + U + 1
        = (1 + U) + (1 + U) := by abel
    rw [h2, smul_add, ← add_smul]
    norm_num
  herm := by
    show ((2⁻¹ : ℂ) • (1 + U))ᴴ = (2⁻¹ : ℂ) • (1 + U)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hHerm]
    norm_num

/-- **THE CORRECTED BRIDGE.**

    The Jordan operator of `(Π, P_U)` has flag-`0` block `(I + B)/2`. Compare
    `jordanOp_pullback_eq_gram`, which gives `BᴴB` for the other pair: this one
    is affine in `B` where that one is quadratic, which is exactly the
    difference between keeping and losing the sign. -/
theorem jordanOp_plusProj_eq_shifted
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (i j : Fin n) :
    Jordan.jordanOp (flagProj n) (plusProj U) (0, i) (0, j)
      = ((2⁻¹ : ℂ) • (1 + flagBlock U)) i j := by
  rw [jordanOp_flagProj_apply]
  simp [plusProj, flagBlock, Matrix.one_apply, Prod.ext_iff]

/-- The same statement as a matrix equation on the flag-`0` block. -/
theorem jordanOp_plusProj_submatrix
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    (Jordan.jordanOp (flagProj n) (plusProj U)).submatrix
        (fun i => ((0 : Fin 2), i)) (fun j => ((0 : Fin 2), j))
      = (2⁻¹ : ℂ) • (1 + flagBlock U) := by
  ext i j
  exact jordanOp_plusProj_eq_shifted U i j

/-- **The shifted Jordan operator's Rayleigh quotient is `(1 + λⱼ)/2`.**
    Stated at `B`'s own eigenvector, for the same index-ordering reason as
    `rayleigh_gram_eq_sq_eigenvalue`. -/
theorem rayleigh_shifted_eq_eigenvalue {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (j : Fin n) :
    dotProduct (star ⇑(hB.eigenvectorBasis j))
        (((2⁻¹ : ℂ) • (1 + B)) *ᵥ ⇑(hB.eigenvectorBasis j))
      = (2⁻¹ : ℂ) * (1 + (hB.eigenvalues j : ℂ)) := by
  have hnorm :
      dotProduct (star ⇑(hB.eigenvectorBasis j)) ⇑(hB.eigenvectorBasis j) = 1 := by
    have h := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal j j
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using h
  rw [Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.one_mulVec,
    hB.mulVec_eigenvectorBasis j, dotProduct_smul, dotProduct_add,
    dotProduct_smul, hnorm, Complex.real_smul, mul_one, smul_eq_mul]

/-- **The sign is recovered.** `λⱼ = 2·⟪vⱼ, ((I+B)/2) vⱼ⟫ − 1`.

    This is the payoff of changing the pair: the signed eigenvalue that
    `qubitization_lifting` quantifies over is now a *proved* function of a Jordan
    operator, rather than something the axiom nominates. -/
theorem plusProj_recovers_sign {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (j : Fin n) :
    2 * dotProduct (star ⇑(hB.eigenvectorBasis j))
        (((2⁻¹ : ℂ) • (1 + B)) *ᵥ ⇑(hB.eigenvectorBasis j)) - 1
      = (hB.eigenvalues j : ℂ) := by
  rw [rayleigh_shifted_eq_eigenvalue hB j]; ring

/-- **The old pair is sign-blind, formally.** Its Rayleigh quotient at `vⱼ` is
    literally unchanged when `λⱼ` is replaced by `−λⱼ`, so no argument routed
    through `BᴴB` can determine the sign — irrespective of how much further
    theory is built. This is the abstract form of the concrete refutation in
    `singularValues_cannot_replace_sigma`. -/
theorem gram_is_sign_blind {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (j : Fin n) :
    dotProduct (star ⇑(hB.eigenvectorBasis j))
        ((Bᴴ * B) *ᵥ ⇑(hB.eigenvectorBasis j))
      = (((-hB.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
  rw [rayleigh_gram_eq_sq_eigenvalue hB j]
  norm_num

end QSVT
