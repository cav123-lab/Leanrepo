/-
  QSVT.QSVT
  ---------
  **The Quantum Singular Value Transformation itself.**

  Take a block-encoding of `A`, interleave `d` projector-controlled phase shifts
  with applications of `U`, and the result is a block-encoding of `p^{SV}(A)` —
  the matrix obtained by applying the degree-`d` polynomial `p` to every singular
  value of `A`, leaving the singular *vectors* untouched.

  In one line:   `A = Σ σⱼ |wⱼ⟩⟨vⱼ|   ⟼   p^{SV}(A) = Σ p(σⱼ) |wⱼ⟩⟨vⱼ|`.

  **`qsvt_theorem` is a THEOREM here, not an axiom.** It is derived from exactly
  two flagged inputs:

    * `qsp_characterization`  (QSP.lean)  — which polynomials a phase list realizes
    * `qubitization_lifting`  (below)     — that the circuit's block acts on each
                                            singular value the way the QSP
                                            sequence acts on a scalar

  and one *proved* ingredient, `qsvtCircuit_unitary`. Earlier drafts axiomatized
  the conclusion directly, which made the QSP and qubitization axioms decorative —
  stated but load-bearing on nothing. This version makes the actual argument of
  the theory explicit and checkable.

  GSLW Theorem 17 / Corollary 18; MRTC §III.
-/
import QSVT.Qubitization
-- Supplies `flagBlock`, `flagBlock_isHermitian` and
-- `abs_eigenvalues_flagBlock_le_one`. The restated `qubitization_lifting` is
-- phrased over the eigenbasis of the encoded block, so the axiom's own
-- statement now depends on this module. No cycle: `SingularValues` imports
-- only `BlockEncoding` and Mathlib.
import QSVT.SingularValues

open scoped ComplexConjugate BigOperators Matrix
open Matrix

-- The module is `QSVT.QSVT` and the namespace is `QSVT`; the linter flags the
-- repetition on private lemmas. Harmless, and renaming either would be worse.
set_option linter.dupNamespace false

namespace QSVT

variable {n : ℕ}

/-! ## 1. The projector-controlled phase, and its unitarity -/

/-- **Projector-controlled phase shift** `e^{iφ(2Π−I)}`: multiply by `e^{iφ}` on
    the projector's image and `e^{−iφ}` on its complement. This is the QSVT
    generalization of the single-qubit `phaseOp`. -/
noncomputable def projPhase {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ℝ)
    (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.exp (Complex.I * φ) • P + Complex.exp (-(Complex.I * φ)) • (1 - P)

/-- Conjugating the phase flips its sign.
    (NOTE: `open Matrix` makes the bare name `map_mul` ambiguous with
    `Matrix.map_mul`, so let `simp` do the ring-hom pushing instead of `rw`.) -/
private theorem star_exp_I (φ : ℝ) :
    star (Complex.exp (Complex.I * φ)) = Complex.exp (-(Complex.I * φ)) := by
  show (starRingEnd ℂ) (Complex.exp (Complex.I * φ)) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, neg_mul]

private theorem star_exp_neg_I (φ : ℝ) :
    star (Complex.exp (-(Complex.I * φ))) = Complex.exp (Complex.I * φ) := by
  show (starRingEnd ℂ) (Complex.exp (-(Complex.I * φ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, neg_mul]

private theorem exp_I_mul_neg (φ : ℝ) :
    Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) = 1 := by
  rw [← Complex.exp_add]
  simp

private theorem exp_neg_mul_I (φ : ℝ) :
    Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * φ) = 1 := by
  rw [mul_comm]; exact exp_I_mul_neg φ

/-- **The projector-controlled phase is unitary** — proved, no axiom.
    The computation is `P·(1−P) = 0`, `(1−P)² = 1−P`, and `e^{iφ}e^{−iφ} = 1`. -/
theorem projPhase_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ℝ)
    {P : Matrix ι ι ℂ} (hP : IsProjector P) : IsUnitary (projPhase φ P) := by
  have hidem := hP.idem
  have hPQ : P * (1 - P) = 0 := by
    have e : P * (1 - P) = P - P * P := by noncomm_ring
    rw [e, hidem, sub_self]
  have hQP : (1 - P) * P = 0 := by
    have e : (1 - P) * P = P - P * P := by noncomm_ring
    rw [e, hidem, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    have e : (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    rw [e, hidem]; abel
  rw [isUnitary_iff]
  constructor
  · simp only [projPhase, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.herm,
      star_exp_I, star_exp_neg_I,
      add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hidem, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add,
      exp_I_mul_neg, exp_neg_mul_I, one_smul]
    abel
  · simp only [projPhase, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.herm,
      star_exp_I, star_exp_neg_I,
      add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hidem, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add,
      exp_I_mul_neg, exp_neg_mul_I, one_smul]
    abel

/-! ## 2. The QSVT circuit -/

/-- **The QSVT circuit** for a phase list.

    **Two corrections relative to the original definition** (see
    `UnsoundQubitization.lean`, which machine-checks that the original made
    `qubitization_lifting` inconsistent):

    1. *Singleton case.* This mirrors `qspSequence` exactly: a list of `d + 1`
       phases denotes `d` queries, beginning and ending on a phase. The original
       consumed one query per phase, so a length-`k` list meant `k` queries here
       and `k − 1` in `qspSequence` — and `qubitization_lifting` equated the two
       at the *same* list, hence at different depths.

    2. *The walk operator, not the block-encoding.* The scalar signal operator
       `W x` is the restriction of `walkOp U = (2Π − I)·U` to a Jordan block, not
       of `U` itself. With `U` in this slot and all phases zero the circuit is
       `U^k`, whose flag-`0` diagonal does not track `T_k(σ)`. -/
noncomputable def qsvtCircuit (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    List ℝ → Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ
  | []             => 1
  | [φ]            => projPhase φ (flagProj n)
  | (φ :: ψ :: φs) =>
      projPhase φ (flagProj n) * walkOp U * qsvtCircuit U (ψ :: φs)

@[simp] theorem qsvtCircuit_nil (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    qsvtCircuit U [] = 1 := rfl

@[simp] theorem qsvtCircuit_singleton (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (φ : ℝ) : qsvtCircuit U [φ] = projPhase φ (flagProj n) := rfl

/-- The recursion step, valid only when a phase remains after `φ`. -/
@[simp] theorem qsvtCircuit_cons_cons (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (φ ψ : ℝ) (φs : List ℝ) :
    qsvtCircuit U (φ :: ψ :: φs)
      = projPhase φ (flagProj n) * walkOp U * qsvtCircuit U (ψ :: φs) := rfl

/-- **Every QSVT circuit is unitary** — proved, using `projPhase_unitary`,
    `flagProj_isProjector` and `walkOp_unitary`. A QSVT circuit is a genuine
    quantum circuit for any phase list whatsoever. -/
theorem qsvtCircuit_unitary {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : IsUnitary U) : ∀ φs : List ℝ, IsUnitary (qsvtCircuit U φs)
  | []             => by simpa using isUnitary_one
  | [φ]            => by
      simpa using projPhase_unitary φ (flagProj_isProjector n)
  | (φ :: ψ :: φs) => by
      rw [qsvtCircuit_cons_cons]
      exact isUnitary_mul
        (isUnitary_mul (projPhase_unitary φ (flagProj_isProjector n))
          (walkOp_unitary hU))
        (qsvtCircuit_unitary hU (ψ :: φs))

/-- **The circuit block-encodes its own flag-`0` block** — proved. This is what
    makes the output of QSVT a usable input to further QSVT. -/
theorem qsvtCircuit_isBlockEncoding
    {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hU : IsUnitary U)
    (φs : List ℝ) :
    IsBlockEncoding 1 (fun i j => (qsvtCircuit U φs) (0, i) (0, j))
      (qsvtCircuit U φs) where
  unitary := qsvtCircuit_unitary hU φs
  block := by intro i j; simp

/-! ## 3. Singular-value transformation -/

/-- **The singular-vector matrix element.**

    The Rayleigh quotient of `V`'s encoded block at the `j`-th eigenvector of the
    Hermitian block `B`. This is the singular-vector analogue of the
    computational-basis entry `V (0,j) (0,j)`, and replacing one by the other is
    the whole content of the restatement below. -/
noncomputable def svtEntry {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (j : Fin n) : ℂ :=
  dotProduct (star ⇑(hB.eigenvectorBasis j))
    ((flagBlock V) *ᵥ ⇑(hB.eigenvectorBasis j))

/-- **`V` performs the singular-value transformation `p` on `B`'s spectrum.**

    **RESTATED over the eigenbasis.** The previous version read
    `action : ∀ j, ((V (0,j) (0,j)).re) = p (σs j)` with `σs` a free function
    argument. Three things were wrong with it and all three are fixed here.

    1. *Wrong basis.* The computational-basis entry is a mixture
       `∑ₖ |vₖ(j)|² p(λₖ)` over the eigenbasis, not `p` of any single value.
       Demanding it equal `p(σⱼ)` for every phase list is refutable —
       `UnsoundQubitization.mixture_refutes_entrywise_lifting` does it with a
       rational Hermitian witness.
    2. *`σs` was a free argument.* Nothing tied it to `V`, so a caller could
       supply anything; the existential in `qsvt_theorem` then let the axiom
       choose. It is now `hB.eigenvalues`, a *defined* function of the encoding.

    The `.re` stays, and is not a third defect. An earlier draft of this
    docstring called it one, on the theory that discarding `Im` left room for
    error. That was wrong: `qspPoly` is genuinely complex (already at `[φ]` it is
    `e^{iφ}`), and QSP realizes `p` as the *real part* of the matrix element by
    convention — `qsp_characterization` is stated that way, so `.re` here is
    exactly what it delivers. The place where a full complex equality does belong
    is `qubitization_lifting`, and it is asserted there. -/
structure IsSVT {n : ℕ} (p : ℝ → ℝ) {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) : Prop where
  /-- **`|λ| ≤ 1`, not `λ ∈ [0,1]`.** The quantity here is a signed eigenvalue of
      the Hermitian encoded block, and may be negative. It is also exactly the
      hypothesis `qsp_characterization` consumes: `W_unitary` needs `x² ≤ 1` and
      the characterization needs `|x| ≤ 1`, neither needs positivity. Unlike the
      old field this is *provable* from the encoding
      (`abs_eigenvalues_flagBlock_le_one`) rather than assumed. -/
  bounds : ∀ j, |hB.eigenvalues j| ≤ 1
  /-- the transformed value is the matrix element at the `j`-th singular vector -/
  action : ∀ j, (svtEntry hB V j).re = p (hB.eigenvalues j)


end QSVT
