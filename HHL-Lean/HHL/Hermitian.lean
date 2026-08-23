/-
  HHL.Hermitian
  --------------
  Hermitian matrices (Appendix V-1, Eq. V.69), eigenpairs (Appendix V-8,
  Eq. V.78), and the spectral decomposition `A = Σᵢ λᵢ |uᵢ⟩⟨uᵢ|` (Eq. 3).

  The existence of the spectral decomposition for a Hermitian matrix is the
  finite-dimensional spectral theorem. Mathlib provides it
  (`Matrix.IsHermitian.spectral_theorem`) in a change-of-basis form; repackaging
  it into the paper's *outer-product* form together with the orthonormal
  eigenbasis is bundled into the `SpectralData` structure, whose existence we
  expose as a single transparently-marked axiom — mirroring MerLean's handling
  of results whose exact Mathlib form is not yet available.
-/
import HHL.Basic
import Mathlib

open scoped ComplexConjugate BigOperators
open Matrix

namespace HHL

variable {N : ℕ}

/-- **Hermitian matrix** (Appendix V-1, Eq. V.69): `A = Aᴴ`, i.e. `A` equals its
    conjugate transpose. We simply reuse Mathlib's predicate so that the whole
    Mathlib Hermitian API is available. -/
abbrev IsHermitian (A : Matrix (Fin N) (Fin N) ℂ) : Prop := A.IsHermitian

/-- `|u⟩⟨v|`, the rank-one outer product, with entries `uᵢ · conj vⱼ`
    (Appendix V-2, V-8). The matrix `A` is reconstructed from these (Eq. 3). -/
def outerProduct (u v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => u i * conj (v j)

@[simp] theorem outerProduct_apply (u v : Fin N → ℂ) (i j : Fin N) :
    outerProduct u v i j = u i * conj (v j) := rfl

/-- **Eigenpair** (Appendix V-8, Eq. V.78): `v ≠ 0` and `A v = λ v`. -/
def HasEigenpair (A : Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) (v : QState N) : Prop :=
  v ≠ 0 ∧ applyGate A v = lam • v

/-- **Spectral data** of a matrix: real eigenvalues `λᵢ`, an orthonormal
    eigenbasis `uᵢ`, the eigenpair relations `A uᵢ = λᵢ uᵢ` (Eq. V.79), and the
    outer-product decomposition `A = Σᵢ λᵢ |uᵢ⟩⟨uᵢ|` (Eq. 3). -/
structure SpectralData (A : Matrix (Fin N) (Fin N) ℂ) where
  /-- The (real) eigenvalues `λᵢ`. -/
  eigenvalue : Fin N → ℝ
  /-- The orthonormal eigenvectors `uᵢ`. -/
  eigenvector : Fin N → QState N
  /-- The eigenvectors form an orthonormal system. -/
  orthonormal : Orthonormal ℂ eigenvector
  /-- Each `uᵢ` is an eigenvector with eigenvalue `λᵢ` (Eq. V.79). -/
  eigenpair : ∀ i, applyGate A (eigenvector i) = (eigenvalue i : ℂ) • eigenvector i
  /-- Resolution of the identity: the orthonormal eigenbasis is complete, so
      every vector expands as `v = Σᵢ ⟪uᵢ, v⟫ uᵢ` (Eq. 4 for `v = b`). -/
  complete : ∀ v : QState N, v = ∑ i, (inner (eigenvector i) v : ℂ) • eigenvector i
  /-- The outer-product (spectral) decomposition, Eq. (3). -/
  decomp : A = ∑ i, (eigenvalue i : ℂ) •
              outerProduct (eigenvector i) (eigenvector i)

/-- Coordinates of a gate action (local copy of the bridge lemma, so this module
    need not depend on `HHL.Measurement`). -/
private theorem applyGate_coord (U : Matrix (Fin N) (Fin N) ℂ) (ψ : QState N)
    (i : Fin N) : (applyGate U ψ) i = ∑ j, U i j * ψ j := by
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

/-- **Spectral theorem (outer-product form), Eq. (3) — PROVED, no longer an
    axiom.**

    Built from Mathlib's `Matrix.IsHermitian` spectral API:
    `eigenvalues`, `eigenvectorBasis` (an `OrthonormalBasis` of eigenvectors),
    `mulVec_eigenvectorBasis` (the eigenpair relation) and `spectral_theorem`
    (`A = U diag(λ) Uᴴ`). The work is repackaging the change-of-basis form into
    the orthonormal-eigenbasis + outer-product form the HHL derivation uses:

      * `complete` comes from `OrthonormalBasis.sum_repr'`;
      * `decomp` is `A = U diag(λ) Uᴴ` read entrywise, since the `(i,j)` entry of
        the right-hand side is `Σₖ λₖ (uₖ)ᵢ conj((uₖ)ⱼ)`.

    This was previously the most load-bearing axiom in the project: it sat under
    both `HHL_correct` and `measure_ancilla_one`. -/
noncomputable def spectral_decomposition {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsHermitian A) : SpectralData A where
  eigenvalue := hA.eigenvalues
  eigenvector := fun i => hA.eigenvectorBasis i
  orthonormal := hA.eigenvectorBasis.orthonormal
  eigenpair := by
    intro i
    funext k
    rw [applyGate_coord]
    have h := congrFun (hA.mulVec_eigenvectorBasis i) k
    simp only [Matrix.mulVec, dotProduct] at h
    -- normalize both sides (the `WithLp.equiv` coercion is defeq but not syntactic)
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    simpa using h
  complete := by
    intro v
    exact (hA.eigenvectorBasis.sum_repr' v).symm
  decomp := by
    ext i j
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.sum_apply, Matrix.smul_apply, outerProduct_apply, smul_eq_mul,
      Function.comp_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    refine Finset.sum_congr rfl ?_
    intro k _
    -- the surviving inner sum is `∑ x, if x = k then … else 0` (note: `x = k`,
    -- so it is `sum_ite_eq'`, not `sum_ite_eq`)
    -- `WithLp.equiv_pi_apply` strips the `PiLp` coercion, which `ring` would
    -- otherwise treat as an opaque atom distinct from plain application.
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, starRingEnd_apply,
      WithLp.equiv_pi_apply]
    -- goal is now `x * λ * star y = x * star y * λ`: pure commutativity.
    -- `ring1` (not `ring` — see the QSP note about silent degradation) first,
    -- then explicit AC rewrites in case the two `λ` occurrences reach `ring`
    -- through different coercion paths and are not the same atom.
    first
      | ring1
      | ac_rfl
      | (rw [mul_assoc, mul_comm ((IsHermitian.eigenvalues hA k : ℝ) : ℂ),
             ← mul_assoc])
      | simp only [mul_comm, mul_left_comm, mul_assoc]
      | (rw [mul_right_comm])

namespace SpectralData

variable {A : Matrix (Fin N) (Fin N) ℂ}

/-- Reading off Eq. (V.79): `A |uⱼ⟩ = λⱼ |uⱼ⟩`. -/
theorem apply_eigvec (sd : SpectralData A) (j : Fin N) :
    applyGate A (sd.eigenvector j) = (sd.eigenvalue j : ℂ) • sd.eigenvector j :=
  sd.eigenpair j

/-- Each `(λⱼ, uⱼ)` is a genuine eigenpair (eigenvectors are nonzero, being unit
    vectors of an orthonormal family). -/
theorem hasEigenpair (sd : SpectralData A) (j : Fin N) :
    HasEigenpair A (sd.eigenvalue j) (sd.eigenvector j) :=
  -- orthonormal vectors are nonzero (Mathlib: `Orthonormal.ne_zero`)
  ⟨sd.orthonormal.ne_zero j, sd.apply_eigvec j⟩

end SpectralData

end HHL
