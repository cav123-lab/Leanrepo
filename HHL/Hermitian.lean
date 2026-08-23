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

/-- **[HHL-AXIOM] Spectral theorem (outer-product form), Eq. (3).**
    Every Hermitian matrix admits spectral data: real eigenvalues, an
    orthonormal eigenbasis, and the decomposition `A = Σᵢ λᵢ |uᵢ⟩⟨uᵢ|`.

    Mathlib proves the spectral theorem in change-of-basis form
    (`Matrix.IsHermitian.spectral_theorem`: `A = U diag(λ) Uᴴ`). Converting that
    to the orthonormal-eigenbasis + outer-product packaging used throughout the
    HHL derivation requires projector calculus not yet bundled in Mathlib, so we
    expose the packaged existence as an axiom. -/
axiom spectral_decomposition {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsHermitian A) : SpectralData A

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
