/-
  HHLPort.LinearSystem
  --------------------
  The linear-system problem, rebased on `QuantumAlg.Core`.

  Source: `HHL-Lean/HHL/LinearSystem.lean`, where all of this is proved.

  ## Changes from the source

  1. **Qubit registers.** The source uses an arbitrary `Fin N`. `QuantumAlg`'s
     tensor is qubit-indexed (`Qubits m → Qubits n → Qubits (m+n)`), so this
     uses `Qubits n`. Faithful — HHL's b-register is a qubit register — and it
     turns `N * 2^n * 2` index arithmetic into `+`.

  2. **Mathlib's spectral theorem directly**, rather than the source's
     `SpectralData` wrapper. `Hermitian.lean` therefore needs no port.

  3. **`R.Index`, never `Fin (2 ^ n)`**, in signatures. The two are defeq but
     only the former lets register-polymorphic definitions infer their
     `Register` (see `Smoke.lean`).
-/

module

public import QuantumAlg.Core
-- v4.31: this moved from `Mathlib.LinearAlgebra.Matrix.Spectrum`.
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace HHLPort

open QuantumAlg

variable {n : ℕ}

/-- **Linear-system problem** (Eq. 1): a Hermitian operator `A` on an `n`-qubit
    register and a unit target `b`. Solve `A x = b`. -/
structure LSP (n : ℕ) where
  /-- The system operator. -/
  A : HilbertOperator (Qubits n)
  /-- `A` is Hermitian — HHL's standing assumption. -/
  hHerm : A.IsHermitian
  /-- The right-hand side, amplitude-encoded as a unit state (Eq. 6). -/
  b : PureState (Qubits n)

namespace LSP

noncomputable section

variable (P : LSP n)

/-- `x` solves the system when `A x = b`. -/
def IsSolution (x : StateVector (Qubits n)) : Prop :=
  HilbertOperator.applyVec P.A x = (P.b : StateVector (Qubits n))

/-- The `j`-th eigenvector of `A`, from Mathlib's spectral theorem. -/
def eigenvector (j : (Qubits n).Index) : StateVector (Qubits n) :=
  P.hHerm.eigenvectorBasis j

/-- The `j`-th eigenvalue of `A` — real, since `A` is Hermitian. -/
def eigenvalue (j : (Qubits n).Index) : ℝ := P.hHerm.eigenvalues j

/-- **`A uⱼ = λⱼ uⱼ`.**

    The only step with real API risk in this file: it has to mediate between
    `Matrix.mulVec` on plain functions and `applyVec` on `EuclideanSpace`, and
    between the `ℝ`-scalar action in Mathlib's statement and the `ℂ`-scalar one
    here. -/
theorem apply_eigenvector (j : (Qubits n).Index) :
    HilbertOperator.applyVec P.A (P.eigenvector j)
      = ((P.eigenvalue j : ℂ)) • P.eigenvector j := by
  ext i
  have hi := congrFun (P.hHerm.mulVec_eigenvectorBasis j) i
  rw [HilbertOperator.applyVec_apply]
  -- `simp only`, not `simp`: unfolding `mulVec`/`dotProduct` inside a full
  -- `simp` set blows the recursion limit.
  simp only [eigenvector, eigenvalue, Matrix.mulVec, dotProduct,
    Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] at hi ⊢
  exact hi

/-- The eigenbasis coefficient `bⱼ = ⟨uⱼ, b⟩` (Eq. 4). -/
def bCoeff (j : (Qubits n).Index) : ℂ :=
  inner ℂ (P.eigenvector j) (P.b : StateVector (Qubits n))

/-- **Eigenbasis expansion of `b`** (Eq. 4): `|b⟩ = Σⱼ bⱼ|uⱼ⟩`.
    Exactly `OrthonormalBasis.sum_repr'`, since `bCoeff` is defined as the
    inner product against the basis. -/
theorem b_expansion :
    (P.b : StateVector (Qubits n)) = ∑ j, P.bCoeff j • P.eigenvector j :=
  (P.hHerm.eigenvectorBasis.sum_repr' _).symm

/-- **Closed-form solution** (Eq. 5): `|x⟩ = Σⱼ λⱼ⁻¹bⱼ|uⱼ⟩`. -/
def eigenSolution : StateVector (Qubits n) :=
  ∑ j, ((P.eigenvalue j : ℂ)⁻¹ * P.bCoeff j) • P.eigenvector j

/-- **The eigenbasis formula solves the system** (Eq. 2, 5).
    `A(Σ λⱼ⁻¹bⱼuⱼ) = Σ λⱼ⁻¹bⱼ(Auⱼ) = Σ λⱼ⁻¹bⱼλⱼuⱼ = Σ bⱼuⱼ = b`. -/
theorem solution_eigenbasis (hlam : ∀ j, P.eigenvalue j ≠ 0) :
    P.IsSolution P.eigenSolution := by
  unfold IsSolution eigenSolution
  rw [HilbertOperator.applyVec_sum]
  have hstep : ∀ j, HilbertOperator.applyVec P.A
      (((P.eigenvalue j : ℂ)⁻¹ * P.bCoeff j) • P.eigenvector j)
        = P.bCoeff j • P.eigenvector j := by
    intro j
    have hne : (P.eigenvalue j : ℂ) ≠ 0 := by exact_mod_cast hlam j
    rw [HilbertOperator.applyVec_smul, P.apply_eigenvector j, smul_smul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl (fun j _ => hstep j), ← P.b_expansion]

/-- **The solution is nonzero** when `A` is nonsingular — needed because the
    final HHL state divides by `‖x‖`. If `x = 0` then `A·0 = 0 = b`, against
    `‖b‖ = 1`. -/
theorem eigenSolution_ne_zero (hlam : ∀ j, P.eigenvalue j ≠ 0) :
    P.eigenSolution ≠ 0 := by
  intro h
  have hsol := P.solution_eigenbasis hlam
  unfold IsSolution at hsol
  rw [h] at hsol
  have hz : HilbertOperator.applyVec P.A (0 : StateVector (Qubits n)) = 0 := by
    ext i; simp
  rw [hz] at hsol
  have hb : ‖(P.b : StateVector (Qubits n))‖ = 1 := P.b.norm_eq_one
  rw [← hsol, norm_zero] at hb
  exact zero_ne_one hb

/-- **Parseval for the solution** (Eq. 7): `‖x‖² = Σⱼ|λⱼ⁻¹bⱼ|²`.

    The source project proved its own `parseval_orthonormal_smul_sum`. Mathlib
    has no such lemma directly, but `OrthonormalBasis.repr` is a
    `LinearIsometryEquiv` onto `EuclideanSpace ℂ ι`, so the norm transfers and
    the coefficients are read off by `Orthonormal.inner_right_fintype`. -/
theorem solution_normSq :
    ‖P.eigenSolution‖ ^ 2
      = ∑ j, ‖(P.eigenvalue j : ℂ)⁻¹ * P.bCoeff j‖ ^ 2 := by
  have hc : ∀ j, P.hHerm.eigenvectorBasis.repr P.eigenSolution j
      = (P.eigenvalue j : ℂ)⁻¹ * P.bCoeff j := by
    intro j
    rw [OrthonormalBasis.repr_apply_apply]
    exact P.hHerm.eigenvectorBasis.orthonormal.inner_right_fintype _ j
  have hnorm : ‖P.eigenSolution‖
      = ‖P.hHerm.eigenvectorBasis.repr P.eigenSolution‖ :=
    (P.hHerm.eigenvectorBasis.repr.norm_map _).symm
  rw [hnorm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl (fun j _ => by rw [hc j])

end

end LSP

end HHLPort
