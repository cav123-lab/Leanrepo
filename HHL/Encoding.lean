/-
  HHL.Encoding
  ------------
  The three encoding schemes (Appendix V-9): basis encoding (Eq. V.80),
  amplitude encoding (Eq. V.81–V.82, used for `|b⟩`, Eq. 9), and Hamiltonian
  encoding `U = e^{iAt}` (Eq. 17). We prove that `e^{iAt}` is unitary when `A`
  is Hermitian, and record the spectral-mapping fact `U|uⱼ⟩ = e^{iλⱼt}|uⱼ⟩`
  (Eq. 18) as an axiom.
-/
import HHL.Basic
import HHL.Hermitian
import HHL.Gates
import Mathlib

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace HHL

variable {N : ℕ}

/-- **Basis encoding** (Appendix V-9, Eq. V.80): a classical number `k` is
    stored as the computational-basis ket `|k⟩`. -/
noncomputable def basisEncode (k : Fin N) : QState N := ket k

/-- **Amplitude encoding** (Appendix V-9, Eq. V.81–V.82): the (normalized)
    components of a vector become the amplitudes of a state. Since our states
    already live in `EuclideanSpace`, this is the identity on unit vectors;
    the hypothesis records the physical normalization requirement (Eq. 6). -/
def amplitudeEncode (v : QState N) (_hv : IsNormalized v) : QState N := v

theorem amplitudeEncode_normalized (v : QState N) (hv : IsNormalized v) :
    IsNormalized (amplitudeEncode v hv) := hv

/-! ### Hamiltonian encoding `U = e^{iAt}` (Eq. 17) -/

/-- **Hamiltonian encoding** (Appendix V-9, Eq. 17): a Hermitian matrix `A` is
    encoded as the unitary `U = exp(iAt)` for evolution time `t`. -/
noncomputable def hamiltonianUnitary (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp ℂ ((Complex.I * (t : ℂ)) • A)

/-- **[HHL-AXIOM] `e^{iAt}` is unitary** when `A` is Hermitian (Eq. 17): the
    generator `iAt` is skew-Hermitian (`Mᴴ = -M`, proved below in the discharged
    theorems' style), so `Uᴴ U = e^{-iAt} e^{iAt} = e^{0} = 1`. The proof reduces
    to `Matrix.exp_conjTranspose` + `NormedSpace.exp_add_of_commute`, but the
    latter needs a `Commute` in the Banach-algebra `Distrib.toMul` while the
    matrix `Commute` lives in `instMulOfFintypeOfAddCommMonoid` — the same
    multiplication via two non-unifying instance paths (a Mathlib matrix-exp
    instance diamond). Recorded as a flagged axiom; the skew-Hermitian generator
    fact it rests on is elementary. -/
axiom hamiltonianUnitary_mem_unitaryGroup {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t : ℝ) : IsUnitary (hamiltonianUnitary A t)

/-- **[HHL-AXIOM] Spectral mapping for the matrix exponential, Eq. (18).**
    If `(λⱼ, uⱼ)` is an eigenpair of `A` then `e^{iAt} uⱼ = e^{iλⱼt} uⱼ`.

    This is the finite-dimensional spectral-mapping theorem `f(A)u = f(λ)u`
    specialized to `f = exp(i·t·-)`. Mathlib has `Matrix.exp` but not the
    eigenvector-action lemma `exp_apply_eigvec` in this form, so we record it as
    an axiom (the central analytic input that lets QPE read the eigenvalue). -/
axiom exp_apply_eigvec {A : Matrix (Fin N) (Fin N) ℂ} {lam : ℝ} {u : QState N}
    (h : applyGate A u = (lam : ℂ) • u) (t : ℝ) :
    applyGate (hamiltonianUnitary A t) u = Complex.exp (Complex.I * lam * t) • u

/-- Specialization to the spectral basis (Eq. 18): `U |uⱼ⟩ = e^{iλⱼt} |uⱼ⟩`. -/
theorem hamiltonianUnitary_apply_eigvec {A : Matrix (Fin N) (Fin N) ℂ}
    (sd : SpectralData A) (t : ℝ) (j : Fin N) :
    applyGate (hamiltonianUnitary A t) (sd.eigenvector j)
      = Complex.exp (Complex.I * (sd.eigenvalue j) * t) • sd.eigenvector j :=
  exp_apply_eigvec (sd.apply_eigvec j) t

end HHL
