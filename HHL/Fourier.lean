/-
  HHL.Fourier
  -----------
  The discrete Fourier transform (Appendix V-10, Eq. V.83), and the quantum
  Fourier transform / inverse QFT matrices (Appendix V-11, Eq. V.85–V.88).
  We compute the action on a basis ket (Eq. V.86) and establish, from a single
  root-of-unity orthogonality axiom, that `IQFT = QFT⁻¹` and both are unitary
  (Eq. V.88). Circuit-level implementation (Appendix V-12) is documented but not
  formalized gate-by-gate.
-/
import HHL.Basic
import HHL.Gates
import Mathlib

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace HHL

variable {N : ℕ}

/-- The primitive `N`-th root of unity `ω = e^{2πi/N}` (Appendix V-10). -/
noncomputable def omega (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem omega_ne_zero (N : ℕ) : omega N ≠ 0 := Complex.exp_ne_zero _

/-- `ω̄ = ω⁻¹`, since `ω` lies on the unit circle. -/
theorem conj_omega (N : ℕ) : conj (omega N) = (omega N)⁻¹ := by
  rw [omega, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, _root_.map_mul, Complex.conj_I, Complex.conj_ofReal,
    map_natCast, map_ofNat]
  ring

/-- **DFT matrix** `Ω` (Appendix V-10, Eq. V.83): entries `(1/√N) ω^{-jk}`. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => (Real.sqrt N : ℂ)⁻¹ * (omega N) ^ (-(j.val * k.val : ℤ))

/-- **IQFT matrix** `U_I` (Appendix V-11, Eq. V.85): entries `(1/√N) ω^{-jk}`. -/
noncomputable def iqftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => (Real.sqrt N : ℂ)⁻¹ * (omega N) ^ (-(j.val * k.val : ℤ))

/-- **QFT matrix** `U_Q` (Appendix V-11, Eq. V.87): entries `(1/√N) ω^{+jk}`. -/
noncomputable def qftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => (Real.sqrt N : ℂ)⁻¹ * (omega N) ^ ((j.val * k.val : ℤ))

/-- **Action of IQFT on a basis ket** (Eq. V.86): the `j`-th amplitude of
    `IQFT |k⟩` is `(1/√N) ω^{-jk}`, i.e. `|k⟩` spreads to a uniform-magnitude
    superposition over all basis states with root-of-unity phases. -/
theorem iqft_apply_basis (N : ℕ) (k j : Fin N) :
    (applyGate (iqftMatrix N) (ket k)) j
      = (Real.sqrt N : ℂ)⁻¹ * (omega N) ^ (-(j.val * k.val : ℤ)) := by
  simp [applyGate, iqftMatrix, ket, Matrix.toEuclideanLin_apply, Matrix.mulVec,
    EuclideanSpace.single_apply, dotProduct, Finset.sum_ite_eq']

/-- `(IQFT)ᴴ = QFT`: conjugating `(1/√N) ω^{-jk}` gives `(1/√N) ω^{+kj}`, and the
    transpose swaps the indices. -/
theorem iqft_conjTranspose (N : ℕ) : (iqftMatrix N)ᴴ = qftMatrix N := by
  ext j k
  simp only [Matrix.conjTranspose_apply, iqftMatrix, qftMatrix, Matrix.of_apply,
    ← starRingEnd_apply, _root_.map_mul, map_inv₀, Complex.conj_ofReal]
  rw [map_zpow₀, conj_omega, _root_.inv_zpow, ← _root_.zpow_neg]
  congr 2
  ring

/-- **[HHL-AXIOM] Root-of-unity orthogonality (Eq. V.88).**
    `Σₖ ω^{k(l−j)} = N` if `j = l` and `0` otherwise. This finite geometric-sum
    identity is the crux of QFT inversion; Mathlib's `Complex` API has the
    pieces but no packaged statement at this `Fin N` index form, so we record it
    as an axiom. -/
axiom rootOfUnity_orthogonality (N : ℕ) (j l : Fin N) :
    ∑ k : Fin N, (omega N) ^ ((k.val : ℤ) * ((l.val : ℤ) - (j.val : ℤ)))
      = if j = l then (N : ℂ) else 0

/-- **IQFT inverts QFT** (Eq. V.88): `U_I · U_Q = 1`. The `(j,l)` entry is
    `(1/N) Σₖ ω^{k(l−j)}`, which the orthogonality axiom collapses to `δ_{jl}`. -/
theorem iqft_mul_qft (N : ℕ) (hN : N ≠ 0) :
    iqftMatrix N * qftMatrix N = 1 := by
  ext j l
  simp only [Matrix.mul_apply, iqftMatrix, qftMatrix, Matrix.of_apply]
  have hcoef : (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    push_cast; ring
  -- rearrange each summand into (1/N) · ω^{k(l−j)}
  have hsummand : ∀ k : Fin N,
      ((Real.sqrt N : ℂ)⁻¹ * (omega N) ^ (-(j.val * k.val : ℤ)))
        * ((Real.sqrt N : ℂ)⁻¹ * (omega N) ^ ((k.val * l.val : ℤ)))
      = (N : ℂ)⁻¹ * (omega N) ^ ((k.val : ℤ) * ((l.val : ℤ) - j.val)) := by
    intro k
    rw [mul_mul_mul_comm, ← zpow_add₀ (omega_ne_zero N), hcoef]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun k _ => hsummand k), ← Finset.mul_sum,
      rootOfUnity_orthogonality N j l, Matrix.one_apply]
  by_cases h : j = l
  · rw [if_pos h, if_pos h, inv_mul_cancel₀ (by exact_mod_cast hN : (N : ℂ) ≠ 0)]
  · rw [if_neg h, if_neg h, mul_zero]

/-- QFT inverts IQFT as well (square inverse): `U_Q · U_I = 1`. -/
theorem qft_mul_iqft (N : ℕ) (hN : N ≠ 0) :
    qftMatrix N * iqftMatrix N = 1 :=
  Matrix.mul_eq_one_comm.mp (iqft_mul_qft N hN)

/-- **QFT is unitary** (Appendix V-11). -/
theorem qft_unitary (N : ℕ) (hN : N ≠ 0) : IsUnitary (qftMatrix N) := by
  have h : (qftMatrix N)ᴴ = iqftMatrix N := by
    rw [← iqft_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [isUnitary_iff, h]
  exact ⟨iqft_mul_qft N hN, qft_mul_iqft N hN⟩

/-- **IQFT is unitary** (Appendix V-11). -/
theorem iqft_unitary (N : ℕ) (hN : N ≠ 0) : IsUnitary (iqftMatrix N) := by
  rw [isUnitary_iff]
  refine ⟨?_, ?_⟩
  · rw [iqft_conjTranspose]; exact qft_mul_iqft N hN
  · rw [iqft_conjTranspose]; exact iqft_mul_qft N hN

end HHL
