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

/-- Coordinates of a gate action (local helper; `HHL.Measurement` has the same
    lemma, but that module is not in this file's import chain). -/
private theorem applyGate_coord' {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ)
    (ψ : QState M) (i : Fin M) : (applyGate U ψ) i = ∑ j, U i j * ψ j := by
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

/-- `ω_N^N = 1`. (Also proved in `QFTAssembly`, but that module imports this one,
    so it is reproved locally here.) -/
theorem omega_pow_card (N : ℕ) (hN : N ≠ 0) : (omega N) ^ N = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [omega, ← Complex.exp_nat_mul]
  rw [show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

/-- **`ω_N` has period `N` in the exponent**: shifting by a multiple of `N`
    changes nothing. Needed wherever an index is reduced mod `N`. -/
theorem omega_zpow_add_mul (N : ℕ) (hN : N ≠ 0) (a q : ℤ) :
    (omega N) ^ (a + q * N) = (omega N) ^ a := by
  rw [zpow_add₀ (omega_ne_zero N), mul_comm q (N : ℤ), _root_.zpow_mul, zpow_natCast,
    omega_pow_card N hN, _root_.one_zpow, mul_one]

/-- **Root-of-unity orthogonality (Eq. V.88) — PROVED, no longer an axiom.**

    `∑ₖ ω^{k(l−j)} = N·δⱼₗ`. This is the interference sum: constructive when
    `j = l` (every term is 1), destructive otherwise (a geometric series whose
    ratio `ω^{l−j} ≠ 1` but whose `N`-th power is 1, so the sum telescopes to 0).

    It is the mathematical core of what makes the inverse QFT extract an
    eigenvalue, and hence the first genuine step of a QPE correctness proof. -/
theorem rootOfUnity_orthogonality (N : ℕ) (j l : Fin N) :
    ∑ k : Fin N, (omega N) ^ ((k.val : ℤ) * ((l.val : ℤ) - (j.val : ℤ)))
      = if j = l then (N : ℂ) else 0 := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hN : N ≠ 0 := hNpos.ne'
  by_cases hjl : j = l
  · -- constructive: exponent is `k · 0 = 0`, every term is 1
    subst hjl
    simp
  · rw [if_neg hjl]
    set m : ℤ := (l.val : ℤ) - (j.val : ℤ) with hm
    set ζ : ℂ := (omega N) ^ m with hzdef
    -- rewrite each term as a power of the common ratio `ζ`
    have hterm : ∀ k : Fin N,
        (omega N) ^ ((k.val : ℤ) * m) = ζ ^ (k.val) := by
      intro k
      -- `_root_.` needed: `open Matrix` makes bare `zpow_mul` ambiguous
      rw [hzdef, mul_comm, _root_.zpow_mul, zpow_natCast]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) N]
    -- the ratio is not 1, because `0 < |l − j| < N`
    have hzne : ζ ≠ 1 := by
      rw [hzdef, omega, ← Complex.exp_int_mul]
      intro hcon
      rw [Complex.exp_eq_one_iff] at hcon
      obtain ⟨n, hn⟩ := hcon
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      -- cancel the common factor `2πi` rather than dividing by it: `ring` cannot
      -- simplify `π * π⁻¹` without knowing `π ≠ 0`.
      have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have key : (m : ℂ) = (n : ℂ) * (N : ℂ) := by
        field_simp at hn
        apply mul_right_cancel₀ hc
        linear_combination hn
      have hmZ : m = n * (N : ℤ) := by exact_mod_cast key
      have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hNpos
      have hlt : m < (N : ℤ) := by
        rw [hm]; have h1 := l.isLt; have h2 := j.isLt; omega
      have hgt : -(N : ℤ) < m := by
        rw [hm]; have h1 := l.isLt; have h2 := j.isLt; omega
      have hne : m ≠ 0 := by
        intro hz
        apply hjl
        have hval : (j.val : ℤ) = (l.val : ℤ) := by rw [hm] at hz; omega
        exact Fin.ext (by exact_mod_cast hval)
      have hn0 : n = 0 := by
        by_contra hcn
        -- `omega` does not know `abs`, so bound it by cases
        have h1 : 1 ≤ |n| := by
          rcases lt_trichotomy n 0 with h | h | h
          · rw [abs_of_neg h]; omega
          · exact absurd h hcn
          · rw [abs_of_pos h]; omega
        have h2 : |m| < (N : ℤ) := abs_lt.mpr ⟨hgt, hlt⟩
        have h3 : (N : ℤ) ≤ |m| := by
          rw [hmZ, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
          nlinarith [h1, hNZ]
        linarith
      rw [hn0, zero_mul] at hmZ
      exact hne hmZ
    -- destructive: geometric sum with `ζ^N = 1`
    rw [geom_sum_eq hzne]
    have hzN : ζ ^ N = 1 := by
      rw [hzdef, ← zpow_natCast ((omega N) ^ m) N, ← _root_.zpow_mul, mul_comm,
        _root_.zpow_mul, zpow_natCast, omega_pow_card N hN, _root_.one_zpow]
    rw [hzN, sub_self, zero_div]

/-- **The inverse QFT extracts a basis-encoded phase — step 3 of the QPE proof.**

    If the clock holds the phase-loaded superposition `(1/√N) Σₖ ω^{e·k}|k⟩` —
    which is what the controlled-`U` layer produces when the eigenphase is exactly
    `e/N` — then applying the IQFT collapses it onto the single basis state `|e⟩`.

    This is *why* QPE reads out an eigenvalue: coordinate `l` of the result is
    `(1/N)·Σₘ ω^{m(e−l)}`, which `rootOfUnity_orthogonality` makes `1` at `l = e`
    and `0` everywhere else. Constructive interference at the right answer,
    destructive everywhere else. -/
theorem iqft_extracts_phase (N : ℕ) (hN : N ≠ 0) (e : Fin N) :
    applyGate (iqftMatrix N)
        ((Real.sqrt N : ℂ)⁻¹ • ∑ k : Fin N,
          (omega N) ^ ((e.val * k.val : ℤ)) • ket k)
      = ket e := by
  funext l
  rw [applyGate_coord']
  -- coordinate `m` of the phase-loaded clock register
  have hpsi : ∀ m : Fin N,
      ((Real.sqrt N : ℂ)⁻¹ • ∑ k : Fin N,
          (omega N) ^ ((e.val * k.val : ℤ)) • ket k) m
        = (Real.sqrt N : ℂ)⁻¹ * (omega N) ^ ((e.val * m.val : ℤ)) := by
    intro m
    -- peel the outer scalar first; a bare `simp` tries to cancel `(√N)⁻¹` from
    -- both sides and produces a spurious `∨ N = 0`.
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_apply]
    simp only [PiLp.smul_apply, ket, EuclideanSpace.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  -- combine the two `1/√N` factors and add the exponents
  have hcomb : ∀ m : Fin N,
      (iqftMatrix N) l m *
          ((Real.sqrt N : ℂ)⁻¹ * (omega N) ^ ((e.val * m.val : ℤ)))
        = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
            (omega N) ^ ((m.val : ℤ) * ((e.val : ℤ) - (l.val : ℤ))) := by
    intro m
    rw [iqftMatrix, Matrix.of_apply, mul_mul_mul_comm,
      ← zpow_add₀ (omega_ne_zero N)]
    congr 2
    ring
  simp only [hpsi]
  rw [Finset.sum_congr rfl (fun m _ => hcomb m), ← Finset.mul_sum,
    rootOfUnity_orthogonality N l e]
  -- `(1/√N)·(1/√N) = 1/N`
  have hsq : ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) = ((N : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  rw [hsq]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  by_cases h : l = e
  · subst h
    simp [ket, EuclideanSpace.single_apply, hNc]
  · simp [h, ket, EuclideanSpace.single_apply, Ne.symm h]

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
