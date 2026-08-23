/-
  HHL.QFTButterfly
  ----------------
  Attacking the residual: the algebraic engine of the Cooley–Tukey / radix-2 QFT
  factorization. The full residual `F_{2N} = (butterfly)(I₂ ⊗ F_N)(shuffle)` has
  two parts — an *algebraic* core (identities on the root of unity ω) and a
  *bookkeeping* shell (Fin-index permutation + √N normalization). This file
  PROVES the algebraic core, general `N`, with no axioms:

    * `omega_pow_half`     ω_{2N}^N = −1            (the ± butterfly sign)
    * `omega_butterfly`    ω_{2N}^{(j+N)k} = (−1)ᵏ ω_{2N}^{jk}
                                                    (top/bottom halves of the DFT)
    * `omega_twiddle_even` ω_{2N}^{j·2m} = ω_N^{jm} (even columns collapse to F_N)
    * `omega_twiddle_odd`  ω_{2N}^{j(2m+1)} = ω_{2N}^j · ω_N^{jm}
                                                    (odd columns = twiddle · F_N)

  Together these are exactly why the size-`2N` DFT is two size-`N` DFTs stitched by
  ±1 and twiddle phases. What remains of the residual is only the mechanical
  assembly of these into the matrix identity (index permutation + the ℤ-power /
  `Fin` cast plumbing), still carried by `qft_exact_synthesis` — the ideal target
  for the compile-fix loop, now that the mathematics underneath it is proved.
-/
import HHL.QFTRecursion

open scoped ComplexConjugate BigOperators Real Matrix
open Matrix

namespace HHL

/-- **ω_{2N}^N = −1** — the crux of the butterfly. `ω_{2N}^N = e^{2πi·N/2N} =
    e^{iπ} = −1`. -/
theorem omega_pow_half (N : ℕ) (hN : N ≠ 0) : (omega (2 * N)) ^ N = -1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [omega, ← Complex.exp_nat_mul]
  have hz : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((2 * N : ℕ) : ℂ))
      = (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp
    ring
  rw [hz, Complex.exp_pi_mul_I]

/-- **Butterfly identity**: the bottom-half DFT rows are `(−1)ᵏ` times the
    top-half rows. `ω_{2N}^{(j+N)k} = ω_{2N}^{jk} · (ω_{2N}^N)^k = (−1)ᵏ ω_{2N}^{jk}`. -/
theorem omega_butterfly (N j k : ℕ) (hN : N ≠ 0) :
    (omega (2 * N)) ^ ((j + N) * k) = (-1 : ℂ) ^ k * (omega (2 * N)) ^ (j * k) := by
  rw [add_mul, pow_add, pow_mul (omega (2 * N)) N k, omega_pow_half N hN]
  ring

/-- **Even-column twiddle**: even input columns reduce a size-`2N` DFT to a
    size-`N` DFT (`ω_{2N}² = ω_N`, from `omega_pow_two_mul`). -/
theorem omega_twiddle_even (N j m : ℕ) (hN : N ≠ 0) :
    (omega (2 * N)) ^ (j * (2 * m)) = (omega N) ^ (j * m) := by
  rw [show j * (2 * m) = 2 * (j * m) by ring, omega_pow_two_mul N (j * m) hN]

/-- **Odd-column twiddle**: odd input columns are the size-`N` DFT times the
    twiddle phase `ω_{2N}^j`. -/
theorem omega_twiddle_odd (N j m : ℕ) (hN : N ≠ 0) :
    (omega (2 * N)) ^ (j * (2 * m + 1))
      = (omega (2 * N)) ^ j * (omega N) ^ (j * m) := by
  rw [mul_add, mul_one, pow_add, omega_twiddle_even N j m hN, mul_comm]

/-- Sanity check tying the butterfly sign to the concrete `N = 1` base:
    `ω₂ = −1`, matching `qftMatrix_two_eq_hadamard`. -/
theorem omega_two_eq_neg_one : omega 2 = -1 := by
  simpa using omega_pow_half 1 (by norm_num)

end HHL
