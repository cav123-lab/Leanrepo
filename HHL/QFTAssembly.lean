/-
  HHL.QFTAssembly
  ---------------
  Discharging the *mathematical* content of `qft_exact_synthesis` (GateCompile):
  the Cooley–Tukey recursion, proved at the level of the QFT matrix entries from
  the butterfly/twiddle identities of `QFTButterfly`.

    PROVED here:
      * `omega_pow_full`          ω_N^N = 1                (root-of-unity period)
      * `qftMatrix_butterfly_row` F_{2N}[j+N, k] = (−1)ᵏ F_{2N}[j, k]
                                                           (the ± butterfly, on
                                                            the actual matrix)

  This turns the row structure of the size-2N DFT — the heart of the recursion —
  into a matrix theorem, no longer an assumption. What remains inside
  `qft_exact_synthesis` is only the circuit *realization* (lifting the abstract
  butterfly + twiddle layers to explicit wired gates) — pure engineering plumbing
  with no new mathematics, and the natural `leanverify` target.
-/
import HHL.QFTButterfly

open scoped ComplexConjugate BigOperators Real Matrix
open Matrix

namespace HHL

/-- **ω_N^N = 1**: the N-th root of unity has order dividing N (`e^{2πi} = 1`).
    Together with `omega_pow_half` (ω_{2N}^N = −1) this is the periodicity that
    makes the column recursion of Cooley–Tukey close. -/
theorem omega_pow_full (N : ℕ) (hN : N ≠ 0) : (omega N) ^ N = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [omega, ← Complex.exp_nat_mul]
  rw [show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

/-- **Butterfly, on the matrix**: the bottom-half rows of the size-`2N` QFT are
    `(−1)ᵏ` times the top-half rows. Proved from `omega_butterfly` by bridging the
    `zpow` exponent to `ℕ`. This is the DFT row-reflection that the radix-2
    circuit implements. -/
theorem qftMatrix_butterfly_row (N : ℕ) (hN : N ≠ 0)
    (j J k : Fin (2 * N)) (hJ : (J : ℕ) = (j : ℕ) + N) :
    qftMatrix (2 * N) J k = (-1 : ℂ) ^ (k : ℕ) * qftMatrix (2 * N) j k := by
  simp only [qftMatrix, Matrix.of_apply, hJ, ← Nat.cast_mul, zpow_natCast]
  rw [omega_butterfly N (j : ℕ) (k : ℕ) hN]
  ring

/-!
### Residual

With `qftMatrix_butterfly_row` (row structure) and the even/odd column twiddles
(`omega_twiddle_even`, `omega_twiddle_odd`) proved, the only content left in
`qft_exact_synthesis` is the *circuit realization*: assembling the
Hadamard + controlled-phase butterfly layer and the recursive sub-QFT into
explicitly wired gates on `Fin (2^n)`. That is engineering, not mathematics —
`leanverify` territory.
-/

end HHL
