/-
  HHL.ShorClassical
  -----------------
  The **classical** halves of Shor's algorithm:

    C.  post-processing — recovering `s/r` from the measured `y/N` by continued
        fractions (Legendre's theorem);
    D.  the reduction — turning an even multiplicative order into a factor of `N`.

  Neither mentions quantum states. Together with `HHL/Approx.lean` (approximate
  phase estimation) and `HHL/PermGate.lean` (orbit eigenstates), these are the
  pillars Shor rests on. What remains after this file is the modular
  exponentiation *circuit* — the genuinely hard engineering, and the part SQIR
  spent years on.
-/
import Mathlib

namespace Shor

/-! ### C. Post-processing: recovering `s/r` by continued fractions -/

/-- **Shor's post-processing step.**

    Phase estimation returns `y` with `|y/N − s/r| ≤ 1/(2N)`. If `r² < N` then
    `s/r` is a **convergent** of the measured value `y/N`, so the classical
    continued-fraction algorithm recovers it exactly.

    The hypothesis `r² < N` is precisely why Shor uses `2n` clock qubits for an
    `n`-bit modulus: one needs `N = 2^{2n} > r²`. The bound is not a technicality
    — it is what makes the rational `s/r` the *unique* fraction that close to
    `y/N`, hence recoverable.

    Legendre's theorem itself is Mathlib's `Real.exists_rat_eq_convergent`; all
    that is needed here is to convert the measurement bound `1/(2N)` into
    Legendre's `1/(2·den²)`. -/
theorem eq_convergent_of_near {ξ : ℝ} {q : ℚ} {N : ℕ} (hN : 0 < N)
    (hden : ((q.den : ℝ)) ^ 2 < N)
    (happ : |ξ - (q : ℝ)| ≤ 1 / (2 * N)) :
    ∃ k, q = ξ.convergent k := by
  refine Real.exists_rat_eq_convergent (lt_of_le_of_lt happ ?_)
  have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hden]

/-! ### D. Reduction: a nontrivial square root of `1` yields a factor -/

/-- **A nontrivial square root of `1` mod `N` splits `N`.**

    If `x² ≡ 1 (mod N)` but `x ≢ 1` and `x ≢ −1`, then `gcd(x−1, N)` is a proper
    nontrivial divisor of `N`.

    Reason: `N ∣ (x−1)(x+1)` while `N` divides neither factor. If the gcd were
    `1`, coprimality would force `N ∣ x+1`; if it were `N`, then `N ∣ x−1`. Both
    are excluded, so it lies strictly between. -/
theorem nontrivial_factor {N : ℕ} (hN : 1 < N) {x : ℤ}
    (hsq : (N : ℤ) ∣ x ^ 2 - 1)
    (h1 : ¬ ((N : ℤ) ∣ x - 1))
    (h2 : ¬ ((N : ℤ) ∣ x + 1)) :
    Int.gcd (x - 1) (N : ℤ) ∣ N
      ∧ 1 < Int.gcd (x - 1) (N : ℤ) ∧ Int.gcd (x - 1) (N : ℤ) < N := by
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hprod : (N : ℤ) ∣ (x - 1) * (x + 1) := by
    have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    rwa [hfac] at hsq
  have hdne0 : Int.gcd (x - 1) (N : ℤ) ≠ 0 := by
    intro h
    rw [Int.gcd_eq_zero_iff] at h
    exact hNz h.2
  have hdne1 : Int.gcd (x - 1) (N : ℤ) ≠ 1 := by
    intro h
    have hcop : IsCoprime ((N : ℤ)) (x - 1) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact h
    exact h2 (hcop.dvd_of_dvd_mul_left hprod)
  have hdvdN : Int.gcd (x - 1) (N : ℤ) ∣ N := by
    have h : ((Int.gcd (x - 1) (N : ℤ) : ℤ)) ∣ ((N : ℕ) : ℤ) := Int.gcd_dvd_right
    exact_mod_cast h
  have hdle : Int.gcd (x - 1) (N : ℤ) ≤ N := Nat.le_of_dvd (by omega) hdvdN
  have hdneN : Int.gcd (x - 1) (N : ℤ) ≠ N := by
    intro h
    apply h1
    have hdl : ((Int.gcd (x - 1) (N : ℤ) : ℤ)) ∣ (x - 1) := Int.gcd_dvd_left
    rwa [h] at hdl
  exact ⟨hdvdN, by omega, by omega⟩

/-- **Shor's reduction, in the form the algorithm uses.**

    If `a` has even multiplicative order `r` mod `N`, and `a^{r/2} ≢ ±1`, then
    `gcd(a^{r/2} − 1, N)` is a nontrivial factor of `N`.

    This is the step that turns *order-finding* into *factoring*, and it is
    entirely classical — the quantum part of Shor does nothing but supply `r`.

    The two hypotheses `h1`, `h2` are the ones that hold with probability at
    least `1/2` over a random `a`; that probability bound is a separate
    (group-theoretic) result and is **not** proved here. -/
theorem factor_of_even_order {N : ℕ} (hN : 1 < N) {a : ℤ} {r : ℕ}
    (hord : (N : ℤ) ∣ a ^ r - 1) (heven : 2 ∣ r)
    (h1 : ¬ ((N : ℤ) ∣ a ^ (r / 2) - 1))
    (h2 : ¬ ((N : ℤ) ∣ a ^ (r / 2) + 1)) :
    Int.gcd (a ^ (r / 2) - 1) (N : ℤ) ∣ N
      ∧ 1 < Int.gcd (a ^ (r / 2) - 1) (N : ℤ)
      ∧ Int.gcd (a ^ (r / 2) - 1) (N : ℤ) < N := by
  refine nontrivial_factor hN ?_ h1 h2
  have hpow : (a ^ (r / 2)) ^ 2 = a ^ r := by
    rw [← pow_mul]
    congr 1
    omega
  rwa [hpow]

end Shor
