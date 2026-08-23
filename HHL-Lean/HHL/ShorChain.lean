/-
  HHL.ShorChain
  -------------
  **Assembling the pieces.** Quantum measurement → continued fractions → the
  recovered rational.

  This is where the separately-proved components have to actually fit, and two
  mismatches surfaced when they were joined:

    * `exists_outcome_prob_ge` exposed only the *probability*, not which grid
      point was hit — so it could not feed Legendre's theorem. It has been
      strengthened to `exists_outcome_near`, which also returns the detuning.
    * `nontrivial_factor` proved `1 < d < N` but never that `d ∣ N`. A factoring
      theorem missing its divisibility claim.

  The remaining join is the **wrap-around**: `exists_outcome_near` bounds the
  detuning only modulo 1, while Legendre needs a bound on `|y/N − s/r|` directly.
  `shift_eq_zero` shows the wrap cannot occur under Shor's own hypotheses.
-/
import HHL.Approx
import HHL.ShorClassical

open scoped BigOperators

namespace Shor

/-- **No wrap-around.**

    `exists_outcome_near` returns an integer shift `q` because the interference
    sum only sees the detuning modulo 1. Legendre's theorem needs a genuine
    bound on `|y/N − φ|`, so the shift must vanish.

    It does, under Shor's own hypotheses: `φ = s/r ≤ 1 − 1/r` keeps the phase
    away from the top of the interval, `y/N ≤ 1 − 1/N` keeps the outcome away
    from `1`, and `r² < N` makes `1/(2N)` smaller than `1/r`. Together these
    force `−1 < q < 1`. -/
theorem shift_eq_zero {N : ℕ} (hN : 0 < N) {d : ℕ} (hd1 : 1 ≤ d)
    (hdN : ((d : ℝ)) ^ 2 < N) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1 - 1 / (d : ℝ))
    {y : Fin N} {q : ℤ} (hq : |φ - ((y.val : ℝ) / N + (q : ℝ))| ≤ 1 / (2 * N)) :
    q = 0 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  -- `y/N` lies in `[0, 1 − 1/N]`
  have hy0 : (0 : ℝ) ≤ (y.val : ℝ) / N := by positivity
  have hyle : (y.val : ℝ) ≤ (N : ℝ) - 1 := by
    have h : (y.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast y.isLt
    linarith
  have hy1 : (y.val : ℝ) / N ≤ 1 - 1 / N := by
    rw [div_le_iff₀ hNR, show (1 - 1 / (N : ℝ)) * N = (N : ℝ) - 1 by field_simp]
    exact hyle
  -- `d ≤ d² < N < 2N`
  have hd2N : (d : ℝ) < 2 * N := by nlinarith [hdN, hd1R, hdR, hNR]
  have hsmall : (1 : ℝ) / (2 * (N : ℝ)) < 1 / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hdR]
    linarith
  have hrel : (1 : ℝ) / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by field_simp; ring
  have hNpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rw [abs_le] at hq
  obtain ⟨hlo, hhi⟩ := hq
  have hqlt : (q : ℝ) < 1 := by linarith
  have hqgt : (-1 : ℝ) < (q : ℝ) := by linarith
  have h1 : q < 1 := by exact_mod_cast hqlt
  have h2 : (-1 : ℤ) < q := by exact_mod_cast hqgt
  omega

/-- **THE CHAIN, ASSEMBLED: quantum measurement recovers the rational.**

    Let `q = s/r` be the eigenphase, with `0 ≤ q ≤ 1 − 1/r` (i.e. `0 ≤ s < r`)
    and `r² < N`. Then there is a measurement outcome `y` such that

    * `y` occurs with probability at least `4/π²`, **and**
    * `q` is a convergent of `y/N`, so the classical continued-fraction
      algorithm run on the measured value returns `q` exactly.

    Both halves hold for the *same* `y` — which is the content of the assembly,
    and the reason `exists_outcome_prob_ge` was not strong enough on its own.

    `q.den` is the order `r`: for a rational in lowest terms the denominator is
    exactly the period being searched for, so recovering `q` recovers `r`. -/
theorem order_recovered {N : ℕ} (hN : 0 < N) (q : ℚ)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 - 1 / (q.den : ℝ))
    (hden : ((q.den : ℝ)) ^ 2 < N) :
    ∃ (y : Fin N) (k : ℕ),
      4 / Real.pi ^ 2
          ≤ ‖HHL.applyGate (HHL.iqftMatrix N) (HHL.phaseState N (q : ℝ)) y‖ ^ 2
        ∧ q = (((y.val : ℝ)) / N).convergent k := by
  obtain ⟨y, m, hnear, hprob⟩ := HHL.exists_outcome_near N hN (q : ℝ)
  have hd1 : 1 ≤ q.den := q.pos
  have hm : m = 0 := shift_eq_zero hN hd1 hden hq0 hq1 hnear
  subst hm
  have hnear' : |((y.val : ℝ)) / N - (q : ℝ)| ≤ 1 / (2 * N) := by
    rw [abs_sub_comm]
    simpa using hnear
  obtain ⟨k, hk⟩ := eq_convergent_of_near hN hden hnear'
  exact ⟨y, k, hprob, hk⟩

end Shor
