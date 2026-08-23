import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Halving an even polynomial

`evenLift` consumes a polynomial `S` and produces something whose value on the
circle is `S(cos²(φ/2))`. The transfer needs to feed it the *even part* of
`R = 1 − p²`, i.e. an `S` with `R = S(X²)`.

Such an `S` exists exactly when `R` has no odd coefficients, and `R` is even
here for a soft reason: `R(−x) = 1 − p(−x)² = 1 − ((−1)^d p(x))² = R(x)`, the
sign of the parity being squared away. So the *function* is even whatever `d`
is, and no case split on the parity of `d` is needed anywhere in this file.

Going from "even as a function" to "odd coefficients vanish" is where
`Polynomial.funext` enters: over an infinite domain, agreement of evaluations
is equality of polynomials, so `R.comp(−X) = R`, and `comp_C_mul_X_coeff` then
reads off `(−1)^n · R.coeff n = R.coeff n`.
-/

namespace QSVT

open Polynomial

/-- `R` has no odd-index coefficients. -/
def OddCoeffZero (R : Polynomial ℝ) : Prop := ∀ n : ℕ, n % 2 = 1 → R.coeff n = 0

/-- An even *function* has vanishing odd coefficients.

    The hypothesis is about evaluations, which is what the parity assumption of
    `qsp_completion` actually gives; the conclusion is about coefficients, which
    is what `halve` needs. `Polynomial.funext` is the bridge, and it is
    available because ℝ is infinite. -/
theorem oddCoeffZero_of_even_fun {R : Polynomial ℝ}
    (h : ∀ x : ℝ, R.eval (-x) = R.eval x) : OddCoeffZero R := by
  have hcomp : R.comp (C (-1 : ℝ) * X) = R := by
    apply Polynomial.funext
    intro r
    rw [eval_comp]
    simp [h r]
  intro n hn
  have hco := congrArg (fun p => Polynomial.coeff p n) hcomp
  simp only [comp_C_mul_X_coeff] at hco
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr hn)] at hco
  linarith [hco]

/-- **Function parity forces coefficient parity.**

    `qsp_completion` states its parity hypothesis about the *function*
    (`p(−x) = (−1)^d p(x)`), but `QSPPair.parP` demands it about *coefficients*.
    This converts one to the other, again via `Polynomial.funext`.

    Note both branches end in the same place: whichever of `n`, `d` is even, the
    two signs disagree, so `c = −c`. -/
theorem coeff_eq_zero_of_parity {q : Polynomial ℝ} {d : ℕ}
    (h : ∀ x : ℝ, q.eval (-x) = (-1) ^ d * q.eval x) :
    ∀ n : ℕ, n % 2 ≠ d % 2 → q.coeff n = 0 := by
  have hcomp : q.comp (C (-1 : ℝ) * X) = C ((-1 : ℝ) ^ d) * q := by
    apply Polynomial.funext
    intro r
    rw [eval_comp]
    simp [h r]
  intro n hn
  have hco := congrArg (fun P => Polynomial.coeff P n) hcomp
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hco
  rcases Nat.even_or_odd n with he | ho
  · have hne : n % 2 = 0 := Nat.even_iff.mp he
    have hd : d % 2 = 1 := by omega
    rw [Even.neg_one_pow he, Odd.neg_one_pow (Nat.odd_iff.mpr hd)] at hco
    linarith [hco]
  · have hno : n % 2 = 1 := Nat.odd_iff.mp ho
    have hd : d % 2 = 0 := by omega
    rw [Odd.neg_one_pow ho, Even.neg_one_pow (Nat.even_iff.mpr hd)] at hco
    linarith [hco]

/-- The half-degree polynomial `S` with `S(X²) = R`, when `R` is even.

    The range is `natDegree R / 2 + 1` rather than something generous, because
    the degree bound has to be *sharp*: the transfer needs `deg S ≤ d` from
    `deg R ≤ 2d`, and a loose range would only give `deg S ≤ 2d`. -/
noncomputable def halve (R : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (R.natDegree / 2 + 1), C (R.coeff (2 * j)) * X ^ j

theorem natDegree_halve_le (R : Polynomial ℝ) : (halve R).natDegree ≤ R.natDegree / 2 := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  refine le_trans (natDegree_C_mul_le _ _) ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

theorem coeff_halve (R : Polynomial ℝ) {j : ℕ} (hj : j ≤ R.natDegree / 2) :
    (halve R).coeff j = R.coeff (2 * j) := by
  rw [halve, finset_sum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro b _ hbj
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hbj), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- **`halve` is a genuine square root in the variable**: `R = S(X²)`. -/
theorem expand_halve (R : Polynomial ℝ) (hR : OddCoeffZero R) :
    expand ℝ 2 (halve R) = R := by
  ext n
  rw [coeff_expand (by norm_num : 0 < 2)]
  by_cases hd : 2 ∣ n
  · rw [if_pos hd]
    obtain ⟨m, hm⟩ := hd
    subst hm
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
    by_cases hle : m ≤ R.natDegree / 2
    · exact coeff_halve R hle
    · have h1 : (halve R).coeff m = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_halve_le R) (by omega))
      have h2 : R.coeff (2 * m) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2]
  · rw [if_neg hd]
    exact (hR n (by omega)).symm

/-- Evaluation form: `S(x²) = R(x)`. -/
theorem eval_halve_sq (R : Polynomial ℝ) (hR : OddCoeffZero R) (x : ℝ) :
    (halve R).eval (x ^ 2) = R.eval x := by
  rw [← expand_halve R hR, expand_eval, expand_halve R hR]

end QSVT
