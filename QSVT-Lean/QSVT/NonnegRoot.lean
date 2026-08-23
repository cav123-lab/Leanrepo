/-
  QSVT.NonnegRoot
  ---------------
  **Mathlib contribution, step 3a**: a real root of a nonnegative polynomial is
  at least a double root.

  This is where analysis enters. If `p ≥ 0` everywhere and `p r = 0`, then `r`
  is a *global* minimum, so the derivative vanishes there. Both `p` and `p'`
  then have `r` as a root, which forces `rootMultiplicity r p ≥ 2`, hence
  `(X − r)² ∣ p`.

  Note this avoids any parity-of-multiplicity argument: the minimum condition
  gives the double root directly, and that is all the induction in step 3b
  needs — extract `(X − r)²`, which is a square and hence `IsSumSq`, and recurse
  on the quotient.
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace QSVT

open Polynomial

/-- A root of a nonnegative real polynomial is a global minimum, so the formal
    derivative vanishes there. -/
theorem eval_derivative_eq_zero_of_nonneg_of_isRoot {p : ℝ[X]}
    (hp : ∀ x, 0 ≤ p.eval x) {r : ℝ} (hr : p.IsRoot r) :
    (derivative p).eval r = 0 := by
  have hmin : IsLocalMin (fun x => p.eval x) r :=
    Filter.Eventually.of_forall fun y => by
      show p.eval r ≤ p.eval y
      rw [hr]
      exact hp y
  have h := hmin.deriv_eq_zero
  rwa [Polynomial.deriv] at h

/-- **A real root of a nonnegative polynomial is at least a double root.** -/
theorem sq_dvd_of_nonneg_of_isRoot {p : ℝ[X]} (hp0 : p ≠ 0)
    (hp : ∀ x, 0 ≤ p.eval x) {r : ℝ} (hr : p.IsRoot r) :
    (X - C r) ^ 2 ∣ p := by
  have hderiv : (derivative p).eval r = 0 :=
    eval_derivative_eq_zero_of_nonneg_of_isRoot hp hr
  have h2 : 1 < p.rootMultiplicity r := by
    refine Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hp0 ?_
    intro m hm
    cases m with
    | zero => simpa using hr
    | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simpa [Polynomial.IsRoot] using hderiv
  exact dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd p r)

end QSVT
