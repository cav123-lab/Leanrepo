/-
  QSVT.MinArg
  -----------
  **The zero-of-a-nonnegative-function argument, factored out.**

  A zero of a non-negative function is a minimum, so the derivative vanishes
  there. This project has now written that inline three times:

  * `NonnegRoot.eval_derivative_eq_zero_of_nonneg_of_isRoot` — global on `ℝ`;
  * `IntervalRoot.sq_dvd_of_nonneg_on_Icc_of_isRoot` — local, on `(−1,1)`;
  * and it is needed a fourth time for Fejér–Riesz step 3, where the
    non-negative function is `R` on the circle.

  The three differ only in *how the neighbourhood is supplied* — globally by
  `Eventually.of_forall`, locally by membership of an open set. Stated once here
  with the neighbourhood as a hypothesis, both specialise.

  Nothing polynomial or quantum: this is about `ℝ → ℝ`.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace QSVT

open Filter Topology

/-- **A zero of a function non-negative near that point is a critical point.**

    No differentiability hypothesis: `IsLocalMin.deriv_eq_zero` holds vacuously
    when `f` is not differentiable at `r`, since `deriv` is then `0` by
    definition. -/
theorem deriv_eq_zero_of_nonneg_nhds {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ᶠ x in 𝓝 r, 0 ≤ f x) (hr : f r = 0) :
    deriv f r = 0 := by
  have hmin : IsLocalMin f r := by
    filter_upwards [hf] with y hy
    rw [hr]
    exact hy
  exact hmin.deriv_eq_zero

/-- Global form: `f ≥ 0` everywhere. -/
theorem deriv_eq_zero_of_nonneg {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hr : f r = 0) :
    deriv f r = 0 :=
  deriv_eq_zero_of_nonneg_nhds (Eventually.of_forall hf) hr

/-- Local form: `f ≥ 0` on a set that is a neighbourhood of `r`. -/
theorem deriv_eq_zero_of_nonneg_on {f : ℝ → ℝ} {r : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 r) (hf : ∀ x ∈ s, 0 ≤ f x) (hr : f r = 0) :
    deriv f r = 0 :=
  deriv_eq_zero_of_nonneg_nhds (by filter_upwards [hs] with y hy using hf y hy) hr

end QSVT
