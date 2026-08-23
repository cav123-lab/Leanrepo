/-
  QSVT.IntervalQuotient
  ---------------------
  **Toward Lukács, step 2b**: dividing out an interior double root preserves
  nonnegativity *on the interval*.

  The interval analogue of `NonnegQuotient`. Off the root the square is
  positive, so it cancels; at the root the value is recovered by continuity from
  the punctured neighbourhood — which stays inside `(−1,1)`, so the hypothesis
  applies there.

  Restricted to interior `r`, matching `IntervalRoot`. At an endpoint the
  punctured neighbourhood would have to be one-sided, and endpoint roots are
  handled by pairing instead (`isSumSqI_wt`).
-/
import QSVT.IntervalRoot
import Mathlib.Topology.Algebra.Polynomial

namespace QSVT

open Polynomial Filter Topology

/-- **Dividing out an interior double root preserves nonnegativity on `[−1,1]`.** -/
theorem eval_nonneg_on_Icc_of_sq_mul {q : ℝ[X]} {r : ℝ}
    (hr1 : -1 < r) (hr2 : r < 1)
    (h : ∀ x, |x| ≤ 1 → 0 ≤ ((X - C r) ^ 2 * q).eval x) :
    ∀ x, |x| ≤ 1 → 0 ≤ q.eval x := by
  -- Away from the root, cancel the strictly positive square.
  have key : ∀ y : ℝ, |y| ≤ 1 → y ≠ r → 0 ≤ q.eval y := by
    intro y hy hne
    have h1 := h y hy
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
    have h2 : 0 < (y - r) ^ 2 := by
      have : y - r ≠ 0 := sub_ne_zero.mpr hne
      positivity
    by_contra hcon
    push_neg at hcon
    nlinarith
  intro x hx
  by_cases hxr : x = r
  · -- At the root, recover the value by continuity from inside `(−1,1)`.
    subst hxr
    have htend : Tendsto (fun y => q.eval y) (𝓝[≠] x) (𝓝 (q.eval x)) :=
      (q.continuous.continuousAt).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hr1 hr2)
    filter_upwards [self_mem_nhdsWithin, hIoo] with y hy hy2
    exact key y (abs_le.mpr ⟨le_of_lt hy2.1, le_of_lt hy2.2⟩) hy
  · exact key x hx hxr

end QSVT
