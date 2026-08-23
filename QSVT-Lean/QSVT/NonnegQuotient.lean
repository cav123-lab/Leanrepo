/-
  QSVT.NonnegQuotient
  -------------------
  **Mathlib contribution, step 3b**: dividing out a double root preserves
  nonnegativity.

  Given `p = (X − r)² · q` with `p ≥ 0`, the quotient `q` is itself `≥ 0`. Away
  from `r` this is immediate, since `(x − r)² > 0` there. At `r` itself the
  factor vanishes and carries no information, so the value is recovered by
  continuity from the punctured neighbourhood.

  This is what lets the extraction in step 3d recurse: each pass peels off a
  square — which is `IsSumSq` — and hands back a strictly smaller polynomial
  satisfying the same hypothesis.
-/
import QSVT.NonnegRoot
import Mathlib.Topology.Algebra.Polynomial

namespace QSVT

open Polynomial Filter Topology

/-- **Dividing out a double root preserves nonnegativity.** -/
theorem eval_nonneg_of_sq_mul_nonneg {q : ℝ[X]} {r : ℝ}
    (h : ∀ x, 0 ≤ ((X - C r) ^ 2 * q).eval x) (x : ℝ) :
    0 ≤ q.eval x := by
  -- Off the root the square is strictly positive, so it can be cancelled.
  have key : ∀ y : ℝ, y ≠ r → 0 ≤ q.eval y := by
    intro y hy
    have h1 := h y
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
    have h2 : 0 < (y - r) ^ 2 := by
      have hne : y - r ≠ 0 := sub_ne_zero.mpr hy
      positivity
    by_contra hcon
    push_neg at hcon
    nlinarith
  by_cases hx : x = r
  · -- At the root the factor vanishes; recover the value by continuity.
    subst hx
    have htend : Tendsto (fun y => q.eval y) (𝓝[≠] x) (𝓝 (q.eval x)) :=
      (q.continuous.continuousAt).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact key y hy
  · exact key x hx

end QSVT
