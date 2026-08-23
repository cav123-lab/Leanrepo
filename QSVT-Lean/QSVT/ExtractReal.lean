/-
  QSVT.ExtractReal
  ----------------
  **Mathlib contribution, step 3d-ii**: one extraction step at a real root.

  Combines 3a (`sq_dvd_of_nonneg_of_isRoot`) and 3b
  (`eval_nonneg_of_sq_mul_nonneg`) into the form the induction consumes: a
  nonnegative `p` with a real root factors as `(X − r)² · q` with `q` again
  nonnegative and of strictly smaller degree.

  The degree drop is what makes the recursion terminate, so it is stated
  exactly rather than as an inequality.
-/
import QSVT.NonnegQuotient
import QSVT.SumSq

namespace QSVT

open Polynomial

/-- `(X − C r)²` has degree exactly two. -/
theorem natDegree_X_sub_C_sq (r : ℝ) : ((X - C r : ℝ[X]) ^ 2).natDegree = 2 := by
  rw [natDegree_pow, natDegree_X_sub_C]

/-- **One extraction step at a real root.** -/
theorem exists_factor_of_isRoot {p : ℝ[X]} (hp0 : p ≠ 0)
    (hp : ∀ x, 0 ≤ p.eval x) {r : ℝ} (hr : p.IsRoot r) :
    ∃ q : ℝ[X], p = (X - C r) ^ 2 * q ∧ (∀ x, 0 ≤ q.eval x) ∧
      q.natDegree + 2 = p.natDegree := by
  obtain ⟨q, hq⟩ := sq_dvd_of_nonneg_of_isRoot hp0 hp hr
  have hqnonneg : ∀ x, 0 ≤ q.eval x :=
    eval_nonneg_of_sq_mul_nonneg (by rw [← hq]; exact hp)
  refine ⟨q, hq, hqnonneg, ?_⟩
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact hp0 hq
  have hsq0 : ((X - C r : ℝ[X]) ^ 2) ≠ 0 := by
    intro h
    have := natDegree_X_sub_C_sq r
    rw [h] at this
    simp at this
  rw [hq, natDegree_mul hsq0 hq0, natDegree_X_sub_C_sq]
  omega

/-- The extracted factor is a sum of two squares. -/
theorem isSumSq_X_sub_C_sq (r : ℝ) : IsSumSq ((X - C r) ^ 2) :=
  isSumSq_sq _

end QSVT
