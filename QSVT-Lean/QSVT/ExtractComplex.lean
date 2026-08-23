/-
  QSVT.ExtractComplex
  -------------------
  **Mathlib contribution, step 3d-iii**: one extraction step at a non-real root.

  The mirror of `ExtractReal`, returning the same tuple so the induction can
  call either branch identically: a factor, the nonnegativity of the quotient,
  and an exact degree drop of two.

  The root and the hypothesis `im z ≠ 0` are taken as arguments rather than
  derived here. Producing a root is `Complex.exists_root` and belongs to the
  induction, which must case-split on `im z = 0` anyway to decide which branch
  to take.
-/
import QSVT.Descent

namespace QSVT

open Polynomial

theorem posQuad_natDegree (a b : ℝ) : (posQuad a b).natDegree = 2 :=
  natDegree_eq_of_degree_eq_some (posQuad_degree a b)

/-- Evaluating a real polynomial at a real point, seen in `ℂ`. -/
theorem aeval_ofReal (p : ℝ[X]) (r : ℝ) :
    Polynomial.aeval ((r : ℂ)) p = ((p.eval r : ℝ) : ℂ) := by
  -- `eval₂_at_apply` matches only when the point is literally `f r`.
  have hr : ((r : ℂ)) = algebraMap ℝ ℂ r := rfl
  rw [Polynomial.aeval_def, hr, Polynomial.eval₂_at_apply]
  rfl

/-- **One extraction step at a non-real root.** -/
theorem exists_factor_of_im_ne_zero {p : ℝ[X]} (hp0 : p ≠ 0)
    (hp : ∀ x, 0 ≤ p.eval x) {z : ℂ} (hz : Polynomial.aeval z p = 0)
    (him : z.im ≠ 0) :
    ∃ q : ℝ[X], p = posQuad z.re (z.im ^ 2) * q ∧ (∀ x, 0 ≤ q.eval x) ∧
      q.natDegree + 2 = p.natDegree := by
  obtain ⟨q, hq⟩ := posQuad_dvd_of_aeval_eq_zero p hz him
  have hqnonneg : ∀ x, 0 ≤ q.eval x :=
    eval_nonneg_of_posQuad_mul_nonneg (im_sq_pos him) (by rw [← hq]; exact hp)
  refine ⟨q, hq, hqnonneg, ?_⟩
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact hp0 hq
  rw [hq, natDegree_mul (posQuad_monic _ _).ne_zero hq0, posQuad_natDegree]
  omega

/-- The extracted factor is a sum of two squares. -/
theorem isSumSq_posQuad_of_im_ne_zero {z : ℂ} (him : z.im ≠ 0) :
    IsSumSq (posQuad z.re (z.im ^ 2)) :=
  isSumSq_posQuad _ (le_of_lt (im_sq_pos him))

end QSVT
