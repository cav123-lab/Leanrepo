/-
  QSVT.PosQuad
  ------------
  **Mathlib contribution, step 3c-i**: positive-definite real quadratics.

  When a nonnegative polynomial has *no* real root, the factor to extract comes
  from a conjugate pair of complex roots `z, z̄`:

      (X − z)(X − z̄)  =  X² − 2(re z)X + |z|²  =  (X − re z)² + (im z)²

  which is real, and positive definite exactly when `im z ≠ 0`. This file
  handles that polynomial on its own terms — no complex numbers appear. Pairing
  it with an actual complex root is step 3c-ii.

  Note the quotient argument here is *easier* than the double-root case in
  `NonnegQuotient`: a positive-definite quadratic never vanishes, so cancelling
  it needs no continuity argument at all.
-/
import QSVT.SumSq
-- `Algebra ℝ ℂ` (needed for `algebraMap ℝ ℂ`) lives here, not in `Complex.Basic`.
import Mathlib.Data.Complex.Module

namespace QSVT

open Polynomial

/-- A positive-definite real quadratic in completed-square form. -/
noncomputable def posQuad (a b : ℝ) : ℝ[X] := (X - C a) ^ 2 + C b

@[simp] theorem posQuad_eval (a b x : ℝ) :
    (posQuad a b).eval x = (x - a) ^ 2 + b := by
  simp [posQuad]

/-- With positive constant term after completing the square, the quadratic is
    strictly positive everywhere — this is what makes it *definite*. -/
theorem posQuad_pos {b : ℝ} (hb : 0 < b) (a x : ℝ) :
    0 < (posQuad a b).eval x := by
  rw [posQuad_eval]
  positivity

/-- It is a sum of two squares, by completing the square. -/
theorem isSumSq_posQuad (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : IsSumSq (posQuad a b) :=
  isSumSq_completedSquare a hb

/-! ### Monicity and degree

    Needed for the descent in 3c-ii: `Polynomial.map_dvd_map` turns
    `Q.map f ∣ p.map f` into `Q ∣ p` for injective `f`, but only when `Q` is
    monic. -/

theorem posQuad_degree (a b : ℝ) : (posQuad a b).degree = 2 := by
  have hsq : ((X - C a : ℝ[X]) ^ 2).degree = 2 := by
    rw [degree_pow, degree_X_sub_C]
    rfl
  rw [posQuad, degree_add_eq_left_of_degree_lt, hsq]
  rw [hsq]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

theorem posQuad_monic (a b : ℝ) : (posQuad a b).Monic := by
  have hsq : ((X - C a : ℝ[X]) ^ 2).degree = 2 := by
    rw [degree_pow, degree_X_sub_C]
    rfl
  refine ((monic_X_sub_C a).pow 2).add_of_left ?_
  rw [hsq]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

/-- **Dividing out a positive-definite quadratic preserves nonnegativity.**
    Unlike the double-root case, no continuity argument is needed: the factor is
    nowhere zero, so it can be cancelled pointwise. -/
theorem eval_nonneg_of_posQuad_mul_nonneg {a b : ℝ} (hb : 0 < b) {q : ℝ[X]}
    (h : ∀ x, 0 ≤ (posQuad a b * q).eval x) (x : ℝ) :
    0 ≤ q.eval x := by
  have h1 := h x
  rw [eval_mul] at h1
  have h2 := posQuad_pos hb a x
  by_contra hcon
  push_neg at hcon
  nlinarith

/-! ### Pairing with a conjugate pair of complex roots

    `posQuad (re z) (im z)²` is exactly the real polynomial whose complexification
    is `(X − z)(X − z̄)`. Both sides expand to `X² − C(z + z̄)·X + C(z·z̄)`; the
    inputs are `Complex.add_conj` and `Complex.mul_conj`. -/

theorem map_posQuad (z : ℂ) :
    (posQuad z.re (z.im ^ 2)).map (algebraMap ℝ ℂ)
      = (X - C z) * (X - C (starRingEnd ℂ z)) := by
  have h1 : ((z.re : ℂ)) + ((z.re : ℂ)) = z + (starRingEnd ℂ) z := by
    rw [Complex.add_conj]; push_cast; ring
  have h2 : ((z.re : ℂ)) ^ 2 + ((z.im : ℂ)) ^ 2 = z * (starRingEnd ℂ) z := by
    rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  have hcast : (((z.im ^ 2 : ℝ)) : ℂ) = ((z.im : ℂ)) ^ 2 := by push_cast; ring
  have hmap : (posQuad z.re (z.im ^ 2)).map (algebraMap ℝ ℂ)
      = (X - C ((z.re : ℂ))) ^ 2 + C (((z.im : ℂ)) ^ 2) := by
    simp [posQuad, hcast]
  have expand : (X - C z) * (X - C (starRingEnd ℂ z))
      = X ^ 2 - C (z + (starRingEnd ℂ) z) * X + C (z * (starRingEnd ℂ) z) := by
    rw [C_add, C_mul]; ring
  rw [hmap, expand, ← h1, ← h2]
  simp only [C_add, C_pow]
  ring

end QSVT
