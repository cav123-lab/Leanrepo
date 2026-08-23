/-
  QSVT.Descent
  ------------
  **Mathlib contribution, step 3d-i**: a non-real root of a real polynomial
  yields a real quadratic factor.

  Mathlib already supplies the hard half. `Polynomial.mul_star_dvd_of_aeval_eq_zero_im_ne_zero`
  packages conjugate-root pairing *and* the distinct-roots divisibility:

      aeval z p = 0 → z.im ≠ 0 → (X − C z̄)(X − C z) ∣ p.map (algebraMap ℝ ℂ)

  All that remains is to recognise that product as the complexification of
  `posQuad (re z) (im z)²` (`map_posQuad`) and descend the divisibility back to
  `ℝ[X]` with `Polynomial.map_dvd_map`, which is exactly why `posQuad_monic` was
  proved.
-/
import QSVT.PosQuad
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div

namespace QSVT

open Polynomial

/-- **A non-real root gives a real positive-definite quadratic factor.** -/
theorem posQuad_dvd_of_aeval_eq_zero (p : ℝ[X]) {z : ℂ}
    (h0 : Polynomial.aeval z p = 0) (hz : z.im ≠ 0) :
    posQuad z.re (z.im ^ 2) ∣ p := by
  have hdvd : (posQuad z.re (z.im ^ 2)).map (algebraMap ℝ ℂ)
      ∣ p.map (algebraMap ℝ ℂ) := by
    rw [map_posQuad, mul_comm]
    exact Polynomial.mul_star_dvd_of_aeval_eq_zero_im_ne_zero p h0 hz
  exact (Polynomial.map_dvd_map _ (algebraMap ℝ ℂ).injective
    (posQuad_monic _ _)).mp hdvd

/-- The constant term after completing the square is strictly positive exactly
    when the root is non-real — which is what makes the factor definite. -/
theorem im_sq_pos {z : ℂ} (hz : z.im ≠ 0) : 0 < z.im ^ 2 := by
  positivity

end QSVT
