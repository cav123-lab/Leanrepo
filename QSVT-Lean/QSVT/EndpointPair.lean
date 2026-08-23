/-
  QSVT.EndpointPair
  -----------------
  **Toward Lukács, step 3a**: roots at both endpoints pair into the weight.

  Neither `1 − X` nor `1 + X` lies in `IsSumSqI` — each changes sign on
  `[−1,1]`. Their product does: `wt = 1 − X² = 0² + (1−X²)·1²`
  (`isSumSqI_wt`). So endpoint roots must be extracted *together*, and this file
  supplies the divisibility that makes that possible.

  `(X − 1)(X + 1) = X² − 1 = −wt`, so the extracted quotient absorbs the sign.
-/
import QSVT.IntervalSumSq
import Mathlib.Algebra.Polynomial.Div

namespace QSVT

open Polynomial

/-- **Roots at `+1` and `−1` together give a factor of `1 − X²`.** -/
theorem wt_dvd_of_isRoot_endpoints {p : ℝ[X]}
    (h1 : p.IsRoot 1) (h2 : p.IsRoot (-1)) : wt ∣ p := by
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot (a := (1 : ℝ)) (p := p)).mpr h1
  -- `-1` survives as a root of the quotient, since `-1 - 1 ≠ 0`.
  have hq2 : q.IsRoot (-1) := by
    have hev : ((-1 : ℝ) - 1) * q.eval (-1) = 0 := by
      have h := h2
      rw [Polynomial.IsRoot, hq, eval_mul, eval_sub, eval_X, eval_C] at h
      exact h
    have hne : ((-1 : ℝ) - 1) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hev).resolve_left hne
  obtain ⟨s, hs⟩ := (dvd_iff_isRoot (a := (-1 : ℝ)) (p := q)).mpr hq2
  refine ⟨-s, ?_⟩
  rw [hq, hs, wt]
  simp only [map_one, map_neg]
  ring

end QSVT
