/-
  QSVT.IntervalRoot
  -----------------
  **Toward Lukács, step 2**: an *interior* root is still a double root.

  The line-case argument (`NonnegRoot`) used global nonnegativity, so
  `IsLocalMin` held by `Eventually.of_forall` with no topology at all. Here
  nonnegativity is only assumed on `[−1,1]`, so the minimum property has to be
  localised: `Ioo (-1) 1` is open and contains `r`, hence is a neighbourhood of
  it, and `p ≥ 0` there.

  That is the only change. Once the derivative vanishes, the multiplicity
  argument is identical.

  **This covers interior roots only.** Roots at `±1` and outside `[−1,1]` are
  genuinely different cases — see `COMPLETION_ROADMAP.md`.
-/
import QSVT.NonnegRoot

namespace QSVT

open Polynomial

/-- **An interior root of a polynomial nonnegative on `[−1,1]` is a double
    root.** -/
theorem sq_dvd_of_nonneg_on_Icc_of_isRoot {p : ℝ[X]} (hp0 : p ≠ 0)
    (hp : ∀ x, |x| ≤ 1 → 0 ≤ p.eval x) {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1)
    (hr : p.IsRoot r) :
    (X - C r) ^ 2 ∣ p := by
  have hmin : IsLocalMin (fun x => p.eval x) r := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds r := Ioo_mem_nhds hr1 hr2
    filter_upwards [hmem] with y hy
    show p.eval r ≤ p.eval y
    rw [hr]
    exact hp y (abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
  have hderiv : (derivative p).eval r = 0 := by
    have h := hmin.deriv_eq_zero
    rwa [Polynomial.deriv] at h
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
