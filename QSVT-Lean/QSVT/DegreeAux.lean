/-
  QSVT.DegreeAux
  --------------
  Degree bookkeeping for the QSP normal form.

  Stage 1, step 1 of `COMPLETION_ROADMAP.md`. These three bounds are all the
  `Polynomial.degree` API the necessity induction needs. They are proved here
  *standalone*, before anything depends on them, because the first attempt at
  the induction stalled precisely in this arithmetic rather than in the
  mathematics (see `QSP_NECESSITY_PLAN.md`).

  `WithBot ℕ` is used throughout rather than `natDegree`: the induction needs
  `deg Q < d` to be *sharp* at `d = 0`, where it must force `Q = 0`. With
  `natDegree` and truncated subtraction, `natDegree Q ≤ 0 - 1 = 0` is satisfied
  by any constant, and the bound on `deg P'` then grows by two per layer instead
  of one.
-/
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace QSVT

open Polynomial

variable {R : Type*} [CommRing R]

/-- Scaling by a constant cannot raise the degree. -/
theorem degree_C_mul_le (c : R) (p : R[X]) :
    (C c * p).degree ≤ p.degree := by
  refine le_trans (degree_mul_le _ _) ?_
  simpa using add_le_add_right (degree_C_le (a := c)) p.degree

/-- Multiplying by `X` raises the degree by at most one. -/
theorem degree_X_mul_le (p : R[X]) :
    (X * p).degree ≤ p.degree + 1 := by
  refine le_trans (degree_mul_le _ _) ?_
  rw [add_comm]
  exact add_le_add_left (degree_X_le (R := R)) _

/-- `1 - X^2` has degree at most two. -/
theorem degree_one_sub_X_sq_le :
    ((1 : R[X]) - X ^ 2).degree ≤ (2 : WithBot ℕ) := by
  refine le_trans (degree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans degree_one_le ?_
    exact_mod_cast WithBot.coe_le_coe.mpr (Nat.zero_le 2)
  · exact degree_X_pow_le 2

/-- Multiplying by `1 - X^2` raises the degree by at most two. -/
theorem degree_one_sub_X_sq_mul_le (p : R[X]) :
    (((1 : R[X]) - X ^ 2) * p).degree ≤ p.degree + 2 := by
  refine le_trans (degree_mul_le _ _) ?_
  rw [add_comm]
  exact add_le_add_left (degree_one_sub_X_sq_le (R := R)) _

end QSVT
