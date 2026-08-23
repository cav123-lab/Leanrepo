/-
  QSVT.RealImagPart
  -----------------
  **Mathlib contribution, step 1a**: real and imaginary parts of a complex
  polynomial, as real polynomials.

  Target (`COMPLETION_ROADMAP.md`): *a real polynomial nonnegative on `ℝ` is a
  sum of two squares*. Confirmed absent from Mathlib — Loogle finds zero
  `Polynomial` declarations mentioning both "sq" and "nonneg", and nothing
  matching "Fejer". It is classical, has no quantum content, and is the
  prerequisite for Lukács' theorem, which is the QSP completion lemma.

  That proof ends by writing `p = |g|²` for complex `g` and reading off
  `|g(x)|² = a(x)² + b(x)²` at real `x`. This file constructs `a` and `b` and
  characterises their coefficients.

  **Deliberately stops at the coefficient lemmas.** `eval_reP` — the bridge to
  evaluation — is the next unit and gets its own build cycle. Two earlier
  attempts in this project failed by carrying several unproved lemmas at once
  and papering the gaps with `sorry`; both files were deleted. Supporting API
  gets proved standalone first.
-/
-- TODO(PR): minimise these before upstreaming; `Coeff` alone gives neither
-- `eval` nor `natDegree`.
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.Basic

namespace QSVT

open Polynomial

/-- Real part of a complex polynomial, coefficientwise. -/
noncomputable def reP (g : ℂ[X]) : ℝ[X] :=
  ∑ n ∈ g.support, monomial n (g.coeff n).re

/-- Imaginary part of a complex polynomial, coefficientwise. -/
noncomputable def imP (g : ℂ[X]) : ℝ[X] :=
  ∑ n ∈ g.support, monomial n (g.coeff n).im

/-- **The defining property**: `reP` takes real parts coefficientwise.
    Off the support both sides vanish, since `g.coeff n = 0` there. -/
@[simp] theorem coeff_reP (g : ℂ[X]) (n : ℕ) :
    (reP g).coeff n = (g.coeff n).re := by
  rw [reP, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' g.support n fun m => (g.coeff m).re]
  by_cases h : n ∈ g.support
  · rw [if_pos h]
  · rw [if_neg h, not_mem_support_iff.mp h, Complex.zero_re]

@[simp] theorem coeff_imP (g : ℂ[X]) (n : ℕ) :
    (imP g).coeff n = (g.coeff n).im := by
  rw [imP, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' g.support n fun m => (g.coeff m).im]
  by_cases h : n ∈ g.support
  · rw [if_pos h]
  · rw [if_neg h, not_mem_support_iff.mp h, Complex.zero_im]

@[simp] theorem reP_zero : reP 0 = 0 := by
  ext n; simp

@[simp] theorem imP_zero : imP 0 = 0 := by
  ext n; simp

/-- `reP` is additive — immediate from the coefficient characterisation. -/
theorem reP_add (g h : ℂ[X]) : reP (g + h) = reP g + reP h := by
  ext n; simp

theorem imP_add (g h : ℂ[X]) : imP (g + h) = imP g + imP h := by
  ext n; simp

/-! ### Evaluation at real points

    Both sides are summed over the *common* range `range (g.natDegree + 1)`,
    which needs the degree bounds first — `reP g` cannot have larger degree than
    `g`, since its coefficients vanish wherever `g`'s do. -/

/-- Taking real parts commutes with finite sums. (`Complex.re_sum` is not
    available under that name here; this is a two-line induction.) -/
theorem re_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

theorem im_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

theorem natDegree_reP_le (g : ℂ[X]) : (reP g).natDegree ≤ g.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [coeff_reP, coeff_eq_zero_of_natDegree_lt hn, Complex.zero_re]

theorem natDegree_imP_le (g : ℂ[X]) : (imP g).natDegree ≤ g.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [coeff_imP, coeff_eq_zero_of_natDegree_lt hn, Complex.zero_im]

theorem eval_reP (g : ℂ[X]) (x : ℝ) :
    (reP g).eval x = (g.eval (x : ℂ)).re := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_reP_le g)),
    eval_eq_sum_range' (Nat.lt_succ_self g.natDegree), re_finset_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_reP, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re]
  ring

theorem eval_imP (g : ℂ[X]) (x : ℝ) :
    (imP g).eval x = (g.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_imP_le g)),
    eval_eq_sum_range' (Nat.lt_succ_self g.natDegree), im_finset_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_imP, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re]
  ring

/-- **The identity the sum-of-squares proof terminates in**: at a real point,
    the squared modulus of a complex polynomial is the sum of the squares of its
    real and imaginary parts. -/
theorem normSq_eval (g : ℂ[X]) (x : ℝ) :
    Complex.normSq (g.eval (x : ℂ)) = (reP g).eval x ^ 2 + (imP g).eval x ^ 2 := by
  rw [eval_reP, eval_imP, Complex.normSq_apply]
  ring

end QSVT
