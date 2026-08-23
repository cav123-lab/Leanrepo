import QSVT.ChebyshevAux
import QSVT.PairFactor
import Mathlib.Data.Complex.BigOperators

/-!
# Reading `A` and `B` off the Fejér–Riesz factor

Fejér–Riesz hands back a factor `k` with `‖k(e^{iφ})‖² = S(cos²(φ/2))`. What
`QSPPair` wants instead is a *pair of real polynomials* `A`, `B` with

    A(x)² + (1 − x²) B(x)² = R(x),    R = 1 − p².

This file is the bridge. Write `h(z) = k(z²)` — even, of degree `≤ 2d` — and
set `g(z) = h(z)·z^{−d}`. On the unit circle `g` has frequencies `j − d` for
`j ∈ [0, 2d]`, and because `h` has **real** coefficients (this is what
`fejer_riesz_real` was for),

    Re g = Σ aⱼ cos((j−d)θ)  and  Im g = Σ aⱼ sin((j−d)θ).

The first is `A(cos θ)` with `A = Σ aⱼ T_{j−d}`, and the second is
`B(cos θ)·sin θ` with `B = Σ aⱼ U_{j−d−1}`. Then

    ‖h(e^{iθ})‖² = (Re g)² + (Im g)² = A(cos θ)² + sin²θ · B(cos θ)²,

which is the target identity at `x = cos θ`.

## Why the sum never splits

The obvious route pairs frequency `m` with `−m` and runs `m` from `1` to `d`,
which forces the sum apart at `j = d` and needs `cos` and `sin` addition
formulas to recombine. That is unnecessary. Mathlib's `T_real_cos` and
`U_real_cos` hold at **integer** index, including negative, so a single sum
over `j ∈ [0, 2d]` with index `j − d` covers every frequency at once. The
`Int.natAbs` phrasing of the degree and parity lemmas in `ChebyshevAux` is what
makes the bounds go through uniformly on that range.

`U` at index `j − d − 1` is exactly right at the bottom end too: at `j = d` the
index is `−1` and `U (−1) = 0`, which is the term that must vanish because
frequency `0` contributes nothing to `Im g`.
-/

namespace QSVT

open Polynomial Polynomial.Chebyshev

variable {d : ℕ} {h : Polynomial ℂ}

/-- The real coefficient sequence of `h`. -/
noncomputable def rc (h : Polynomial ℂ) (j : ℕ) : ℝ := (h.coeff j).re

/-- `A = Σ aⱼ T_{j−d}`. -/
noncomputable def chebA (d : ℕ) (h : Polynomial ℂ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (2 * d + 1), C (rc h j) * T ℝ ((j : ℤ) - (d : ℤ))

/-- `B = Σ aⱼ U_{j−d−1}`. -/
noncomputable def chebB (d : ℕ) (h : Polynomial ℂ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (2 * d + 1), C (rc h j) * U ℝ ((j : ℤ) - (d : ℤ) - 1)

/-! ### Degrees -/

theorem natDegree_chebA_le (d : ℕ) (h : Polynomial ℂ) : (chebA d h).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  refine le_trans (natDegree_C_mul_le _ _) ?_
  refine le_trans (natDegree_T_le_natAbs _) ?_
  have := Finset.mem_range.mp hj
  omega

theorem degree_chebA_le (d : ℕ) (h : Polynomial ℂ) : (chebA d h).degree ≤ (d : WithBot ℕ) :=
  natDegree_le_iff_degree_le.mp (natDegree_chebA_le d h)

/-- `deg B < d`, strictly.

    At `d = 0` the whole sum is the single term `C a₀ · U (−1) = 0`, so the
    conclusion is `⊥ < 0` rather than an inequality between naturals — which is
    why this is proved by cases on `d` rather than by an `≤ d − 1` bound with
    truncated subtraction. -/
theorem degree_chebB_lt (d : ℕ) (h : Polynomial ℂ) : (chebB d h).degree < (d : WithBot ℕ) := by
  match d with
  | 0 =>
    have hz : chebB 0 h = 0 := by
      rw [chebB]
      simp
    rw [hz, degree_zero]
    exact WithBot.bot_lt_coe 0
  | (e + 1) =>
    have hnat : (chebB (e + 1) h).natDegree ≤ e := by
      refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
      refine le_trans (natDegree_C_mul_le _ _) ?_
      have hj' := Finset.mem_range.mp hj
      rcases Nat.eq_zero_or_pos ((j : ℤ) - ((e : ℤ) + 1)).natAbs with h0 | h0
      · have hidx : (j : ℤ) - ((e : ℤ) + 1) - 1 = -1 := by omega
        rw [show ((j : ℤ) - ((e + 1 : ℕ) : ℤ) - 1) = -1 by push_cast; omega]
        simp
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, ((j : ℤ) - ((e : ℤ) + 1)).natAbs = m + 1 :=
          ⟨((j : ℤ) - ((e : ℤ) + 1)).natAbs - 1, by omega⟩
        have hshift : ((j : ℤ) - ((e + 1 : ℕ) : ℤ) - 1 + 1).natAbs = m + 1 := by
          rw [show ((j : ℤ) - ((e + 1 : ℕ) : ℤ) - 1 + 1) = (j : ℤ) - ((e : ℤ) + 1) by
            push_cast; ring]
          exact hm
        exact le_trans (natDegree_U_le_pred hshift) (by omega)
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hnat)
      (by exact_mod_cast Nat.lt_succ_self e)

/-! ### Parity

    `h` is even, so `rc h j = 0` at odd `j`; at even `j` the Chebyshev index
    `j − d` has `|j − d| ≡ d (mod 2)`, so the `ChebyshevAux` parity lemmas fire
    with exactly the residue `QSPPair` demands. -/

theorem coeff_chebA_eq_zero (d : ℕ) (h : Polynomial ℂ)
    (heven : ∀ j : ℕ, j % 2 = 1 → rc h j = 0) (m : ℕ) (hm : m % 2 ≠ d % 2) :
    (chebA d h).coeff m = 0 := by
  rw [chebA, finset_sum_coeff]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [coeff_C_mul]
  rcases Nat.even_or_odd j with hj | hj
  · have hpar : ((j : ℤ) - (d : ℤ)).natAbs % 2 = d % 2 := by
      have : j % 2 = 0 := Nat.even_iff.mp hj
      omega
    rw [coeff_T_eq_zero _ m (by omega), mul_zero]
  · rw [heven j (Nat.odd_iff.mp hj), zero_mul]

theorem coeff_chebB_eq_zero (d : ℕ) (h : Polynomial ℂ)
    (heven : ∀ j : ℕ, j % 2 = 1 → rc h j = 0) (m : ℕ) (hm : m % 2 ≠ (d + 1) % 2) :
    (chebB d h).coeff m = 0 := by
  rw [chebB, finset_sum_coeff]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [coeff_C_mul]
  rcases Nat.even_or_odd j with hj | hj
  · have hpar : ((j : ℤ) - (d : ℤ) - 1).natAbs % 2 = (d + 1) % 2 := by
      have : j % 2 = 0 := Nat.even_iff.mp hj
      omega
    rw [coeff_U_eq_zero _ m (by omega), mul_zero]
  · rw [heven j (Nat.odd_iff.mp hj), zero_mul]

/-! ### Evaluation on the circle -/

theorem chebA_eval (d : ℕ) (h : Polynomial ℂ) (θ : ℝ) :
    (chebA d h).eval (Real.cos θ)
      = ∑ j ∈ Finset.range (2 * d + 1), rc h j * Real.cos (((j : ℝ) - (d : ℝ)) * θ) := by
  rw [chebA, eval_finset_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_C, T_real_cos]
  push_cast
  ring_nf

theorem chebB_eval (d : ℕ) (h : Polynomial ℂ) (θ : ℝ) :
    (chebB d h).eval (Real.cos θ) * Real.sin θ
      = ∑ j ∈ Finset.range (2 * d + 1), rc h j * Real.sin (((j : ℝ) - (d : ℝ)) * θ) := by
  rw [chebB, eval_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_C, mul_assoc, U_real_cos]
  push_cast
  ring_nf

/-! ### The modulus identity

    `‖h(e^{iθ})‖²` equals the sum of squares of the two trigonometric sums. The
    multiplication by `e^{−idθ}` is invisible to the norm but is what recentres
    the frequencies on zero, turning `Σ aⱼ e^{ijθ}` into `Σ aⱼ e^{i(j−d)θ}`. -/

theorem circle_eval_shift (d : ℕ) (h : Polynomial ℂ) (hdeg : h.natDegree ≤ 2 * d)
    (hreal : ∀ j : ℕ, ((rc h j : ℝ) : ℂ) = h.coeff j) (θ : ℝ) :
    h.eval (Complex.exp ((θ : ℂ) * Complex.I))
        * Complex.exp (((-(d : ℝ) * θ : ℝ) : ℂ) * Complex.I)
      = ∑ j ∈ Finset.range (2 * d + 1),
          ((rc h j : ℝ) : ℂ)
            * Complex.exp (((((j : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
  rw [Polynomial.eval_eq_sum_range' (by omega : h.natDegree < 2 * d + 1), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hreal j, mul_assoc]
  congr 1
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem circle_norm_sq (d : ℕ) (h : Polynomial ℂ) (hdeg : h.natDegree ≤ 2 * d)
    (hreal : ∀ j : ℕ, ((rc h j : ℝ) : ℂ) = h.coeff j) (θ : ℝ) :
    ‖h.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
      = (∑ j ∈ Finset.range (2 * d + 1), rc h j * Real.cos (((j : ℝ) - (d : ℝ)) * θ)) ^ 2
      + (∑ j ∈ Finset.range (2 * d + 1), rc h j * Real.sin (((j : ℝ) - (d : ℝ)) * θ)) ^ 2 := by
  have hshift := circle_eval_shift d h hdeg hreal θ
  set w : ℂ := ∑ j ∈ Finset.range (2 * d + 1),
      ((rc h j : ℝ) : ℂ) * Complex.exp (((((j : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ) * Complex.I)
    with hw
  have hnormeq : ‖h.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ = ‖w‖ := by
    rw [← hshift, norm_mul, norm_exp_circ, mul_one]
  have hre : w.re
      = ∑ j ∈ Finset.range (2 * d + 1), rc h j * Real.cos (((j : ℝ) - (d : ℝ)) * θ) := by
    rw [hw, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : w.im
      = ∑ j ∈ Finset.range (2 * d + 1), rc h j * Real.sin (((j : ℝ) - (d : ℝ)) * θ) := by
    rw [hw, Complex.im_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hnormeq, Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply, hre, him]
  ring

end QSVT
