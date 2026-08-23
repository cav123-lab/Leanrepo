/-
  QSVT.EvenLift
  -------------
  **The transfer, step 1: lifting a real polynomial to the circle.**

  To apply `fejer_riesz` we need a self-inversive complex polynomial whose
  circle value is `R(cos θ)`, where `R = 1 − p²`. The obvious construction goes
  through the Chebyshev expansion of `R` and a Laurent polynomial in `z`, which
  is a substantial piece of machinery.

  **It can be skipped.** Because `p` has definite parity, `R` is *even*, so
  `R = S(X²)` for some `S` of degree `≤ d`. Working with `S` instead of `R`
  replaces `cos θ` by

      cos²(θ)  =  (w + 1)² / (4w)        at `w = e^{2iθ}`,

  and *that* is a rational function whose numerator and denominator are already
  polynomials in `w`. Clearing `w^d` gives an honest polynomial with no
  Chebyshev coefficients anywhere:

      evenLift d S  =  ∑_{j≤d} (S_j / 4^j) · (X+1)^{2j} · X^{d−j}.

  Two properties fall out almost mechanically, where the Chebyshev route would
  have needed real work:

  * **self-inversiveness**, because `X + 1` is palindromic and
    `reflAt M (X^m) = X^{M−m}` — so every summand is fixed by `reflAt (2d)`;
  * **the circle value**, because the sum is by construction the expansion of
    `S((w+1)²/(4w))` times `w^d`.

  This is the same lesson as `pairFactor` and `svtEntry`: pick the formulation
  in which the hard case is not special.
-/
import QSVT.FejerRiesz

namespace QSVT

open Polynomial Finset

/-! ## Reflection helpers -/

theorem reflAt_add (N : ℕ) (f g : ℂ[X]) :
    reflAt N (f + g) = reflAt N f + reflAt N g := by
  rw [reflAt, reflAt, reflAt, Polynomial.map_add, Polynomial.reflect_add]

theorem reflAt_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℂ[X]) :
    reflAt N (∑ i ∈ s, f i) = ∑ i ∈ s, reflAt N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [reflAt]
  | insert h ih => rw [Finset.sum_insert h, reflAt_add, ih, Finset.sum_insert h]

@[simp] theorem reflAt_zero_C (c : ℂ) :
    reflAt 0 (Polynomial.C c) = Polynomial.C ((starRingEnd ℂ) c) := by
  rw [reflAt, Polynomial.map_C, Polynomial.reflect_C]
  simp

/-- `reflAt M (X^m) = X^{M−m}` for `m ≤ M`. -/
theorem reflAt_X_pow {m M : ℕ} (h : m ≤ M) :
    reflAt M ((X : ℂ[X]) ^ m) = X ^ (M - m) := by
  rw [reflAt, Polynomial.map_pow, Polynomial.map_X]
  ext i
  rw [Polynomial.coeff_reflect, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ M
  · rw [Polynomial.revAt_le hi]
    by_cases hm : M - i = m
    · rw [if_pos hm, if_pos (by omega)]
    · rw [if_neg hm, if_neg (by omega)]
  · push_neg at hi
    rw [Polynomial.revAt_eq_self_of_lt hi, if_neg (by omega), if_neg (by omega)]

/-- `X + 1` is palindromic. -/
theorem reflAt_X_add_one : reflAt 1 ((X : ℂ[X]) + 1) = X + 1 := by
  rw [reflAt, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  ext i
  rw [Polynomial.coeff_reflect]
  match i with
  | 0 => rw [Polynomial.revAt_le (by norm_num)]; simp [Polynomial.coeff_one]
  | 1 => rw [Polynomial.revAt_le (by norm_num)]; simp [Polynomial.coeff_one]
  | (n + 2) => rw [Polynomial.revAt_eq_self_of_lt (by omega)]

/-- Scaling by a constant, with the constant conjugated. -/
theorem reflAt_C_mul {N : ℕ} (c : ℂ) {p : ℂ[X]} (hp : p.natDegree ≤ N) :
    reflAt N (Polynomial.C c * p)
      = Polynomial.C ((starRingEnd ℂ) c) * reflAt N p := by
  have hC : (Polynomial.C c).natDegree ≤ 0 := (Polynomial.natDegree_C _).le
  have h := reflAt_mul hC hp
  rw [Nat.zero_add] at h
  rw [h, reflAt_zero_C]

/-- Powers of a palindromic linear factor stay palindromic. Stated at `N = 1`
    so the index matches `reflAt k` rather than `reflAt (k * 1)`. -/
theorem reflAt_pow_one {f : ℂ[X]} (hdeg : f.natDegree ≤ 1) (hf : reflAt 1 f = f) :
    ∀ k : ℕ, reflAt k (f ^ k) = f ^ k
  | 0 => by simp [reflAt]
  | (k + 1) => by
      have hpk : (f ^ k).natDegree ≤ k :=
        le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left k hdeg)
      rw [pow_succ, reflAt_mul hpk hdeg, reflAt_pow_one hdeg hf k, hf]

/-! ## The lift -/

/-- The self-inversive lift of `S` to the circle:
    `∑_{j≤d} (S_j / 4^j)·(X+1)^{2j}·X^{d−j}`. -/
noncomputable def evenLift (d : ℕ) (S : Polynomial ℝ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (((S.coeff j : ℝ) : ℂ) / 4 ^ j) * ((X + 1) ^ (2 * j) * X ^ (d - j))

theorem natDegree_evenLift_le (d : ℕ) (S : Polynomial ℝ) :
    (evenLift d S).natDegree ≤ 2 * d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  refine le_trans Polynomial.natDegree_mul_le ?_
  refine le_trans (add_le_add (Polynomial.natDegree_C _).le
    Polynomial.natDegree_mul_le) ?_
  have h1 : ((X : ℂ[X]) + 1).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  have h2 : (((X : ℂ[X]) + 1) ^ (2 * j)).natDegree ≤ 2 * j :=
    le_trans Polynomial.natDegree_pow_le (by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2 * j) h1)
  have h3 : ((X : ℂ[X]) ^ (d - j)).natDegree ≤ d - j := by
    simp [Polynomial.natDegree_X_pow]
  omega

/-- **The lift is self-inversive.** Every summand is fixed by `reflAt (2d)`:
    `X + 1` is palindromic, and the `X^{d−j}` factor reflects to itself at the
    complementary index. -/
theorem selfInversive_evenLift (d : ℕ) (S : Polynomial ℝ) :
    SelfInversive d (evenLift d S) := by
  rw [selfInversive_iff_reflAt (natDegree_evenLift_le d S)]
  rw [evenLift, reflAt_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hjd : j ≤ d := by omega
  have h1 : ((X : ℂ[X]) + 1).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  have hA : (((X : ℂ[X]) + 1) ^ (2 * j)).natDegree ≤ 2 * j :=
    le_trans Polynomial.natDegree_pow_le (by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2 * j) h1)
  have hB : ((X : ℂ[X]) ^ (d - j)).natDegree ≤ 2 * d - 2 * j := by
    simp only [Polynomial.natDegree_X_pow]
    omega
  have hAB : (((X : ℂ[X]) + 1) ^ (2 * j) * X ^ (d - j)).natDegree ≤ 2 * d := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    omega
  have hconjc : (starRingEnd ℂ) (((S.coeff j : ℝ) : ℂ) / 4 ^ j)
      = ((S.coeff j : ℝ) : ℂ) / 4 ^ j := by
    have h4 : (starRingEnd ℂ) 4 = 4 := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) from by norm_num, Complex.conj_ofReal]
    rw [map_div₀, Complex.conj_ofReal, map_pow, h4]
  -- `C c * (A · B)` first, then split `A · B` at `2j + (2d − 2j)`
  rw [reflAt_C_mul _ hAB, hconjc,
    show (2 : ℕ) * d = 2 * j + (2 * d - 2 * j) by omega,
    reflAt_mul hA hB, reflAt_pow_one h1 reflAt_X_add_one, reflAt_X_pow (by omega),
    show 2 * d - 2 * j - (d - j) = d - j from by omega]

/-- **The circle value.** `evenLift d S` evaluated at `w` is `w^d · S((w+1)²/4w)`
    — by construction, since the sum *is* that expansion with `w^d` cleared. -/
theorem evenLift_eval {d : ℕ} {S : Polynomial ℝ} (hS : S.natDegree ≤ d)
    {w : ℂ} (hw : w ≠ 0) :
    (evenLift d S).eval w
      = w ^ d * (S.map (algebraMap ℝ ℂ)).eval ((w + 1) ^ 2 / (4 * w)) := by
  have hmap : (S.map (algebraMap ℝ ℂ)).natDegree ≤ d :=
    le_trans Polynomial.natDegree_map_le hS
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hmap), Finset.mul_sum,
    evenLift, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hjd : j ≤ d := by omega
  have h4w : (4 : ℂ) * w ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨by norm_num, hw⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.coeff_map]
  rw [div_pow, mul_pow, ← pow_mul]
  have hwd : w ^ d = w ^ j * w ^ (d - j) := by
    rw [← pow_add]; congr 1; omega
  field_simp
  rw [hwd]
  ring

/-! ## The circle value is `S(cos²(φ/2))`

    This is where the choice of `(w+1)²/(4w)` pays off: on the circle that
    expression is `(w + 2 + w⁻¹)/4 = (cos φ + 1)/2`, which the double-angle
    formula turns into `cos²(φ/2)`. So `evenLift d S` denotes exactly
    `S(cos²(φ/2))` — and since `R = S(X²)`, that is `R(cos(φ/2))`. -/

theorem circ_add_inv (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) + (Complex.exp ((φ : ℂ) * Complex.I))⁻¹
      = 2 * ((Real.cos φ : ℝ) : ℂ) := by
  have hzz := conj_mul_self_of_norm_one (norm_exp_circ φ)
  have hinv : (Complex.exp ((φ : ℂ) * Complex.I))⁻¹
      = (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) :=
    inv_eq_of_mul_eq_one_right hzz
  rw [hinv, Complex.exp_mul_I, map_add, map_mul, Complex.conj_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal,
    Complex.conj_ofReal]
  push_cast
  ring

/-- **The substitution collapses on the circle.** -/
theorem circ_cos_sq (φ : ℝ) :
    (Complex.exp ((φ : ℂ) * Complex.I) + 1) ^ 2
        / (4 * Complex.exp ((φ : ℂ) * Complex.I))
      = ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) := by
  have hw0 : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h4w : (4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨by norm_num, hw0⟩
  have hkey := circ_add_inv φ
  -- `w + w⁻¹ = 2cos φ`  ⟹  `w² + 1 = 2cos φ · w`
  have h2 : Complex.exp ((φ : ℂ) * Complex.I) ^ 2 + 1
      = 2 * ((Real.cos φ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    have := congrArg (fun t : ℂ => t * Complex.exp ((φ : ℂ) * Complex.I)) hkey
    simp only [add_mul, inv_mul_cancel₀ hw0] at this
    linear_combination this
  have hcosC : ((Real.cos φ : ℝ) : ℂ)
      = 2 * ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) - 1 := by
    have hr : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (φ / 2)
      rwa [show 2 * (φ / 2) = φ by ring] at h
    rw [hr]; push_cast; ring
  rw [div_eq_iff h4w]
  -- no `push_cast`: it rewrites some `↑(Real.cos _)` to `Complex.cos ↑_` and not
  -- others, leaving `ring` with two spellings of the same atom.
  linear_combination h2 + (2 * Complex.exp ((φ : ℂ) * Complex.I)) * hcosC

/-- **The circle value of the lift.** -/
theorem circVal_evenLift {d : ℕ} {S : Polynomial ℝ} (hS : S.natDegree ≤ d)
    (φ : ℝ) :
    circVal d (evenLift d S) φ = ((S.eval (Real.cos (φ / 2) ^ 2) : ℝ) : ℂ) := by
  have hw0 : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hpow : Complex.exp ((φ : ℂ) * Complex.I) ^ d
      * Complex.exp (-((d : ℂ) * (φ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add,
      show (d : ℂ) * ((φ : ℂ) * Complex.I) + -((d : ℂ) * (φ : ℂ) * Complex.I)
        = 0 from by ring]
    exact Complex.exp_zero
  have hmapev : (S.map (algebraMap ℝ ℂ)).eval ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ)
      = ((S.eval (Real.cos (φ / 2) ^ 2) : ℝ) : ℂ) := by
    -- `eval₂_hom` needs the point in the form `f a`, so present `↑r` as
    -- `algebraMap ℝ ℂ r` first.
    rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_hom]
  rw [circVal, evenLift_eval hS hw0, circ_cos_sq, hmapev]
  calc Complex.exp ((φ : ℂ) * Complex.I) ^ d
        * ((S.eval (Real.cos (φ / 2) ^ 2) : ℝ) : ℂ)
        * Complex.exp (-((d : ℂ) * (φ : ℂ) * Complex.I))
      = ((S.eval (Real.cos (φ / 2) ^ 2) : ℝ) : ℂ)
        * (Complex.exp ((φ : ℂ) * Complex.I) ^ d
          * Complex.exp (-((d : ℂ) * (φ : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [hpow, mul_one]

/-- **Non-negativity**, from `S(x²) ≥ 0` on `[−1,1]` and `|cos(φ/2)| ≤ 1`. -/
theorem circVal_evenLift_nonneg {d : ℕ} {S : Polynomial ℝ} (hS : S.natDegree ≤ d)
    (hnn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ S.eval (x ^ 2)) (φ : ℝ) :
    0 ≤ (circVal d (evenLift d S) φ).re := by
  rw [circVal_evenLift hS φ, Complex.ofReal_re]
  exact hnn (Real.cos (φ / 2)) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

/-- **The lift has real coefficients** — every summand does. This is what lets
    the *real* Fejér–Riesz apply, and hence what makes `Re (p + iA) = p`
    achievable downstream. -/
theorem isRealPoly_evenLift (d : ℕ) (S : Polynomial ℝ) :
    IsRealPoly (evenLift d S) := by
  rw [evenLift]
  refine isRealPoly_sum _ _ (fun j _ => ?_)
  have hc : (starRingEnd ℂ) (((S.coeff j : ℝ) : ℂ) / 4 ^ j)
      = ((S.coeff j : ℝ) : ℂ) / 4 ^ j := by
    have h4 : (starRingEnd ℂ) 4 = 4 := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) from by norm_num, Complex.conj_ofReal]
    rw [map_div₀, Complex.conj_ofReal, map_pow, h4]
  exact (isRealPoly_C_of_conj hc).mul
    (((isRealPoly_X.add isRealPoly_one).pow _).mul (isRealPoly_X.pow _))

/-- **The lift is a squared modulus on the circle, with a REAL factor.**

    `fejer_riesz_real` rather than `fejer_riesz`: the factor must have real
    coefficients, because `A` is read off from it and `P = p + iA` needs
    `Re P = p`. Using the plain version here would leave `A` complex and the
    whole transfer would fail at the last step. -/
theorem evenLift_eq_sq_modulus {d : ℕ} {S : Polynomial ℝ} (hS : S.natDegree ≤ d)
    (hnn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ S.eval (x ^ 2)) :
    ∃ k : Polynomial ℂ, k.natDegree ≤ d ∧ IsRealPoly k ∧
      ∀ φ : ℝ, ((S.eval (Real.cos (φ / 2) ^ 2) : ℝ) : ℂ)
        = ((‖k.eval (Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨k, hkdeg, hkRe, hk⟩ := fejer_riesz_circle_real (selfInversive_evenLift d S)
    (natDegree_evenLift_le d S) (isRealPoly_evenLift d S)
    (circVal_evenLift_nonneg hS hnn)
  refine ⟨k, hkdeg, hkRe, fun φ => ?_⟩
  rw [← circVal_evenLift hS φ]
  exact hk φ

end QSVT
