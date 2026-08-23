/-
  QSVT.PairFactor
  ---------------
  **Fejér–Riesz, step 4a: the factor peeled off at each stage.**

  The induction that builds the spectral factor removes one root-pair per step.
  There are two kinds of root and the textbook treats them separately — off the
  circle, `α` pairs with `1/ᾱ`; on the circle, `α` pairs with itself and the
  multiplicity is even. This file shows **one factor handles both**:

      pairFactor α  =  (X − α)·(1 − ᾱX)

  Its two virtues:

  * **On the circle it is `z·‖z − α‖²`** — a *positive real* multiple of `z`,
    for every `α` without exception. So dividing by it drops the `z^N` bookkeeping
    by exactly one and preserves non-negativity, which is what lets the induction
    hypothesis reattach.

  * **It divides `Q` in both cases**, for different reasons. Off the circle
    `1 − ᾱX` is a unit multiple of `X − 1/ᾱ`, whose root is supplied by
    `isRoot_inv_conj`, and the two factors are coprime. On the circle
    `ᾱα = 1` makes `1 − ᾱX = −ᾱ(X − α)`, so `pairFactor α` is a unit multiple of
    `(X − α)²` — and *that* is `sq_dvd_of_circle_root`.

  Writing the two cases with a common factor is what keeps the induction from
  splitting into two parallel developments with separate degree bookkeeping.
-/
import QSVT.CircleRoot
import QSVT.ConjRoots

namespace QSVT

open Polynomial Filter Topology

/-- `(X − α)(1 − ᾱX)`: the degree-two factor removed at each step of the
    Fejér–Riesz induction. -/
noncomputable def pairFactor (α : ℂ) : ℂ[X] :=
  (X - C α) * (1 - C ((starRingEnd ℂ) α) * X)

@[simp] theorem pairFactor_zero : pairFactor 0 = X := by
  simp [pairFactor]

/-- **On the unit circle, `pairFactor α` is `z·‖z − α‖²`.**

    A positive real multiple of `z`, for every `α`. This is the property that
    makes the peel uniform: the quotient's circle value is the original divided
    by `‖z − α‖² > 0`, with the power of `z` dropping by one. -/
theorem pairFactor_eval_circle (α : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (pairFactor α).eval z = z * ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
  have hzz : z * (starRingEnd ℂ) z = 1 := conj_mul_self_of_norm_one hz
  have hns : ((‖z - α‖ ^ 2 : ℝ) : ℂ) = (z - α) * (starRingEnd ℂ) (z - α) := by
    rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]
  rw [pairFactor, hns]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, map_sub]
  linear_combination (-(z - α)) * hzz

/-- Scaling a divisor by a nonzero constant keeps it a divisor. (`Dvd.dvd.mul_left`
    is the wrong lemma here — it multiplies the *dividend*, not the divisor.) -/
theorem dvd_of_C_mul_dvd {c : ℂ} (hc : c ≠ 0) {p Q : ℂ[X]} (h : p ∣ Q) :
    C c * p ∣ Q := by
  obtain ⟨k, hk⟩ := h
  refine ⟨C c⁻¹ * k, ?_⟩
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  calc Q = p * k := hk
    _ = C (c * c⁻¹) * p * k := by rw [hcc]; simp
    _ = C c * p * (C c⁻¹ * k) := by rw [C_mul]; ring

/-- Off the circle, `1 − ᾱX` is a unit multiple of `X − 1/ᾱ`. -/
theorem one_sub_conj_mul_X (α : ℂ) (hα : α ≠ 0) :
    (1 : ℂ[X]) - C ((starRingEnd ℂ) α) * X
      = C (-(starRingEnd ℂ) α) * (X - C (1 / (starRingEnd ℂ) α)) := by
  have hcα : (starRingEnd ℂ) α ≠ 0 := by simpa using hα
  rw [mul_sub, ← C_mul, C_neg]
  field_simp
  ring

/-- **The off-circle case.** `α` and `1/ᾱ` are distinct roots, and the two
    linear factors are coprime. -/
theorem pairFactor_dvd_of_norm_ne_one {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    (hdeg : Q.natDegree < 2 * N + 1) {α : ℂ} (hα : Q.IsRoot α) (hne : ‖α‖ ≠ 1) :
    pairFactor α ∣ Q := by
  by_cases hα0 : α = 0
  · subst hα0
    simpa using (dvd_iff_isRoot (a := (0 : ℂ)) (p := Q)).mpr (by simpa using hα)
  · have hcα : (starRingEnd ℂ) α ≠ 0 := by simpa using hα0
    set β : ℂ := 1 / (starRingEnd ℂ) α with hβ
    have hβroot : Q.IsRoot β := isRoot_inv_conj hQ hdeg hα0 hα
    -- `β ≠ α`, else `‖α‖ = 1`
    -- `β = α` says `1/ᾱ = α`, i.e. `α·ᾱ = 1`, i.e. `‖α‖ = 1`.
    -- Done through `normSq` rather than `norm`, so everything stays in one
    -- notation (mixing `‖·‖` and `Complex.abs` is what defeated `nlinarith`).
    have hβα : β ≠ α := by
      intro h
      apply hne
      have h1 : α * (starRingEnd ℂ) α = 1 := by
        rw [hβ] at h
        field_simp at h
        -- `field_simp` leaves `1 = α * conj α`, the reverse of the goal.
        linear_combination -h
      rw [Complex.mul_conj] at h1
      have h2 : Complex.normSq α = 1 := by exact_mod_cast h1
      rw [Complex.normSq_eq_abs] at h2
      rw [Complex.norm_eq_abs]
      nlinarith [Complex.abs.nonneg α, h2]
    have hcop : IsCoprime (X - C α) (X - C β) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hβα)))
    have hd1 : (X - C α) ∣ Q := (dvd_iff_isRoot).mpr hα
    have hd2 : (X - C β) ∣ Q := (dvd_iff_isRoot).mpr hβroot
    have hprod : (X - C α) * (X - C β) ∣ Q := hcop.mul_dvd hd1 hd2
    have hrw : pairFactor α = C (-(starRingEnd ℂ) α) * ((X - C α) * (X - C β)) := by
      rw [pairFactor, one_sub_conj_mul_X α hα0, ← hβ]
      ring
    rw [hrw]
    exact dvd_of_C_mul_dvd (neg_ne_zero.mpr hcα) hprod

/-- **The on-circle case.** `ᾱα = 1` collapses `pairFactor α` to a unit multiple
    of `(X − α)²`, and the double root is `sq_dvd_of_circle_root`. -/
theorem pairFactor_dvd_of_norm_one {N : ℕ} {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (hreal : ∀ θ : ℝ, (circVal N Q θ).im = 0)
    (hnn : ∀ θ : ℝ, 0 ≤ (circVal N Q θ).re)
    {α : ℂ} (hnorm : ‖α‖ = 1) (hα : Q.IsRoot α) :
    pairFactor α ∣ Q := by
  have hsq := sq_dvd_of_circle_root hQ0 hreal hnn hnorm hα
  have hmul : (starRingEnd ℂ) α * α = 1 := by
    rw [mul_comm]; exact conj_mul_self_of_norm_one hnorm
  have key : C (-(starRingEnd ℂ) α) * (X - C α)
      = 1 - C ((starRingEnd ℂ) α) * X := by
    have h1 : (-(starRingEnd ℂ) α) * α = -1 := by rw [neg_mul, hmul]
    calc C (-(starRingEnd ℂ) α) * (X - C α)
        = C (-(starRingEnd ℂ) α) * X - C ((-(starRingEnd ℂ) α) * α) := by
          rw [C_mul]; ring
      _ = 1 - C ((starRingEnd ℂ) α) * X := by
          rw [h1]; simp; ring
  have hrw : pairFactor α = C (-(starRingEnd ℂ) α) * (X - C α) ^ 2 := by
    rw [pairFactor, ← key]; ring
  have hcα : (starRingEnd ℂ) α ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  rw [hrw]
  exact dvd_of_C_mul_dvd (neg_ne_zero.mpr hcα) hsq

/-- **The uniform peel.** Every root of `Q` — on the circle or off it — yields a
    `pairFactor` dividing `Q`. This is the single inductive step of the
    Fejér–Riesz construction. -/
theorem pairFactor_dvd {N : ℕ} {Q : ℂ[X]} (hQ0 : Q ≠ 0) (hQ : SelfInversive N Q)
    (hdeg : Q.natDegree < 2 * N + 1)
    (hreal : ∀ θ : ℝ, (circVal N Q θ).im = 0)
    (hnn : ∀ θ : ℝ, 0 ≤ (circVal N Q θ).re)
    {α : ℂ} (hα : Q.IsRoot α) :
    pairFactor α ∣ Q := by
  by_cases h : ‖α‖ = 1
  · exact pairFactor_dvd_of_norm_one hQ0 hreal hnn h hα
  · exact pairFactor_dvd_of_norm_ne_one hQ hdeg hα h

/-! ## Step 4b-i: the reflection operator

    `reflAt N h` reverses the coefficients of `h` about `N` and conjugates them.
    On the unit circle it computes `z^N · conj (h z)`, but its role in the
    induction is **purely algebraic**: the target `Q = h · reflAt N h` is a
    polynomial identity, and the circle interpretation is only needed to carry
    the *hypotheses* from one stage to the next. That is what lets this layer be
    built on `Polynomial.reflect` with no analysis at all.

    Multiplicativity — the property the induction actually consumes — is
    Mathlib's `reflect_mul` composed with `Polynomial.map_mul`. -/

/-- Reverse the coefficients of `h` about `N`, and conjugate. -/
noncomputable def reflAt (N : ℕ) (h : ℂ[X]) : ℂ[X] :=
  Polynomial.reflect N (h.map (starRingEnd ℂ))

/-- **Reflection is multiplicative, with the indices adding.** This is what
    makes `h = (X − α)·h₁` reflect to `reflAt 1 (X − α) · reflAt (N−1) h₁`, so
    the peeled factor reassembles into `pairFactor α`. -/
theorem reflAt_mul {M N : ℕ} {f g : ℂ[X]}
    (hf : f.natDegree ≤ M) (hg : g.natDegree ≤ N) :
    reflAt (M + N) (f * g) = reflAt M f * reflAt N g := by
  rw [reflAt, reflAt, reflAt, Polynomial.map_mul]
  exact Polynomial.reflect_mul _ _
    (le_trans Polynomial.natDegree_map_le hf)
    (le_trans Polynomial.natDegree_map_le hg)

/-- `reflAt N` lands in degree `≤ N`, provided `h` does. -/
theorem reflAt_natDegree_le {N : ℕ} {h : ℂ[X]} (hN : h.natDegree ≤ N) :
    (reflAt N h).natDegree ≤ N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw [reflAt, Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hi,
    Polynomial.coeff_map]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hN hi), map_zero]

/-- **The reflection of a linear factor is the pair partner.**
    `reflAt 1 (X − α) = 1 − ᾱX`, so `pairFactor α = (X − α)·reflAt 1 (X − α)`. -/
theorem reflAt_one_X_sub_C (α : ℂ) :
    reflAt 1 (X - C α) = 1 - C ((starRingEnd ℂ) α) * X := by
  have hmap : (X - C α).map (starRingEnd ℂ) = X - C ((starRingEnd ℂ) α) := by
    simp
  rw [reflAt, hmap]
  ext i
  rw [Polynomial.coeff_reflect]
  match i with
  | 0 =>
      rw [Polynomial.revAt_le (by norm_num)]
      simp
  | 1 =>
      rw [Polynomial.revAt_le (by norm_num)]
      simp [Polynomial.coeff_one]
  | (n + 2) =>
      rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]

/-- **`pairFactor` is a factor times its own reflection.** This is the identity
    the induction reassembles with. -/
theorem pairFactor_eq_mul_reflAt (α : ℂ) :
    pairFactor α = (X - C α) * reflAt 1 (X - C α) := by
  rw [pairFactor, reflAt_one_X_sub_C]

/-! ## Step 4b-ii: transporting self-inversiveness across the peel

    The obvious way to show the quotient `Q₁ = Q / pairFactor α` is again
    self-inversive is to chase coefficients through the division, which is
    unpleasant. There is a much better route.

    `SelfInversive N Q` says `Q.coeff j = conj (Q.coeff (2N − j))` for `j ≤ 2N`,
    and that is *exactly* `reflAt (2N) Q = Q` once `deg Q ≤ 2N` (the indices
    above `2N` are zero on both sides). Recast that way, the transport is one
    cancellation:

        reflAt (2N) Q = reflAt 2 (pairFactor α) · reflAt (2N−2) Q₁
                      = pairFactor α · reflAt (2N−2) Q₁,

    and comparing with `Q = pairFactor α · Q₁` in the domain `ℂ[X]` gives
    `reflAt (2N−2) Q₁ = Q₁`. No coefficient chase at all — the work is done by
    `reflAt_mul` and by `pairFactor` being its own reflection. -/

/-- Reflection is an involution: `revAt` is one, and conjugating twice is the
    identity. -/
theorem reflAt_reflAt (N : ℕ) (h : ℂ[X]) : reflAt N (reflAt N h) = h := by
  have hmm : ((h.map (starRingEnd ℂ)).map (starRingEnd ℂ)) = h := by
    rw [Polynomial.map_map]
    simp
  -- `←`: `reflect_map` moves `map` *outward*, and here it needs to go inward.
  rw [reflAt, reflAt, ← Polynomial.reflect_map, hmm]
  ext i
  rw [Polynomial.coeff_reflect, Polynomial.coeff_reflect, Polynomial.revAt_invol]

/-- **`SelfInversive` is reflection-fixedness.** -/
theorem selfInversive_iff_reflAt {N : ℕ} {Q : ℂ[X]}
    (hdeg : Q.natDegree ≤ 2 * N) :
    SelfInversive N Q ↔ reflAt (2 * N) Q = Q := by
  constructor
  · intro hQ
    ext j
    rw [reflAt, Polynomial.coeff_reflect, Polynomial.coeff_map]
    by_cases hj : j ≤ 2 * N
    · rw [Polynomial.revAt_le hj]
      exact (hQ j hj).symm
    · push_neg at hj
      -- the second rewrite fires on *both* sides, so this closes by `rfl`
      rw [Polynomial.revAt_eq_self_of_lt hj,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), map_zero]
  · intro hQ j hj
    have := congrArg (fun p : ℂ[X] => p.coeff j) hQ
    simp only [reflAt, Polynomial.coeff_reflect, Polynomial.coeff_map,
      Polynomial.revAt_le hj] at this
    exact this.symm

/-- **`pairFactor` is its own reflection at index `2`.** Immediate from
    `pairFactor α = (X − α)·reflAt 1 (X − α)` and involutivity. -/
theorem reflAt_pairFactor (α : ℂ) : reflAt 2 (pairFactor α) = pairFactor α := by
  have h1 : (X - C α).natDegree ≤ 1 := Polynomial.natDegree_X_sub_C_le α
  have h2 : (reflAt 1 (X - C α)).natDegree ≤ 1 := reflAt_natDegree_le h1
  rw [pairFactor_eq_mul_reflAt, show (2 : ℕ) = 1 + 1 from rfl,
    reflAt_mul h1 h2, reflAt_reflAt]
  ring

/-- **The quotient stays self-inversive.** One cancellation in `ℂ[X]`. -/
theorem selfInversive_quotient {N : ℕ} {Q Q₁ : ℂ[X]} {α : ℂ}
    (hQ : SelfInversive (N + 1) Q) (hdeg : Q.natDegree ≤ 2 * (N + 1))
    (hdeg₁ : Q₁.natDegree ≤ 2 * N) (heq : Q = pairFactor α * Q₁) :
    SelfInversive N Q₁ := by
  rw [selfInversive_iff_reflAt hdeg] at hQ
  rw [selfInversive_iff_reflAt hdeg₁]
  have hpf : (pairFactor α).natDegree ≤ 2 := by
    rw [pairFactor_eq_mul_reflAt]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : (X - C α).natDegree ≤ 1 := Polynomial.natDegree_X_sub_C_le α
    exact add_le_add h1 (reflAt_natDegree_le h1)
  have hpf0 : pairFactor α ≠ 0 := by
    rw [pairFactor]
    refine mul_ne_zero (Polynomial.X_sub_C_ne_zero α) ?_
    -- the second factor has constant coefficient `1`
    intro h
    have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simp at hc
  -- split the reflection across the product and cancel
  have hsplit : reflAt (2 * (N + 1)) Q
      = pairFactor α * reflAt (2 * N) Q₁ := by
    rw [heq, show 2 * (N + 1) = 2 + 2 * N by ring, reflAt_mul hpf hdeg₁,
      reflAt_pairFactor]
  rw [hQ, heq] at hsplit
  exact (mul_right_injective₀ hpf0 hsplit).symm

/-! ## Step 4b-iii: transporting the circle hypotheses

    The natural way to state "the quotient is still non-negative" is
    `circVal N Q₁ = circVal (N+1) Q / ‖z − α‖²`, which is undefined exactly where
    `α` sits on the circle — the case that matters most. Stating it
    **multiplicatively** avoids that entirely:

        circVal (N+1) Q θ  =  ‖z − α‖² · circVal N Q₁ θ,

    an identity with no division and no side condition. Where `‖z − α‖² > 0` it
    transfers reality and non-negativity directly; only at the finitely many
    `θ` with `e^{iθ} = α` is a continuity argument needed, and there the
    identity is still true (both sides vanish) rather than meaningless. -/

theorem norm_exp_circ (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]

/-- `pairFactor` has degree at most two. -/
theorem natDegree_pairFactor_le (α : ℂ) : (pairFactor α).natDegree ≤ 2 := by
  rw [pairFactor_eq_mul_reflAt]
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h1 : (X - C α).natDegree ≤ 1 := Polynomial.natDegree_X_sub_C_le α
  exact add_le_add h1 (reflAt_natDegree_le h1)

/-- **The circle values multiply.** No division, so this holds at every `θ`,
    including where `e^{iθ} = α`. -/
theorem circVal_pairFactor {N : ℕ} {Q Q₁ : ℂ[X]} {α : ℂ}
    (heq : Q = pairFactor α * Q₁) (θ : ℝ) :
    circVal (N + 1) Q θ
      = ((‖Complex.exp ((θ : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ)
          * circVal N Q₁ θ := by
  have hz := norm_exp_circ θ
  have hpf := pairFactor_eval_circle α hz
  have hexp : Complex.exp ((θ : ℂ) * Complex.I)
      * Complex.exp (-(((N : ℂ) + 1) * (θ : ℂ) * Complex.I))
      = Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [circVal, circVal, heq, Polynomial.eval_mul, hpf]
  have hcast : (((N + 1 : ℕ) : ℂ)) = (N : ℂ) + 1 := by push_cast; ring
  rw [hcast]
  -- no `push_cast` here: it rewrites `↑(‖·‖ ^ 2)` to `(↑‖·‖) ^ 2` and then
  -- nothing downstream matches. `linear_combination` handles the shape as is.
  linear_combination (((‖Complex.exp ((θ : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ)
    * Q₁.eval (Complex.exp ((θ : ℂ) * Complex.I))) * hexp

/-- Where `α` is off the circle at `θ`, reality and non-negativity transfer
    directly: the multiplier is a strictly positive real. -/
theorem circVal_quotient_of_ne {N : ℕ} {Q Q₁ : ℂ[X]} {α : ℂ}
    (heq : Q = pairFactor α * Q₁) {θ : ℝ}
    (hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ α)
    (hreal : (circVal (N + 1) Q θ).im = 0)
    (hnn : 0 ≤ (circVal (N + 1) Q θ).re) :
    (circVal N Q₁ θ).im = 0 ∧ 0 ≤ (circVal N Q₁ θ).re := by
  set r : ℝ := ‖Complex.exp ((θ : ℂ) * Complex.I) - α‖ ^ 2 with hr
  have hrpos : 0 < r := by
    rw [hr]
    have : Complex.exp ((θ : ℂ) * Complex.I) - α ≠ 0 := sub_ne_zero.mpr hne
    positivity
  have hid := circVal_pairFactor (N := N) heq θ
  rw [← hr] at hid
  constructor
  · have him : (circVal (N + 1) Q θ).im = r * (circVal N Q₁ θ).im := by
      rw [hid]; simp
    rw [hreal] at him
    exact (mul_eq_zero.mp him.symm).resolve_left (ne_of_gt hrpos)
  · have hre : (circVal (N + 1) Q θ).re = r * (circVal N Q₁ θ).re := by
      rw [hid]; simp
    rw [hre] at hnn
    exact nonneg_of_mul_nonneg_right hnn hrpos

/-! ## Step 4b-iv: the remaining hypothesis, and only it

    Of the two circle hypotheses, **reality is free**: `SelfInversive N Q₁` was
    already transported (`selfInversive_quotient`), and step 1's
    `conj_eval_div_pow_of_norm_one` says a self-inversive polynomial's circle
    value is real. So no continuity argument is needed for the imaginary part at
    all — it follows from algebra already in hand.

    That leaves **non-negativity**, and only at the `θ` where `e^{iθ} = α`, since
    everywhere else `circVal_quotient_of_ne` applies directly. Those `θ` form the
    discrete set `θ₀ + 2πℤ`, so the value is recovered as a limit from a
    punctured neighbourhood — the same shape as `IntervalQuotient.lean`, which
    does this for an interior root on `[−1,1]`. -/

/-- `circVal` is literally `Q(z)/z^N` on the circle. -/
theorem circVal_eq_div (N : ℕ) (Q : ℂ[X]) (θ : ℝ) :
    circVal N Q θ
      = Q.eval (Complex.exp ((θ : ℂ) * Complex.I))
        / (Complex.exp ((θ : ℂ) * Complex.I)) ^ N := by
  rw [circVal, div_eq_mul_inv]
  congr 1
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  ring

/-- **Reality comes free from self-inversiveness** — no analysis required. -/
theorem circVal_im_eq_zero {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    (hdeg : Q.natDegree < 2 * N + 1) (θ : ℝ) :
    (circVal N Q θ).im = 0 := by
  have h := conj_eval_div_pow_of_norm_one hQ hdeg (norm_exp_circ θ)
  rw [← circVal_eq_div] at h
  exact Complex.conj_eq_iff_im.mp h

/-- **`e^{iθ}` hits `α` only on a discrete set.** So on a small punctured
    neighbourhood of any `θ₀`, the multiplier `‖e^{iθ} − α‖²` is nonzero. -/
-- `θ : ℝ` must be pinned: without it the `(θ : ℂ)` in the body lets Lean
-- elaborate `θ` as complex, and the filter ends up on `ℂ`.
theorem eventually_exp_ne (α : ℂ) (θ₀ : ℝ) :
    ∀ᶠ θ : ℝ in 𝓝[≠] θ₀, Complex.exp ((θ : ℂ) * Complex.I) ≠ α := by
  have hcont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.mul continuous_const).cexp
  by_cases hα : Complex.exp ((θ₀ : ℂ) * Complex.I) = α
  · -- `α` is hit at `θ₀`; on a ball of radius `π` it is hit nowhere else
    have hball : Set.Ioo (θ₀ - Real.pi) (θ₀ + Real.pi) ∈ nhds θ₀ :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with θ hθ hθb
    intro hcon
    rw [← hα, Complex.exp_eq_exp_iff_exists_int] at hcon
    obtain ⟨n, hn⟩ := hcon
    -- `θ·I = θ₀·I + n·(2πI)` ⟹ `θ = θ₀ + 2πn`
    have hI : ((θ : ℂ) - (θ₀ : ℂ) - (n : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
      linear_combination hn
    have hr : (θ : ℂ) - (θ₀ : ℂ) - (n : ℂ) * (2 * Real.pi) = 0 :=
      (mul_eq_zero.mp hI).resolve_right Complex.I_ne_zero
    have hreal : θ - θ₀ - (n : ℝ) * (2 * Real.pi) = 0 := by
      exact_mod_cast hr
    -- the ball forces `n = 0`, hence `θ = θ₀`
    have hpi := Real.pi_pos
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by linarith
    have hn0 : n = 0 := by
      rcases lt_trichotomy n 0 with h | h | h
      · exfalso
        have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        have hprod : (n : ℝ) * (2 * Real.pi) ≤ (-1) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hn1 h2pi
        linarith [hθb.1]
      · exact h
      · exfalso
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
        have hprod : (1 : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hn1 h2pi
        linarith [hθb.2]
    rw [hn0] at hreal
    simp at hreal
    exact hθ (by linarith [hreal] : θ = θ₀)
  · exact (hcont.continuousAt.eventually_ne hα).filter_mono nhdsWithin_le_nhds

/-- **Non-negativity of the quotient, everywhere.** Direct where the multiplier
    is positive; a limit from a punctured neighbourhood at the isolated points
    where it vanishes. -/
theorem circVal_re_nonneg_quotient {N : ℕ} {Q Q₁ : ℂ[X]} {α : ℂ}
    (heq : Q = pairFactor α * Q₁)
    (hreal : ∀ θ : ℝ, (circVal (N + 1) Q θ).im = 0)
    (hnn : ∀ θ : ℝ, 0 ≤ (circVal (N + 1) Q θ).re) (θ₀ : ℝ) :
    0 ≤ (circVal N Q₁ θ₀).re := by
  have hdiff : Differentiable ℝ (circVal N Q₁) :=
    fun θ => (hasDerivAt_circVal N Q₁ θ).differentiableAt
  have hcont : Continuous (fun θ : ℝ => (circVal N Q₁ θ).re) :=
    Complex.continuous_re.comp hdiff.continuous
  have htend : Filter.Tendsto (fun θ : ℝ => (circVal N Q₁ θ).re)
      (𝓝[≠] θ₀) (𝓝 ((circVal N Q₁ θ₀).re)) :=
    (hcont.continuousAt).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_exp_ne α θ₀] with θ hθ
  exact (circVal_quotient_of_ne heq hθ (hreal θ) (hnn θ)).2

end QSVT
