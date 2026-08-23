/-
  QSVT.FejerRiesz
  ---------------
  **Fejér–Riesz, step 4c: the induction.**

  Everything the peel needs is now in place:

    * `pairFactor_dvd`      — every root yields a degree-≤2 factor (step 4a);
    * `selfInversive_quotient` — the quotient keeps the symmetry (step 4b-ii);
    * `circVal_im_eq_zero`  — reality, free from that symmetry (step 4b-iv);
    * `circVal_re_nonneg_quotient` — non-negativity survives (step 4b-iv);
    * `reflAt_mul`          — reflections multiply, so `h` reassembles.

  This file runs the induction. Two traps found while writing it, both worth
  naming because neither is visible from the informal proof:

  1. **A nonzero self-inversive `Q` at index `N ≥ 1` cannot be constant.**
     Reading the symmetry at `j = 0` gives `Q.coeff 0 = conj (Q.coeff 2N)`, and
     a nonzero constant has `coeff 0 ≠ 0` but `coeff 2N = 0`. This is what
     guarantees a root exists to peel — without it the induction has no step.

  2. **`pairFactor 0 = X` has degree one, not two.** The degree accounting
     `deg Q₁ = deg Q − 2` fails at `α = 0`. It is rescued by the same symmetry:
     if `0` is a root then `Q.coeff 0 = 0`, hence `Q.coeff (2N+2) = 0`, hence
     `deg Q ≤ 2N+1`, and `deg Q₁ = deg Q − 1 ≤ 2N` after all.
-/
import QSVT.PairFactor

namespace QSVT

open Polynomial

/-- **A nonzero self-inversive polynomial at a positive index is nonconstant.**
    Reading the symmetry at `j = 0` kills the constant case. This is what
    supplies a root to peel. -/
theorem zero_lt_degree_of_selfInversive {N : ℕ} {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (hQ : SelfInversive (N + 1) Q) : 0 < Q.degree := by
  rcases Nat.eq_zero_or_pos Q.natDegree with h | h
  · exfalso
    have hc : Q = Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero h
    have h0 := hQ 0 (by omega)
    rw [Nat.sub_zero] at h0
    have htop : Q.coeff (2 * (N + 1)) = 0 := by
      rw [hc, Polynomial.coeff_C]
      rw [if_neg (by omega)]
    rw [htop, map_zero] at h0
    exact hQ0 (by rw [hc, h0]; simp)
  · exact Polynomial.natDegree_pos_iff_degree_pos.mp h

/-- **The `α = 0` degree rescue.** A root at the origin forces the top
    coefficient to vanish, so the degree is one lower than the bound allows —
    exactly compensating for `pairFactor 0` having degree one. -/
theorem natDegree_le_of_root_zero {N : ℕ} {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (hQ : SelfInversive (N + 1) Q) (hdeg : Q.natDegree ≤ 2 * (N + 1))
    (hroot : Q.IsRoot 0) : Q.natDegree ≤ 2 * N + 1 := by
  by_contra hcon
  push_neg at hcon
  have hEq : Q.natDegree = 2 * (N + 1) := by omega
  have hlead : Q.coeff (2 * (N + 1)) ≠ 0 := by
    rw [← hEq]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have h0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hroot
  have hsym := hQ 0 (by omega)
  rw [Nat.sub_zero, h0] at hsym
  exact hlead (by
    have := congrArg (starRingEnd ℂ) hsym.symm
    simpa using this)

/-- `pairFactor α` has degree exactly two when `α ≠ 0`. -/
theorem natDegree_pairFactor_of_ne {α : ℂ} (hα : α ≠ 0) :
    (pairFactor α).natDegree = 2 := by
  have hcα : (starRingEnd ℂ) α ≠ 0 := by simpa using hα
  have h2 : ((1 : ℂ[X]) - C ((starRingEnd ℂ) α) * X).natDegree = 1 := by
    rw [one_sub_conj_mul_X α hα, Polynomial.natDegree_C_mul (neg_ne_zero.mpr hcα),
      Polynomial.natDegree_X_sub_C]
  have hpf0 : (X - C α) ≠ 0 := Polynomial.X_sub_C_ne_zero α
  have hpf1 : ((1 : ℂ[X]) - C ((starRingEnd ℂ) α) * X) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simp at hc
  rw [pairFactor, Polynomial.natDegree_mul hpf0 hpf1,
    Polynomial.natDegree_X_sub_C, h2]

/-- **FEJÉR–RIESZ.** A self-inversive polynomial whose circle value is
    non-negative factors as `h · reflAt N h`, with `deg h ≤ N`.

    On the unit circle this says `Q(z)/z^N = ‖h(z)‖²` — the spectral
    factorisation. Reality of the circle value is *not* a hypothesis: it follows
    from self-inversiveness (`circVal_im_eq_zero`). -/
theorem fejer_riesz : ∀ (N : ℕ) (Q : ℂ[X]), SelfInversive N Q →
    Q.natDegree ≤ 2 * N →
    (∀ θ : ℝ, 0 ≤ (circVal N Q θ).re) →
    ∃ h : ℂ[X], h.natDegree ≤ N ∧ Q = h * reflAt N h
  | 0, Q, hQ, hdeg, hnn => by
      -- `Q` is a constant, real by symmetry and non-negative by hypothesis
      have hc : Q = Polynomial.C (Q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (by simpa using hdeg))
      have him : (Q.coeff 0).im = 0 := by
        have h := hQ 0 (by omega)
        simp only [Nat.mul_zero, Nat.sub_zero] at h
        exact Complex.conj_eq_iff_im.mp h.symm
      -- `conv_lhs`, not `simp [hc]`: `hc : Q = C (Q.coeff 0)` mentions `Q` on
      -- both sides, so handing it to `simp` loops.
      have hev : circVal 0 Q 0 = Q.coeff 0 := by
        rw [circVal]
        conv_lhs => rw [hc]
        simp
      have hre : 0 ≤ (Q.coeff 0).re := by
        have h := hnn 0
        rwa [hev] at h
      refine ⟨Polynomial.C ((Real.sqrt ((Q.coeff 0).re) : ℝ) : ℂ), by simp, ?_⟩
      have hrefl :
          reflAt 0 (Polynomial.C ((Real.sqrt ((Q.coeff 0).re) : ℝ) : ℂ))
            = Polynomial.C ((Real.sqrt ((Q.coeff 0).re) : ℝ) : ℂ) := by
        rw [reflAt, Polynomial.map_C, Complex.conj_ofReal, Polynomial.reflect_C]
        simp
      rw [hrefl, ← Polynomial.C_mul]
      conv_lhs => rw [hc]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre]
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact him
  | (N + 1), Q, hQ, hdeg, hnn => by
      by_cases hQ0 : Q = 0
      · exact ⟨0, by simp, by simp [hQ0]⟩
      -- peel one root
      have hpos := zero_lt_degree_of_selfInversive hQ0 hQ
      obtain ⟨α, hα⟩ := Complex.exists_root hpos
      have hreal := circVal_im_eq_zero hQ (by omega)
      obtain ⟨Q₁, hQ₁⟩ := pairFactor_dvd hQ0 hQ (by omega) hreal hnn hα
      have hpf0 : pairFactor α ≠ 0 := by
        rw [pairFactor]
        refine mul_ne_zero (Polynomial.X_sub_C_ne_zero α) ?_
        intro h
        have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h
        simp at hc
      have hQ₁0 : Q₁ ≠ 0 := by
        intro h; rw [h, mul_zero] at hQ₁; exact hQ0 hQ₁
      have hnd : Q.natDegree = (pairFactor α).natDegree + Q₁.natDegree := by
        rw [hQ₁, Polynomial.natDegree_mul hpf0 hQ₁0]
      -- the degree of the quotient, with the `α = 0` rescue
      have hdeg₁ : Q₁.natDegree ≤ 2 * N := by
        by_cases hα0 : α = 0
        · subst hα0
          have hlow := natDegree_le_of_root_zero hQ0 hQ hdeg hα
          rw [pairFactor_zero, Polynomial.natDegree_X] at hnd
          omega
        · rw [natDegree_pairFactor_of_ne hα0] at hnd
          omega
      have hsi₁ : SelfInversive N Q₁ := selfInversive_quotient hQ hdeg hdeg₁ hQ₁
      have hnn₁ : ∀ θ : ℝ, 0 ≤ (circVal N Q₁ θ).re :=
        fun θ => circVal_re_nonneg_quotient hQ₁ hreal hnn θ
      obtain ⟨h₁, hh₁deg, hh₁⟩ := fejer_riesz N Q₁ hsi₁ hdeg₁ hnn₁
      refine ⟨(X - C α) * h₁, ?_, ?_⟩
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have := Polynomial.natDegree_X_sub_C_le (R := ℂ) α
        omega
      · -- reflections multiply, and the pieces reassemble into `pairFactor α`
        have hrefl : reflAt (N + 1) ((X - C α) * h₁)
            = reflAt 1 (X - C α) * reflAt N h₁ := by
          rw [show N + 1 = 1 + N by ring]
          exact reflAt_mul (Polynomial.natDegree_X_sub_C_le α) hh₁deg
        rw [hrefl, hQ₁, hh₁, pairFactor_eq_mul_reflAt]
        ring

/-! ## What the factorisation says on the circle

    `fejer_riesz` produces a *polynomial* identity `Q = h · reflAt N h`. The
    reason that identity is worth having is analytic: on the unit circle it says
    `Q(z)/z^N = ‖h(z)‖²`, i.e. the non-negative trigonometric polynomial `Q`
    denotes is a squared modulus. This section proves that, closing the loop
    between the algebraic statement and `circVal`.

    Without it `fejer_riesz` is a true theorem with no proved link to the thing
    it is meant to support — the disconnected-island defect this project
    documents for the cost model and for Jordan's lemma. -/

/-- **`reflAt` conjugates on the circle**: `(reflAt N h)(z) = z^N · conj (h z)`.

    This is the bridge between the coefficient-level definition of `reflAt` and
    its analytic meaning. Mathlib's `eval₂_reflect_mul_pow` supplies the
    reversal at `z⁻¹`; on the circle `z⁻¹ = conj z`, which turns it into a
    conjugation. -/
theorem reflAt_eval_circle {N : ℕ} {h : ℂ[X]} (hdeg : h.natDegree ≤ N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (reflAt N h).eval z = z ^ N * (starRingEnd ℂ) (h.eval z) := by
  have hz0 : z ≠ 0 := by
    intro hzz; rw [hzz, norm_zero] at hz; exact one_ne_zero hz.symm
  have hzz := conj_mul_self_of_norm_one hz
  have hinv : z⁻¹ = (starRingEnd ℂ) z := inv_eq_of_mul_eq_one_right hzz
  have hzinv : z⁻¹ ≠ 0 := inv_ne_zero hz0
  letI : Invertible z⁻¹ := invertibleOfNonzero hzinv
  have hmapdeg : (h.map (starRingEnd ℂ)).natDegree ≤ N :=
    le_trans Polynomial.natDegree_map_le hdeg
  have key := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ N
    (h.map (starRingEnd ℂ)) hmapdeg
  have hio : (⅟(z⁻¹) : ℂ) = z := invOf_eq_right_inv (inv_mul_cancel₀ hz0)
  rw [hio] at key
  -- `Polynomial.eval` *is* `eval₂ (RingHom.id _)`, and `reflAt` unfolds to
  -- `reflect ∘ map`, so this is a type ascription rather than a rewrite.
  replace key : (reflAt N h).eval z * (z⁻¹) ^ N
      = (h.map (starRingEnd ℂ)).eval z⁻¹ := key
  have hconj : (h.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (h.eval z) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hinv, hconj] at key
  -- `hpow` must be stated in `conj z` too, since `hinv` rewrote `key`
  have hpow : (starRingEnd ℂ) z ^ N * z ^ N = 1 := by
    rw [← mul_pow, show (starRingEnd ℂ) z * z = 1 from by rw [mul_comm]; exact hzz,
      one_pow]
  calc (reflAt N h).eval z
      = (reflAt N h).eval z * ((starRingEnd ℂ) z ^ N * z ^ N) := by
        rw [hpow, mul_one]
    _ = ((reflAt N h).eval z * (starRingEnd ℂ) z ^ N) * z ^ N := by ring
    _ = z ^ N * (starRingEnd ℂ) (h.eval z) := by rw [key]; ring

/-- **The circle value of a Fejér–Riesz product is a squared modulus.**

    This is the analytic content of `fejer_riesz`: combined with it, a
    self-inversive `Q` with non-negative circle value satisfies
    `Q(z)/z^N = ‖h(z)‖²` for the factor `h` it produces. -/
theorem circVal_mul_reflAt {N : ℕ} {h : ℂ[X]} (hdeg : h.natDegree ≤ N) (θ : ℝ) :
    circVal N (h * reflAt N h) θ
      = ((‖h.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  have hz := norm_exp_circ θ
  have hns : ((‖h.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)
      = h.eval (Complex.exp ((θ : ℂ) * Complex.I))
        * (starRingEnd ℂ) (h.eval (Complex.exp ((θ : ℂ) * Complex.I))) := by
    rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]
  have hpow : Complex.exp ((θ : ℂ) * Complex.I) ^ N
      * Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show (N : ℂ) * ((θ : ℂ) * Complex.I) + -((N : ℂ) * (θ : ℂ) * Complex.I)
      = 0 from by ring]
    exact Complex.exp_zero
  rw [circVal, Polynomial.eval_mul, reflAt_eval_circle hdeg hz, hns]
  calc h.eval (Complex.exp ((θ : ℂ) * Complex.I))
        * (Complex.exp ((θ : ℂ) * Complex.I) ^ N
          * (starRingEnd ℂ) (h.eval (Complex.exp ((θ : ℂ) * Complex.I))))
        * Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I))
      = (h.eval (Complex.exp ((θ : ℂ) * Complex.I))
          * (starRingEnd ℂ) (h.eval (Complex.exp ((θ : ℂ) * Complex.I))))
        * (Complex.exp ((θ : ℂ) * Complex.I) ^ N
          * Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [hpow, mul_one]

/-- **Fejér–Riesz, in its analytic form.** A self-inversive polynomial with
    non-negative circle value *is* a squared modulus there. -/
theorem fejer_riesz_circle {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    (hdeg : Q.natDegree ≤ 2 * N) (hnn : ∀ θ : ℝ, 0 ≤ (circVal N Q θ).re) :
    ∃ h : ℂ[X], h.natDegree ≤ N ∧
      ∀ θ : ℝ, circVal N Q θ
        = ((‖h.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h, hhdeg, hfac⟩ := fejer_riesz N Q hQ hdeg hnn
  refine ⟨h, hhdeg, fun θ => ?_⟩
  rw [hfac]
  exact circVal_mul_reflAt hhdeg θ

/-! ## Toward the real-coefficient version

    `qsp_completion` needs `P = p + iA` with `Re P = p`, which forces `A` to
    have **real** coefficients — and `A` is read off from the Fejér–Riesz factor.
    So the factor must be real. `fejer_riesz` does not deliver that: it peels
    whatever root `Complex.exists_root` returns, so its `k` is an arbitrary
    factor even when the input is real.

    The repair is to peel *conjugate pairs*. If `E` has real coefficients its
    roots are closed under conjugation, and self-inversiveness closes them under
    `α ↦ 1/ᾱ`, so roots come in orbits `{α, ᾱ, 1/α, 1/ᾱ}`. Taking `α` together
    with `ᾱ` accumulates `(X−α)(X−ᾱ)`, which is real by construction.

    This section proves the four facts that peel needs. The induction itself is
    a separate step, because the degree drops by four in the non-real case and
    two in the real case, so the recursion has to change shape. -/

/-- Having real coefficients, stated as being fixed by coefficientwise
    conjugation. -/
def IsRealPoly (E : ℂ[X]) : Prop := E.map (starRingEnd ℂ) = E

/-- **Real polynomials have conjugate-closed root sets.** -/
theorem isRoot_conj_of_isRealPoly {E : ℂ[X]} (hE : IsRealPoly E) {α : ℂ}
    (h : E.IsRoot α) : E.IsRoot ((starRingEnd ℂ) α) := by
  have hmap : (E.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) α)
      = (starRingEnd ℂ) (E.eval α) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hE] at hmap
  rw [Polynomial.IsRoot, hmap, h, map_zero]

/-- Conjugating the coefficients of `pairFactor α` conjugates its root. -/
theorem pairFactor_map_conj (α : ℂ) :
    (pairFactor α).map (starRingEnd ℂ) = pairFactor ((starRingEnd ℂ) α) := by
  rw [pairFactor, pairFactor, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Complex.conj_conj]

/-- **A real root gives a real factor.** -/
theorem isRealPoly_pairFactor_of_real {α : ℂ} (hα : (starRingEnd ℂ) α = α) :
    IsRealPoly (pairFactor α) := by
  rw [IsRealPoly, pairFactor_map_conj, hα]

/-- **A conjugate pair of roots gives a real factor.** This is the object the
    strengthened induction peels when the root is not real. -/
theorem isRealPoly_pairFactor_mul_conj (α : ℂ) :
    IsRealPoly (pairFactor α * pairFactor ((starRingEnd ℂ) α)) := by
  rw [IsRealPoly, Polynomial.map_mul, pairFactor_map_conj, pairFactor_map_conj,
    Complex.conj_conj]
  ring

/-- **Realness descends to the quotient.** Cancellation in the domain `ℂ[X]`. -/
theorem isRealPoly_quotient {E F E₁ : ℂ[X]} (hF0 : F ≠ 0)
    (hE : IsRealPoly E) (hF : IsRealPoly F) (heq : E = F * E₁) :
    IsRealPoly E₁ := by
  -- `hE`/`hF` have type `IsRealPoly _`, which is a `def`; name the underlying
  -- equations so `rw` can use them.
  have hE' : E.map (starRingEnd ℂ) = E := hE
  have hF' : F.map (starRingEnd ℂ) = F := hF
  show E₁.map (starRingEnd ℂ) = E₁
  have h : E.map (starRingEnd ℂ) = F * E₁.map (starRingEnd ℂ) := by
    rw [heq, Polynomial.map_mul, hF']
  rw [hE', heq] at h
  exact (mul_right_injective₀ hF0 h).symm

/-- The real-coefficient condition is preserved by products, so the accumulated
    factor `h` stays real. -/
theorem IsRealPoly.mul {f g : ℂ[X]} (hf : IsRealPoly f) (hg : IsRealPoly g) :
    IsRealPoly (f * g) := by
  rw [IsRealPoly, Polynomial.map_mul, hf, hg]

/-- `X − α` for real `α`, and `(X − α)(X − ᾱ)` in general, are real. -/
theorem isRealPoly_X_sub_C_mul_conj (α : ℂ) :
    IsRealPoly ((X - C α) * (X - C ((starRingEnd ℂ) α))) := by
  -- `simp only`, not `rw`: `rw` rewrites every occurrence of one instantiation
  -- at once, so a second copy of `map_X` in the list has nothing left to do.
  rw [IsRealPoly]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Complex.conj_conj]
  -- conjugation swaps the two factors, so close with commutativity
  ring

theorem isRealPoly_C_ofReal (r : ℝ) : IsRealPoly (Polynomial.C ((r : ℝ) : ℂ)) := by
  rw [IsRealPoly, Polynomial.map_C, Complex.conj_ofReal]

theorem isRealPoly_C_of_conj {c : ℂ} (hc : (starRingEnd ℂ) c = c) :
    IsRealPoly (Polynomial.C c) := by
  rw [IsRealPoly, Polynomial.map_C, hc]

theorem IsRealPoly.add {f g : ℂ[X]} (hf : IsRealPoly f) (hg : IsRealPoly g) :
    IsRealPoly (f + g) := by
  rw [IsRealPoly, Polynomial.map_add, hf, hg]

theorem isRealPoly_zero : IsRealPoly (0 : ℂ[X]) := by
  rw [IsRealPoly, Polynomial.map_zero]

theorem isRealPoly_one : IsRealPoly (1 : ℂ[X]) := by
  rw [IsRealPoly, Polynomial.map_one]

theorem isRealPoly_X : IsRealPoly (X : ℂ[X]) := by
  rw [IsRealPoly, Polynomial.map_X]

theorem IsRealPoly.pow {f : ℂ[X]} (hf : IsRealPoly f) (n : ℕ) :
    IsRealPoly (f ^ n) := by
  rw [IsRealPoly, Polynomial.map_pow, hf]

theorem isRealPoly_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (h : ∀ i ∈ s, IsRealPoly (f i)) : IsRealPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRealPoly_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add
        (ih (fun i hmem => h i (Finset.mem_insert_of_mem hmem)))

theorem isRealPoly_X_sub_C_of_real {α : ℂ} (hα : (starRingEnd ℂ) α = α) :
    IsRealPoly ((X : ℂ[X]) - C α) := by
  rw [IsRealPoly, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hα]

/-- The quotient's degree bound, extracted from `fejer_riesz`'s inductive step
    so the real version can reuse it. The `α = 0` case is the one that needs the
    rescue: `pairFactor 0 = X` has degree one, not two. -/
theorem natDegree_quotient_le {N : ℕ} {Q Q₁ : ℂ[X]} {α : ℂ} (hQ0 : Q ≠ 0)
    (hQ : SelfInversive (N + 1) Q) (hdeg : Q.natDegree ≤ 2 * (N + 1))
    (hα : Q.IsRoot α) (heq : Q = pairFactor α * Q₁) :
    Q₁.natDegree ≤ 2 * N := by
  have hpf0 : pairFactor α ≠ 0 := by
    rw [pairFactor]
    refine mul_ne_zero (Polynomial.X_sub_C_ne_zero α) ?_
    intro h
    have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simp at hc
  have hQ₁0 : Q₁ ≠ 0 := by
    intro h; rw [h, mul_zero] at heq; exact hQ0 heq
  have hnd : Q.natDegree = (pairFactor α).natDegree + Q₁.natDegree := by
    rw [heq, Polynomial.natDegree_mul hpf0 hQ₁0]
  by_cases hα0 : α = 0
  · subst hα0
    have hlow := natDegree_le_of_root_zero hQ0 hQ hdeg hα
    rw [pairFactor_zero, Polynomial.natDegree_X] at hnd
    omega
  · rw [natDegree_pairFactor_of_ne hα0] at hnd
    omega

/-! ### The real-coefficient induction

    The non-real case does **not** need a new joint peel. If `α` is not real then
    `ᾱ ∉ {α, 1/ᾱ}` — the first because `α` is non-real, the second because
    `ᾱ = 1/ᾱ` forces `ᾱ = ±1` — so `ᾱ` is *not* a root of `pairFactor α` and
    therefore survives into the quotient. Peeling twice with the existing
    single-root machinery accumulates `pairFactor α · pairFactor ᾱ`, which is
    real (`isRealPoly_pairFactor_mul_conj`), so the quotient is real by
    cancellation.

    That also supplies the index bound for free: both factors have degree two
    (a non-real root is nonzero), so `deg E ≥ 3` after the first peel, forcing
    the recursion index to be large enough for the second. -/

theorem fejer_riesz_real : ∀ (N : ℕ) (E : ℂ[X]), SelfInversive N E →
    E.natDegree ≤ 2 * N → IsRealPoly E →
    (∀ θ : ℝ, 0 ≤ (circVal N E θ).re) →
    ∃ k : ℂ[X], k.natDegree ≤ N ∧ E = k * reflAt N k ∧ IsRealPoly k
  | 0, E, hQ, hdeg, _, hnn => by
      obtain ⟨k, hkdeg, hkfac⟩ := fejer_riesz 0 E hQ hdeg hnn
      -- at index `0` the factor produced is `C √r` with `r` real, hence real
      have hc : E = Polynomial.C (E.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (by simpa using hdeg))
      have him : (E.coeff 0).im = 0 := by
        have h := hQ 0 (by omega)
        simp only [Nat.mul_zero, Nat.sub_zero] at h
        exact Complex.conj_eq_iff_im.mp h.symm
      have hev : circVal 0 E 0 = E.coeff 0 := by
        rw [circVal]; conv_lhs => rw [hc]; simp
      have hre : 0 ≤ (E.coeff 0).re := by
        have h := hnn 0; rwa [hev] at h
      refine ⟨Polynomial.C ((Real.sqrt ((E.coeff 0).re) : ℝ) : ℂ), by simp, ?_,
        isRealPoly_C_ofReal _⟩
      have hrefl :
          reflAt 0 (Polynomial.C ((Real.sqrt ((E.coeff 0).re) : ℝ) : ℂ))
            = Polynomial.C ((Real.sqrt ((E.coeff 0).re) : ℝ) : ℂ) := by
        rw [reflAt, Polynomial.map_C, Complex.conj_ofReal, Polynomial.reflect_C]
        simp
      rw [hrefl, ← Polynomial.C_mul]
      conv_lhs => rw [hc]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre]
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact him
  | (N + 1), E, hQ, hdeg, hRe, hnn => by
      by_cases hE0 : E = 0
      · exact ⟨0, by simp, by simp [hE0], by rw [IsRealPoly]; simp⟩
      have hreal := circVal_im_eq_zero hQ (by omega)
      obtain ⟨α, hα⟩ := Complex.exists_root (zero_lt_degree_of_selfInversive hE0 hQ)
      obtain ⟨E₁, hE₁⟩ := pairFactor_dvd hE0 hQ (by omega) hreal hnn hα
      have hdeg₁ : E₁.natDegree ≤ 2 * N := natDegree_quotient_le hE0 hQ hdeg hα hE₁
      have hsi₁ : SelfInversive N E₁ := selfInversive_quotient hQ hdeg hdeg₁ hE₁
      have hnn₁ : ∀ θ : ℝ, 0 ≤ (circVal N E₁ θ).re :=
        fun θ => circVal_re_nonneg_quotient hE₁ hreal hnn θ
      by_cases hαr : (starRingEnd ℂ) α = α
      · -- real root: one peel, and `pairFactor α` is already real
        have hRe₁ : IsRealPoly E₁ :=
          isRealPoly_quotient (by
            rw [pairFactor]
            refine mul_ne_zero (Polynomial.X_sub_C_ne_zero α) ?_
            intro h
            have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h
            simp at hc) hRe (isRealPoly_pairFactor_of_real hαr) hE₁
        obtain ⟨k₁, hk₁deg, hk₁fac, hk₁Re⟩ :=
          fejer_riesz_real N E₁ hsi₁ hdeg₁ hRe₁ hnn₁
        refine ⟨(X - C α) * k₁, ?_, ?_, ?_⟩
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have := Polynomial.natDegree_X_sub_C_le (R := ℂ) α
          omega
        · have hrefl : reflAt (N + 1) ((X - C α) * k₁)
              = reflAt 1 (X - C α) * reflAt N k₁ := by
            rw [show N + 1 = 1 + N by ring]
            exact reflAt_mul (Polynomial.natDegree_X_sub_C_le α) hk₁deg
          rw [hrefl, hE₁, hk₁fac, pairFactor_eq_mul_reflAt]
          ring
        · exact (isRealPoly_X_sub_C_of_real hαr).mul hk₁Re
      · -- non-real root: `ᾱ` survives the first peel, so peel again
        have hE₁0 : E₁ ≠ 0 := by
          intro h; rw [h, mul_zero] at hE₁; exact hE0 hE₁
        have hα0 : α ≠ 0 := by
          intro h; exact hαr (by rw [h]; simp)
        -- a fixed point of conjugation would make `α` real
        have hfix : ∀ c : ℂ, (starRingEnd ℂ) c = c → (starRingEnd ℂ) α = c →
            (starRingEnd ℂ) α = α := by
          intro c hc h
          have hac : α = c := by
            have h' := congrArg (starRingEnd ℂ) h
            rwa [Complex.conj_conj, hc] at h'
          rw [h, hac]
        -- `ᾱ` is a root of `E`, and not of `pairFactor α`, so it survives
        have hconjroot : E.IsRoot ((starRingEnd ℂ) α) :=
          isRoot_conj_of_isRealPoly hRe hα
        have hpfne : (pairFactor α).eval ((starRingEnd ℂ) α) ≠ 0 := by
          rw [pairFactor]
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_one]
          refine mul_ne_zero (sub_ne_zero.mpr hαr) ?_
          intro h
          have hprod : ((starRingEnd ℂ) α - 1) * ((starRingEnd ℂ) α + 1) = 0 := by
            linear_combination -h
          rcases mul_eq_zero.mp hprod with h1 | h1
          · exact hαr (hfix 1 (by simp) (by linear_combination h1))
          · exact hαr (hfix (-1) (by simp) (by linear_combination h1))
        have hroot₁ : E₁.IsRoot ((starRingEnd ℂ) α) := by
          have h := hconjroot
          rw [Polynomial.IsRoot, hE₁, Polynomial.eval_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hpfne
        -- the second peel needs index ≥ 1; degree forces it
        have hdegE₁pos : 1 ≤ E₁.natDegree := by
          by_contra hc
          push_neg at hc
          have hc0 : E₁.natDegree = 0 := by omega
          have hC : E₁ = Polynomial.C (E₁.coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hc0
          have : E₁.coeff 0 = 0 := by
            have h := hroot₁
            rw [Polynomial.IsRoot, hC, Polynomial.eval_C] at h
            exact h
          exact hE₁0 (by rw [hC, this]; simp)
        have hN1 : 1 ≤ N := by
          have hpf0 : pairFactor α ≠ 0 := by
            rw [pairFactor]
            refine mul_ne_zero (Polynomial.X_sub_C_ne_zero α) ?_
            intro h
            have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h
            simp at hc
          have hnd : E.natDegree = (pairFactor α).natDegree + E₁.natDegree := by
            rw [hE₁, Polynomial.natDegree_mul hpf0 hE₁0]
          rw [natDegree_pairFactor_of_ne hα0] at hnd
          omega
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        -- peel `ᾱ` from `E₁`
        have hreal₁ := circVal_im_eq_zero hsi₁ (by omega)
        obtain ⟨E₂, hE₂⟩ :=
          pairFactor_dvd hE₁0 hsi₁ (by omega) hreal₁ hnn₁ hroot₁
        have hdeg₂ : E₂.natDegree ≤ 2 * M :=
          natDegree_quotient_le hE₁0 hsi₁ hdeg₁ hroot₁ hE₂
        have hsi₂ : SelfInversive M E₂ := selfInversive_quotient hsi₁ hdeg₁ hdeg₂ hE₂
        have hnn₂ : ∀ θ : ℝ, 0 ≤ (circVal M E₂ θ).re :=
          fun θ => circVal_re_nonneg_quotient hE₂ hreal₁ hnn₁ θ
        -- the *pair* is real, so the quotient is
        have hpair0 : pairFactor α * pairFactor ((starRingEnd ℂ) α) ≠ 0 := by
          refine mul_ne_zero ?_ ?_ <;>
          · rw [pairFactor]
            refine mul_ne_zero (Polynomial.X_sub_C_ne_zero _) ?_
            intro h
            have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h
            simp at hc
        have hEfac : E = (pairFactor α * pairFactor ((starRingEnd ℂ) α)) * E₂ := by
          rw [hE₁, hE₂]; ring
        have hRe₂ : IsRealPoly E₂ :=
          isRealPoly_quotient hpair0 hRe (isRealPoly_pairFactor_mul_conj α) hEfac
        obtain ⟨k₂, hk₂deg, hk₂fac, hk₂Re⟩ :=
          fejer_riesz_real M E₂ hsi₂ hdeg₂ hRe₂ hnn₂
        refine ⟨(X - C α) * (X - C ((starRingEnd ℂ) α)) * k₂, ?_, ?_, ?_⟩
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have h1 := Polynomial.natDegree_X_sub_C_le (R := ℂ) α
          have h2 := Polynomial.natDegree_X_sub_C_le (R := ℂ) ((starRingEnd ℂ) α)
          have h3 : ((X - C α) * (X - C ((starRingEnd ℂ) α))).natDegree ≤ 2 :=
            le_trans Polynomial.natDegree_mul_le (by omega)
          omega
        · have hFdeg : ((X - C α) * (X - C ((starRingEnd ℂ) α))).natDegree ≤ 2 := by
            refine le_trans Polynomial.natDegree_mul_le ?_
            have h1 := Polynomial.natDegree_X_sub_C_le (R := ℂ) α
            have h2 := Polynomial.natDegree_X_sub_C_le (R := ℂ) ((starRingEnd ℂ) α)
            omega
          have hrefl : reflAt (M + 1 + 1)
              ((X - C α) * (X - C ((starRingEnd ℂ) α)) * k₂)
              = reflAt 2 ((X - C α) * (X - C ((starRingEnd ℂ) α))) * reflAt M k₂ := by
            rw [show M + 1 + 1 = 2 + M by ring]
            exact reflAt_mul hFdeg hk₂deg
          have hrefl2 : reflAt 2 ((X - C α) * (X - C ((starRingEnd ℂ) α)))
              = reflAt 1 (X - C α) * reflAt 1 (X - C ((starRingEnd ℂ) α)) := by
            rw [show (2 : ℕ) = 1 + 1 from rfl]
            exact reflAt_mul (Polynomial.natDegree_X_sub_C_le α)
              (Polynomial.natDegree_X_sub_C_le _)
          rw [hrefl, hrefl2, hEfac, hk₂fac, pairFactor_eq_mul_reflAt,
            pairFactor_eq_mul_reflAt]
          ring
        · exact ((isRealPoly_X_sub_C_mul_conj α).mul hk₂Re)

/-- **Fejér–Riesz with a real factor, in circle form.** The version the QSP
    completion consumes: `Q(z)/z^N = ‖h(z)‖²` with `h` real, so the `A` read off
    from `h` will have real coefficients and `Re (p + iA) = p` holds. -/
theorem fejer_riesz_circle_real {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    (hdeg : Q.natDegree ≤ 2 * N) (hRe : IsRealPoly Q)
    (hnn : ∀ θ : ℝ, 0 ≤ (circVal N Q θ).re) :
    ∃ h : ℂ[X], h.natDegree ≤ N ∧ IsRealPoly h ∧
      ∀ θ : ℝ, circVal N Q θ
        = ((‖h.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h, hhdeg, hfac, hhRe⟩ := fejer_riesz_real N Q hQ hdeg hRe hnn
  refine ⟨h, hhdeg, hhRe, fun θ => ?_⟩
  rw [hfac]
  exact circVal_mul_reflAt hhdeg θ

end QSVT
