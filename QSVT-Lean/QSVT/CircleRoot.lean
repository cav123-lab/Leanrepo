/-
  QSVT.CircleRoot
  ---------------
  **Fejér–Riesz, step 3: the even-multiplicity half.**

  `SelfInversive.lean` supplies the algebra — the functional equation, the root
  pairing `α ↦ 1/ᾱ`, and the fact that `Q(z)/z^N` is *real* on the circle. It
  says explicitly that the remaining input is analytic: non-negativity, and the
  even multiplicity of circle roots that follows from it. This file supplies it.

  ## The statement

  Roots off the circle are handled by pairing: `α` and `1/ᾱ` are distinct, and
  the factorisation takes one from each pair. A root *on* the circle is its own
  partner — `1/ᾱ = α` — so pairing gives nothing, and the factorisation can only
  take "half" of it if the multiplicity is even. That is what has to be proved,
  and it is the only place non-negativity is used.

  ## The argument

  Write `R(θ) = Q(e^{iθ})·e^{-iNθ}`, real by `conj_eval_div_pow_of_norm_one` and
  non-negative by hypothesis. A zero of a non-negative function is a minimum, so
  `R'(θ₀) = 0` — this is `MinArg.deriv_eq_zero_of_nonneg`, whose header already
  names this as its fourth intended use.

  Differentiating,

      R'(θ) = Q'(e^{iθ})·i·e^{iθ}·e^{-iNθ}  −  iN·Q(e^{iθ})·e^{-iNθ},

  and at a root the second term drops. Since `e^{iθ} ≠ 0`, `R'(θ₀) = 0` forces
  `Q'(ω) = 0`, and a root of both `Q` and `Q'` has multiplicity at least two.

  ## Reality is used twice, differently

  `R` real gives `R'(θ₀).im = 0` for free — the imaginary part is identically
  zero, so its derivative is. Non-negativity gives `R'(θ₀).re = 0`. Together
  they give `R'(θ₀) = 0`; neither suffices alone. This is why the split in
  `SelfInversive.lean` (algebra there, analysis here) lands where it does.
-/
import QSVT.SelfInversive
import QSVT.MinArg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace QSVT

open Polynomial Filter Topology

/-- `Q(e^{iθ})·e^{-iNθ}` — the trigonometric polynomial `Q` denotes. -/
noncomputable def circVal (N : ℕ) (Q : ℂ[X]) (θ : ℝ) : ℂ :=
  Q.eval (Complex.exp ((θ : ℂ) * Complex.I))
    * Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I))

/-- `θ ↦ e^{iθ}` and its derivative. -/
theorem hasDerivAt_circ (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ :=
    Complex.ofRealCLM.hasDerivAt
  simpa using (h1.mul_const Complex.I).cexp

/-- `θ ↦ e^{-iNθ}` and its derivative. -/
theorem hasDerivAt_circPow (N : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-((N : ℂ) * (t : ℂ) * Complex.I)))
      (Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I)) * (-((N : ℂ) * Complex.I)))
      θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ :=
    Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => -((N : ℂ) * (t : ℂ) * Complex.I))
      (-((N : ℂ) * Complex.I)) θ := by
    have := ((h1.const_mul (N : ℂ)).mul_const Complex.I).neg
    simpa using this
  exact h2.cexp

/-- **The derivative of the circle value.** -/
theorem hasDerivAt_circVal (N : ℕ) (Q : ℂ[X]) (θ : ℝ) :
    HasDerivAt (circVal N Q)
      ((Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
          * Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))
          * Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I))
        + Q.eval (Complex.exp ((θ : ℂ) * Complex.I))
          * (Complex.exp (-((N : ℂ) * (θ : ℂ) * Complex.I))
              * (-((N : ℂ) * Complex.I)))) θ := by
  have hQ : HasDerivAt (fun t : ℝ => Q.eval (Complex.exp ((t : ℂ) * Complex.I)))
      ((Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
        * Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))) θ := by
    have hpoly := Q.hasDerivAt (Complex.exp ((θ : ℂ) * Complex.I))
    have := hpoly.scomp θ (hasDerivAt_circ θ)
    simpa [Function.comp, smul_eq_mul] using this
  exact hQ.mul (hasDerivAt_circPow N θ)

/-- **A circle root of a non-negative self-inversive polynomial is a critical
    point of the trigonometric polynomial.**

    Reality kills the imaginary part of the derivative for free; non-negativity
    kills the real part. -/
theorem circVal_deriv_eq_zero {N : ℕ} {Q : ℂ[X]} {θ₀ : ℝ}
    (hreal : ∀ θ : ℝ, (circVal N Q θ).im = 0)
    (hnn : ∀ θ : ℝ, 0 ≤ (circVal N Q θ).re)
    (hz : circVal N Q θ₀ = 0) :
    deriv (circVal N Q) θ₀ = 0 := by
  -- Re-derive `HasDerivAt` with `deriv` as the value, so the `re`/`im`
  -- projections land on `(deriv … θ₀).re` rather than on the raw expression.
  have hdiff : DifferentiableAt ℝ (circVal N Q) θ₀ :=
    (hasDerivAt_circVal N Q θ₀).differentiableAt
  have hcv : HasDerivAt (circVal N Q) (deriv (circVal N Q) θ₀) θ₀ :=
    hdiff.hasDerivAt
  have hreD : HasDerivAt (fun θ => (circVal N Q θ).re)
      (deriv (circVal N Q) θ₀).re θ₀ := by
    simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hcv
  have himD : HasDerivAt (fun θ => (circVal N Q θ).im)
      (deriv (circVal N Q) θ₀).im θ₀ := by
    simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ₀ hcv
  -- real part: a zero of a non-negative function is a minimum
  have hre : (deriv (circVal N Q) θ₀).re = 0 := by
    have hzero : (circVal N Q θ₀).re = 0 := by rw [hz]; simp
    have h := deriv_eq_zero_of_nonneg (f := fun θ => (circVal N Q θ).re)
      (r := θ₀) hnn hzero
    rwa [hreD.deriv] at h
  -- imaginary part: identically zero, so its derivative is
  have him : (deriv (circVal N Q) θ₀).im = 0 := by
    have hconst : (fun θ : ℝ => (circVal N Q θ).im) = fun _ => (0 : ℝ) :=
      funext hreal
    have h : deriv (fun θ : ℝ => (circVal N Q θ).im) θ₀ = 0 := by
      rw [hconst]; simp
    rwa [himD.deriv] at h
  exact Complex.ext hre him

/-- **`Q'` vanishes at a circle root.** -/
theorem derivative_isRoot_of_circle {N : ℕ} {Q : ℂ[X]} {ω : ℂ}
    (hreal : ∀ θ : ℝ, (circVal N Q θ).im = 0)
    (hnn : ∀ θ : ℝ, 0 ≤ (circVal N Q θ).re)
    (hnorm : ‖ω‖ = 1) (hroot : Q.IsRoot ω) :
    Q.derivative.IsRoot ω := by
  set θ₀ := Complex.arg ω with hθ₀
  have hω : Complex.exp ((θ₀ : ℂ) * Complex.I) = ω := by
    have h := Complex.abs_mul_exp_arg_mul_I ω
    rw [Complex.norm_eq_abs] at hnorm
    rw [hnorm] at h
    simpa using h
  have hz : circVal N Q θ₀ = 0 := by
    rw [circVal, hω, hroot, zero_mul]
  have hd := circVal_deriv_eq_zero hreal hnn hz
  rw [(hasDerivAt_circVal N Q θ₀).deriv, hω, hroot] at hd
  simp only [zero_mul] at hd
  rw [add_zero] at hd
  -- `ω · i · Q'(ω) · e^{-iNθ₀} = 0` with every factor but `Q'(ω)` nonzero
  have hω0 : ω ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; exact one_ne_zero hnorm.symm
  have hE : Complex.exp (-((N : ℂ) * (θ₀ : ℂ) * Complex.I)) ≠ 0 :=
    Complex.exp_ne_zero _
  have := mul_eq_zero.mp hd
  rcases this with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hω0
      · exact absurd h'' Complex.I_ne_zero
    · exact h'
  · exact absurd h hE

/-- **THE EVEN-MULTIPLICITY STEP.** A root on the unit circle of a polynomial
    whose circle value is real and non-negative is at least a double root.

    Same `rootMultiplicity` route as `IntervalRoot.sq_dvd_of_nonneg_on_Icc_of_isRoot`,
    over `ℂ` instead of `ℝ`. -/
theorem sq_dvd_of_circle_root {N : ℕ} {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (hreal : ∀ θ : ℝ, (circVal N Q θ).im = 0)
    (hnn : ∀ θ : ℝ, 0 ≤ (circVal N Q θ).re)
    {ω : ℂ} (hnorm : ‖ω‖ = 1) (hroot : Q.IsRoot ω) :
    (X - C ω) ^ 2 ∣ Q := by
  have hderiv := derivative_isRoot_of_circle hreal hnn hnorm hroot
  have h2 : 1 < Q.rootMultiplicity ω := by
    refine Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hQ0 ?_
    intro m hm
    cases m with
    | zero => simpa using hroot
    | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simpa [Polynomial.IsRoot] using hderiv
  exact dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd Q ω)

end QSVT
