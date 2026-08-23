/-
  HHLPort.Approx
  --------------
  **The success bound their Shor development assumes.**

  `QuantumAlg.Algorithms.QPE` proves the geometric-sum amplitude
  (`invQFT_phaseState_apply_geometricSum`) but never bounds it, and
  `Algorithms/OrderFinding.lean` carries the analytic estimate as a *hypothesis*:

      "the source-specific analytic lower bound is supplied as the certificate's
       `successLowerBound_le_goodMass` field"

  with the proof discharging it by `exact cert.successLowerBound_le_goodMass`.

  This module proves it. Everything here is register-agnostic complex analysis —
  no quantum content — so it applies directly to their
  `phaseRegisterGeometricAmplitude`.

  Source: `HHL-Lean/HHL/Approx.lean`, where all of this is proved.

  Everything is stated in **squared** magnitudes: probability is squared
  amplitude, so no square roots ever enter.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace HHLPort

open scoped BigOperators

/-! ### The chord identity — absent from Mathlib -/

/-- **Chord length, squared**: `‖e^{iθ} − 1‖² = 4 sin²(θ/2)`.

    `e^{iθ} − 1` sits at `(cos θ − 1, sin θ)`, so its squared modulus is
    `2 − 2cos θ`; the half-angle identity converts that. -/
theorem normSq_exp_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul', Real.sin_sq]
    ring
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.sin_two_mul _
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.exp_mul_I, Complex.cos_ofReal_re]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.exp_mul_I, Complex.sin_ofReal_re]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hcos, hsin]
  linear_combination (4 * Real.sin (θ / 2) ^ 2) * Real.sin_sq_add_cos_sq (θ / 2)

/-! ### The Dirichlet kernel -/

/-- The per-step phase factor `e^{2πiδ}`. -/
noncomputable def stepPhase (δ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I)

/-- The interference sum `∑_{k<N} e^{2πikδ}`, as a geometric series. -/
noncomputable def dirichletSum (N : ℕ) (δ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, (stepPhase δ) ^ k

theorem stepPhase_pow (δ : ℝ) (N : ℕ) :
    (stepPhase δ) ^ N
      = Complex.exp ((2 * Real.pi * ((N : ℝ) * δ) : ℝ) * Complex.I) := by
  rw [stepPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `e^{2πiδ} ≠ 1` for nonzero `δ` of modulus `< 1` — the condition under which
    the geometric closed form applies. -/
theorem stepPhase_ne_one {δ : ℝ} (h0 : δ ≠ 0) (h1 : |δ| < 1) : stepPhase δ ≠ 1 := by
  rw [stepPhase]
  intro hcon
  rw [Complex.exp_eq_one_iff] at hcon
  obtain ⟨m, hm⟩ := hcon
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have key : ((δ : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast at hm ⊢
    linear_combination hm
  have hδm : ((δ : ℝ) : ℂ) = (m : ℂ) := mul_right_cancel₀ hc key
  have hδ : δ = (m : ℝ) := by exact_mod_cast hδm
  have hne : m ≠ 0 := by intro hz; apply h0; rw [hδ, hz]; simp
  have h1m : 1 ≤ |m| := by
    rcases lt_trichotomy m 0 with h | h | h
    · rw [abs_of_neg h]; omega
    · exact absurd h hne
    · rw [abs_of_pos h]; omega
  have : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1m
  rw [hδ] at h1
  linarith

/-- **Magnitude of the interference sum, squared**:
    `|∑_{k<N} e^{2πikδ}|² = sin²(πNδ)/sin²(πδ)`. -/
theorem normSq_dirichletSum (N : ℕ) {δ : ℝ} (h : stepPhase δ ≠ 1) :
    ‖dirichletSum N δ‖ ^ 2
      = Real.sin (Real.pi * N * δ) ^ 2 / Real.sin (Real.pi * δ) ^ 2 := by
  have e1 : (2 * Real.pi * ((N : ℝ) * δ)) / 2 = Real.pi * N * δ := by ring
  have e2 : (2 * Real.pi * δ) / 2 = Real.pi * δ := by ring
  rw [dirichletSum, geom_sum_eq h, stepPhase_pow, stepPhase, norm_div, div_pow,
    normSq_exp_sub_one, normSq_exp_sub_one, e1, e2,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-! ### The `4/π²` bound -/

/-- Jordan's inequality, squared and sign-free. -/
private theorem sq_jordan {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2) :
    (2 / Real.pi * x) ^ 2 ≤ Real.sin x ^ 2 := by
  have h := Real.mul_le_sin h0 h1
  have hnn : (0 : ℝ) ≤ 2 / Real.pi * x := by positivity
  nlinarith [h, hnn]

/-- `sin²` is even. -/
private theorem sin_sq_abs (c δ : ℝ) :
    Real.sin (c * |δ|) ^ 2 = Real.sin (c * δ) ^ 2 := by
  rcases abs_cases δ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, show c * (-δ) = -(c * δ) by ring, Real.sin_neg, neg_sq]

/-- **The success bound**: if the detuning satisfies `|δ| ≤ 1/(2N)` — i.e. `y/N`
    is the nearest `n`-bit grid point to the phase — then the outcome has
    probability at least `4/π² ≈ 0.405`.

    Jordan's inequality bounds the numerator below, `sin_sq_le_sq` bounds the
    denominator above, and every `N` and `δ` cancels — which is why the constant
    is absolute. -/
theorem four_div_pi_sq_le_prob {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (2 * N)) :
    4 / Real.pi ^ 2 ≤ ‖dirichletSum N δ‖ ^ 2 / (N : ℝ) ^ 2 := by
  have hpi := Real.pi_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi4 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi, hpi]
  have hNd : (N : ℝ) * |δ| ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  have hd2 : |δ| ≤ 1 / 2 := by nlinarith [hNd, h1N, abs_nonneg δ]
  rcases eq_or_ne δ 0 with rfl | hδ0
  · have hsum : dirichletSum N 0 = (N : ℂ) := by simp [dirichletSum, stepPhase]
    have hn : ‖((N : ℕ) : ℂ)‖ = (N : ℝ) := by simp
    rw [hsum, hn, div_self (by positivity : ((N : ℝ) ^ 2) ≠ 0),
      div_le_one (by positivity)]
    exact hpi4
  · have habs0 : 0 < |δ| := abs_pos.mpr hδ0
    have hlt1 : |δ| < 1 := by linarith
    rw [normSq_dirichletSum N (stepPhase_ne_one hδ0 hlt1)]
    have hxN : Real.pi * N * |δ| ≤ Real.pi / 2 := by nlinarith [hNd, hpi]
    have hnum : 4 * (N : ℝ) ^ 2 * δ ^ 2 ≤ Real.sin (Real.pi * N * δ) ^ 2 := by
      have h := sq_jordan (by positivity : (0 : ℝ) ≤ Real.pi * N * |δ|) hxN
      have hsimp : 2 / Real.pi * (Real.pi * (N : ℝ) * |δ|) = 2 * N * |δ| := by
        field_simp
      rw [hsimp, show Real.pi * (N : ℝ) * |δ| = (Real.pi * N) * |δ| by ring,
        sin_sq_abs] at h
      nlinarith [h, sq_abs δ]
    have hden : Real.sin (Real.pi * δ) ^ 2 ≤ Real.pi ^ 2 * δ ^ 2 := by
      have h := Real.sin_sq_le_sq (x := Real.pi * δ)
      nlinarith [h]
    have hdpos : 0 < Real.sin (Real.pi * δ) ^ 2 := by
      have hj := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi * |δ|)
        (by nlinarith [hd2, hpi] : Real.pi * |δ| ≤ Real.pi / 2)
      have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp
      rw [hsimp] at hj
      have hpos : 0 < Real.sin (Real.pi * |δ|) := by linarith
      rw [← sin_sq_abs Real.pi δ]
      exact pow_pos hpos 2
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2),
      mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ Real.pi ^ 2)]

end HHLPort
