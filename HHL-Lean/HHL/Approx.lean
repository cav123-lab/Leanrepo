/-
  HHL.Approx
  ----------
  **Approximate** quantum phase estimation.

  `HHL/PhaseEstimation.lean` proves the *exact* case: when the eigenphase is
  exactly `k/2ⁿ` (the `henc` hypothesis of `QPEData`), the IQFT output is
  precisely `|λ̃ⱼ⟩`, by exact cancellation (`rootOfUnity_orthogonality`).

  That hypothesis is unrealistic. A general eigenphase is not a dyadic rational,
  and in Shor's algorithm it is `s/r` where `r` is the unknown order — if `r`
  divided `2ⁿ` the problem would already be solved. The honest statement is a
  *bound*: the outcome nearest the true phase occurs with probability at least
  `4/π² ≈ 0.405`.

  Everything here is stated in **squared** magnitudes. Probabilities are squared
  amplitudes, so this is the natural form and it keeps square roots out of the
  development entirely.
-/
import HHL.Fourier

open scoped BigOperators
open Matrix

namespace HHL

/-! ### The chord identity

    `|e^{iθ} − 1|² = 4 sin²(θ/2)`. Mathlib does not have this; it is the bridge
    from the geometric-sum closed form to the trigonometric bounds. -/

/-- **Chord length, squared.** `|e^{iθ} − 1|² = 4 sin²(θ/2)`.

    Proof: the point `e^{iθ} − 1` has coordinates `(cos θ − 1, sin θ)`, so its
    squared modulus is `2 − 2cos θ`; the half-angle identity
    `cos θ = 1 − 2 sin²(θ/2)` turns that into `4 sin²(θ/2)`. -/
theorem normSq_exp_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  -- half-angle: `cos θ = 1 − 2 sin²(θ/2)`
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul', Real.sin_sq]
    ring
  -- double angle: `sin θ = 2 sin(θ/2) cos(θ/2)`
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.sin_two_mul _
  -- coordinates of `e^{iθ} − 1`
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.exp_mul_I, Complex.cos_ofReal_re]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.exp_mul_I, Complex.sin_ofReal_re]
  rw [Complex.norm_eq_abs, ← Complex.normSq_eq_abs, Complex.normSq_apply, hre, him,
    hcos, hsin]
  -- `4s⁴ + 4s²c² = 4s²(s² + c²) = 4s²`
  linear_combination (4 * Real.sin (θ / 2) ^ 2) * Real.sin_sq_add_cos_sq (θ / 2)

/-! ### The interference sum at detuning `δ`

    After phase kickback the clock holds `(1/√N)∑ₖ e^{2πiφk}|k⟩`. The IQFT
    amplitude at outcome `y` is `(1/N)∑ₖ e^{2πikδ}` with **detuning**
    `δ = φ − y/N`. In the exact case `δ = 0` and the sum is `N`; in general it is
    a Dirichlet kernel. -/

/-- The per-step phase factor `e^{2πiδ}`. -/
noncomputable def stepPhase (δ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I)

/-- The interference sum `∑_{k<N} e^{2πikδ}`, written as a geometric series. -/
noncomputable def dirichletSum (N : ℕ) (δ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, (stepPhase δ) ^ k

theorem stepPhase_pow (δ : ℝ) (N : ℕ) :
    (stepPhase δ) ^ N = Complex.exp ((2 * Real.pi * ((N : ℝ) * δ) : ℝ) * Complex.I) := by
  rw [stepPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `e^{2πiδ} ≠ 1` whenever `δ` is a nonzero number of modulus `< 1`. This is
    exactly the condition under which the geometric-series closed form applies. -/
theorem stepPhase_ne_one {δ : ℝ} (h0 : δ ≠ 0) (h1 : |δ| < 1) : stepPhase δ ≠ 1 := by
  rw [stepPhase]
  intro hcon
  rw [Complex.exp_eq_one_iff] at hcon
  obtain ⟨n, hn⟩ := hcon
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have key : ((δ : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast at hn ⊢
    linear_combination hn
  have hδn : ((δ : ℝ) : ℂ) = (n : ℂ) := mul_right_cancel₀ hc key
  have hδ : δ = (n : ℝ) := by exact_mod_cast hδn
  have hne : n ≠ 0 := by
    intro hz; apply h0; rw [hδ, hz]; simp
  have h1n : 1 ≤ |n| := by
    rcases lt_trichotomy n 0 with h | h | h
    · rw [abs_of_neg h]; omega
    · exact absurd h hne
    · rw [abs_of_pos h]; omega
  have : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast h1n
  rw [hδ] at h1
  linarith

/-- **Magnitude of the interference sum, squared.**

    `|∑_{k<N} e^{2πikδ}|² = sin²(πNδ) / sin²(πδ)` — the Dirichlet kernel.
    Geometric-series closed form, then the chord identity on numerator and
    denominator, where the halving `θ ↦ θ/2` turns `2πNδ` into `πNδ`. -/
theorem normSq_dirichletSum (N : ℕ) {δ : ℝ} (h : stepPhase δ ≠ 1) :
    ‖dirichletSum N δ‖ ^ 2
      = Real.sin (Real.pi * N * δ) ^ 2 / Real.sin (Real.pi * δ) ^ 2 := by
  have e1 : (2 * Real.pi * ((N : ℝ) * δ)) / 2 = Real.pi * N * δ := by ring
  have e2 : (2 * Real.pi * δ) / 2 = Real.pi * δ := by ring
  rw [dirichletSum, geom_sum_eq h, stepPhase_pow, stepPhase, norm_div, div_pow,
    normSq_exp_sub_one, normSq_exp_sub_one, e1, e2,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-! ### The `4/π²` success bound

    The heart of approximate QPE. `Real.mul_le_sin` (Jordan's inequality,
    `2x/π ≤ sin x` on `[0, π/2]`) bounds the numerator from below;
    `Real.sin_sq_le_sq` bounds the denominator from above. The `N`s and `δ`s
    cancel exactly, leaving the absolute constant `4/π²`. -/

/-- Jordan's inequality, squared and sign-free: `(2x/π)² ≤ sin²x` on `[0, π/2]`. -/
private theorem sq_jordan {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2) :
    (2 / Real.pi * x) ^ 2 ≤ Real.sin x ^ 2 := by
  have h := Real.mul_le_sin h0 h1
  have hnn : (0 : ℝ) ≤ 2 / Real.pi * x := by positivity
  nlinarith [h, hnn]

/-- `sin²` is even, in the form needed to swap `|δ|` for `δ`. -/
private theorem sin_sq_abs (c δ : ℝ) :
    Real.sin (c * |δ|) ^ 2 = Real.sin (c * δ) ^ 2 := by
  rcases abs_cases δ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, show c * (-δ) = -(c * δ) by ring, Real.sin_neg, neg_sq]

/-- **APPROXIMATE QPE: the success probability is at least `4/π² ≈ 0.405`.**

    If the detuning `δ = φ − y/N` satisfies `|δ| ≤ 1/(2N)` — i.e. `y/N` is the
    best `n`-bit approximation of the phase `φ`, which some `y` always achieves —
    then the outcome `y` is measured with probability at least `4/π²`.

    This is the statement that replaces exactness. `PhaseEstimation.lean` proves
    the `δ = 0` case *exactly*, via `rootOfUnity_orthogonality`; here `δ` is
    arbitrary and the conclusion is a bound rather than an identity. That is the
    form Shor's algorithm needs, since there the phase is `s/r` with `r` the
    unknown order, which is not a dyadic rational.

    The constant is absolute — independent of `N`, of `δ`, and of the phase. -/
theorem four_div_pi_sq_le_prob {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (2 * N)) :
    4 / Real.pi ^ 2 ≤ ‖dirichletSum N δ‖ ^ 2 / (N : ℝ) ^ 2 := by
  have hpi := Real.pi_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi4 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  -- `N|δ| ≤ 1/2`, the geometric meaning of "y/N is the nearest grid point"
  have hNd : (N : ℝ) * |δ| ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  have hd2 : |δ| ≤ 1 / 2 := by nlinarith [hNd, h1N, abs_nonneg δ]
  rcases eq_or_ne δ 0 with rfl | hδ0
  · -- exact case: the sum is `N`, probability 1
    have hsum : dirichletSum N 0 = (N : ℂ) := by simp [dirichletSum, stepPhase]
    have hn : ‖((N : ℕ) : ℂ)‖ = (N : ℝ) := by simp
    rw [hsum, hn, div_self (by positivity : ((N : ℝ) ^ 2) ≠ 0), div_le_one (by positivity)]
    exact hpi4
  · have habs0 : 0 < |δ| := abs_pos.mpr hδ0
    have hlt1 : |δ| < 1 := by linarith
    rw [normSq_dirichletSum N (stepPhase_ne_one hδ0 hlt1)]
    -- numerator: Jordan at `πN|δ|`
    have hxN : Real.pi * N * |δ| ≤ Real.pi / 2 := by nlinarith [hNd, hpi]
    have hnum : 4 * (N : ℝ) ^ 2 * δ ^ 2 ≤ Real.sin (Real.pi * N * δ) ^ 2 := by
      have h := sq_jordan (by positivity : (0 : ℝ) ≤ Real.pi * N * |δ|) hxN
      have hsimp : 2 / Real.pi * (Real.pi * (N : ℝ) * |δ|) = 2 * N * |δ| := by
        field_simp; ring
      rw [hsimp, show Real.pi * (N : ℝ) * |δ| = (Real.pi * N) * |δ| by ring,
        sin_sq_abs] at h
      nlinarith [h, sq_abs δ]
    -- denominator: `sin²(πδ) ≤ (πδ)²`, and it is strictly positive
    have hden : Real.sin (Real.pi * δ) ^ 2 ≤ Real.pi ^ 2 * δ ^ 2 := by
      have h := Real.sin_sq_le_sq (x := Real.pi * δ)
      nlinarith [h]
    have hdpos : 0 < Real.sin (Real.pi * δ) ^ 2 := by
      have hj := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi * |δ|)
        (by nlinarith [hd2, hpi] : Real.pi * |δ| ≤ Real.pi / 2)
      have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp; ring
      rw [hsimp] at hj
      have hpos : 0 < Real.sin (Real.pi * |δ|) := by linarith
      rw [← sin_sq_abs Real.pi δ]
      exact pow_pos hpos 2
    -- combine: the `N`s and `δ`s cancel exactly
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2),
      mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ Real.pi ^ 2)]

/-! ### Bridge to the circuit

    The results above are about complex exponential sums. This section connects
    them to the actual IQFT, making them statements about phase estimation. -/

/-- The clock loaded with an **arbitrary** phase `φ`: `(1/√N) ∑ₖ e^{2πiφk}|k⟩`.

    Compare `QPEData.phaseReg`, which is the same state but is only ever used
    under the exactness hypothesis `henc`. Here `φ` is unconstrained. -/
noncomputable def phaseState (N : ℕ) (φ : ℝ) : QState N :=
  (Real.sqrt N : ℂ)⁻¹ • ∑ k : Fin N, (stepPhase φ) ^ (k : ℕ) • ket k

/-- `ω^{−ym} · e^{2πiφm} = e^{2πim(φ − y/N)}`: the IQFT phase and the loaded
    phase combine into a single detuned phase. -/
private theorem omega_mul_stepPhase (N : ℕ) (hN : N ≠ 0) (φ : ℝ) (y m : Fin N) :
    (omega N) ^ (-(y.val * m.val : ℤ)) * (stepPhase φ) ^ (m.val)
      = (stepPhase (φ - (y.val : ℝ) / N)) ^ (m.val) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [omega, ← Complex.exp_int_mul, stepPhase, ← Complex.exp_nat_mul, ← Complex.exp_add,
    stepPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- **The IQFT amplitude at outcome `y`** is `(1/N)·∑ₖ e^{2πik(φ − y/N)}`.

    This is the approximate analogue of `iqft_extracts_phase`: no exactness
    hypothesis, and the sum is left as a Dirichlet kernel instead of collapsing
    to a delta. Combined with `four_div_pi_sq_le_prob`, it says the measured
    outcome is the nearest grid point with probability at least `4/π²`. -/
theorem iqft_amplitude (N : ℕ) (hN : N ≠ 0) (φ : ℝ) (y : Fin N) :
    applyGate (iqftMatrix N) (phaseState N φ) y
      = (N : ℂ)⁻¹ * dirichletSum N (φ - (y.val : ℝ) / N) := by
  have hco : ∀ (K : ℕ) (U : Matrix (Fin K) (Fin K) ℂ) (ψ : QState K) (r : Fin K),
      (applyGate U ψ) r = ∑ s, U r s * ψ s := by
    intro K U ψ r
    simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  have hsq : ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) = ((N : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  have hpsi : ∀ m : Fin N,
      (phaseState N φ) m = (Real.sqrt N : ℂ)⁻¹ * (stepPhase φ) ^ (m : ℕ) := by
    intro m
    rw [phaseState, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_apply]
    simp only [PiLp.smul_apply, ket, EuclideanSpace.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hcomb : ∀ m : Fin N,
      (iqftMatrix N) y m * ((Real.sqrt N : ℂ)⁻¹ * (stepPhase φ) ^ (m : ℕ))
        = (N : ℂ)⁻¹ * (stepPhase (φ - (y.val : ℝ) / N)) ^ (m : ℕ) := by
    intro m
    rw [iqftMatrix, Matrix.of_apply, mul_mul_mul_comm, hsq,
      omega_mul_stepPhase N hN φ y m]
  rw [hco]
  simp only [hpsi]
  rw [Finset.sum_congr rfl (fun m _ => hcomb m), ← Finset.mul_sum]
  congr 1
  rw [dirichletSum, Fin.sum_univ_eq_sum_range (fun i => (stepPhase (φ - (y.val : ℝ) / N)) ^ i) N]

/-- **The interference sum depends only on the detuning modulo 1**, since
    `e^{2πi} = 1`. This is what lets an integer grid index be replaced by an
    actual `Fin N` measurement outcome. -/
theorem stepPhase_int_add (δ : ℝ) (j : ℤ) : stepPhase (δ + j) = stepPhase δ := by
  rw [stepPhase, stepPhase,
    show ((2 * Real.pi * (δ + j) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I
        + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
    _root_.one_zpow, mul_one]

theorem dirichletSum_int_add (N : ℕ) (δ : ℝ) (j : ℤ) :
    dirichletSum N (δ + j) = dirichletSum N δ := by
  rw [dirichletSum, dirichletSum, stepPhase_int_add]

/-- **Some grid point is always within `1/(2N)` of the phase**: take
    `j = round(Nφ)`. So the hypothesis of `four_div_pi_sq_le_prob` is reachable
    for every `φ`, not only favourable ones. -/
theorem exists_int_near (N : ℕ) (hN : 0 < N) (φ : ℝ) :
    ∃ j : ℤ, |φ - (j : ℝ) / N| ≤ 1 / (2 * N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨round ((N : ℝ) * φ), ?_⟩
  have h := abs_sub_round ((N : ℝ) * φ)
  rw [show φ - ((round ((N : ℝ) * φ) : ℤ) : ℝ) / N
      = ((N : ℝ) * φ - (round ((N : ℝ) * φ) : ℤ)) / N by field_simp; ring,
    abs_div, abs_of_pos hNR, div_le_div_iff₀ hNR (by positivity)]
  nlinarith [h, hNR]

/-- **APPROXIMATE PHASE ESTIMATION SUCCEEDS.**

    For **every** phase `φ` there is a measurement outcome `y : Fin N` whose Born
    probability `‖amplitude‖²` is at least `4/π² ≈ 0.405`.

    This is the headline statement of approximate QPE, and the one Shor's
    algorithm rests on. Nothing is assumed about `φ`: in particular it need not
    be a dyadic rational, which is exactly the case `PhaseEstimation.lean` cannot
    reach (its `henc` field requires `φ = k/2ⁿ` exactly).

    The outcome is `y = round(Nφ) mod N`; the `mod` is harmless because the
    interference sum only sees the detuning modulo 1. -/
theorem exists_outcome_near (N : ℕ) (hN : 0 < N) (φ : ℝ) :
    ∃ (y : Fin N) (q : ℤ),
      |φ - ((y.val : ℝ) / N + (q : ℝ))| ≤ 1 / (2 * N)
        ∧ 4 / Real.pi ^ 2 ≤ ‖applyGate (iqftMatrix N) (phaseState N φ) y‖ ^ 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  obtain ⟨j, hj⟩ := exists_int_near N hN φ
  have h0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j (by omega)
  have h1 : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j hNZ
  have hlt : (j % (N : ℤ)).toNat < N := by omega
  have hval : (((⟨(j % (N : ℤ)).toNat, hlt⟩ : Fin N) : ℕ) : ℝ)
      = ((j % (N : ℤ) : ℤ) : ℝ) := by
    simp only [Fin.val_mk]
    exact_mod_cast Int.toNat_of_nonneg h0
  have hdiv : ((N : ℤ) : ℝ) * ((j / (N : ℤ) : ℤ) : ℝ) + ((j % (N : ℤ) : ℤ) : ℝ)
      = (j : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.ediv_add_emod j (N : ℤ))
  have hshift : φ - (((⟨(j % (N : ℤ)).toNat, hlt⟩ : Fin N) : ℕ) : ℝ) / N
      = (φ - (j : ℝ) / N) + ((j / (N : ℤ) : ℤ) : ℝ) := by
    rw [hval]
    field_simp
    push_cast at hdiv ⊢
    linarith [hdiv]
  refine ⟨⟨(j % (N : ℤ)).toNat, hlt⟩, j / (N : ℤ), ?_, ?_⟩
  · -- the detuning is exactly `φ − j/N`, which `exists_int_near` bounded
    have hre : φ - ((((⟨(j % (N : ℤ)).toNat, hlt⟩ : Fin N) : ℕ) : ℝ) / N
          + ((j / (N : ℤ) : ℤ) : ℝ))
        = φ - (j : ℝ) / N := by
      rw [← sub_sub, hshift]; ring
    rw [hre]
    exact hj
  · rw [iqft_amplitude N (by omega) φ, hshift, dirichletSum_int_add, norm_mul, mul_pow,
      norm_inv, show ‖((N : ℕ) : ℂ)‖ = (N : ℝ) from by simp,
      show ((N : ℝ)⁻¹) ^ 2 * ‖dirichletSum N (φ - (j : ℝ) / N)‖ ^ 2
        = ‖dirichletSum N (φ - (j : ℝ) / N)‖ ^ 2 / (N : ℝ) ^ 2 from by
        field_simp]
    exact four_div_pi_sq_le_prob hN hj

/-- The probability bound alone, without the detuning witness. -/
theorem exists_outcome_prob_ge (N : ℕ) (hN : 0 < N) (φ : ℝ) :
    ∃ y : Fin N,
      4 / Real.pi ^ 2 ≤ ‖applyGate (iqftMatrix N) (phaseState N φ) y‖ ^ 2 := by
  obtain ⟨y, _, _, h⟩ := exists_outcome_near N hN φ
  exact ⟨y, h⟩

end HHL
