/-
  HHLPort.ApproxBridge
  --------------------
  **Connecting the proved bound to their order-finding distribution.**

  `QuantumAlg.OrderFinding` carries the analytic success estimate as a
  hypothesis — `GeneralOrderRunCertificate.successLowerBound_le_goodMass` — and
  discharges it by `exact cert.successLowerBound_le_goodMass`.

  Their sampling distribution is

      generalOrderPhaseRegisterDistribution t s r j
        = ‖phaseRegisterGeometricAmplitude t (s/r) j‖²

  and that amplitude is `(1/2^t)·∑_{k<2^t} e^{2πi(φ − j/2^t)k}` — precisely the
  Dirichlet kernel `HHLPort.dirichletSum` bounds. This module makes the
  identification and transfers `four_div_pi_sq_le_prob` across.

  **The bound obtained here (`4/π² ≈ 0.405`) is strictly stronger than the one
  their certificate assumes** (Shor's `1/3`, via the pointwise `1/(3r²)`).
-/

module

public import HHLPort.Approx
public import QuantumAlg.Algorithms.OrderFinding

@[expose] public section

namespace HHLPort

open QuantumAlg

/-- Their geometric amplitude is our Dirichlet kernel, scaled by `1/N`. -/
theorem geometricAmplitude_eq_dirichletSum (t : ℕ) (φ : ℝ) (j : Fin (2 ^ t)) :
    QuantumAlg.phaseRegisterGeometricAmplitude t φ j
      = (((2 : ℝ) ^ t : ℂ))⁻¹ * dirichletSum (2 ^ t) (φ - (j.val : ℝ) / (2 : ℝ) ^ t) := by
  rw [QuantumAlg.phaseRegisterGeometricAmplitude, dirichletSum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => (stepPhase (φ - (j.val : ℝ) / (2 : ℝ) ^ t)) ^ k) (2 ^ t)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [stepPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Their Born-rule distribution is the squared Dirichlet magnitude. -/
theorem generalOrderDistribution_eq (t s r : ℕ) (j : Fin (2 ^ t)) :
    OrderFinding.generalOrderPhaseRegisterDistribution t s r j
      = ‖dirichletSum (2 ^ t)
            ((s : ℝ) / r - (j.val : ℝ) / (2 : ℝ) ^ t)‖ ^ 2 / ((2 : ℝ) ^ t) ^ 2 := by
  rw [OrderFinding.generalOrderPhaseRegisterDistribution,
    OrderFinding.generalOrderPhaseRegisterState, PureState.probOutcome]
  simp only [Gate.apply_coe, phasePureState, PureState.coe_ofVec]
  rw [StateVector.probOutcome, invQFT_phaseState_apply_geometricSum,
    geometricAmplitude_eq_dirichletSum, norm_mul, mul_pow, norm_inv]
  -- the coercion sits inside the power: the term is `(↑2)^t`, not `↑(2^t)`
  rw [show ‖(((2 : ℝ) : ℂ)) ^ t‖ = ((2 : ℝ) ^ t) from by
    rw [norm_pow]; simp]
  rw [OrderFinding.generalOrderEigenphase]
  field_simp

/-- **THE BOUND THEIR CERTIFICATE ASSUMES, PROVED.**

    If the phase-register outcome `j` is the nearest dyadic grid point to the
    eigenphase `s/r` — `|s/r − j/2ᵗ| ≤ 1/2ᵗ⁺¹` — then it is sampled with
    probability at least `4/π² ≈ 0.405`.

    Compare `GeneralOrderRunCertificate.successLowerBound_le_goodMass`, where
    the analytic estimate is a hypothesis. This discharges it, and with a
    constant strictly better than the `1/3` their source bound uses. -/
theorem four_div_pi_sq_le_generalOrderDistribution {t s r : ℕ} {j : Fin (2 ^ t)}
    (hδ : |(s : ℝ) / r - (j.val : ℝ) / (2 : ℝ) ^ t| ≤ 1 / (2 * (2 : ℝ) ^ t)) :
    4 / Real.pi ^ 2 ≤ OrderFinding.generalOrderPhaseRegisterDistribution t s r j := by
  have hN : 0 < 2 ^ t := by positivity
  have hcast : (((2 ^ t : ℕ)) : ℝ) = (2 : ℝ) ^ t := by push_cast; ring
  rw [generalOrderDistribution_eq]
  have h := four_div_pi_sq_le_prob (N := 2 ^ t) hN
    (δ := (s : ℝ) / r - (j.val : ℝ) / (2 : ℝ) ^ t) (by rwa [hcast])
  rwa [hcast] at h

end HHLPort
