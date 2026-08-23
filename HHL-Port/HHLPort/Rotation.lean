/-
  HHLPort.Rotation
  ----------------
  The ancilla rotation (Eq. 22): conditioned on the clock holding `λ̃`, the
  ancilla is rotated so its `|1⟩` amplitude is `1/λ̃`. Post-selecting on `|1⟩`
  is what applies `A⁻¹`.

  Source: `HHL-Lean/HHL/Rotation.lean`.
-/

module

public import HHLPort.Algorithm

@[expose] public section

namespace HHLPort

open QuantumAlg

/-- **Ancilla rotation** (Eq. 22): `√(1 − 1/λ²)|0⟩ + (1/λ)|1⟩`.

    The `|1⟩` amplitude is `1/λ`, so post-selecting the ancilla on `|1⟩`
    multiplies each eigen-branch by `1/λⱼ` — i.e. applies `A⁻¹`. -/
noncomputable def ancillaRot (lam : ℝ) : StateVector (Qubits 1) :=
  ((Real.sqrt (1 - 1 / lam ^ 2) : ℝ) : ℂ) •
      (PureState.ket (0 : (Qubits 1).Index) : StateVector (Qubits 1))
    + (((1 / lam : ℝ)) : ℂ) •
      (PureState.ket (1 : (Qubits 1).Index) : StateVector (Qubits 1))

@[simp]
theorem ancillaRot_apply_zero (lam : ℝ) :
    ancillaRot lam (0 : (Qubits 1).Index) = ((Real.sqrt (1 - 1 / lam ^ 2) : ℝ) : ℂ) := by
  simp [ancillaRot]

@[simp]
theorem ancillaRot_apply_one (lam : ℝ) :
    ancillaRot lam (1 : (Qubits 1).Index) = (((1 / lam : ℝ)) : ℂ) := by
  simp [ancillaRot]

/-- **The rotated ancilla is a unit state**, provided `1 ≤ |λ|` — which is
    exactly the condition that `1/λ` is a legal amplitude.

    `‖·‖² = (1 − 1/λ²) + 1/λ² = 1`. -/
theorem ancillaRot_normalized {lam : ℝ} (hlam : 1 ≤ |lam|) :
    ‖ancillaRot lam‖ = 1 := by
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h] at hlam; simp at hlam; linarith
  have hsq : 1 ≤ lam ^ 2 := by
    rw [← sq_abs]; nlinarith [hlam, abs_nonneg lam]
  have hnn : (0 : ℝ) ≤ 1 - 1 / lam ^ 2 := by
    have : 1 / lam ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hsq
    linarith
  rw [EuclideanSpace.norm_eq]
  rw [show (∑ i : (Qubits 1).Index, ‖ancillaRot lam i‖ ^ 2)
      = ‖ancillaRot lam 0‖ ^ 2 + ‖ancillaRot lam 1‖ ^ 2 from Fin.sum_univ_two _]
  rw [ancillaRot_apply_zero, ancillaRot_apply_one]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt hnn]
  rw [show (1 - 1 / lam ^ 2) + (1 / lam) ^ 2 = 1 by
    field_simp; ring]
  exact Real.sqrt_one

end HHLPort
