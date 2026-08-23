/-
  HHLPort.RotGate
  ---------------
  **Shrinking `hC` further: the ancilla rotation as a gate.**

  `Rotation.lean` gives the rotated ancilla *state* `ancillaRot λ`. To remove the
  rotation layer from the `hC` hypothesis it has to be a *unitary* that produces
  that state from `|0⟩` — otherwise there is no circuit to speak of.

  It is the real rotation

      [ c  −s ]        c = √(1 − 1/λ²),  s = 1/λ
      [ s   c ]

  unitary because `c² + s² = (1 − 1/λ²) + 1/λ² = 1`, which needs `1 ≤ |λ|` —
  exactly the condition making `1/λ` a legal amplitude, and the same hypothesis
  `ancillaRot_normalized` already carries.

  Next step after this: condition it on the clock register via `blockOp`
  (`Ladder.lean`), giving the controlled rotation that `hC` currently assumes.
-/

module

public import HHLPort.Rotation

@[expose] public section

namespace HHLPort

open QuantumAlg

/-- The single-qubit rotation taking `|0⟩` to `ancillaRot λ`. -/
noncomputable def rotOp (lam : ℝ) : HilbertOperator (Qubits 1) :=
  !![((Real.sqrt (1 - lam⁻¹ ^ 2) : ℝ) : ℂ), (-((lam⁻¹ : ℝ)) : ℂ);
     (((lam⁻¹ : ℝ)) : ℂ), ((Real.sqrt (1 - lam⁻¹ ^ 2) : ℝ) : ℂ)]

/-- The square root's argument is non-negative exactly when `1 ≤ |λ|`. -/
theorem rot_arg_nonneg {lam : ℝ} (hlam : 1 ≤ |lam|) :
    (0 : ℝ) ≤ 1 - lam⁻¹ ^ 2 := by
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h] at hlam; simp at hlam; linarith
  have hsq : 1 ≤ lam ^ 2 := by
    rw [← sq_abs]; nlinarith [hlam, abs_nonneg lam]
  have h1 : lam⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, inv_le_one₀ (by positivity)]
    exact hsq
  linarith

/-- `c² + s² = 1`, the identity behind unitarity. -/
theorem rot_sq_add_sq {lam : ℝ} (hlam : 1 ≤ |lam|) :
    (Real.sqrt (1 - lam⁻¹ ^ 2)) ^ 2 + lam⁻¹ ^ 2 = 1 := by
  rw [Real.sq_sqrt (rot_arg_nonneg hlam)]
  ring

/-- **The rotation is unitary**, given `1 ≤ |λ|`. -/
theorem rotOp_mem_unitaryGroup {lam : ℝ} (hlam : 1 ≤ |lam|) :
    rotOp lam ∈ Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ := by
  -- Replace the square root by its square outright; then it is pure algebra.
  have hsq : ((Real.sqrt (1 - lam⁻¹ ^ 2) : ℝ) : ℂ) ^ 2
      = 1 - ((lam : ℂ))⁻¹ ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (rot_arg_nonneg hlam)]
    push_cast
    ring
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotOp, Matrix.mul_apply, Fin.sum_univ_two] <;>
    push_cast <;>
    ring_nf <;>
    linear_combination hsq

/-- **The rotation produces the rotated ancilla from `|0⟩`.** -/
theorem rotOp_applyVec_ket0 (lam : ℝ) :
    (rotOp lam).applyVec
        ((PureState.ket (0 : (Qubits 1).Index) : PureState (Qubits 1))
          : StateVector (Qubits 1))
      = ancillaRot lam := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;>
    simp [rotOp, HilbertOperator.applyVec_apply, PureState.ket_apply,
      ancillaRot, one_div, inv_pow]

end HHLPort
