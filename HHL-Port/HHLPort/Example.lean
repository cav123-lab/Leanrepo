/-
  HHLPort.Example
  ---------------
  **Concrete validation.** Everything else in this development is stated for
  general `A`, `N`, `δ`. A definition can be self-consistent and still describe
  the wrong object, so this file pins several of them to actual numbers and
  checks them two independent ways where possible.

  Source: `HHL-Lean/HHL/Example.lean` and `QSVT-Lean/QSVT/Example.lean`, added
  after an audit found five axioms that were satisfiable by trivial witnesses
  while the build was green.
-/

module

public import HHLPort.Pipeline
-- `Pipeline` does not import `Approx`; the Dirichlet results live there.
public import HHLPort.Approx
public import HHLPort.Ladder
public import HHLPort.BitPerm

@[expose] public section

namespace HHLPort

open QuantumAlg

/-! ### The chord identity, checked at `θ = π`

    `e^{iπ} = −1`, so the chord is `|−2|² = 4`; the formula gives
    `4 sin²(π/2) = 4`. Two routes, same number. -/

example : ‖Complex.exp ((Real.pi : ℂ) * Complex.I) - 1‖ ^ 2 = 4 := by
  rw [normSq_exp_sub_one]
  simp

/-- The same value the other way: `e^{iπ} − 1 = −2` directly. -/
example : Complex.exp ((Real.pi : ℂ) * Complex.I) - 1 = -2 := by
  rw [Complex.exp_mul_I]
  simp
  norm_num

/-! ### The Dirichlet kernel at zero detuning

    With `δ = 0` every term is `1`, so the sum is `N` — the exact-QPE case,
    where all amplitude lands on one outcome. -/

example (N : ℕ) : dirichletSum N 0 = (N : ℂ) := by
  simp [dirichletSum, stepPhase]

/-! ### The `4/π²` bound on a concrete instance

    `N = 4`, `δ = 0`: the bound must hold, and here the true probability is `1`. -/

example : 4 / Real.pi ^ 2 ≤ ‖dirichletSum 4 0‖ ^ 2 / (4 : ℝ) ^ 2 :=
  four_div_pi_sq_le_prob (by norm_num) (by norm_num)

/-- At zero detuning the probability is exactly `1`, so the `4/π² ≈ 0.405`
    bound is satisfied with room to spare — a sanity check that the bound is
    not accidentally vacuous or inverted. -/
example : ‖dirichletSum 4 0‖ ^ 2 / (4 : ℝ) ^ 2 = 1 := by
  rw [show dirichletSum 4 0 = ((4 : ℕ) : ℂ) from by simp [dirichletSum, stepPhase]]
  norm_num

/-! ### The ancilla rotation at `λ = 2`

    `√(1 − 1/4)|0⟩ + (1/2)|1⟩ = (√3/2)|0⟩ + (1/2)|1⟩`. The `|1⟩` amplitude is
    `1/λ`, which is what post-selection uses to apply `A⁻¹`. -/

example : ‖ancillaRot 2‖ = 1 :=
  ancillaRot_normalized (by norm_num)

example : ancillaRot 2 (1 : (Qubits 1).Index) = ((1 / 2 : ℝ) : ℂ) := by
  simp

example : ancillaRot 2 (0 : (Qubits 1).Index)
    = ((Real.sqrt (1 - 1 / 2 ^ 2) : ℝ) : ℂ) := by
  simp

/-! ### A concrete Hermitian system operator

    `A = diag(1, 2)` on one qubit. Hermitian, and its eigenvalues are visible. -/

/-- A concrete `2 × 2` Hermitian operator. -/
def exA : HilbertOperator (Qubits 1) := !![1, 0; 0, 2]

theorem exA_isHermitian : exA.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exA, Matrix.conjTranspose_apply]

/-! ### The clock scale is uniform

    `c = 2^m t / 2π` does not mention `j`. That is the whole reason the encoded
    eigenvalues `λ̃ⱼ = c·λⱼ` can be used in place of `λⱼ`: the scale factors out
    of the eigenbasis sum and cancels against the normalization.

    Checked here at `m = 3`, `t = 2π`: `c = 8`. -/

example : ((2 : ℝ) ^ 3 * (2 * Real.pi)) / (2 * Real.pi) = 8 := by
  have : (2 : ℝ) * Real.pi ≠ 0 := by
    have := Real.pi_ne_zero; positivity
  field_simp
  norm_num

/-! ### Non-vacuity of the ladder theorem

    `ladder_produces_phaseState` is stated under the hypothesis
    `U|u⟩ = e^{2πiφ}|u⟩`. **A theorem whose hypothesis nothing satisfies says
    nothing** — this is failure mode #1, and it is what made v1 of
    `inverseQPE_inverts` worthless. So the hypothesis is discharged here on a
    concrete witness, and at a phase that is not the degenerate `φ = 0`. -/

/-- `e^{2πi·(1/2)} = e^{iπ} = −1`. -/
theorem exp_half_turn :
    Complex.exp (2 * Real.pi * (1 / 2 : ℝ) * Complex.I) = -1 := by
  rw [show ((2 : ℂ) * Real.pi * ((1 / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) by push_cast; ring]
  rw [Complex.exp_mul_I]
  simp

/-- **The ladder hypothesis is satisfiable, non-degenerately**: `Z|1⟩ = −|1⟩`,
    so `Z` with eigenstate `|1⟩` realizes phase `φ = 1/2`. -/
theorem Z_ket1_eigen :
    (Gate.Z).applyVec ((PureState.ket1 : PureState (Qubits 1)) : StateVector (Qubits 1))
      = Complex.exp (2 * Real.pi * (1 / 2 : ℝ) * Complex.I)
          • ((PureState.ket1 : PureState (Qubits 1)) : StateVector (Qubits 1)) := by
  rw [Gate.Z_applyVec_ket1, exp_half_turn, neg_one_smul]

/-- So the ladder theorem applies to a real instance. -/
example (t : ℕ) :
    (ctrlPowOp Gate.Z t).applyVec
        ((clockHadamard 1 t).applyVec
          (StateVector.tensor
            ((PureState.ket (0 : Fin (2 ^ t)) : PureState (Qubits t))
              : StateVector (Qubits t))
            ((PureState.ket1 : PureState (Qubits 1)) : StateVector (Qubits 1))))
      = StateVector.tensor (phaseState t (1 / 2 : ℝ))
          ((PureState.ket1 : PureState (Qubits 1)) : StateVector (Qubits 1)) :=
  ladder_produces_phaseState Gate.Z t PureState.ket1 (1 / 2 : ℝ) Z_ket1_eigen

/-! ### And the ladder is not a no-op

    If `ctrlPowOp` were the identity the theorem would still typecheck but would
    say only that Hadamards make a uniform state. At `φ = 1/2` the output has
    alternating signs, so it is *not* the uniform state — the controlled-power
    stage demonstrably contributed. -/

example : phaseState 1 (1 / 2 : ℝ) (1 : Fin (2 ^ 1)) = -invSqrtN 1 := by
  rw [phaseState_apply]
  rw [show ((2 : ℂ) * Real.pi * ((1 / 2 : ℝ) : ℂ) * ((1 : Fin (2 ^ 1)) : ℕ))
      = (Real.pi : ℂ) by norm_num; ring]
  rw [Complex.exp_mul_I]
  simp

example : WalshHadamard.uniformStateVec 1 (1 : Fin (2 ^ 1))
    = WalshHadamard.invSqrtCard 1 := rfl

/-! ### The ladder rungs are genuinely different

    `ladderOp_eq_ctrlPowOp` would still typecheck if `ctrlBitOp` ignored its `s`
    argument: the "decomposition" would then be a product of `t` *identical*
    factors and would say nothing about a ladder. Same check as above, applied
    to the decomposition rather than to the main theorem. -/

/-- At clock value `1`, rung `0` contributes exponent `2⁰ = 1`. -/
example : (if (1 : Fin (2 ^ 2)).val.testBit 0 then 2 ^ 0 else 0) = 1 := by decide

/-- At the *same* clock value, rung `1` contributes `0`. So the two rungs apply
    different powers of `U`, and `ctrlBitOp` really does depend on `s`. -/
example : (if (1 : Fin (2 ^ 2)).val.testBit 1 then 2 ^ 1 else 0) = 0 := by decide

/-- And the rung exponents reconstruct the clock value rather than collapsing:
    at `k = 3` the rungs contribute `1` and `2`, summing to `3`. -/
example :
    ∑ s : Fin 2, (if (3 : Fin (2 ^ 2)).val.testBit s.val then 2 ^ s.val else 0) = 3 := by
  rw [Fin.sum_univ_two]
  decide

/-- The general lemma instantiates at that point. -/
example :
    ∑ s : Fin 2, (if (3 : Fin (2 ^ 2)).val.testBit s.val then 2 ^ s.val else 0)
      = (3 : Fin (2 ^ 2)).val :=
  sum_testBit_eq 2 3

/-! ### The qubit permutation actually permutes

    `bitPermGate` would satisfy all its lemmas if `bitPermFun` were the identity.
    Swapping the two qubits of a 2-qubit register sends `|01⟩` to `|10⟩`, i.e.
    label `1` to label `2`. -/

example : bitPermFun 2 (Equiv.swap 0 1) 1 = 2 := by decide

/-- …and swapping twice is the identity, as an `Equiv` should be. -/
example : bitPermFun 2 (Equiv.swap 0 1) (bitPermFun 2 (Equiv.swap 0 1) 1) = 1 := by
  decide

end HHLPort
