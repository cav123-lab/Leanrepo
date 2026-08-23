/-
  HHLPort.Pipeline
  ----------------
  The joint register, the staged states, ancilla post-selection, uncomputation,
  and the HHL correctness capstone.

  Source: `HHL-Lean/HHL/Algorithm.lean`.

  ## Two design changes forced by their `Core`

  1. **Ancilla first.** The source orders the joint register as
     `(b ⊗ clock) ⊗ ancilla`. Their `StateVector.probQubit0` gives the marginal
     of the *first* qubit of `Qubits (1 + n)`, so this uses
     `ancilla ⊗ (system ⊗ clock)` and post-selection is theirs, not ours.

  2. **Uncomputation is free.** The source built a `Sem.Circuit` list-of-gates
     semantics with `dagger` in order to state it. Their `Circuit.inverse` has
     matrix `body.matrix.conjTranspose`, and `Gate.conjTranspose_applyVec_applyVec`
     is already proved — so `inverseQPE_inverts` is a two-line corollary rather
     than a module.
-/

module

public import HHLPort.Rotation
public import QuantumAlg.Core.Circuit

@[expose] public section

namespace HHLPort

open QuantumAlg

variable {n m : ℕ}

/-! ### The joint register -/

/-- Joint state `|a⟩ ⊗ |u⟩ ⊗ |c⟩`: ancilla, system, clock. Ancilla first so
    their `probQubit0` applies to post-selection directly. -/
noncomputable def jointState (a : StateVector (Qubits 1))
    (u : StateVector (Qubits n)) (c : StateVector (Qubits m)) :
    StateVector (Qubits (1 + (n + m))) :=
  StateVector.tensor a (StateVector.tensor u c)

theorem jointState_smul (z : ℂ) (a : StateVector (Qubits 1))
    (u : StateVector (Qubits n)) (c : StateVector (Qubits m)) :
    jointState a (z • u) c = z • jointState a u c := by
  rw [jointState, jointState, StateVector.smul_tensor, StateVector.tensor_smul]

theorem jointState_add (a : StateVector (Qubits 1))
    (u v : StateVector (Qubits n)) (c : StateVector (Qubits m)) :
    jointState a (u + v) c = jointState a u c + jointState a v c := by
  rw [jointState, jointState, jointState, StateVector.add_tensor,
    StateVector.tensor_add]

/-- Assembling a joint state is linear in the system register, over sums. -/
theorem jointState_sum {ι : Type} [Fintype ι] (a : StateVector (Qubits 1))
    (f : ι → StateVector (Qubits n)) (c : StateVector (Qubits m)) :
    jointState a (∑ i, f i) c = ∑ i, jointState a (f i) c := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, jointState, StateVector.zero_tensor,
      StateVector.tensor_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, jointState_add, ih]

/-! ### Uncomputation — a corollary of their circuit inverse -/

/-- **Running a circuit backwards undoes it.** The source needed a bespoke
    list-of-gates semantics with `dagger` to state this; here it follows from
    `Circuit.inverse` and `Gate.conjTranspose_applyVec_applyVec`. -/
theorem circuit_inverse_undoes {R : Register} (C : Circuit R) (psi : StateVector R) :
    (Circuit.inverse C).apply (C.apply psi) = psi := by
  change (Circuit.inverse C).matrix.applyVec (C.matrix.applyVec psi) = psi
  exact Gate.conjTranspose_applyVec_applyVec C.matrix psi

/-- If a circuit carries `ψ` to `φ`, its inverse carries `φ` back to `ψ`. -/
theorem circuit_inverse_maps_back {R : Register} (C : Circuit R)
    {psi phi : StateVector R} (h : C.apply psi = phi) :
    (Circuit.inverse C).apply phi = psi := by
  rw [← h]; exact circuit_inverse_undoes C psi

/-! ### The staged states -/

namespace HHLData

noncomputable section

variable (D : HHLData n)

/-- **Ψ₉** (Eq. 28): the disentangled final state
    `|1⟩ ⊗ (x/‖x‖) ⊗ |0…0⟩` — solution in the b-register, clock reset,
    ancilla `|1⟩`. -/
def psi9 : StateVector (Qubits (1 + (n + D.clockQubits))) :=
  jointState (PureState.ket (1 : (Qubits 1).Index)) D.normalizedSolution
    (PureState.ket (0 : (Qubits D.clockQubits).Index))

/-- **Ψ₆** (Eq. 23): the state conditioned on measuring the ancilla `|1⟩`,
    renormalized — `(1/𝒩) Σⱼ (bⱼ/λ̃ⱼ)|1⟩|uⱼ⟩|λ̃ⱼ⟩`. -/
def psi6 : StateVector (Qubits (1 + (n + D.clockQubits))) :=
  ∑ j, (((D.psi6Norm : ℝ) : ℂ)⁻¹ * (D.toLSP.bCoeff j / (((D.enc j).val : ℂ))))
    • jointState (PureState.ket (1 : (Qubits 1).Index)) (D.toLSP.eigenvector j)
        (PureState.ket (D.enc j))

/-- **Ψ₉ in eigen-branch form.** The b-register of the final state expands over
    the eigenbasis with exactly the coefficients appearing in `Ψ₆`.

    This is `normalizedSolution_eq` lifted to the joint register, and it is the
    content of HHL correctness: the disentangled output carries the *same*
    amplitudes that post-selection produced, so the clock can be uncomputed
    without disturbing the solution. -/
theorem psi9_eq_branchSum (hlam : ∀ j, D.toLSP.eigenvalue j ≠ 0) :
    D.psi9 = ∑ j, (((D.psi6Norm : ℝ) : ℂ)⁻¹
        * (D.toLSP.bCoeff j / (((D.enc j).val : ℂ))))
      • jointState (PureState.ket (1 : (Qubits 1).Index)) (D.toLSP.eigenvector j)
          (PureState.ket (0 : (Qubits D.clockQubits).Index)) := by
  rw [psi9, D.normalizedSolution_eq hlam, jointState_sum]
  exact Finset.sum_congr rfl (fun j _ => jointState_smul _ _ _ _)

/-- **HHL CORRECTNESS — for the exact-encoding case.**

    ## Scope, stated here and not only at `HHLData.henc`

    `D : HHLData` carries the field

        henc : ∀ j, (enc j).val = 2^m · λⱼ · t / 2π

    i.e. **every scaled eigenvalue is exactly representable as a clock-register
    integer**. That is a real restriction on the input, not a normalisation: it
    is what makes the inverse QFT return `|λ̃ⱼ⟩` on the nose rather than a
    superposition peaked near it, and hence what makes the statement below an
    *equation* rather than an error bound.

    Drop it and everything changes shape: `Ψ₆` gains a sum over clock outcomes,
    the rotation is conditioned on the measured `k` rather than on `λ̃ⱼ` (so the
    branch amplitude is `1/k`, not `1/λⱼ`), and the conclusion becomes
    `‖x/‖x‖ − output‖ ≤ ε`. The approximate analysis is **not** covered here.
    `HHLPort.Approx` and `HHLPort.ApproxBridge` prove the `4/π²` success bound
    that such an analysis would rest on, but nothing connects them to this
    theorem.

    ## What is proved

    Assume a circuit `C` carries the disentangled `Ψ₉` to the post-selected
    `Ψ₆`. Then:

    1. running `C` backwards recovers `Ψ₉` exactly (uncomputation), and
    2. `Ψ₉`'s b-register is `x/‖x‖`, the normalized solution of `Ax = b`,
       expanded over the eigenbasis with the post-selection amplitudes.

    (1) is unconditional — it needs only unitarity. (2) is where the algorithm
    is actually *correct*: the circuit computes with the encoded `λ̃ⱼ`, and the
    clock scale `c = 2^m t/2π` cancels because it does not depend on `j`.

    ## On the hypothesis `hC`

    `hC` is an assumption about the circuit, not a theorem. It is close to being
    discharged: `HHLPort.QPEForward.qpe_forward_exact` proves the phase-estimation
    stage, `HHLPort.RotGate.rotOp` supplies the rotation as an actual unitary, and
    `psi9_eq_branchSum` plus `jointState_sum` reduce `hC` to applying the former
    branchwise. What blocks it is register ordering — `jointState` is
    `a ⊗ (u ⊗ c)` (system before clock) while `ctrlPowOp` puts the control
    register first. See `CORRECTNESS_AUDIT.md`. -/
theorem hhl_correct (hlam : ∀ j, D.toLSP.eigenvalue j ≠ 0)
    (C : Circuit (Qubits (1 + (n + D.clockQubits))))
    (hC : C.apply D.psi9 = D.psi6) :
    (Circuit.inverse C).apply D.psi6 = D.psi9
      ∧ D.psi9 = ∑ j, (((D.psi6Norm : ℝ) : ℂ)⁻¹
            * (D.toLSP.bCoeff j / (((D.enc j).val : ℂ))))
          • jointState (PureState.ket (1 : (Qubits 1).Index)) (D.toLSP.eigenvector j)
              (PureState.ket (0 : (Qubits D.clockQubits).Index)) :=
  ⟨circuit_inverse_maps_back C hC, D.psi9_eq_branchSum hlam⟩

end

end HHLData

end HHLPort
