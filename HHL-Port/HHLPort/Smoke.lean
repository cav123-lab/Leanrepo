/-
  HHLPort.Smoke
  -------------
  Setup check. Build this BEFORE porting anything:

      lake build HHLPort.Smoke

  It verifies four things, in increasing order of what they'd cost to discover
  later:

    1. the v4.31 module syntax (`module`, `public import`, `@[expose]`) is right;
    2. `QuantumAlg.Core` is reachable;
    3. the API names `PORT_PLAN.md` assumes actually exist and have the shapes
       claimed;
    4. `tensor_applyVec_tensor` — their version of our `applyGate_kronGate` —
       really is a drop-in replacement.

  If (4) fails, the port is materially harder than planned, because that lemma
  is what lets register-local reasoning lift to the joint register.
-/

module

public import QuantumAlg.Core

@[expose] public section

namespace HHLPortSmoke

open QuantumAlg

variable {m n : ℕ}

/-- Coordinates of an operator action. Replaces the private `coord'` helper that
    the source project hand-rolled in four separate files. -/
example (A : HilbertOperator (Qubits n)) (ψ : StateVector (Qubits n))
    (i : Fin (2 ^ n)) :
    HilbertOperator.applyVec A ψ i = ∑ j, A i j * ψ j := by
  simp

/-- Basis kets. -/
example (x i : Fin (2 ^ n)) :
    (PureState.ket x : PureState (Qubits n)) i = if i = x then 1 else 0 := by
  simp

/-- Linearity of the action over finite sums — our `applyGate_sum`. -/
example (A : HilbertOperator (Qubits n)) (f : Fin (2 ^ n) → StateVector (Qubits n)) :
    HilbertOperator.applyVec A (∑ i, f i) = ∑ i, HilbertOperator.applyVec A (f i) :=
  HilbertOperator.applyVec_sum A f

/-- Linearity in the operator — our `applyGate_sum_matrix`. -/
example (f : Fin (2 ^ n) → HilbertOperator (Qubits n)) (ψ : StateVector (Qubits n)) :
    HilbertOperator.applyVec (∑ i, f i) ψ = ∑ i, HilbertOperator.applyVec (f i) ψ :=
  HilbertOperator.sum_applyVec f ψ

/-- **The one that matters**: a tensor operator acts factor by factor.
    This is `applyGate_kronGate` from the source project. -/
example (G : HilbertOperator (Qubits m)) (K : HilbertOperator (Qubits n))
    (ψ : StateVector (Qubits m)) (φ : StateVector (Qubits n)) :
    HilbertOperator.applyVec (HilbertOperator.tensor G K) (StateVector.tensor ψ φ)
      = StateVector.tensor (HilbertOperator.applyVec G ψ)
          (HilbertOperator.applyVec K φ) :=
  HilbertOperator.tensor_applyVec_tensor G K ψ φ

/-- Tensor of unitaries is unitary — our `kronGate_unitary`. -/
example {G : HilbertOperator (Qubits m)} {K : HilbertOperator (Qubits n)}
    (hG : G ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    HilbertOperator.tensor G K ∈ Matrix.unitaryGroup (Fin (2 ^ (m + n))) ℂ :=
  HilbertOperator.tensor_mem_unitaryGroup hG hK

/-- Permutation gates — replaces all of the source's `PermGate.lean` gate layer.

    ⚠ **Porting lesson.** Writing `Fin (2 ^ n)` here instead of
    `(Qubits n).Index` makes `PureState.ket` un-inferable: `ket` is
    register-polymorphic, and the two types are defeq but do not *determine* the
    `Register`. Prefer `R.Index` in signatures throughout the port. -/
example (sigma : Equiv.Perm (Qubits n).Index) (x : (Qubits n).Index) :
    (Gate.ofPerm sigma).apply (PureState.ket x) = PureState.ket (sigma⁻¹ x) :=
  Gate.ofPerm_apply_ket sigma x

end HHLPortSmoke
