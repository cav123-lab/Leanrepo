/-
  HHLPort.BitPerm
  ---------------
  **Qubit addressing** — the layer Lean-QuantumAlg does not have.

  Every gate in that library is assembled with `Gate.tensor` on *adjacent*
  registers, and `Gate.controlled` always controls the first qubit. So there is
  no way to say "apply this gate to qubits 3 and 7". That gap is why
  `HHLPort.Ladder` has to define its rungs semantically rather than deriving
  them from `Gate.controlled`, and it is very likely why the `Algorithms/` layer
  reaches for `Circuit.abstract` (whose matrix is the identity) instead of
  building circuits.

  This module supplies the missing primitive: a permutation of *qubit positions*
  induces a permutation of basis labels, hence a gate. Conjugating by it moves
  any qubit to the front, where `Gate.controlled` and `Gate.tensor` can reach it.

  Nothing here is quantum-specific — it is bit bookkeeping on `Fin (2 ^ N)` — but
  it is exactly what a circuit layer needs.
-/

module

public import QuantumAlg.Core.Circuit
-- `Fin.ofBits` and the `Nat.ofBits` lemmas are not reachable through QuantumAlg.
public import Batteries.Data.Fin.OfBits
public import Batteries.Data.Nat.Lemmas

@[expose] public section

namespace HHLPort

open QuantumAlg

/-! ### Basis labels are determined by their bits -/

/-- Two labels in `Fin (2 ^ N)` agree as soon as their first `N` bits do.
    Bits at index `≥ N` are false for both, since both are `< 2 ^ N`. -/
theorem fin_ext_testBit {N : ℕ} {a b : Fin (2 ^ N)}
    (h : ∀ j : Fin N, a.val.testBit j.val = b.val.testBit j.val) : a = b := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < N
  · exact h ⟨i, hi⟩
  · have hpow : (2 : ℕ) ^ N ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by norm_num) (Nat.not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hpow)]

/-! ### Permuting qubit positions -/

/-- Reindex the bits of a basis label: bit `j` of the result is bit `π j` of the
    input. -/
def bitPermFun (N : ℕ) (π : Equiv.Perm (Fin N)) (k : Fin (2 ^ N)) : Fin (2 ^ N) :=
  Fin.ofBits (fun j => k.val.testBit (π j).val)

theorem bitPermFun_testBit (N : ℕ) (π : Equiv.Perm (Fin N)) (k : Fin (2 ^ N))
    (j : Fin N) :
    (bitPermFun N π k).val.testBit j.val = k.val.testBit (π j).val := by
  rw [bitPermFun, Fin.val_ofBits, Nat.testBit_ofBits_lt _ _ j.isLt]

theorem bitPermFun_leftInv (N : ℕ) (π : Equiv.Perm (Fin N)) (k : Fin (2 ^ N)) :
    bitPermFun N π.symm (bitPermFun N π k) = k :=
  fin_ext_testBit fun j => by
    rw [bitPermFun_testBit, bitPermFun_testBit, Equiv.apply_symm_apply]

theorem bitPermFun_rightInv (N : ℕ) (π : Equiv.Perm (Fin N)) (k : Fin (2 ^ N)) :
    bitPermFun N π (bitPermFun N π.symm k) = k :=
  fin_ext_testBit fun j => by
    rw [bitPermFun_testBit, bitPermFun_testBit, Equiv.symm_apply_apply]

/-- **A permutation of qubit positions, as a permutation of basis labels.** -/
def bitPerm (N : ℕ) (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (2 ^ N)) where
  toFun := bitPermFun N π
  invFun := bitPermFun N π.symm
  left_inv := bitPermFun_leftInv N π
  right_inv := bitPermFun_rightInv N π

@[simp]
theorem bitPerm_apply (N : ℕ) (π : Equiv.Perm (Fin N)) (k : Fin (2 ^ N)) :
    bitPerm N π k = bitPermFun N π k := rfl

@[simp]
theorem bitPerm_symm (N : ℕ) (π : Equiv.Perm (Fin N)) :
    (bitPerm N π).symm = bitPerm N π.symm := rfl

theorem bitPerm_one (N : ℕ) : bitPerm N (Equiv.refl (Fin N)) = Equiv.refl _ :=
  Equiv.ext fun k =>
    fin_ext_testBit fun j => by rw [bitPerm_apply, bitPermFun_testBit]; rfl

/-! ### …and as a gate -/

/-- **The qubit-reordering gate.** Conjugating by this moves any chosen qubit to
    the front, where `Gate.controlled` and `Gate.tensor` can address it. -/
def bitPermGate (N : ℕ) (π : Equiv.Perm (Fin N)) : Gate (Qubits N) :=
  Gate.ofPerm (bitPerm N π)

theorem bitPermGate_applyVec (N : ℕ) (π : Equiv.Perm (Fin N))
    (psi : StateVector (Qubits N)) (i : Fin (2 ^ N)) :
    (bitPermGate N π).applyVec psi i = psi (bitPermFun N π i) :=
  Gate.ofPerm_applyVec _ psi i

theorem bitPermGate_apply_ket (N : ℕ) (π : Equiv.Perm (Fin N)) (x : Fin (2 ^ N)) :
    (bitPermGate N π).apply (PureState.ket (R := Qubits N) x)
      = PureState.ket (bitPermFun N π.symm x) := by
  rw [bitPermGate, Gate.ofPerm_apply_ket]
  rfl

theorem bitPermGate_mem_unitaryGroup (N : ℕ) (π : Equiv.Perm (Fin N)) :
    (bitPermGate N π : HilbertOperator (Qubits N))
      ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ :=
  (bitPermGate N π).unitary

end HHLPort
