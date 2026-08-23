/-
  HHLPort.Addressing
  ------------------
  Connecting `QuantumAlg`'s `Gate.controlled` to the `blockOp` vocabulary that
  `HHLPort.Ladder` is written in.

  `Gate.controlled V` controls on the *first* qubit of `Qubits (1 + m)`. In
  block-diagonal terms that is exactly a one-qubit clock register whose block at
  `|0⟩` is the identity and whose block at `|1⟩` is `V`. Saying so is cast-free,
  and it is the step that turns `blockOp` from "a convenient abstraction we
  invented" into "the shape their own primitive already has".

  Placing such a gate at clock position `s` rather than the front additionally
  needs `HHLPort.BitPerm` (to move the qubit) and a register cast (because
  `1 + ((t-1) + n)` and `t + n` are equal but not definitionally so).
-/

module

public import HHLPort.Ladder
public import HHLPort.BitPerm

@[expose] public section

namespace HHLPort

open QuantumAlg

variable {m : ℕ}

/-! ### Their `controlled` is our `blockOp` on one clock qubit -/

/-- **`Gate.controlled V` is block-diagonal on its control qubit**, with blocks
    `1` and `V`.

    This is the bridge between `QuantumAlg`'s controlled-gate primitive and the
    `blockOp` construction the ladder is built from: `blockOp` is not a new
    notion, it is what `controlled` already does, generalized from one control
    qubit to `t`. -/
theorem controlled_eq_blockOp (V : Gate (Qubits m)) :
    (Gate.controlled V : HilbertOperator (Qubits (1 + m)))
      = blockOp 1 (fun b => if b = 1 then (V : HilbertOperator (Qubits m)) else 1) := by
  ext i j
  change Gate.controlledOp V i j = _
  rw [Gate.controlledOp, blockOp_apply]
  simp only [Matrix.add_apply, HilbertOperator.tensor_apply]
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 ^ 1), (prodEquiv.symm i).1 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (2 ^ 1), (prodEquiv.symm j).1 = b := ⟨_, rfl⟩
  rw [ha, hb]
  fin_cases a <;> fin_cases b <;>
    simp [Gate.proj0, Gate.proj1, Matrix.one_apply]

/-! ### Transporting a gate across a register-size identity

    `1 + ((t - 1) + n)` and `t + n` are equal as naturals but not definitionally,
    because `Nat.add` recurses on its second argument. Placing a controlled gate
    at a clock position therefore needs an explicit transport. -/

/-- Reindex a gate along `a = b`. -/
def castGate {a b : ℕ} (h : a = b) (G : Gate (Qubits a)) : Gate (Qubits b) :=
  Gate.ofUnitary
    ((G : HilbertOperator (Qubits a)).submatrix
      (finCongr (congrArg (2 ^ ·) h)).symm (finCongr (congrArg (2 ^ ·) h)).symm)
    (by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp G.unitary,
        Matrix.submatrix_one_equiv])

theorem castGate_apply {a b : ℕ} (h : a = b) (G : Gate (Qubits a))
    (i j : Fin (2 ^ b)) :
    (castGate h G : HilbertOperator (Qubits b)) i j
      = (G : HilbertOperator (Qubits a))
          ((finCongr (congrArg (2 ^ ·) h)).symm i)
          ((finCongr (congrArg (2 ^ ·) h)).symm j) := rfl

theorem castGate_rfl {a : ℕ} (G : Gate (Qubits a)) :
    castGate (rfl : a = a) G = G := by
  apply Gate.ext
  intro i j
  rfl

/-! ### The single-qubit case needs no addressing at all

    With one clock qubit the rung *is* their primitive, on the nose: no cast, no
    permutation. This is the sanity check that `ctrlBitOp` is the right notion
    rather than merely a self-consistent one — a definitional slip in the
    exponent or the bit test would show up right here. -/

theorem ctrlBitOp_one (U : Gate (Qubits m)) :
    ctrlBitOp U 1 (0 : Fin 1)
      = (Gate.controlled U : HilbertOperator (Qubits (1 + m))) := by
  rw [ctrlBitOp, controlled_eq_blockOp]
  congr 1
  funext k
  fin_cases k <;> simp

/-! ### Blocks that do not depend on the clock are just a tensor identity -/

theorem blockOp_const (t : ℕ) (V : HilbertOperator (Qubits m)) :
    blockOp t (fun _ => V) = HilbertOperator.tensor (1 : HilbertOperator (Qubits t)) V := by
  ext i j
  rw [blockOp_apply, HilbertOperator.tensor_apply, Matrix.one_apply]
  by_cases h : (prodEquiv.symm i).1 = (prodEquiv.symm j).1
  · rw [if_pos h, if_pos h, one_mul]
  · rw [if_neg h, if_neg h, zero_mul]

/-! ### `prodEquiv` against bit positions

    The library states `prodEquiv_testBit_left`/`_right` in the *forward*
    direction — the bits of an assembled label. Addressing needs the converse:
    the components of a label, read off from its bits. Both follow by rewriting
    `i` as `prodEquiv (prodEquiv.symm i)`, and together with `fin_ext_testBit`
    they let the tensor split be reasoned about entirely bitwise.

    Convention (theirs): the *first* factor is high, so for `Qubits (m + n)`
    the second component occupies bits `0 … n-1` and the first occupies bits
    `n … n+m-1`. -/

/-- The low component of a label carries its low bits. -/
theorem prodEquiv_symm_snd_testBit {m n : ℕ} (i : Fin (2 ^ (m + n))) (b : Fin n) :
    (prodEquiv.symm i).2.val.testBit b.val = i.val.testBit b.val := by
  conv_rhs => rw [← Equiv.apply_symm_apply (prodEquiv (m := m) (n := n)) i]
  exact (prodEquiv_testBit_right _ _ b).symm

/-- The high component of a label carries its high bits, shifted by `n`. -/
theorem prodEquiv_symm_fst_testBit {m n : ℕ} (i : Fin (2 ^ (m + n))) (b : Fin m) :
    (prodEquiv.symm i).1.val.testBit b.val = i.val.testBit (n + b.val) := by
  conv_rhs => rw [← Equiv.apply_symm_apply (prodEquiv (m := m) (n := n)) i]
  exact (prodEquiv_testBit_left _ _ b).symm

/-- Two labels have the same high component as soon as their high bits agree. -/
theorem prodEquiv_symm_fst_eq {m n : ℕ} {i i' : Fin (2 ^ (m + n))}
    (h : ∀ b : Fin m, i.val.testBit (n + b.val) = i'.val.testBit (n + b.val)) :
    (prodEquiv.symm i).1 = (prodEquiv.symm i').1 :=
  fin_ext_testBit fun b => by
    rw [prodEquiv_symm_fst_testBit, prodEquiv_symm_fst_testBit]; exact h b

/-- Two labels have the same low component as soon as their low bits agree. -/
theorem prodEquiv_symm_snd_eq {m n : ℕ} {i i' : Fin (2 ^ (m + n))}
    (h : ∀ b : Fin n, i.val.testBit b.val = i'.val.testBit b.val) :
    (prodEquiv.symm i).2 = (prodEquiv.symm i').2 :=
  fin_ext_testBit fun b => by
    rw [prodEquiv_symm_snd_testBit, prodEquiv_symm_snd_testBit]; exact h b

/-! ### A qubit permutation that fixes the low register acts only on the high one

    This is the fact that makes conjugation by `bitPermGate` usable for
    addressing: reordering clock qubits leaves the system register untouched. -/

/-- If `π` fixes every position below `n`, permuting by it does not move the low
    component of a label. -/
theorem bitPermFun_snd {m n : ℕ} (π : Equiv.Perm (Fin (m + n)))
    (hπ : ∀ b : Fin (m + n), b.val < n → (π b).val = b.val)
    (i : Fin (2 ^ (m + n))) :
    (prodEquiv.symm (bitPermFun (m + n) π i)).2 = (prodEquiv.symm i).2 :=
  prodEquiv_symm_snd_eq fun b => by
    have hb : (b.val : ℕ) < m + n := lt_of_lt_of_le b.isLt (Nat.le_add_left n m)
    have := bitPermFun_testBit (m + n) π i ⟨b.val, hb⟩
    rw [this, hπ ⟨b.val, hb⟩ b.isLt]

/-- If `π` acts on the positions `n + ·` as `ρ` does on `Fin m`, then permuting
    by `π` permutes the high component by `ρ`. Together with `bitPermFun_snd`
    this says: reordering clock qubits reorders the clock register and leaves
    the system register alone. -/
theorem bitPermFun_fst {m n : ℕ} (π : Equiv.Perm (Fin (m + n)))
    (ρ : Equiv.Perm (Fin m))
    (hπ : ∀ b : Fin m, ∀ hb : n + b.val < m + n,
      (π ⟨n + b.val, hb⟩).val = n + (ρ b).val)
    (i : Fin (2 ^ (m + n))) :
    (prodEquiv.symm (bitPermFun (m + n) π i)).1
      = bitPermFun m ρ ((prodEquiv.symm i).1) :=
  fin_ext_testBit fun b => by
    have hb : n + b.val < m + n := by omega
    -- stated explicitly: `n + ↑b` is a bare `Nat`, so the general
    -- `bitPermFun_testBit` pattern `(…).testBit ↑j` does not match it.
    have h1 : (bitPermFun (m + n) π i).val.testBit (n + b.val)
        = i.val.testBit (π ⟨n + b.val, hb⟩).val :=
      bitPermFun_testBit (m + n) π i ⟨n + b.val, hb⟩
    rw [prodEquiv_symm_fst_testBit, h1, hπ b hb, bitPermFun_testBit,
      prodEquiv_symm_fst_testBit]

end HHLPort
