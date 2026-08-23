/-
  HHLPort.Ladder
  --------------
  **The missing middle of QPE.**

  `QuantumAlg.Algorithms.QPE` proves the two ends of phase estimation:

  * `controlled_pow_kickback` — each control qubit picks up `e^{2πiφ2ˢ}`;
  * `invQFT_phaseState_*` / `qpe_readout` — the inverse QFT reads `phaseState`
    back as `|j⟩`.

  It does not connect them. Searching the library for a theorem of the form
  `_.applyVec _ = phaseState t φ` returns nothing: `phaseState` is a definition
  that appears only on the *input* side of `invQFT`. So nothing shows that
  running the ladder on `|0…0⟩ ⊗ |u⟩` actually produces it.

  This module supplies that step.

  ## Trust boundary — read this before citing the result

  The controlled-power stage is modelled here as one block-diagonal operator
  `ctrlPowOp U t : |k⟩ ⊗ |ψ⟩ ↦ |k⟩ ⊗ Uᵏ|ψ⟩`, which is the standard
  specification of the ladder and matches SQIR's `controlled_powers`.

  What is proved: `ctrlPowOp` is **unitary** (`ctrlPowOp_mem_unitaryGroup`, hence
  the gate `ctrlPow`), and the Hadamard layer followed by it sends
  `|0…0⟩ ⊗ |u⟩` to `phaseState t φ ⊗ |u⟩`.

  It is also **factored into rungs**: `ladderOp_eq_ctrlPowOp` proves

      ctrlPowOp U t = ((List.finRange t).map (ctrlBitOp U t)).prod

  where `ctrlBitOp U t s` is controlled on clock bit `s` alone. So the stage is
  an ordered product of `t` single-bit-controlled factors, and the exponents
  they contribute sum to `k` by `sum_testBit_eq`.

  What is **not** proved: that each rung `ctrlBitOp U t s` *is*
  `QuantumAlg.Gate.controlled (U ^ 2ˢ)` embedded at clock position `s`. That
  step needs register-addressing infrastructure — splitting `Qubits t` around
  position `s`, `prodEquiv` associativity, and conjugation by a permutation —
  which the library does not have: every gate there is built with
  `Gate.tensor` on *adjacent* registers, and `Gate.controlled` always controls
  on the first qubit. This is the one remaining gap, it is about register
  conventions rather than about phase estimation, and it is deliberately not
  assumed anywhere below.

  Note the asymmetry with the resource layer this replaces: `Circuit.abstract`
  attaches gate counts to the *identity matrix*, so a count there constrains
  nothing. `ctrlPow` carries its semantics, so any count later attached to it
  is a claim about an operator that provably does the right thing.

  ## Prior art — this is not a new theorem

  SQIR proved the whole chain gate-level in Coq, published in PNAS 2023
  (`examples/shor/QPEGeneral.v`, `QPE_semantics_full`, whose statement applies
  `uc_eval (QPE k n c)` directly to `k ⨂ ∣0⟩ ⊗ ψ`). Their `QPE_simplify` is
  this step. The contribution here is filling the gap **in Lean**, against
  Lean-QuantumAlg's own `phaseState`.
-/

module

public import QuantumAlg.Algorithms.QPE
public import QuantumAlg.Primitives.WalshHadamard

@[expose] public section

namespace HHLPort

open QuantumAlg

noncomputable section

variable {n t : ℕ}

/-! ### Clock-block-diagonal operators

    Every operator the ladder needs is block-diagonal in the clock register.
    Naming the pattern once means `blockOp_mul` is proved once, and both
    unitarity and the ladder factorization fall out of it. -/

/-- An operator block-diagonal in the clock register: on clock value `k` it acts
    on the system register as `f k`, and never moves clock amplitude. -/
def blockOp (t : ℕ) (f : Fin (2 ^ t) → HilbertOperator (Qubits n)) :
    HilbertOperator (Qubits (t + n)) :=
  Matrix.of fun i j =>
    if (prodEquiv.symm i).1 = (prodEquiv.symm j).1
    then f (prodEquiv.symm i).1 (prodEquiv.symm i).2 (prodEquiv.symm j).2
    else 0

theorem blockOp_apply (t : ℕ) (f : Fin (2 ^ t) → HilbertOperator (Qubits n))
    (i j : Fin (2 ^ (t + n))) :
    blockOp t f i j =
      if (prodEquiv.symm i).1 = (prodEquiv.symm j).1
      then f (prodEquiv.symm i).1 (prodEquiv.symm i).2 (prodEquiv.symm j).2
      else 0 := rfl

/-- Two joint indices agree iff both their clock and system components do. -/
theorem prodEquiv_symm_ext {t : ℕ} {y s : Fin (2 ^ (t + n))}
    (h1 : (prodEquiv.symm y).1 = (prodEquiv.symm s).1)
    (h2 : (prodEquiv.symm y).2 = (prodEquiv.symm s).2) : y = s :=
  prodEquiv.symm.injective (Prod.ext h1 h2)

/-- **Block-diagonal operators compose blockwise.** The one computation the rest
    of this file rests on. -/
theorem blockOp_mul (t : ℕ) (f g : Fin (2 ^ t) → HilbertOperator (Qubits n)) :
    blockOp t f * blockOp t g = blockOp t (fun k => f k * g k) := by
  classical
  ext i j
  rw [Matrix.mul_apply,
    ← Equiv.sum_comp (prodEquiv (m := t) (n := n))
      (fun l => blockOp t f i l * blockOp t g l j),
    Fintype.sum_prod_type]
  have hterm : ∀ (a : Fin (2 ^ t)) (b : Fin (2 ^ n)),
      blockOp t f i (prodEquiv (a, b)) * blockOp t g (prodEquiv (a, b)) j
        = (if (prodEquiv.symm i).1 = a then
             f (prodEquiv.symm i).1 (prodEquiv.symm i).2 b else 0)
          * (if a = (prodEquiv.symm j).1 then
             g a b (prodEquiv.symm j).2 else 0) := by
    intro a b
    rw [blockOp_apply, blockOp_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b)),
    blockOp_apply]
  by_cases hij : (prodEquiv.symm i).1 = (prodEquiv.symm j).1
  · rw [if_pos hij, Finset.sum_eq_single ((prodEquiv.symm i).1)]
    · rw [Finset.sum_congr rfl (fun b _ => by rw [if_pos rfl, if_pos hij]),
        Matrix.mul_apply]
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by rw [if_neg (fun h => ha h.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h : (prodEquiv.symm i).1 = a
    · have h' : ¬(a = (prodEquiv.symm j).1) := fun hc => hij (h.trans hc)
      rw [if_neg h', mul_zero]
    · rw [if_neg h, zero_mul]

theorem blockOp_one (t : ℕ) :
    blockOp t (fun _ => (1 : HilbertOperator (Qubits n))) = 1 := by
  ext i j
  rw [blockOp_apply]
  simp only [Matrix.one_apply]
  by_cases hij : (prodEquiv.symm i).1 = (prodEquiv.symm j).1
  · rw [if_pos hij]
    by_cases h2 : (prodEquiv.symm i).2 = (prodEquiv.symm j).2
    · rw [if_pos h2, if_pos (prodEquiv_symm_ext hij h2)]
    · rw [if_neg h2, if_neg (fun hc : i = j => h2 (by rw [hc]))]
  · rw [if_neg hij, if_neg (fun hc : i = j => hij (by rw [hc]))]

theorem star_blockOp (t : ℕ) (f : Fin (2 ^ t) → HilbertOperator (Qubits n)) :
    star (blockOp t f) = blockOp t (fun k => star (f k)) := by
  ext i j
  rw [Matrix.star_apply, blockOp_apply, blockOp_apply]
  by_cases hij : (prodEquiv.symm i).1 = (prodEquiv.symm j).1
  · rw [if_pos hij.symm, if_pos hij, Matrix.star_apply, ← hij]
  · rw [if_neg (fun hc => hij hc.symm), if_neg hij, star_zero]

/-- Block-diagonal with unitary blocks is unitary. -/
theorem blockOp_mem_unitaryGroup (t : ℕ) (f : Fin (2 ^ t) → HilbertOperator (Qubits n))
    (hf : ∀ k, f k ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    blockOp t f ∈ Matrix.unitaryGroup (Fin (2 ^ (t + n))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_blockOp, blockOp_mul,
    show (fun k => f k * star (f k)) = (fun _ => (1 : HilbertOperator (Qubits n))) from
      funext fun k => Matrix.mem_unitaryGroup_iff.mp (hf k),
    blockOp_one]

/-! ### The controlled-power stage -/

/-- **Controlled powers of `U`, as one operator on clock ⊗ system.**

    Block-diagonal in the clock register: the block at clock value `k` is `Uᵏ`.
    Acting on a basis clock state, `|k⟩ ⊗ |ψ⟩ ↦ |k⟩ ⊗ Uᵏ|ψ⟩`. -/
def ctrlPowOp (U : Gate (Qubits n)) (t : ℕ) : HilbertOperator (Qubits (t + n)) :=
  blockOp t (fun k => ((U ^ k.val : Gate (Qubits n)) : HilbertOperator (Qubits n)))

theorem ctrlPowOp_apply (U : Gate (Qubits n)) (t : ℕ) (i j : Fin (2 ^ (t + n))) :
    ctrlPowOp U t i j =
      if (prodEquiv.symm i).1 = (prodEquiv.symm j).1 then
        ((U ^ (prodEquiv.symm i).1.val : Gate (Qubits n)) : HilbertOperator (Qubits n))
          (prodEquiv.symm i).2 (prodEquiv.symm j).2
      else 0 := rfl

theorem ctrlPowOp_eq_blockOp (U : Gate (Qubits n)) (t : ℕ) :
    ctrlPowOp U t
      = blockOp t (fun k => ((U ^ k.val : Gate (Qubits n))
          : HilbertOperator (Qubits n))) := rfl

/-- **The controlled-power stage acts blockwise.**

    On a product input, the clock amplitude at `k` is carried through unchanged
    and the system register has `Uᵏ` applied to it. This is the whole content of
    the controlled-power ladder, stated without reference to any decomposition
    into per-qubit gates. -/
theorem ctrlPowOp_applyVec_tensor (U : Gate (Qubits n)) (t : ℕ)
    (psi : StateVector (Qubits t)) (phi : StateVector (Qubits n))
    (i : Fin (2 ^ (t + n))) :
    (ctrlPowOp U t).applyVec (StateVector.tensor psi phi) i
      = psi (prodEquiv.symm i).1
        * ((U ^ (prodEquiv.symm i).1.val : Gate (Qubits n)).applyVec phi)
            (prodEquiv.symm i).2 := by
  classical
  rw [HilbertOperator.applyVec_apply,
    ← Equiv.sum_comp (prodEquiv (m := t) (n := n))
      (fun j => ctrlPowOp U t i j * StateVector.tensor psi phi j),
    Fintype.sum_prod_type]
  have hterm : ∀ a : Fin (2 ^ t), ∀ b : Fin (2 ^ n),
      ctrlPowOp U t i (prodEquiv (a, b)) * StateVector.tensor psi phi (prodEquiv (a, b))
        = if (prodEquiv.symm i).1 = a then
            ((U ^ (prodEquiv.symm i).1.val : Gate (Qubits n)) : HilbertOperator (Qubits n))
              (prodEquiv.symm i).2 b * (psi a * phi b)
          else 0 := by
    intro a b
    rw [ctrlPowOp_apply, StateVector.tensor_apply_prod, Equiv.symm_apply_apply]
    by_cases h : (prodEquiv.symm i).1 = a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))]
  -- collapse the `a` sum at `a = (prodEquiv.symm i).1`
  rw [Finset.sum_eq_single ((prodEquiv.symm i).1)]
  · rw [show ((U ^ (prodEquiv.symm i).1.val : Gate (Qubits n)).applyVec phi)
            (prodEquiv.symm i).2
          = ∑ b, ((U ^ (prodEquiv.symm i).1.val : Gate (Qubits n))
              : HilbertOperator (Qubits n)) (prodEquiv.symm i).2 b * phi b from rfl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos rfl]
    ring
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by rw [if_neg (fun h => ha h.symm)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### `ctrlPowOp` is a legitimate quantum operation

    Block-diagonal with unitary blocks `Uᵏ`, so this is now one line. Without it
    the development would exhibit only *a matrix* that behaves correctly; this is
    what makes it a `Gate`, and so a `Circuit`. -/

theorem ctrlPowOp_mem_unitaryGroup (U : Gate (Qubits n)) (t : ℕ) :
    ctrlPowOp U t ∈ Matrix.unitaryGroup (Fin (2 ^ (t + n))) ℂ :=
  blockOp_mem_unitaryGroup t _ (fun k => (U ^ k.val).unitary)

/-- **The controlled-power stage as a gate.** -/
def ctrlPow (U : Gate (Qubits n)) (t : ℕ) : Gate (Qubits (t + n)) :=
  Gate.ofUnitary (ctrlPowOp U t) (ctrlPowOp_mem_unitaryGroup U t)

theorem ctrlPow_applyVec (U : Gate (Qubits n)) (t : ℕ)
    (v : StateVector (Qubits (t + n))) :
    (ctrlPow U t).applyVec v = (ctrlPowOp U t).applyVec v := rfl

/-! ### The ladder: one rung per clock qubit

    `ctrlPowOp` above is the *specification* of the controlled-power stage. Here
    it is factored into `t` rungs, each controlled on a single clock bit. The
    residual gap to `QuantumAlg`'s `Gate.controlled` is then purely one of
    register addressing — see the header. -/

theorem Gate.coe_pow (U : Gate (Qubits n)) (m : ℕ) :
    ((U ^ m : Gate (Qubits n)) : HilbertOperator (Qubits n))
      = ((U : HilbertOperator (Qubits n))) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; rfl

/-- Reconstructing a natural from its bits, as a weighted sum. -/
theorem nat_ofBits_eq_sum {m : ℕ} (f : Fin m → Bool) :
    Nat.ofBits f = ∑ i : Fin m, (f i).toNat * 2 ^ i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.ofBits_succ, ih (f ∘ Fin.succ), Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Function.comp_apply, Fin.val_succ, Fin.val_zero, pow_zero, mul_one,
        pow_succ]
      rw [Nat.add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

/-- **The bits of a clock value reconstruct it.** This is what makes the ladder
    compute `Uᵏ`: the exponents contributed by the rungs sum to `k`. -/
theorem sum_testBit_eq (t : ℕ) (k : Fin (2 ^ t)) :
    ∑ s : Fin t, (if k.val.testBit s.val then 2 ^ s.val else 0) = k.val := by
  have h : k.val = ∑ i : Fin t, ((k.val.testBit i.val).toNat) * 2 ^ i.val := by
    conv_lhs => rw [← Nat.mod_eq_of_lt k.isLt, ← Nat.ofBits_testBit k.val t]
    exact nat_ofBits_eq_sum _
  -- only the right-hand side: a plain `rw [h]` would also rewrite the `k.val`
  -- occurrences *inside* `testBit`.
  conv_rhs => rw [h]
  exact Finset.sum_congr rfl fun s _ => by
    cases k.val.testBit s.val <;> simp

/-- Block-diagonal operators multiply blockwise along a list. -/
theorem blockOp_listProd (T : ℕ) (L : List (Fin (2 ^ T) → HilbertOperator (Qubits n))) :
    (L.map (blockOp T)).prod = blockOp T (fun k => (L.map (fun f => f k)).prod) := by
  induction L with
  | nil => simpa using (blockOp_one (n := n) T).symm
  | cons f L ih =>
      rw [List.map_cons, List.prod_cons, ih, blockOp_mul]
      congr 1

theorem listProd_pow {M : Type*} [Monoid M] (x : M) (L : List ℕ) :
    (L.map (fun e => x ^ e)).prod = x ^ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, pow_add]

/-- **One rung of the ladder**: controlled on clock bit `s` alone, applying
    `U ^ 2ˢ` to the system exactly when that bit is set. -/
def ctrlBitOp (U : Gate (Qubits n)) (t : ℕ) (s : Fin t) :
    HilbertOperator (Qubits (t + n)) :=
  blockOp t (fun k =>
    (U : HilbertOperator (Qubits n)) ^ (if k.val.testBit s.val then 2 ^ s.val else 0))

theorem ctrlBitOp_mem_unitaryGroup (U : Gate (Qubits n)) (t : ℕ) (s : Fin t) :
    ctrlBitOp U t s ∈ Matrix.unitaryGroup (Fin (2 ^ (t + n))) ℂ :=
  blockOp_mem_unitaryGroup t _ (fun _ => pow_mem U.unitary _)

/-- **The ladder as an ordered product of its rungs.**

    `List.prod` rather than `∏` deliberately: matrix multiplication is not
    commutative, so there is no `CommMonoid` to quantify over — and a circuit is
    an ordered sequence of gates anyway. -/
def ladderOp (U : Gate (Qubits n)) (t : ℕ) : HilbertOperator (Qubits (t + n)) :=
  ((List.finRange t).map (ctrlBitOp U t)).prod

/-- **The ladder computes the controlled power.**

    Each rung contributes `U ^ (bit ⋅ 2ˢ)`; the exponents sum to `k` by
    `sum_testBit_eq`, so the product is `Uᵏ` — which is `ctrlPowOp`. -/
theorem ladderOp_eq_ctrlPowOp (U : Gate (Qubits n)) (t : ℕ) :
    ladderOp U t = ctrlPowOp U t := by
  rw [ladderOp, ctrlPowOp_eq_blockOp,
    show ((List.finRange t).map (ctrlBitOp U t))
        = (((List.finRange t).map (fun (s : Fin t) (k : Fin (2 ^ t)) =>
            (U : HilbertOperator (Qubits n))
              ^ (if k.val.testBit s.val then 2 ^ s.val else 0))).map (blockOp t)) from by
      rw [List.map_map]; rfl,
    blockOp_listProd]
  congr 1
  funext k
  rw [List.map_map,
    show ((fun f => f k) ∘ (fun (s : Fin t) (k' : Fin (2 ^ t)) =>
        (U : HilbertOperator (Qubits n))
          ^ (if k'.val.testBit s.val then 2 ^ s.val else 0)))
      = (fun s : Fin t => (U : HilbertOperator (Qubits n))
          ^ (if k.val.testBit s.val then 2 ^ s.val else 0)) from rfl,
    show ((List.finRange t).map (fun s : Fin t => (U : HilbertOperator (Qubits n))
          ^ (if k.val.testBit s.val then 2 ^ s.val else 0)))
      = (((List.finRange t).map (fun s : Fin t =>
          if k.val.testBit s.val then 2 ^ s.val else 0)).map
            (fun e => (U : HilbertOperator (Qubits n)) ^ e)) from by
      rw [List.map_map]; rfl,
    listProd_pow, Gate.coe_pow, ← Fin.sum_univ_def, sum_testBit_eq]

/-! ### The Hadamard layer, tensored with the identity on the system -/

/-- The clock-register Hadamard layer acting on the joint register. -/
def clockHadamard (n t : ℕ) : Gate (Qubits (t + n)) :=
  (WalshHadamard.hadamardLayer t).tensor (1 : Gate (Qubits n))

theorem clockHadamard_applyVec_zero (n t : ℕ) (u : StateVector (Qubits n)) :
    (clockHadamard n t).applyVec
        (StateVector.tensor
          ((PureState.ket (0 : Fin (2 ^ t)) : PureState (Qubits t))
            : StateVector (Qubits t)) u)
      = StateVector.tensor (WalshHadamard.uniformStateVec t) u := by
  rw [clockHadamard, Gate.tensor_applyVec_tensor]
  congr 1
  · have h := WalshHadamard.hadamardLayer_apply_zero (n := t)
    have h' : (WalshHadamard.hadamardLayer t).applyVec
        ((PureState.ket (0 : Fin (2 ^ t)) : PureState (Qubits t))
          : StateVector (Qubits t))
        = ((WalshHadamard.uniformState t : PureState (Qubits t)) : StateVector (Qubits t)) := by
      exact congrArg (fun p : PureState (Qubits t) => (p : StateVector (Qubits t))) h
    rw [h']
    rfl
  · exact Gate.one_applyVec u

/-! ### The two normalizations agree -/

theorem invSqrtCard_eq_invSqrtN (t : ℕ) :
    WalshHadamard.invSqrtCard t = invSqrtN t := by
  rw [WalshHadamard.invSqrtCard, invSqrtN]
  norm_num

/-! ### The main result -/

/-- **The QPE forward stage produces `phaseState`.**

    Starting from `|0…0⟩ ⊗ |u⟩` with `U|u⟩ = e^{2πiφ}|u⟩`, the Hadamard layer
    followed by the controlled-power stage yields exactly

    `phaseState t φ ⊗ |u⟩`,

    which is the input `QuantumAlg.Algorithms.QPE` assumes when it applies
    `invQFT`. Together with `qpe_readout` this closes the QPE chain; together
    with `HHLPort.four_div_pi_sq_le_generalOrderDistribution` it closes the
    approximate case as well. -/
theorem ladder_produces_phaseState (U : Gate (Qubits n)) (t : ℕ)
    (u : PureState (Qubits n)) (phi : Real)
    (hu : U.applyVec (u : StateVector (Qubits n)) =
      Complex.exp (2 * Real.pi * phi * Complex.I) • (u : StateVector (Qubits n))) :
    (ctrlPowOp U t).applyVec
        ((clockHadamard n t).applyVec
          (StateVector.tensor
            ((PureState.ket (0 : Fin (2 ^ t)) : PureState (Qubits t))
              : StateVector (Qubits t))
            (u : StateVector (Qubits n))))
      = StateVector.tensor (phaseState t phi) (u : StateVector (Qubits n)) := by
  rw [clockHadamard_applyVec_zero]
  apply WithLp.ofLp_injective
  funext i
  change (ctrlPowOp U t).applyVec
      (StateVector.tensor (WalshHadamard.uniformStateVec t) (u : StateVector (Qubits n))) i
    = StateVector.tensor (phaseState t phi) (u : StateVector (Qubits n)) i
  rw [ctrlPowOp_applyVec_tensor, StateVector.tensor_apply,
    Gate.applyVec_pow_eigenstate hu]
  have hclock : WalshHadamard.uniformStateVec t (prodEquiv.symm i).1
      = invSqrtN t := by
    rw [WalshHadamard.uniformStateVec]
    exact invSqrtCard_eq_invSqrtN t
  have hphase : phaseState t phi (prodEquiv.symm i).1
      = invSqrtN t
        * Complex.exp (2 * Real.pi * phi * Complex.I) ^ ((prodEquiv.symm i).1.val) := by
    rw [phaseState_apply, ← Complex.exp_nat_mul]
    congr 2
    ring
  rw [hclock, hphase]
  change invSqrtN t
      * (Complex.exp (2 * Real.pi * phi * Complex.I) ^ ((prodEquiv.symm i).1.val)
          • (u : StateVector (Qubits n))) (prodEquiv.symm i).2
    = _
  rw [show ∀ (c : ℂ) (v : StateVector (Qubits n)) (k : Fin (2 ^ n)), (c • v) k = c * v k from
    fun _ _ _ => rfl]
  ring

end

end HHLPort
