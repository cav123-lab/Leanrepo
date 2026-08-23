/-
  QSVT.GateCompile
  ----------------
  Compiling QSVT blocks into gates, for cost estimation and fault-tolerant
  implementation — the same two-layer scheme as the sibling HHL project:

    * Layer 1 (rotation-level, EXACT): a QSVT circuit is a phase list; each phase
      becomes one projector-controlled rotation plus one block-encoding query.
      The gate count is therefore *linear in the polynomial degree* — proved.
    * Layer 2 (Clifford+T): each rotation is ε-approximated by a Clifford+T
      sequence (Ross–Selinger), giving the T-count. Flagged as an axiom, exactly
      as in HHL-Lean.
-/
import QSVT.QSVT

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace QSVT

/-- Names in the universal fault-tolerant gate set, plus the rotation-level
    gates QSVT uses before T-synthesis. -/
inductive GateLabel where
  | H | S | T | X | CNOT | SWAP
  | Rz (θ : ℝ)
  | ProjPhase (φ : ℝ)   -- projector-controlled phase (the QSVT primitive)
  | BEQuery             -- one query to the block-encoding U (or U†)
  deriving Inhabited

/-- A gate on an `N`-dimensional register: its unitary action, its T-cost, and a
    label. -/
structure Gate (N : ℕ) where
  U : Matrix (Fin N) (Fin N) ℂ
  unitary : IsUnitary U
  tCost : ℕ
  label : GateLabel

abbrev Circuit (N : ℕ) : Type := List (Gate N)

/-- The unitary a circuit implements. -/
noncomputable def denote {N : ℕ} (c : Circuit N) : Matrix (Fin N) (Fin N) ℂ :=
  (c.map Gate.U).prod

@[simp] theorem denote_nil {N : ℕ} : denote ([] : Circuit N) = 1 := rfl

@[simp] theorem denote_cons {N : ℕ} (g : Gate N) (gs : Circuit N) :
    denote (g :: gs) = g.U * denote gs := by
  simp [denote, List.prod_cons]

/-- **Circuits denote to unitaries** — proved by induction. -/
theorem denote_unitary {N : ℕ} (c : Circuit N) : IsUnitary (denote c) := by
  induction c with
  | nil => simpa using isUnitary_one
  | cons g gs ih => rw [denote_cons]; exact isUnitary_mul g.unitary ih

/-! ## Resource model -/

/-- Fault-tolerant resource summary. `queries` is the QSVT-specific one: the
    number of calls to the block-encoding, which is the standard complexity
    measure in the literature. -/
structure Resources where
  gateCount : ℕ
  tCount : ℕ
  queries : ℕ
  depthUB : ℕ

def resources {N : ℕ} (c : Circuit N) : Resources where
  gateCount := c.length
  tCount := (c.map Gate.tCost).sum
  queries := (c.filter (fun g => match g.label with | .BEQuery => true | _ => false)).length
  depthUB := c.length

@[simp] theorem tCount_nil {N : ℕ} : (resources ([] : Circuit N)).tCount = 0 := rfl

@[simp] theorem tCount_cons {N : ℕ} (g : Gate N) (gs : Circuit N) :
    (resources (g :: gs)).tCount = g.tCost + (resources gs).tCount := by
  simp [resources]

@[simp] theorem gateCount_cons {N : ℕ} (g : Gate N) (gs : Circuit N) :
    (resources (g :: gs)).gateCount = (resources gs).gateCount + 1 := by
  simp [resources]

/-! ## Layer 1 — QSVT phase list → gate count (EXACT, proved) -/

/-- Layer-1 gate count for a degree-`d` QSVT circuit: `d` projector-controlled
    phases + `d` block-encoding queries. -/
def qsvtGateCountL1 (d : ℕ) : ℕ := 2 * d

/-- The explicit gate list of a QSVT circuit: each phase contributes one
    projector-controlled rotation followed by one block-encoding query. -/
def qsvtGates {N : ℕ} (query : Gate N) (phase : ℝ → Gate N) :
    List ℝ → Circuit N
  | []        => []
  | (φ :: φs) => phase φ :: query :: qsvtGates query phase φs

/-- **Gate count = 2 × degree** — proved by induction over the phase list.
    This is the real content behind "degree = queries": every complexity claim in
    the literature (`O(κ log 1/ε)` queries, `O(√N)` queries) is this identity
    composed with a degree bound from `Applications.lean`. -/
theorem qsvtGates_length {N : ℕ} (query : Gate N) (phase : ℝ → Gate N)
    (φs : List ℝ) : (qsvtGates query phase φs).length = 2 * φs.length := by
  induction φs with
  | nil => simp [qsvtGates]
  | cons φ φs ih => simp [qsvtGates, ih]; omega

/-- The gate count of a QSVT circuit matches the Layer-1 cost formula — proved,
    tying the explicit gate list to `qsvtGateCountL1`. -/
theorem qsvtGates_cost {N : ℕ} (query : Gate N) (phase : ℝ → Gate N)
    (φs : List ℝ) :
    (resources (qsvtGates query phase φs)).gateCount = qsvtGateCountL1 φs.length := by
  simpa [resources, qsvtGateCountL1] using qsvtGates_length query phase φs

/-- **Gate count is linear in the degree** — proved. Contrast with the QFT block
    in HHL, which is quadratic in the register size: QSVT's cost is carried
    entirely by the polynomial degree. -/
theorem qsvtGateCountL1_linear (d : ℕ) : qsvtGateCountL1 d = 2 * d := rfl

theorem qsvtGateCountL1_mono {d e : ℕ} (h : d ≤ e) :
    qsvtGateCountL1 d ≤ qsvtGateCountL1 e := by
  unfold qsvtGateCountL1; omega

/-! ## Layer 2 — Clifford+T synthesis -/

/-- Ross–Selinger T-cost of one rotation to precision `ε`: `≈ 3 log₂(1/ε)`. -/
noncomputable def tSynthCost (ε : ℝ) : ℕ := ⌈3 * Real.logb 2 (1 / ε)⌉₊

/-- **[QSVT-AXIOM] Clifford+T synthesis** (Ross–Selinger; Solovay–Kitaev).
    Every single-qubit `z`-rotation is `ε`-approximable by a Clifford+T circuit
    using `O(log(1/ε))` T-gates. Mathlib has no operator-norm synthesis theorem,
    so this is flagged — identical in role to `cliffordT_synthesis` in HHL-Lean.

    AUDIT NOTE — an earlier version asserted only `tCount ≤ tSynthCost ε`, which
    is **vacuously true** (the empty circuit has T-count 0) and said nothing about
    approximating the rotation. The approximation clause below is the content;
    it matches the sibling `HHL.cliffordT_synthesis`. -/
axiom cliffordT_synthesis (θ ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit 2,
      (∀ ψ : QState 2, ‖applyGate (denote c) ψ - applyGate (phaseOp θ) ψ‖ ≤ ε * ‖ψ‖)
      ∧ (resources c).tCount ≤ tSynthCost ε

/-- **Total T-count of a degree-`d` QSVT circuit**: `d` rotations, each costing
    `tSynthCost ε`. Proved arithmetic — this is the automatic cost-estimation
    output, the QSVT analogue of `qftTCount`. -/
noncomputable def qsvtTCount (d : ℕ) (ε : ℝ) : ℕ := d * tSynthCost ε

theorem qsvtTCount_eq (d : ℕ) (ε : ℝ) : qsvtTCount d ε = d * tSynthCost ε := rfl

theorem qsvtTCount_zero (ε : ℝ) : qsvtTCount 0 ε = 0 := by
  simp [qsvtTCount]

end QSVT
