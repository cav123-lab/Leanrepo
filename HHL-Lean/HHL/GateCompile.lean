/-
  HHL.GateCompile
  ---------------
  Compiling algorithm blocks into gates, for cost estimation and fault-tolerant
  (error-corrected) implementation. This is the first step of the "algorithm →
  blocks → gates → cost/EC" pipeline, applied to the Quantum Fourier Transform
  block of QPE (Section II-C; `Fourier.lean`).

  Two layers, as designed:

    * Layer 1 (rotation-level, EXACT): QFT factors into Hadamards + controlled
      phase rotations + SWAPs. Provable as a matrix identity. Proved here for the
      base case `n = 1` (QFT₁ = H); the general case is the stated target.
    * Layer 2 (Clifford+T, error-correctable): each phase rotation is
      ε-approximated by a Clifford+T sequence (Solovay–Kitaev / Ross–Selinger),
      turning the circuit into the fault-tolerant gate set and giving a T-count.
      Mathlib has no operator-norm synthesis theorem, so Layer 2 is axiomatized
      and clearly flagged — exactly the boundary `leanverify` would surface.

  The resource functions (`qftGateCountL1`, `qftTCount`) are the automatic
  cost-estimation outputs.
-/
import HHL.Fourier
import HHL.Gates

open scoped ComplexConjugate BigOperators Real Matrix
open Matrix

namespace HHL

/-! ## 1. A fault-tolerant gate / circuit model -/

/-- Names in the universal fault-tolerant set (Clifford = H,S,CNOT,SWAP,X;
    plus the π/8 gate T; plus rotation-level gates used before T-synthesis). -/
inductive GateLabel where
  | H | S | T | X | CNOT | SWAP
  | Rz (θ : ℝ)          -- rotation-level (Layer 1)
  | CPhase (k : ℕ)      -- controlled phase by 2π/2ᵏ (appears in QFT)
  deriving Inhabited

/-- A gate placed on an `N`-dimensional register: its unitary action, its
    fault-tolerant **T-cost** (T-count contribution; Clifford gates cost 0), and
    a label. -/
structure Gate (N : ℕ) where
  U : Matrix (Fin N) (Fin N) ℂ
  unitary : IsUnitary U
  tCost : ℕ
  label : GateLabel

/-- A circuit is a sequence of gates. In `denote`, the list is read in
    matrix-composition order (rightmost gate acts on the state first). -/
abbrev Circuit (N : ℕ) : Type := List (Gate N)

/-- The unitary a circuit implements: the product of its gates. -/
noncomputable def denote {N : ℕ} (c : Circuit N) : Matrix (Fin N) (Fin N) ℂ :=
  (c.map Gate.U).prod

@[simp] theorem denote_nil {N : ℕ} : denote ([] : Circuit N) = 1 := rfl

@[simp] theorem denote_cons {N : ℕ} (g : Gate N) (gs : Circuit N) :
    denote (g :: gs) = g.U * denote gs := by
  simp [denote, List.prod_cons]

/-- Circuits denote to unitaries (a product of unitary gates is unitary). -/
theorem denote_unitary {N : ℕ} (c : Circuit N) : IsUnitary (denote c) := by
  induction c with
  | nil => simpa using isUnitary_one
  | cons g gs ih => rw [denote_cons]; exact isUnitary_mul g.unitary ih

/-! ## 2. Resource model (the cost-estimation output) -/

/-- Fault-tolerant resource summary: total gate count, **T-count** (the dominant
    error-corrected cost), and a sequential depth upper bound. -/
structure Resources where
  gateCount : ℕ
  tCount : ℕ
  depthUB : ℕ

/-- Tally the resources of a circuit. -/
def resources {N : ℕ} (c : Circuit N) : Resources where
  gateCount := c.length
  tCount := (c.map Gate.tCost).sum
  depthUB := c.length

@[simp] theorem tCount_nil {N : ℕ} : (resources ([] : Circuit N)).tCount = 0 := rfl

@[simp] theorem tCount_cons {N : ℕ} (g : Gate N) (gs : Circuit N) :
    (resources (g :: gs)).tCount = g.tCost + (resources gs).tCount := by
  simp [resources]

/-! ## 3. Concrete gates -/

/-- Hadamard as a Clifford gate (T-cost 0). -/
noncomputable def hGate : Gate 2 := ⟨hadamard, hadamard_unitary, 0, .H⟩

/-- Single-qubit phase rotation `Rz θ = diag(1, e^{iθ})`. -/
noncomputable def rz (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * θ)]

/-- `Rz θ` is unitary: `|e^{iθ}| = 1`. -/
theorem rz_unitary (θ : ℝ) : IsUnitary (rz θ) := by
  rw [isUnitary_iff]
  have hconj : conj (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_I, Complex.conj_ofReal, mul_comm, neg_add_cancel,
      Complex.exp_zero, neg_mul]
  have hconj2 : Complex.exp (Complex.I * θ) * conj (Complex.exp (Complex.I * θ)) = 1 := by
    rw [mul_comm]; exact hconj
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply, hconj, hconj2]

/-! ## 4. Layer 1 — exact QFT → gates (rotation-level) -/

/-- **QFT on one qubit is exactly a Hadamard** (Layer-1 base case, EXACT).
    For `N = 2`, `ω = e^{2πi/2} = −1`, so `qftMatrix 2 = (1/√2)!![1,1;1,−1] = H`. -/
theorem qftMatrix_two_eq_hadamard : qftMatrix 2 = hadamard := by
  have hω : omega 2 = -1 := by
    rw [omega]; norm_num
    rw [show (2 * Real.pi * Complex.I / 2) = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qftMatrix, hadamard, hω, zpow_natCast, Matrix.smul_apply]

/-- The one-qubit QFT circuit: a single Hadamard. -/
noncomputable def qftCircuit1 : Circuit 2 := [hGate]

/-- **Verified compilation (base case):** the one-qubit QFT block equals its
    gate circuit exactly. This is the "analytically compile a block into gates,
    then verify" step, discharged for `n = 1`. -/
theorem qftCircuit1_correct : denote qftCircuit1 = qftMatrix 2 := by
  simp [qftCircuit1, hGate, denote, qftMatrix_two_eq_hadamard]

/-- The one-qubit QFT is Clifford: zero T-cost. -/
theorem qftCircuit1_tCount : (resources qftCircuit1).tCount = 0 := rfl

/-! ## 5. Layer-1 resource counts (automatic cost estimation) -/

/-- Textbook `n`-qubit QFT gate tallies. -/
def qftHadamards (n : ℕ) : ℕ := n
def qftCPhases (n : ℕ) : ℕ := n * (n - 1) / 2
def qftSwaps (n : ℕ) : ℕ := n / 2

/-- Total rotation-level (Layer-1) gate count of the `n`-qubit QFT. -/
def qftGateCountL1 (n : ℕ) : ℕ := qftHadamards n + qftCPhases n + qftSwaps n

/-- The HHL example uses a 2-qubit clock ⇒ its QFT is 2 H + 1 controlled-phase +
    1 SWAP = 4 gates. -/
theorem qftGateCountL1_two : qftGateCountL1 2 = 4 := by
  norm_num [qftGateCountL1, qftHadamards, qftCPhases, qftSwaps]

/-- **[HHL-AXIOM] Exact QFT synthesis, general `n` (Layer 1).**
    For every `n` the `2ⁿ×2ⁿ` QFT factors exactly into the textbook circuit of
    Hadamards, controlled-phase rotations and SWAPs, with `qftGateCountL1 n`
    gates. Proved above for `n = 1` (`qftCircuit1_correct`); the general
    induction (the recursive QFT identity) is the next verification target. -/
axiom qft_exact_synthesis (n : ℕ) :
    ∃ c : Circuit (2 ^ n),
      denote c = qftMatrix (2 ^ n) ∧ (resources c).gateCount = qftGateCountL1 n

/-! ## 6. Layer 2 — Clifford+T refinement (fault-tolerant gate set) -/

/-- Ross–Selinger scaling: T-count to approximate a single-qubit `Rz` to accuracy
    `ε` grows like `3·log₂(1/ε)`. -/
noncomputable def tSynthCost (ε : ℝ) : ℕ := Nat.ceil (3 * Real.logb 2 (1 / ε))

/-- **[HHL-AXIOM] Solovay–Kitaev / optimal single-qubit T-synthesis.**
    Every `Rz θ` is ε-approximable by a Clifford+T circuit whose action differs
    from `Rz θ` by at most `ε` (operator norm, expressed on states) and whose
    T-count is at most `tSynthCost ε`. This is the analytic crux of
    fault-tolerant cost; Mathlib has no operator-norm approximation / SK theorem,
    so it is axiomatized. -/
axiom cliffordT_synthesis (θ ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit 2,
      (∀ ψ : QState 2, ‖applyGate (denote c) ψ - applyGate (rz θ) ψ‖ ≤ ε * ‖ψ‖)
      ∧ (resources c).tCount ≤ tSynthCost ε

/-- **Fault-tolerant T-count of the `n`-qubit QFT at accuracy `ε`** (cost
    estimate): each of the `qftCPhases n` phase rotations is T-synthesized at
    cost `tSynthCost ε`; Hadamards and SWAPs are Clifford, hence T-free. -/
noncomputable def qftTCount (n : ℕ) (ε : ℝ) : ℕ := qftCPhases n * tSynthCost ε

/-- HHL example clock QFT (`n = 2`): a single phase rotation to T-synthesize, so
    its fault-tolerant T-count is exactly one rotation's worth. -/
theorem qftTCount_two (ε : ℝ) : qftTCount 2 ε = tSynthCost ε := by
  simp [qftTCount, qftCPhases]

end HHL
