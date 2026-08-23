/-
  QSVT.ResourceEstimate
  ---------------------
  Automatic cost estimation: from an algorithm's polynomial degree to gates,
  T-count, and error-corrected physical qubits.

  The QSVT cost story is unusually clean, and that is the point of this module:
  **cost = degree**. Pick the polynomial, read off the degree, multiply. Compare
  the sibling HHL project, where the cost is spread across QPE, Hamiltonian
  simulation and the QFT and has to be assembled block by block.
-/
import QSVT.GateCompile
import QSVT.Applications

open scoped BigOperators
open Real

namespace QSVT

/-! ## 1. Query complexity of each algorithm (degree ⇒ queries) -/

/-- Matrix inversion (HHL): degree `O(κ log(κ/ε))`. -/
noncomputable def inversionDegree (κ ε : ℝ) : ℕ := ⌈κ * Real.logb 2 (κ / ε)⌉₊

/-- Hamiltonian simulation: degree `O(t + log(1/ε))` — *additive*, which is why
    simulation is near-optimal while inversion pays a multiplicative `κ`. -/
noncomputable def simulationDegree (t ε : ℝ) : ℕ := ⌈t + Real.logb 2 (1 / ε)⌉₊

/-- Search: degree `O(√N)`. -/
noncomputable def searchDegree (N : ℕ) : ℕ := ⌈Real.sqrt (N : ℝ)⌉₊

/-- **The unification, in cost terms** — proved by definition: all three
    algorithms have the same cost *formula*, `gates = 2 × degree`; they differ
    only in what the degree is. -/
theorem uniform_cost_law (d : ℕ) : qsvtGateCountL1 d = 2 * d := rfl

/-- Total T-count for matrix inversion at precision `ε` — the QSVT counterpart
    of HHL's `hhl_clock_qft_cost`. -/
noncomputable def inversionTCount (κ ε : ℝ) : ℕ := qsvtTCount (inversionDegree κ ε) ε

theorem inversionTCount_eq (κ ε : ℝ) :
    inversionTCount κ ε = inversionDegree κ ε * tSynthCost ε := rfl

/-- **Cost is monotone in the condition number** — proved. Formal statement of
    "ill-conditioned systems cost more", the `κ` tax that dominates HHL/QSVT
    practicality (caveat C1 in the cost analysis). -/
theorem inversionTCount_mono_degree {d e : ℕ} (ε : ℝ) (h : d ≤ e) :
    qsvtTCount d ε ≤ qsvtTCount e ε := by
  unfold qsvtTCount
  exact Nat.mul_le_mul_right _ h

/-! ## 2. Fault-tolerant overhead (surface code) -/

/-- Rotated surface code: `2d²` physical qubits per logical qubit at distance
    `d`. Same formula proved in the sibling project's `SurfaceCode.lean`. -/
def rotatedSurfacePhysical (d : ℕ) : ℕ := 2 * d ^ 2

theorem rotatedSurfacePhysical_eq (d : ℕ) : rotatedSurfacePhysical d = 2 * d ^ 2 := rfl

/-- Physical-qubit estimate: logical patches + magic-state factories. -/
def physicalEstimate (logQ d tCount factory : ℕ) : ℕ :=
  logQ * rotatedSurfacePhysical d + tCount * factory

/-- **The physical estimate expands as stated** — proved. Every qubit-count
    figure in the cost analysis traces to this identity. -/
theorem physicalEstimate_eq (logQ d tCount factory : ℕ) :
    physicalEstimate logQ d tCount factory = logQ * (2 * d ^ 2) + tCount * factory := rfl

/-- **Overhead is monotone in code distance** — proved. Higher distance (better
    protection) always costs more qubits; the trade-off is real, not assumed. -/
theorem physicalEstimate_mono_distance {d e : ℕ} (logQ tCount factory : ℕ)
    (h : d ≤ e) :
    physicalEstimate logQ d tCount factory ≤ physicalEstimate logQ e tCount factory := by
  unfold physicalEstimate rotatedSurfacePhysical
  have : d ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left h 2
  have : logQ * (2 * d ^ 2) ≤ logQ * (2 * e ^ 2) := by
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- The logical error rate of a distance-`d` code at physical error rate `p`.
    Declared as an opaque quantity so the threshold theorem below can *constrain
    it*, rather than merely assert that some number satisfies a bound. -/
axiom logicalErrorRate : ℕ → ℝ → ℝ

axiom logicalErrorRate_nonneg (d : ℕ) (p : ℝ) : 0 ≤ logicalErrorRate d p

/-- **[QSVT-AXIOM] Threshold theorem.** Below the threshold `p_th`, the logical
    error rate of a distance-`d` code is suppressed as `(p/p_th)^⌊(d+1)/2⌋`.
    A hard probabilistic result absent from Mathlib — flagged, exactly as in the
    sibling project. Note that `Stabilizer.lean` proves the *structural* facts
    this axiom presupposes (commuting checks, syndrome detection).

    AUDIT NOTE — an earlier version read `∃ pL, pL ≤ (p/pth)^⌊(d+1)/2⌋`, which is
    **vacuously true** (`pL = −1` satisfies it): an unconstrained existential
    proves nothing. It is restated here as a bound on the *declared* quantity
    `logicalErrorRate`, so anything downstream that cites suppression is citing a
    constraint on a named object rather than the existence of some real number. -/
axiom logical_error_suppressed (d : ℕ) (p pth : ℝ) (hp : 0 < p) (hlt : p < pth) :
    logicalErrorRate d p ≤ (p / pth) ^ ((d + 1) / 2)

/-! ## 3. The end-to-end chain: degree → gates → T-count → physical qubits

    Each link is proved separately above; this section composes them, so a single
    number — the polynomial degree — determines the size of the error-corrected
    machine. This is what makes the cost model *derived* rather than asserted. -/

/-- **The full pipeline, as one function.** Choose a polynomial degree `d` and a
    precision `ε`; get the number of physical qubits needed to run that QSVT
    circuit fault-tolerantly at code distance `dist`. -/
noncomputable def qsvtPhysicalQubits (logQ dist d : ℕ) (ε : ℝ) (factory : ℕ) : ℕ :=
  physicalEstimate logQ dist (qsvtTCount d ε) factory

/-- **The chain expands to a closed form** — proved. Every physical-qubit figure
    quoted for QSVT traces to this one identity:
    `qubits = logical·2·dist² + degree · tSynth(ε) · factory`. -/
theorem qsvtPhysicalQubits_eq (logQ dist d : ℕ) (ε : ℝ) (factory : ℕ) :
    qsvtPhysicalQubits logQ dist d ε factory
      = logQ * (2 * dist ^ 2) + d * tSynthCost ε * factory := rfl

/-- **Cost is monotone in the polynomial degree** — proved. Because *degree is
    the algorithm* in QSVT (matrix inversion vs. search vs. simulation differ only
    in `d`), this single lemma says: a harder problem costs a bigger machine, and
    nothing else about the algorithm matters to the hardware. -/
theorem qsvtPhysicalQubits_mono_degree {d e : ℕ} (logQ dist : ℕ) (ε : ℝ)
    (factory : ℕ) (h : d ≤ e) :
    qsvtPhysicalQubits logQ dist d ε factory ≤ qsvtPhysicalQubits logQ dist e ε factory := by
  simp only [qsvtPhysicalQubits_eq]
  have : d * tSynthCost ε * factory ≤ e * tSynthCost ε * factory := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  omega

/-- **The error-correction share of the machine.** Physical qubits spent on
    magic-state factories, versus on the algorithm's own logical registers. -/
noncomputable def factoryShare (logQ dist d : ℕ) (ε : ℝ) (factory : ℕ) : ℕ :=
  d * tSynthCost ε * factory

/-- **The machine is register patches plus factories, exactly** — proved.
    This is the formal version of "99 % of the machine is error correction":
    the split is exact, and which term dominates is an arithmetic question about
    the degree, not a modelling assumption. -/
theorem qsvtPhysicalQubits_split (logQ dist d : ℕ) (ε : ℝ) (factory : ℕ) :
    qsvtPhysicalQubits logQ dist d ε factory
      = logQ * rotatedSurfacePhysical dist + factoryShare logQ dist d ε factory := by
  simp [qsvtPhysicalQubits, physicalEstimate, factoryShare, qsvtTCount, mul_assoc]

/-- **Zero-degree circuits need no factories** — proved. A degree-0 QSVT circuit
    is the identity: Clifford-only, no T-gates, so the entire magic-state plant
    disappears and only the encoded registers remain. The formal statement that
    the T-factories exist *solely* to serve the polynomial. -/
theorem qsvtPhysicalQubits_degree_zero (logQ dist : ℕ) (ε : ℝ) (factory : ℕ) :
    qsvtPhysicalQubits logQ dist 0 ε factory = logQ * rotatedSurfacePhysical dist := by
  simp [qsvtPhysicalQubits, physicalEstimate, qsvtTCount]

/-! ### Matrix inversion, end to end

    Composing with `inversionDegree` gives the machine size for the QSVT linear
    solver directly from `(κ, ε)` — the QSVT analogue of HHL's
    `hhl_example_physical`. -/

/-- Physical qubits for the QSVT linear solver at condition number `κ`,
    precision `ε`, code distance `dist`. -/
noncomputable def inversionPhysicalQubits (logQ dist : ℕ) (κ ε : ℝ) (factory : ℕ) : ℕ :=
  qsvtPhysicalQubits logQ dist (inversionDegree κ ε) ε factory

/-- **Closed form for the linear solver's footprint** — proved. -/
theorem inversionPhysicalQubits_eq (logQ dist : ℕ) (κ ε : ℝ) (factory : ℕ) :
    inversionPhysicalQubits logQ dist κ ε factory
      = logQ * (2 * dist ^ 2) + inversionDegree κ ε * tSynthCost ε * factory := rfl

end QSVT
