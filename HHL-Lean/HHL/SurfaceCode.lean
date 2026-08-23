/-
  HHL.SurfaceCode
  ---------------
  The error-correction layer: turning the logical T-count (from GateCompile /
  HamiltonianSim) into a physical-resource estimate under the surface code —
  physical qubits and magic-state cost. This closes the pipeline

      algorithm → gates → T-count → physical qubits & time.

  The quantum-error-correction physics Mathlib does not have (the threshold
  theorem / logical-error suppression) is one flagged axiom; the physical-resource
  arithmetic is proved.
-/
import HHL.ResourceEstimate

open scoped BigOperators

namespace HHL

/-- Physical data qubits per logical qubit in a rotated surface code of distance
    `d`: `2d²` (roughly). -/
def rotatedSurfacePhysical (d : ℕ) : ℕ := 2 * d * d

theorem rotatedSurfacePhysical_five : rotatedSurfacePhysical 5 = 50 := rfl

/-- The logical error rate of a distance-`d` code at physical error rate `p`.
    Declared as an opaque quantity so the threshold theorem below can *constrain
    it*, rather than merely assert that some number satisfies a bound. -/
axiom logicalErrorRate : ℕ → ℝ → ℝ

axiom logicalErrorRate_nonneg (d : ℕ) (p : ℝ) : 0 ≤ logicalErrorRate d p

/-- **[HHL-AXIOM] Threshold theorem / logical-error suppression.** Below the
    surface-code threshold `p_th`, a distance-`d` code suppresses the per-logical
    error rate as `(p/p_th)^{⌊(d+1)/2⌋}`. Fault-tolerance threshold theorems are
    not in Mathlib; this is the one substantive axiom of the error-correction
    layer.

    AUDIT NOTE — an earlier version read `∃ pL, 0 ≤ pL ∧ pL ≤ (p/pth)^⌊(d+1)/2⌋`,
    which is **vacuously true** (`pL = 0` satisfies it). Restated as a bound on
    the *declared* quantity `logicalErrorRate`, so it constrains a named object
    instead of asserting that some real number exists. -/
axiom logical_error_suppressed (d : ℕ) (p pth : ℝ) (hp : 0 < p) (hlt : p < pth) :
    logicalErrorRate d p ≤ (p / pth) ^ ((d + 1) / 2)

/-- Physical qubits to host `logQ` logical qubits at distance `d`. -/
def physicalQubits (logQ d : ℕ) : ℕ := logQ * rotatedSurfacePhysical d

/-- Magic-state cost: each logical `T` gate consumes a distilled magic state, at
    `factory` physical-qubit·rounds each. -/
def magicStateCost (tCount factory : ℕ) : ℕ := tCount * factory

/-- **End-to-end physical estimate** of the fault-tolerant HHL run: the data
    register plus the magic-state factory that supplies its T-gates. -/
def hhlPhysicalEstimate (logQ d tCount factory : ℕ) : ℕ :=
  physicalQubits logQ d + magicStateCost tCount factory

theorem hhlPhysicalEstimate_eq (logQ d tCount factory : ℕ) :
    hhlPhysicalEstimate logQ d tCount factory
      = logQ * (2 * d * d) + tCount * factory := by
  rw [hhlPhysicalEstimate, physicalQubits, magicStateCost, rotatedSurfacePhysical]

/-- **Fully-worked physical estimate for the HHL 4-qubit example.**
    With the 4 logical qubits (`hhlExampleQubits_eq_four`), distance `d = 5`
    (`2·5² = 50` physical per logical), a T-count `T`, and a factory footprint
    `f`, the run needs `4·50 + T·f = 200 + T·f` physical qubits. -/
theorem hhl_example_physical (tCount factory : ℕ) :
    hhlPhysicalEstimate hhlExampleQubits 5 tCount factory
      = 200 + tCount * factory := by
  rw [hhlPhysicalEstimate_eq, hhlExampleQubits_eq_four]

end HHL
