/-
  HHL.ResourceEstimate
  --------------------
  The capstone of the algorithm → blocks → gates → cost pipeline: concrete
  fault-tolerant resource estimates for the HHL algorithm's Fourier (QFT/IQFT)
  block. It ties together

    * the PROVED gate-count recursion  (QFTRecursion: `qftCPhases_eq_choose`),
    * the Clifford+T refinement layer  (GateCompile: `qftTCount`, `tSynthCost`),

  into the three numbers that matter for cost estimation and error correction:
  qubit count, (rotation-level) gate count, and **T-count** — the dominant
  fault-tolerant cost. General `n` gets a closed form; the 4-qubit HHL example
  gets exact, proved values.
-/
import HHL.GateCompile
import HHL.QFTRecursion

open scoped BigOperators

namespace HHL

/-- **Closed-form fault-tolerant T-count of the `n`-qubit QFT** at accuracy `ε`:
    one Clifford+T rotation synthesis per pair of qubits,
    `T(n, ε) = C(n,2) · tSynthCost ε`. Proved from the Pascal recursion. -/
theorem qftTCount_eq_choose (n : ℕ) (ε : ℝ) :
    qftTCount n ε = n.choose 2 * tSynthCost ε := by
  rw [qftTCount, qftCPhases_eq_choose]

/-- A fault-tolerant resource line for compiling a block to gates: physical/logical
    qubit count, rotation-level (Layer-1) gate count, and Clifford+T `T`-count. -/
structure FTCost where
  qubits : ℕ
  gates : ℕ
  tCount : ℕ
deriving DecidableEq

/-- Fault-tolerant cost of the `n`-qubit QFT at accuracy `ε`. -/
noncomputable def qftFTCost (n : ℕ) (ε : ℝ) : FTCost where
  qubits := n
  gates := qftGateCountL1 n
  tCount := qftTCount n ε

@[simp] theorem qftFTCost_gates (n : ℕ) (ε : ℝ) :
    (qftFTCost n ε).gates = qftGateCountL1 n := rfl

@[simp] theorem qftFTCost_tCount (n : ℕ) (ε : ℝ) :
    (qftFTCost n ε).tCount = n.choose 2 * tSynthCost ε := by
  simp [qftFTCost, qftTCount_eq_choose]

/-! ### The HHL 4-qubit example — concrete, proved estimate -/

/-- The example uses `n_b + n + 1 = 1 + 2 + 1` qubits (state prep Eq. 8): the
    "4-qubit" of the paper title. -/
def hhlExampleQubits : ℕ := 1 + 2 + 1

theorem hhlExampleQubits_eq_four : hhlExampleQubits = 4 := rfl

/-- **HHL example clock-register QFT — concrete fault-tolerant estimate.**
    The 2-qubit clock QFT compiles to `4` rotation-level gates and, error-corrected
    at accuracy `ε`, costs exactly one rotation's T-synthesis (`tSynthCost ε`),
    since `C(2,2) = 1`. -/
theorem hhl_clock_qft_cost (ε : ℝ) :
    qftFTCost 2 ε = ⟨2, 4, tSynthCost ε⟩ := by
  have hg : qftGateCountL1 2 = 4 := qftGateCountL1_two
  have ht : qftTCount 2 ε = tSynthCost ε := qftTCount_two ε
  simp only [qftFTCost, hg, ht]

/-- The clock QFT is dominated by its `T`-count under error correction; here it is
    a single synthesized rotation. -/
theorem hhl_clock_qft_tCount (ε : ℝ) : (qftFTCost 2 ε).tCount = tSynthCost ε := by
  rw [hhl_clock_qft_cost]

/-! ### General scaling (the standard QFT resource estimate) -/

/-- The `n`-qubit QFT is `O(n²)` rotation-level gates and `O(n²·log(1/ε))`
    T-gates under fault tolerance: `gates = n + C(n,2) + ⌊n/2⌋`,
    `T = C(n,2)·tSynthCost ε`. Both counts are exact and (for the gate count)
    fully proved; the T-count rests only on the single `cliffordT_synthesis`
    axiom (Solovay–Kitaev). -/
theorem qft_resource_scaling (n : ℕ) (ε : ℝ) :
    (qftFTCost n ε).gates = n + n.choose 2 + n / 2
      ∧ (qftFTCost n ε).tCount = n.choose 2 * tSynthCost ε := by
  refine ⟨?_, by simp⟩
  simp [qftFTCost, qftGateCountL1, qftHadamards, qftSwaps, qftCPhases_eq_choose]

end HHL
