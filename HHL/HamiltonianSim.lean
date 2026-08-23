/-
  HHL.HamiltonianSim
  ------------------
  The controlled-`U` block: compiling `U = e^{iAt}` (Encoding, Eq. 17) into gates
  by Trotter–Suzuki product formulas. This is the resource-DOMINANT block of HHL —
  the QPE applies controlled powers `U^{2^r}`, so this is where the algorithm's
  T-count actually lives.

  As throughout the project: the physics that Mathlib lacks (the product-formula
  operator-norm error bound) is one transparently-flagged axiom; the resource
  arithmetic (step count → gate count → T-count) is proved.
-/
import HHL.Encoding
import HHL.GateCompile

open scoped BigOperators Real

namespace HHL

/-- A Hamiltonian-simulation task: a Hermitian `A` on `dim` levels, decomposed
    into `L` efficiently-simulable terms `A = Σ_{l<L} H_l` with `‖H_l‖ ≤ Λ`,
    evolved for time `t`. -/
structure HamSimSpec (dim : ℕ) where
  A : Matrix (Fin dim) (Fin dim) ℂ
  hA : A.IsHermitian
  L : ℕ            -- number of Hamiltonian terms
  t : ℝ            -- evolution time
  Λ : ℝ            -- per-term norm bound

/-- First-order Trotter step count for operator-norm accuracy `ε`:
    `r = ⌈(LΛt)² / 2ε⌉` suffices (standard first-order product-formula bound). -/
noncomputable def trotterSteps {dim : ℕ} (s : HamSimSpec dim) (ε : ℝ) : ℕ :=
  Nat.ceil (((s.L : ℝ) * s.Λ * s.t) ^ 2 / (2 * ε))

/-- Gate count of the Trotter circuit: `r` steps, each applying the `L`
    term-evolutions `e^{iH_l t/r}`. -/
noncomputable def trotterGateCount {dim : ℕ} (s : HamSimSpec dim) (ε : ℝ) : ℕ :=
  trotterSteps s ε * s.L

/-- **[HHL-AXIOM] Trotter–Suzuki error bound.** For `r = trotterSteps s ε` there
    is a circuit of at most `trotterGateCount s ε` term-evolution gates whose
    action approximates `e^{iAt}` to operator-norm `ε` (expressed on states).
    Mathlib has `Matrix.exp` but no product-formula error theorem, so this is
    axiomatized — it is the analytic crux of Hamiltonian-simulation cost. -/
axiom trotter_error_bound {dim : ℕ} (s : HamSimSpec dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit dim,
      (∀ ψ : QState dim,
        ‖applyGate (denote c) ψ - applyGate (hamiltonianUnitary s.A s.t) ψ‖
          ≤ ε * ‖ψ‖)
      ∧ (resources c).gateCount ≤ trotterGateCount s ε

/-- **Fault-tolerant T-count of Hamiltonian simulation**: each of the
    `trotterGateCount` term-evolutions is a rotation, Clifford+T-synthesized at
    per-gate accuracy `εg` for cost `tSynthCost εg`. -/
noncomputable def hamSimTCount {dim : ℕ} (s : HamSimSpec dim) (ε εg : ℝ) : ℕ :=
  trotterGateCount s ε * tSynthCost εg

theorem hamSimTCount_eq {dim : ℕ} (s : HamSimSpec dim) (ε εg : ℝ) :
    hamSimTCount s ε εg = trotterSteps s ε * s.L * tSynthCost εg := by
  rw [hamSimTCount, trotterGateCount]

/-- In QPE the clock applies controlled `U^{2^r}` for `r = 0 … n−1`, i.e. total
    evolution time `t·(2ⁿ − 1)`; so the QPE Hamiltonian-simulation T-count is the
    single-evolution cost scaled by the geometric clock factor. This is the
    dominant term in the whole HHL fault-tolerant estimate. -/
def qpeClockFactor (n : ℕ) : ℕ := 2 ^ n - 1

theorem qpeClockFactor_two : qpeClockFactor 2 = 3 := rfl

end HHL
