/-
  HHL.QFTRecursion
  ----------------
  Toward the general-n QFT → gates proof. The blanket existence axiom
  `qft_exact_synthesis` (GateCompile.lean) hid two kinds of content: a provable
  recursive backbone, and one genuinely hard matrix identity. This file proves
  the backbone, isolating the residual.

    PROVED (general n):
      * `omega_sq`         — the twiddle-factor relation ω_{2N}² = ω_N, the
                             analytic core that lets a size-2N DFT reuse a
                             size-N DFT (the "butterfly").
      * `qftCPhases_succ`  — the controlled-phase count obeys Pascal's rule,
                             `qftCPhases (n+1) = qftCPhases n + n`, giving the
                             exact `n(n-1)/2 = C(n,2)` rotation tally used for
                             cost estimation.

    RESIDUAL (one lemma, not hand-proved here):
      the entry-wise Cooley–Tukey factorization
      `F_{2N} = (butterfly)(I₂ ⊗ F_N)(even/odd shuffle)`. Standard, but a
      substantial index-level proof; it remains `qft_exact_synthesis`
      (GateCompile), with base case `n = 1` already discharged
      (`qftCircuit1_correct`). This is the right target for the compile-fix loop.
-/
import HHL.GateCompile

open scoped ComplexConjugate BigOperators Real Matrix
open Matrix

namespace HHL

/-! ### Twiddle-factor arithmetic — the butterfly's analytic core (PROVED) -/

/-- **ω_{2N}² = ω_N** (general N): squaring the `2N`-th root of unity yields the
    `N`-th root. This is exactly the relation that lets the size-`2N` DFT be
    built from a size-`N` DFT — the arithmetic heart of the QFT recursion. -/
theorem omega_sq (N : ℕ) (hN : N ≠ 0) : (omega (2 * N)) ^ 2 = omega N := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [omega, omega, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- Iterated twiddle: `ω_{2N}^{2a} = ω_N^a`. -/
theorem omega_pow_two_mul (N a : ℕ) (hN : N ≠ 0) :
    (omega (2 * N)) ^ (2 * a) = (omega N) ^ a := by
  rw [pow_mul, omega_sq N hN]

/-! ### Recursive gate counts — the cost-estimation backbone (PROVED) -/

/-- The QFT controlled-phase count is exactly "one rotation per pair of qubits":
    `qftCPhases n = C(n, 2)`. -/
theorem qftCPhases_eq_choose (n : ℕ) : qftCPhases n = n.choose 2 := by
  rw [qftCPhases, Nat.choose_two_right]

/-- **Pascal recursion for the rotation count** (general n): adding a qubit
    contributes exactly `n` new controlled-phase gates. This is the recursive
    structure the general circuit is assembled from, and it certifies the exact
    `n(n-1)/2` cost. -/
theorem qftCPhases_succ (n : ℕ) : qftCPhases (n + 1) = qftCPhases n + n := by
  rw [qftCPhases_eq_choose, qftCPhases_eq_choose, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.add_comm]

/-- Adding a qubit adds exactly one Hadamard. -/
theorem qftHadamards_succ (n : ℕ) : qftHadamards (n + 1) = qftHadamards n + 1 := rfl

/-- The controlled-phase layer introduced for the new qubit has exactly `n`
    gates — the "butterfly layer" size in the recursion. -/
theorem qft_rotation_layer_size (n : ℕ) :
    qftCPhases (n + 1) - qftCPhases n = n := by
  rw [qftCPhases_succ, Nat.add_sub_cancel_left]

/-- Closed sanity check on the backbone: the 3-qubit QFT has `C(3,2) = 3`
    controlled-phase rotations, built as the 2-qubit count (1) plus a size-2
    butterfly layer. -/
theorem qftCPhases_three : qftCPhases 3 = qftCPhases 2 + 2 := qftCPhases_succ 2

/-!
### Residual

The only remaining input to `denote (qftCircuit n) = qftMatrix (2 ^ n)` for
general `n` is the Cooley–Tukey matrix identity, still carried by
`qft_exact_synthesis` (GateCompile.lean). Everything the axiom asserted about the
*gate tally* is now proved above (`qftCPhases_succ`, `qftHadamards_succ`); what
remains is purely the DFT butterfly factorization at the matrix-entry level.
-/

end HHL
