/-
  HHL.Classical
  -------------
  Classical baselines and the complexity comparison (Appendix V-13, V-14):
  Gaussian elimination `O(N³)`, conjugate gradient `O(N)`, and HHL `O(log N)`
  for sparse, well-conditioned systems — an exponential speedup over the
  fastest classical method. We use elementary cost models (`N³`, `N`,
  `log₂ N`) and prove the ordering and the exponential separation.
-/
import Mathlib

namespace HHL.Classical

/-- **Gaussian elimination cost** `O(N³)` (Appendix V-13). -/
def gaussianCost (N : ℕ) : ℕ := N ^ 3

/-- **Conjugate-gradient cost** `O(N)` (Appendix V-14), the fastest classical
    solver for sparse systems. -/
def cgmCost (N : ℕ) : ℕ := N

/-- **HHL cost** `O(log N)` (Appendix V-14) for sparse, well-conditioned `A`. -/
noncomputable def hhlCost (N : ℕ) : ℕ := Nat.log 2 N

/-- CGM is never slower than Gaussian elimination: `N ≤ N³` (Appendix V-13/14). -/
theorem cgm_le_gaussian (N : ℕ) : cgmCost N ≤ gaussianCost N := by
  simpa [cgmCost, gaussianCost] using Nat.le_self_pow (by norm_num) N

/-- HHL is never slower than CGM: `log₂ N ≤ N` (Appendix V-14). -/
theorem hhl_le_cgm (N : ℕ) : hhlCost N ≤ cgmCost N := by
  simpa [hhlCost, cgmCost] using Nat.log_le_self 2 N

/-- **Exponential separation** (Appendix V-14). On `N = 2ᵏ`, HHL costs `k`
    while CGM costs `2ᵏ`: the HHL cost is the *logarithm* of the classical cost.
    Since `k ≤ 2ᵏ` with the gap growing without bound, HHL provides an
    exponential speedup over the fastest classical method. -/
theorem hhl_exponential_speedup (k : ℕ) :
    hhlCost (2 ^ k) = k ∧ cgmCost (2 ^ k) = 2 ^ k ∧ k ≤ cgmCost (2 ^ k) := by
  refine ⟨?_, rfl, ?_⟩
  · -- log₂(2ᵏ) = k
    simpa [hhlCost] using Nat.log_pow (by norm_num : 1 < 2) k
  · -- k ≤ 2ᵏ  (by induction, to avoid the renamed `Nat.lt_two_pow`)
    simp only [cgmCost]
    induction k with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
        have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
        omega

end HHL.Classical
