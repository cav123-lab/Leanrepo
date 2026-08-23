/-
  QSVT.Chebyshev
  --------------
  Chebyshev polynomials of the first kind — the natural basis for QSVT, because
  a length-`d` QSP phase sequence realizes exactly the degree-`d` polynomials,
  and the Chebyshev basis is what qubitization produces "for free" (the walk
  operator's `k`-th power acts as `T_k` on each invariant 2-D subspace).

  Everything here is proved from first principles: the recurrence is definitional,
  and the cosine identity `T n (cos θ) = cos (n θ)` — the bridge from polynomials
  to rotations, and the reason QSP works at all — is proved by strong induction.
-/
import Mathlib

open scoped BigOperators
open Real

namespace QSVT

/-- Chebyshev polynomial of the first kind, as a function ℝ → ℝ:
    `T₀ = 1`, `T₁ = x`, `T_{n+2}(x) = 2x·T_{n+1}(x) − T_n(x)`. -/
noncomputable def chebT : ℕ → ℝ → ℝ
  | 0,     _ => 1
  | 1,     x => x
  | (n+2), x => 2 * x * chebT (n+1) x - chebT n x

@[simp] theorem chebT_zero (x : ℝ) : chebT 0 x = 1 := rfl
@[simp] theorem chebT_one (x : ℝ) : chebT 1 x = x := rfl

/-- The defining three-term recurrence. -/
theorem chebT_succ_succ (n : ℕ) (x : ℝ) :
    chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := rfl

/-- **The cosine identity: `T n (cos θ) = cos (n θ)`.**
    This is the mathematical heart of Quantum Signal Processing — it is why a
    product of rotations realizes a polynomial. Proved by two-step induction from
    the product-to-sum formula `cos(a+b) + cos(a−b) = 2 cos a cos b`. -/
theorem chebT_cos (n : ℕ) (θ : ℝ) : chebT n (Real.cos θ) = Real.cos (n * θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | (m + 2) =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      -- normalize `↑(m+1)` to `↑m + 1` and `↑(m+2)` to `↑m + 2` everywhere
      push_cast at h1 h0 ⊢
      have key : Real.cos (((m : ℝ) + 2) * θ) + Real.cos ((m : ℝ) * θ)
          = 2 * Real.cos θ * Real.cos (((m : ℝ) + 1) * θ) := by
        have e1 : ((m : ℝ) + 2) * θ = ((m : ℝ) + 1) * θ + θ := by ring
        have e2 : (m : ℝ) * θ = ((m : ℝ) + 1) * θ - θ := by ring
        rw [e1, e2, Real.cos_add, Real.cos_sub]
        ring
      rw [chebT_succ_succ, h1, h0]
      linarith [key]

/-- `T n` maps `[−1, 1]` into `[−1, 1]` — the boundedness QSP requires of any
    achievable polynomial. Proved via the cosine identity on that interval. -/
theorem chebT_abs_le_one {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |chebT n x| ≤ 1 := by
  obtain ⟨θ, hθ⟩ : ∃ θ, Real.cos θ = x :=
    ⟨Real.arccos x, Real.cos_arccos (by cases abs_le.mp hx; linarith)
      (by cases abs_le.mp hx; linarith)⟩
  rw [← hθ, chebT_cos]
  exact Real.abs_cos_le_one _

/-- Parity: `T n` is even for even `n`, odd for odd `n`. QSVT can only realize
    definite-parity polynomials, so this is a genuine structural constraint. -/
theorem chebT_neg (n : ℕ) (x : ℝ) : chebT n (-x) = (-1) ^ n * chebT n x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | (m + 2) =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      rw [chebT_succ_succ, chebT_succ_succ, h1, h0]
      ring

end QSVT
