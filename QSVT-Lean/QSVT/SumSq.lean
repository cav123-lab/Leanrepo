/-
  QSVT.SumSq
  ----------
  **Mathlib contribution, step 2**: the algebraic core of
  *a real polynomial nonnegative on `ℝ` is a sum of two squares*.

  Being a sum of two squares is closed under multiplication — the
  Brahmagupta–Fibonacci identity, which is just `ring` once stated. That is what
  lets the eventual induction multiply its factors back together: each real root
  contributes `(X − r)²`, each conjugate pair of complex roots contributes a
  positive-definite quadratic, and both are sums of two squares.

  No analysis here and no factorisation; those are step 3. This file is
  deliberately small and self-contained.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace QSVT

open Polynomial

/-- A real polynomial that is a sum of two squares. -/
def IsSumSq (p : ℝ[X]) : Prop := ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2

/-- **Brahmagupta–Fibonacci.** Sums of two squares are closed under
    multiplication: `(a² + b²)(c² + d²) = (ac − bd)² + (ad + bc)²`. -/
theorem IsSumSq.mul {p q : ℝ[X]} (hp : IsSumSq p) (hq : IsSumSq q) :
    IsSumSq (p * q) := by
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨c, d, rfl⟩ := hq
  exact ⟨a * c - b * d, a * d + b * c, by ring⟩

/-- A nonnegative constant is a sum of two squares. -/
theorem isSumSq_C {c : ℝ} (hc : 0 ≤ c) : IsSumSq (C c) :=
  ⟨C (Real.sqrt c), 0, by rw [← C_pow, Real.sq_sqrt hc]; ring⟩

/-- A square is a sum of two squares. -/
theorem isSumSq_sq (a : ℝ[X]) : IsSumSq (a ^ 2) :=
  ⟨a, 0, by ring⟩

/-- **A completed square with nonnegative remainder.** This is the shape a
    positive-definite real quadratic takes: `(X − z.re)² + (|z|² − z.re²)`,
    the real factor coming from a conjugate pair of complex roots. -/
theorem isSumSq_completedSquare (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq ((X - C a) ^ 2 + C c) :=
  ⟨X - C a, C (Real.sqrt c), by rw [← C_pow, Real.sq_sqrt hc]⟩

/-- Sums of two squares are nonnegative where they are evaluated. This is the
    trivial direction, and it is worth recording: it says the target theorem's
    conclusion actually implies its hypothesis, so the eventual statement is an
    equivalence rather than a one-way implication. -/
theorem IsSumSq.eval_nonneg {p : ℝ[X]} (hp : IsSumSq p) (x : ℝ) :
    0 ≤ p.eval x := by
  obtain ⟨a, b, rfl⟩ := hp
  simp only [eval_add, eval_pow]
  positivity

end QSVT
