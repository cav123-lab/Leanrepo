/-
  QSVT.IntervalSumSq
  ------------------
  **Toward Lukács' theorem**: the representation class for `[−1,1]`.

  Lukács' theorem says a polynomial nonnegative on `[−1,1]` of even degree `2m`
  can be written `A² + (1−x²)B²` with `deg A ≤ m`, `deg B ≤ m−1`. That is the
  QSP completion lemma (see `COMPLETION_ROADMAP.md`), and the interval analogue
  of `isSumSq_of_nonneg`, which is already proved.

  This file sets up the class and proves it closed under multiplication —
  the step the eventual induction needs in order to recombine extracted
  factors, exactly as `IsSumSq.mul` did on the line.

  The identity is Brahmagupta twisted by `t = 1 − x²`:

      (A² + tB²)(C² + tD²) = (AC − tBD)² + t(AD + BC)²

  which is the norm form of `ℝ[x][√t]`. Note the **minus** sign in the first
  bracket, where the line case has a plus — that is the whole difference.
-/
import QSVT.SumSq

namespace QSVT

open Polynomial

/-- `1 − X²`, the weight distinguishing the interval case from the line case. -/
noncomputable def wt : ℝ[X] := 1 - X ^ 2

@[simp] theorem wt_eval (x : ℝ) : wt.eval x = 1 - x ^ 2 := by simp [wt]

/-- Representable as `A² + (1−x²)B²` — the Lukács form. -/
def IsSumSqI (p : ℝ[X]) : Prop := ∃ A B : ℝ[X], p = A ^ 2 + wt * B ^ 2

/-- **Brahmagupta twisted by `t = 1 − x²`.** Note the sign: the line case pairs
    `(AC − BD, AD + BC)`, and here the first component picks up the weight. -/
theorem IsSumSqI.mul {p q : ℝ[X]} (hp : IsSumSqI p) (hq : IsSumSqI q) :
    IsSumSqI (p * q) := by
  obtain ⟨A, B, rfl⟩ := hp
  obtain ⟨C, D, rfl⟩ := hq
  exact ⟨A * C - wt * (B * D), A * D + B * C, by ring⟩

/-- A square is in the class, with `B = 0`. -/
theorem isSumSqI_sq (a : ℝ[X]) : IsSumSqI (a ^ 2) := ⟨a, 0, by ring⟩

/-- A nonnegative constant is in the class. -/
theorem isSumSqI_C {c : ℝ} (hc : 0 ≤ c) : IsSumSqI (C c) :=
  ⟨C (Real.sqrt c), 0, by rw [← C_pow, Real.sq_sqrt hc]; ring⟩

/-  NOT provable for free: `IsSumSq p → IsSumSqI p`.

    A first attempt used the witness `⟨a, 0⟩`, which silently drops `b²` — the
    identity `a² + b² = a² + (1−x²)·0²` is simply false. Nor is there a uniform
    witness: `1 + X²` is representable, but only as `(√2·X)² + (1−X²)·1²`, whose
    coefficients depend on the polynomial.

    The implication *is* true — a sum of two squares is nonnegative everywhere,
    hence on `[−1,1]` — but deriving it needs Lukács itself, so it is a
    consequence of the target theorem rather than a step toward it. -/

/-- The weight itself is in the class, via `A = 0`, `B = 1`. This is what lets
    a pair of simple roots at `+1` and `−1` be absorbed together. -/
theorem isSumSqI_wt : IsSumSqI wt := ⟨0, 1, by ring⟩

/-! ### This class is too coarse for the QSP completion

    `IsSumSqI` records only that *some* representation exists. The QSP
    completion lemma (`QSPPeel.qsp_completion`) needs a representation with
    **bounded degrees** (`deg A ≤ m`, `deg B < m` for a target of degree `2m`)
    and **definite parity**. Neither is recoverable from membership, because a
    single polynomial has representations both respecting and violating the
    bound.

    `X²` is the smallest witness. It has degree `2 = 2·1`, so Lukács would
    give `deg A ≤ 1`; but it also admits a representation with `deg A = 2`,
    since the leading terms of `A²` and `wt·B²` cancel. Concretely
    `(X²)² + (1−X²)·X² = X⁴ + X² − X⁴ = X²`.

    So proving `nonneg on [−1,1] → IsSumSqI p` — the theorem this file's
    roadmap is aimed at — would **not** discharge `qsp_completion`. Recording
    that here rather than discovering it after the induction is finished. -/

/-- The representation respecting the Lukács degree bound. -/
theorem isSumSqI_X_sq_small : IsSumSqI (X ^ 2) := ⟨X, 0, by rw [wt]; ring⟩

/-- A representation of the *same* polynomial violating it: `deg A = 2` where
    the bound says `≤ 1`. The leading terms cancel against the weight. -/
theorem isSumSqI_X_sq_large : IsSumSqI (X ^ 2) := ⟨X ^ 2, X, by rw [wt]; ring⟩

/-- **The class cannot imply the degree bound.** Both representations above are
    members, and they disagree on `deg A`, so no theorem of the form
    `IsSumSqI p → deg A ≤ …` can hold for the witness the class provides. -/
theorem isSumSqI_degree_underdetermined :
    ∃ A₁ B₁ A₂ B₂ : ℝ[X],
      (X ^ 2 : ℝ[X]) = A₁ ^ 2 + wt * B₁ ^ 2 ∧
      (X ^ 2 : ℝ[X]) = A₂ ^ 2 + wt * B₂ ^ 2 ∧
      A₁.degree ≠ A₂.degree :=
  ⟨X, 0, X ^ 2, X, by rw [wt]; ring, by rw [wt]; ring, by
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    decide⟩

/-- **The trivial converse**, on the interval only: members of the class are
    nonnegative on `[−1,1]`, since the weight is nonnegative exactly there.

    This is why the theorem is confined to the interval — off it the weight goes
    negative and the representation carries no sign information. -/
theorem IsSumSqI.eval_nonneg {p : ℝ[X]} (hp : IsSumSqI p) {x : ℝ}
    (hx : |x| ≤ 1) : 0 ≤ p.eval x := by
  obtain ⟨A, B, rfl⟩ := hp
  have hw : 0 ≤ 1 - x ^ 2 := by
    have := abs_le.mp hx
    nlinarith [this.1, this.2]
  simp only [eval_add, eval_mul, eval_pow, wt_eval]
  positivity

end QSVT
