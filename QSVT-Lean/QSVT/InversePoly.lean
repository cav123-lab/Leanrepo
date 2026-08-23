import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The inverse polynomial exists

`inverse_poly_exists` asserts that `1/(κx)` is `ε`-approximable on `[1/κ, 1]` by
a polynomial that is bounded by `1` on `[−1,1]` and has definite parity.

## What this proof does and does not give

The docstring on the axiom described the Childs–Kothari–Somma construction and
its degree bound `O(κ log(κ/ε))`. **The formal statement asks for no such
bound** — `d` is bare-existentially quantified and related to neither `κ` nor
`ε`. So the statement is a Weierstrass-type claim, not an approximation-theory
estimate, and that is what is proved here.

This is worth stating plainly because it is the same gap as
`Cref{sec:vacuity}`, one notch weaker: not a statement satisfiable by a
degenerate witness, but a statement whose *docstring* promises strictly more
than the statement asks. Discharging it removes the axiom; it does **not**
establish the query count that `ResourceEstimate.inversionDegree` asserts, and
`inversionDegree` remains a free-standing definition with no proved link to the
`d` produced here.

## The construction

Weierstrass needs a continuous function on `[−1,1]` that agrees with `1/(κx)` on
`[1/κ, 1]`, is odd, and is bounded by `1`. Rather than glue pieces together we
use a closed form:

    clampedInv κ x = κx / max 1 ((κx)²)

For `|κx| ≤ 1` the denominator is `1`, so this is `κx`, which is bounded by `1`
and vanishes at `0`. For `|κx| ≥ 1` the denominator is `(κx)²`, so this is
`1/(κx)`. The two branches agree at `|κx| = 1`, and there is no case split to
prove continuous: `max 1 _ ≥ 1 > 0`, so it is a quotient of continuous functions
with nonvanishing denominator.

Oddness is likewise free — the numerator is odd and the denominator even — and
it is oddness that lets the parity requirement be met by symmetrising the
Weierstrass polynomial without damaging the approximation.
-/

namespace QSVT

open Polynomial

/-- The condition number's role: on the spectrum `[1/κ, 1]` we must approximate
    `1/x`, which is exactly where the `κ` in every HHL/QSVT cost bound comes
    from — `1/x` gets steep near `0`, so higher `κ` needs higher degree.

    Defined here rather than in `Applications` so that this file, which proves
    the approximation, does not have to import the file that consumes it. -/
noncomputable def inverseTarget (κ : ℝ) (x : ℝ) : ℝ := 1 / (κ * x)

/-- `κx` clamped to modulus `≤ 1`; equals `1/(κx)` once `|κx| ≥ 1`. -/
noncomputable def clampedInv (κ x : ℝ) : ℝ := κ * x / max 1 ((κ * x) ^ 2)

theorem one_le_max_sq (y : ℝ) : (1 : ℝ) ≤ max 1 (y ^ 2) := le_max_left _ _

theorem max_sq_pos (y : ℝ) : (0 : ℝ) < max 1 (y ^ 2) :=
  lt_of_lt_of_le zero_lt_one (one_le_max_sq y)

theorem clampedInv_odd (κ x : ℝ) : clampedInv κ (-x) = -clampedInv κ x := by
  rw [clampedInv, clampedInv, mul_neg, neg_sq, neg_div]

theorem continuous_clampedInv (κ : ℝ) : Continuous (clampedInv κ) := by
  refine Continuous.div ?_ ?_ (fun x => ne_of_gt (max_sq_pos (κ * x)))
  · exact continuous_const.mul continuous_id
  · exact continuous_const.max ((continuous_const.mul continuous_id).pow 2)

/-- The clamp is what makes the global bound free. -/
theorem abs_clampedInv_le_one (κ x : ℝ) : |clampedInv κ x| ≤ 1 := by
  rw [clampedInv, abs_div, abs_of_pos (max_sq_pos (κ * x))]
  rw [div_le_one (max_sq_pos (κ * x))]
  rcases le_total |κ * x| 1 with h | h
  · exact le_trans h (one_le_max_sq (κ * x))
  · refine le_trans ?_ (le_max_right 1 ((κ * x) ^ 2))
    calc |κ * x| = |κ * x| * 1 := (mul_one _).symm
      _ ≤ |κ * x| * |κ * x| := by
          exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = (κ * x) ^ 2 := by rw [← sq, sq_abs]

/-- On the domain of interest the clamp is exactly the target. -/
theorem clampedInv_eq_target {κ x : ℝ} (hκ : 1 ≤ κ) (h1 : 1 / κ ≤ x) (_h2 : x ≤ 1) :
    clampedInv κ x = 1 / (κ * x) := by
  have hκ0 : (0 : ℝ) < κ := lt_of_lt_of_le zero_lt_one hκ
  have hinv : κ * (1 / κ) = 1 := by field_simp
  have hx : 1 ≤ κ * x := by nlinarith [h1, hκ0, hinv]
  have hsq : (1 : ℝ) ≤ (κ * x) ^ 2 := by nlinarith
  rw [clampedInv, max_eq_right hsq]
  have hne : κ * x ≠ 0 := by positivity
  field_simp
  ring

/-! ### The symmetrised approximant

    Both applications need the same three things of a polynomial — a unit bound,
    a definite parity, and closeness to a target — so the argument is done once,
    parameterised by the parity `m`. Matrix inversion instantiates it at `m = 1`
    and Hamiltonian simulation at `m = 0`. -/

/-- The part of `q` with the parity of `m`. -/
noncomputable def parityPart (m : ℕ) (q : Polynomial ℝ) : Polynomial ℝ :=
  C (1 / 2 : ℝ) * (q + C ((-1 : ℝ) ^ m) * q.comp (-X))

theorem parityPart_eval (m : ℕ) (q : Polynomial ℝ) (x : ℝ) :
    (parityPart m q).eval x = (q.eval x + (-1) ^ m * q.eval (-x)) / 2 := by
  rw [parityPart, eval_mul, eval_C, eval_add, eval_mul, eval_C, eval_comp,
    eval_neg, eval_X]
  ring

theorem parityPart_natDegree_le (m : ℕ) (q : Polynomial ℝ) :
    (parityPart m q).natDegree ≤ q.natDegree := by
  refine le_trans (natDegree_C_mul_le _ _) ?_
  refine le_trans (natDegree_add_le _ _) ?_
  refine max_le le_rfl ?_
  refine le_trans (natDegree_C_mul_le _ _) ?_
  refine le_trans (natDegree_comp_le) ?_
  simp

theorem sq_neg_one (m : ℕ) : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- **Weierstrass, with a unit bound and a parity preserved.**

    The unit bound is obtained by rescaling, which costs a second `δ`; the
    parity is obtained by symmetrising, which costs nothing because the target
    already has that parity. -/
theorem exists_parity_poly_near (m : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ x : ℝ, |x| ≤ 1 → |f x| ≤ 1)
    (hpar : ∀ x : ℝ, f (-x) = (-1) ^ m * f x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ) (p : ℝ → ℝ),
      (∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1) ∧
      (∀ x : ℝ, p (-x) = (-1) ^ d * p x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x - f x| ≤ ε) := by
  classical
  set δ : ℝ := ε / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f
    hf.continuousOn δ hδ
  have hmem : ∀ x : ℝ, |x| ≤ 1 → x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    exact ⟨h1, h2⟩
  set r : Polynomial ℝ := parityPart m q with hrdef
  have hr : ∀ x : ℝ, |x| ≤ 1 → |r.eval x - f x| ≤ δ := by
    intro x hx
    have hnx : |(-x)| ≤ 1 := by rwa [abs_neg]
    have h1 := hq x (hmem x hx)
    have h2 := hq (-x) (hmem (-x) hnx)
    rw [hrdef, parityPart_eval]
    -- `(-1)^m * f(-x) = f x`: the parity applied twice is the identity.
    have hff : (-1 : ℝ) ^ m * f (-x) = f x := by
      rw [hpar x, ← mul_assoc, sq_neg_one m, one_mul]
    have hkey : (q.eval x + (-1) ^ m * q.eval (-x)) / 2 - f x
        = ((q.eval x - f x) + (-1) ^ m * (q.eval (-x) - f (-x))) / 2 := by
      linear_combination hff / 2
    rw [hkey, abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc |q.eval x - f x + (-1) ^ m * (q.eval (-x) - f (-x))|
        ≤ |q.eval x - f x| + |(-1 : ℝ) ^ m * (q.eval (-x) - f (-x))| := abs_add _ _
      _ = |q.eval x - f x| + |q.eval (-x) - f (-x)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ δ + δ := add_le_add (le_of_lt h1) (le_of_lt h2)
      _ = δ * 2 := by ring
  have hrbound : ∀ x : ℝ, |x| ≤ 1 → |r.eval x| ≤ 1 + δ := by
    intro x hx
    calc |r.eval x| = |(r.eval x - f x) + f x| := by rw [sub_add_cancel]
      _ ≤ |r.eval x - f x| + |f x| := abs_add _ _
      _ ≤ δ + 1 := add_le_add (hr x hx) (hb x hx)
      _ = 1 + δ := by ring
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  set p : Polynomial ℝ := C (1 / (1 + δ)) * r with hpdef
  have hpeval : ∀ x : ℝ, p.eval x = r.eval x / (1 + δ) := by
    intro x; rw [hpdef, eval_mul, eval_C]; ring
  refine ⟨2 * r.natDegree + m % 2, fun x => p.eval x, ⟨p, ?_, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · refine le_trans (natDegree_C_mul_le _ _) ?_
    omega
  · intro x hx
    show |Polynomial.eval x p| ≤ 1
    rw [hpeval, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact hrbound x hx
  · intro x
    show Polynomial.eval (-x) p
      = (-1) ^ (2 * r.natDegree + m % 2) * Polynomial.eval x p
    have hodd : r.eval (-x) = (-1) ^ m * r.eval x := by
      rw [hrdef, parityPart_eval, parityPart_eval, neg_neg]
      linear_combination (-(Polynomial.eval (-x) q) / 2) * sq_neg_one m
    have hsign : ((-1 : ℝ)) ^ (2 * r.natDegree + m % 2) = (-1) ^ m := by
      rw [pow_add, pow_mul]
      norm_num
      rcases Nat.even_or_odd m with he | ho
      · rw [Nat.even_iff.mp he, Even.neg_one_pow he]; norm_num
      · rw [Nat.odd_iff.mp ho, Odd.neg_one_pow ho]; norm_num
    rw [hpeval, hpeval, hodd, hsign]
    ring
  · intro x hx
    show |Polynomial.eval x p - f x| ≤ ε
    rw [hpeval]
    have hsplit : r.eval x / (1 + δ) - f x
        = (r.eval x - f x) / (1 + δ) + f x * (1 / (1 + δ) - 1) := by
      field_simp
      ring
    rw [hsplit]
    have hA : |(r.eval x - f x) / (1 + δ)| ≤ δ := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |r.eval x - f x| ≤ δ := hr x hx
        _ ≤ δ * (1 + δ) := by nlinarith
    have hB : |f x * (1 / (1 + δ) - 1)| ≤ δ := by
      rw [abs_mul]
      have hfac : |1 / (1 + δ) - 1| = δ / (1 + δ) := by
        rw [show 1 / (1 + δ) - 1 = -(δ / (1 + δ)) by field_simp, abs_neg,
          abs_of_pos (div_pos hδ hpos)]
      rw [hfac]
      calc |f x| * (δ / (1 + δ)) ≤ 1 * (δ / (1 + δ)) :=
            mul_le_mul_of_nonneg_right (hb x hx) (le_of_lt (div_pos hδ hpos))
        _ = δ / (1 + δ) := one_mul _
        _ ≤ δ := by rw [div_le_iff₀ hpos]; nlinarith
    calc |(r.eval x - f x) / (1 + δ) + f x * (1 / (1 + δ) - 1)|
        ≤ |(r.eval x - f x) / (1 + δ)| + |f x * (1 / (1 + δ) - 1)| := abs_add _ _
      _ ≤ δ + δ := add_le_add hA hB
      _ ≤ ε := by rw [hδdef]; linarith

/-- **`inverse_poly_exists`, proved.** Parity `1`: the target is odd. -/
theorem inverse_poly_exists_proof (κ ε : ℝ) (hκ : 1 ≤ κ) (hε : 0 < ε) :
    ∃ (d : ℕ) (p : ℝ → ℝ),
      (∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1) ∧
      (∀ x : ℝ, p (-x) = (-1) ^ d * p x) ∧
      (∀ x : ℝ, 1 / κ ≤ x → x ≤ 1 → |p x - inverseTarget κ x| ≤ ε) := by
  obtain ⟨d, p, hpoly, hbound, hparity, happrox⟩ :=
    exists_parity_poly_near 1 (clampedInv κ) (continuous_clampedInv κ)
      (fun x _ => abs_clampedInv_le_one κ x)
      (fun x => by rw [clampedInv_odd]; ring) ε hε
  refine ⟨d, p, hpoly, hbound, hparity, fun x h1 h2 => ?_⟩
  have hκ0 : (0 : ℝ) < κ := lt_of_lt_of_le zero_lt_one hκ
  have hx1 : |x| ≤ 1 := by
    rw [abs_le]
    refine ⟨by nlinarith [one_div_pos.mpr hκ0], h2⟩
  rw [inverseTarget, ← clampedInv_eq_target hκ h1 h2]
  exact happrox x hx1

/-- **`jacobi_anger_poly`, proved.** Parity `0`: `cos(xt)` is even.

    The same lemma as inversion at the other parity. No clamping is needed here
    because `cos` is already bounded by `1` everywhere, which is the only reason
    inversion needed `clampedInv` at all. -/
theorem jacobi_anger_poly_proof (t ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ) (p : ℝ → ℝ),
      (∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1) ∧
      (∀ x : ℝ, p (-x) = (-1) ^ d * p x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x - Real.cos (x * t)| ≤ ε) :=
  exists_parity_poly_near 0 (fun x => Real.cos (x * t))
    (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    (fun x _ => Real.abs_cos_le_one _)
    (fun x => by
      show Real.cos (-x * t) = (-1 : ℝ) ^ 0 * Real.cos (x * t)
      rw [neg_mul, Real.cos_neg, pow_zero, one_mul]) ε hε

end QSVT
