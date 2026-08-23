/-
  QSVT.SelfInversive
  ------------------
  **Fejér–Riesz, step 1: the self-inversive symmetry.**

  For a real trigonometric polynomial `R(θ) = Σ_{k=-N}^{N} r_k e^{ikθ}` the
  reality condition is `r_{-k} = conj (r_k)`. Clearing denominators with
  `Q(z) = z^N · R(z)` turns that into a symmetry of the *coefficients* of an
  ordinary polynomial of degree `≤ 2N`:

      Q.coeff j = conj (Q.coeff (2N − j))

  which is the definition below. Its consequence — proved here — is the
  functional equation

      Q(z) = z^{2N} · conj (Q (1 / conj z))          (z ≠ 0)

  from which the root pairing `α ↦ 1/ᾱ` is immediate: this is the structure that
  makes Fejér–Riesz work, and the reason the *exterior* roots that obstruct
  Lukács in `x`-coordinates become tractable in `z`-coordinates.

  Deliberately independent of any trigonometric-polynomial type: everything here
  is about `ℂ[X]`, so it transplants.
-/
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace QSVT

open Polynomial Finset

/-- `Q` has conjugate-symmetric coefficients about `N`. -/
def SelfInversive (N : ℕ) (Q : ℂ[X]) : Prop :=
  ∀ j, j ≤ 2 * N → Q.coeff j = (starRingEnd ℂ) (Q.coeff (2 * N - j))

/-- The symmetry read in the other direction. -/
theorem SelfInversive.conj_coeff {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    {j : ℕ} (hj : j ≤ 2 * N) :
    (starRingEnd ℂ) (Q.coeff (2 * N - j)) = Q.coeff j :=
  (hQ j hj).symm

/-- Reflecting the index twice is the identity, on the relevant range. -/
theorem SelfInversive.coeff_reflect {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    {j : ℕ} (hj : j ≤ 2 * N) :
    (starRingEnd ℂ) (Q.coeff j) = Q.coeff (2 * N - j) := by
  have h := hQ (2 * N - j) (by omega)
  rw [show 2 * N - (2 * N - j) = j by omega] at h
  rw [h]

/-- **The functional equation.**

    `Q(z) = z^{2N} · conj (Q (1 / conj z))` for `z ≠ 0`. Roots therefore pair as
    `α ↦ 1 / conj α`, which is the whole point. -/
theorem eval_selfInversive {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    (hdeg : Q.natDegree < 2 * N + 1) {z : ℂ} (hz : z ≠ 0) :
    Q.eval z
      = z ^ (2 * N) * (starRingEnd ℂ) (Q.eval (1 / (starRingEnd ℂ) z)) := by
  have hcz : (starRingEnd ℂ) z ≠ 0 := by
    simpa using hz
  rw [eval_eq_sum_range' hdeg, eval_eq_sum_range' hdeg, map_sum, mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ 2 * N := by
    have := Finset.mem_range.mp hj; omega
  have hidx : 2 * N + 1 - 1 - j = 2 * N - j := by omega
  rw [hidx]
  -- conj of the summand
  rw [map_mul, map_pow, map_div₀, map_one, starRingEnd_self_apply]
  -- z ^ (2N) * (conj c_{2N-j} * (1/z) ^ (2N-j))  =  c_j * z ^ j
  -- goal: `c_{2N−j} · z^{2N−j} = z^{2N} · (conj c_j · (1/z)^j)`
  rw [← hQ.coeff_reflect hjle, one_div, inv_pow]
  have hpow : z ^ (2 * N - j) = z ^ (2 * N) * ((z ^ j)⁻¹) := by
    rw [pow_sub₀ z hz hjle]
  rw [hpow]
  ring

/-- **Roots pair under `α ↦ 1/ᾱ`.**

    Immediate from the functional equation, since `z ^ 2N ≠ 0`. This is the
    pairing that makes Fejér–Riesz possible: one root is selected from each
    pair, and the selected multiset assembles into `P`.

    It is also why *exterior* roots — the obstruction to Lukács in
    `x`-coordinates, see `COMPLETION_ROADMAP.md` — become tractable here: off the
    unit circle a root and its partner sit strictly inside and strictly outside,
    so "choose the inside one" is well defined. -/
theorem isRoot_inv_conj {N : ℕ} {Q : ℂ[X]} (hQ : SelfInversive N Q)
    (hdeg : Q.natDegree < 2 * N + 1) {z : ℂ} (hz : z ≠ 0) (h : Q.IsRoot z) :
    Q.IsRoot (1 / (starRingEnd ℂ) z) := by
  have heq := eval_selfInversive hQ hdeg hz
  rw [Polynomial.IsRoot] at h ⊢
  rw [h] at heq
  have hzp : z ^ (2 * N) ≠ 0 := pow_ne_zero _ hz
  have hconj : (starRingEnd ℂ) (Q.eval (1 / (starRingEnd ℂ) z)) = 0 := by
    rcases mul_eq_zero.mp heq.symm with h1 | h2
    · exact absurd h1 hzp
    · exact h2
  have h' := congrArg (starRingEnd ℂ) hconj
  rwa [starRingEnd_self_apply, map_zero] at h'

/-! ### On the unit circle the functional equation collapses

    For `‖z‖ = 1` we have `1 / conj z = z`, so `eval_selfInversive` becomes
    `Q(z) = z^{2N} · conj (Q z)`. Equivalently `Q(z)/z^N` is **real** — which is
    the "`R` is real-valued" half of Fejér–Riesz step 3, obtained without any
    `θ`-parametrisation. -/

theorem conj_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj]
  norm_cast
  rw [Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hz]
  norm_num

theorem one_div_conj_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    1 / (starRingEnd ℂ) z = z := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact one_ne_zero hz.symm
  have hcz0 : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
  rw [div_eq_iff hcz0]
  exact (conj_mul_self_of_norm_one hz).symm

/-- **On the circle, `Q` is `z^{2N}` times its own conjugate.** -/
theorem eval_eq_pow_mul_conj_of_norm_one {N : ℕ} {Q : ℂ[X]}
    (hQ : SelfInversive N Q) (hdeg : Q.natDegree < 2 * N + 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    Q.eval z = z ^ (2 * N) * (starRingEnd ℂ) (Q.eval z) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact one_ne_zero hz.symm
  have h := eval_selfInversive hQ hdeg hz0
  rwa [one_div_conj_of_norm_one hz] at h

/-- **`Q(z)/z^N` is real on the unit circle.**

    This is the hypothesis Fejér–Riesz takes as `hR_real`: the trigonometric
    polynomial `R` recovered from `Q` by dividing out `z^N` is real-valued.
    Everything here is algebra — the *non-negativity* of `R`, and hence the
    even-multiplicity statement for circle roots, is the genuinely analytic
    part and is not addressed by this file. -/
theorem conj_eval_div_pow_of_norm_one {N : ℕ} {Q : ℂ[X]}
    (hQ : SelfInversive N Q) (hdeg : Q.natDegree < 2 * N + 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) (Q.eval z / z ^ N) = Q.eval z / z ^ N := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact one_ne_zero hz.symm
  have hpow0 : (z : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ hz0
  have heq := eval_eq_pow_mul_conj_of_norm_one hQ hdeg hz
  have hcz : (starRingEnd ℂ) z = z⁻¹ := by
    have := conj_mul_self_of_norm_one hz
    field_simp
    linear_combination this
  have hconj : (starRingEnd ℂ) (Q.eval z) = Q.eval z / z ^ (2 * N) := by
    rw [eq_div_iff hpow0, mul_comm]
    exact heq.symm
  rw [map_div₀, map_pow, hcz, inv_pow, hconj]
  field_simp
  ring

end QSVT
