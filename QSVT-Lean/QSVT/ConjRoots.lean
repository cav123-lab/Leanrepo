/-
  QSVT.ConjRoots
  --------------
  **For the `fejer_riesz_real` upstream proposal.**

  The addition proposed to `FourierBochnerLean` needs the root multiset of a
  *real* polynomial to be closed under complex conjugation — that, combined with
  their existing closure under `α ↦ 1/ᾱ`, is what permits a conjugation-closed
  root selection and hence a real factor.

  That closure is not specific to their development: it is a fact about
  `Polynomial ℝ` mapped into `ℂ`, provable from Mathlib alone. Proving it here
  means it can be handed over ready-made rather than described in prose.

  Written against the toolchain that builds in this project, not theirs, so it
  is a statement-and-proof to transplant rather than a compiled contribution.
-/
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace QSVT

open Polynomial

/-- Evaluating the complexification at `z` is `aeval z`. -/
theorem eval_map_eq_aeval (p : ℝ[X]) (z : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval z = Polynomial.aeval z p := by
  rw [Polynomial.aeval_def, Polynomial.eval_map]

/-- **The complexification of a real polynomial has conjugation-closed roots.**

    Immediate from `Polynomial.aeval_conj`, which says `aeval` commutes with
    conjugation for real coefficients. Stated as an iff so it can be used in
    either direction when partitioning a root multiset. -/
theorem isRoot_map_conj_iff (p : ℝ[X]) (z : ℂ) :
    (p.map (algebraMap ℝ ℂ)).IsRoot ((starRingEnd ℂ) z)
      ↔ (p.map (algebraMap ℝ ℂ)).IsRoot z := by
  constructor
  · intro h
    have h' : Polynomial.aeval ((starRingEnd ℂ) z) p = 0 := by
      rw [← eval_map_eq_aeval]; exact h
    rw [Polynomial.aeval_conj] at h'
    have := congrArg (starRingEnd ℂ) h'
    rw [starRingEnd_self_apply, map_zero] at this
    rw [Polynomial.IsRoot, eval_map_eq_aeval]
    exact this
  · intro h
    have h' : Polynomial.aeval z p = 0 := by
      rw [← eval_map_eq_aeval]; exact h
    rw [Polynomial.IsRoot, eval_map_eq_aeval, Polynomial.aeval_conj, h', map_zero]

/-- The conjugate of a root is a root — the direction usually applied. -/
theorem isRoot_map_conj (p : ℝ[X]) {z : ℂ}
    (h : (p.map (algebraMap ℝ ℂ)).IsRoot z) :
    (p.map (algebraMap ℝ ℂ)).IsRoot ((starRingEnd ℂ) z) :=
  (isRoot_map_conj_iff p z).mpr h

/-- Conjugation fixes the modulus, so it preserves the partition of roots by
    `‖·‖` — in particular it maps roots inside the unit disc to roots inside it.

    This is the compatibility the selection argument needs: conjugation permutes
    the reflection pairs `{α, 1/ᾱ}` rather than crossing between inside and
    outside. -/
theorem norm_conj_eq (z : ℂ) : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by
  simp

/-- Conjugation commutes with the circle reflection `α ↦ 1/ᾱ`. Together with
    `isRoot_map_conj` and `norm_conj_eq`, this is what makes a simultaneously
    inside-closed and conjugation-closed root selection possible. -/
theorem conj_comm_reflect {z : ℂ} (hz : z ≠ 0) :
    (starRingEnd ℂ) (1 / (starRingEnd ℂ) z) = 1 / (starRingEnd ℂ) ((starRingEnd ℂ) z) := by
  simp [starRingEnd_self_apply]

end QSVT
