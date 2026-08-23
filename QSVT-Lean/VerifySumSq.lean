/-
  Trust boundary for the Mathlib contribution.

  Run:  lake env lean VerifySumSq.lean

  Expect every result to rest on `[propext, Classical.choice, Quot.sound]` only
  — no QSVT axioms anywhere. This is a self-contained classical theorem, not a
  consequence of anything assumed in this project.
-/
import QSVT.NonnegSumSq

open QSVT

#print axioms QSVT.isSumSq_of_nonneg
#print axioms QSVT.isSumSq_iff_nonneg

-- the supporting chain
#print axioms QSVT.IsSumSq.mul
#print axioms QSVT.sq_dvd_of_nonneg_of_isRoot
#print axioms QSVT.eval_nonneg_of_sq_mul_nonneg
#print axioms QSVT.map_posQuad
#print axioms QSVT.posQuad_dvd_of_aeval_eq_zero
#print axioms QSVT.exists_factor_of_isRoot
#print axioms QSVT.exists_factor_of_im_ne_zero
