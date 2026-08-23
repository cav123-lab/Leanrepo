/-
  Stabilizer — a first genuine quantum-error-correction layer  (DRAFT · M1, v2)
  =============================================================================
  The 3-qubit bit-flip code [[3,1,1]]. Every claim here was first checked
  NUMERICALLY (numpy) to be true; this file is the Lean proof of the same facts.

  Standalone draft — NOT imported by `HHL.lean`, so it cannot affect the build.
  Check with:  lake env lean Stabilizer.lean

  v2 fixes vs the first draft: prove diagonal equalities by `ext … ; split`
  (rather than `congr`, which would not peel `diagonal`); mark `CodeSpace`
  `noncomputable`; state error detection with `-v` (not `(-1) • v`); reduce the
  `mulVec`-on-a-basis-vector facts by `fin_cases` + `simp` + `decide`.

  Convention: i : Fin 8 encodes bits i = 4·q₀ + 2·q₁ + q₂, so q₀ = i/4,
  q₁ = i/2 % 2, q₂ = i % 2.  |000⟩ = Pi.single 0 1,  |111⟩ = Pi.single 7 1.
-/
import Mathlib

open scoped BigOperators Matrix
open Matrix

-- the `fin_cases <;> simp <;> closer` proofs trip a style linter harmlessly
set_option linter.unnecessarySeqFocus false

namespace Stabilizer

/-! ### Paulis and the two stabilizer generators (these already compiled) -/

/-- `±1` sign `(-1)^(a+b)` for a two-qubit `Z⊗Z` diagonal entry. -/
def zsign (a b : ℕ) : ℂ := if (a + b) % 2 = 0 then 1 else -1

/-- Stabilizer `S₁ = Z₀Z₁` on ℂ⁸ (diagonal, entry `(-1)^{q₀+q₁}`). -/
def S1 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal (fun i => zsign (i.val / 4) (i.val / 2 % 2))

/-- Stabilizer `S₂ = Z₁Z₂` on ℂ⁸ (diagonal, entry `(-1)^{q₁+q₂}`). -/
def S2 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal (fun i => zsign (i.val / 2 % 2) (i.val % 2))

/-- **Logical X** `X₀X₁X₂`: flips all three bits, `i ↦ 7 - i`. -/
def logX : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of (fun i j => if (j : ℕ) = 7 - (i : ℕ) then 1 else 0)

/-! ### M1 theorem ladder -/

/-- **T1 — the stabilizers commute.** Two diagonal matrices, entries in ℂ. -/
theorem S1_comm_S2 : S1 * S2 = S2 * S1 := by
  rw [S1, S2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Pi.mul_apply]
  split <;> ring

/-- **T2 — each generator is an involution** (`S² = I`), so eigenvalues are `±1`. -/
theorem S1_involutive : S1 * S1 = 1 := by
  rw [S1, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.mul_apply]
  split
  · simp only [zsign]; split <;> norm_num
  · rfl

theorem S2_involutive : S2 * S2 = 1 := by
  rw [S2, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.mul_apply]
  split
  · simp only [zsign]; split <;> norm_num
  · rfl

/-! The **code states** are the joint `+1` eigenvectors of both stabilizers —
    this *is* the content of "they live in the code space". -/

theorem S1_fix_zero : Matrix.mulVec S1 (Pi.single (0 : Fin 8) (1 : ℂ))
    = Pi.single (0 : Fin 8) (1 : ℂ) := by
  funext i
  fin_cases i <;>
    simp [S1, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      Fin.sum_univ_eight, zsign]

theorem S2_fix_zero : Matrix.mulVec S2 (Pi.single (0 : Fin 8) (1 : ℂ))
    = Pi.single (0 : Fin 8) (1 : ℂ) := by
  funext i
  fin_cases i <;>
    simp [S2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      Fin.sum_univ_eight, zsign]

theorem S1_fix_seven : Matrix.mulVec S1 (Pi.single (7 : Fin 8) (1 : ℂ))
    = Pi.single (7 : Fin 8) (1 : ℂ) := by
  funext i
  fin_cases i <;>
    simp [S1, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      Fin.sum_univ_eight, zsign] <;>
    (first | rfl | (intro h; exact absurd h (by decide)))

theorem S2_fix_seven : Matrix.mulVec S2 (Pi.single (7 : Fin 8) (1 : ℂ))
    = Pi.single (7 : Fin 8) (1 : ℂ) := by
  funext i
  fin_cases i <;>
    simp [S2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      Fin.sum_univ_eight, zsign] <;>
    (first | rfl | (intro h; exact absurd h (by decide)))

/-- **T4 — a single bit-flip error is DETECTED** (the heart of QEC): an `X` on
    qubit 2 sends `|000⟩ ↦ |001⟩`, which lands in the `−1` eigenspace of `S₂` —
    the syndrome measurement returns `−1`. -/
theorem error_detected_q2 :
    Matrix.mulVec S2 (Pi.single (1 : Fin 8) (1 : ℂ))
      = - Pi.single (1 : Fin 8) (1 : ℂ) := by
  funext i
  fin_cases i <;>
    simp [S2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      Pi.neg_apply, Fin.sum_univ_eight, zsign]

/-- **T6 — logical X maps `|000⟩` to `|111⟩`.** -/
theorem logX_zero :
    Matrix.mulVec logX (Pi.single (0 : Fin 8) (1 : ℂ)) = Pi.single (7 : Fin 8) (1 : ℂ) := by
  funext i
  fin_cases i <;>
    simp [logX, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
      Fin.sum_univ_eight] <;>
    decide

/-! ### The code space as a subspace, and the two capstones

    The genuinely harder facts (subspace dimension / operator commutation): logical
    X preserves the code space (`logX_comm_S1`) and the code space is exactly the
    2-dimensional logical qubit (`codeSpace_eq_span`). Both are now fully PROVED —
    the whole M1 layer is machine-verified, with no axiom and no unproved gap. -/

/-- The **code space**: joint `+1` eigenspace of the stabilizers. -/
noncomputable def CodeSpace : Submodule ℂ (Fin 8 → ℂ) :=
  (LinearMap.ker (Matrix.mulVecLin S1 - LinearMap.id)) ⊓
  (LinearMap.ker (Matrix.mulVecLin S2 - LinearMap.id))

theorem mem_codeSpace_zero : (Pi.single (0 : Fin 8) (1 : ℂ)) ∈ CodeSpace := by
  rw [CodeSpace, Submodule.mem_inf]
  refine ⟨?_, ?_⟩ <;>
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
      LinearMap.id_apply, sub_eq_zero]
  · exact S1_fix_zero
  · exact S2_fix_zero

theorem mem_codeSpace_seven : (Pi.single (7 : Fin 8) (1 : ℂ)) ∈ CodeSpace := by
  rw [CodeSpace, Submodule.mem_inf]
  refine ⟨?_, ?_⟩ <;>
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
      LinearMap.id_apply, sub_eq_zero]
  · exact S1_fix_seven
  · exact S2_fix_seven

/-- **T6b — logical X preserves the code space** (`logX·S₁ = S₁·logX`).
    A 64-entry matrix identity; `X⊗X⊗X` and `Z₀Z₁` share two qubits, so the two
    sign flips cancel. -/
theorem logX_comm_S1 : logX * S1 = S1 * logX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true })
      [logX, S1, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
       Fin.sum_univ_eight, zsign]

/-- **T5 — capstone: the code space is exactly the logical qubit**
    (`= span{|000⟩, |111⟩}`, dimension 2). `⊇` is the two membership lemmas; `⊆` is
    the support argument — a state fixed by both `Z`-stabilizers has zero amplitude
    on indices 1–6 (each carries a `zsign = −1` in `S₁` or `S₂`, so `−v i = v i`
    forces `v i = 0`), hence equals `v₀|000⟩ + v₇|111⟩`. -/
theorem codeSpace_eq_span :
    CodeSpace = Submodule.span ℂ
      {Pi.single (0 : Fin 8) (1 : ℂ), Pi.single (7 : Fin 8) (1 : ℂ)} := by
  apply le_antisymm
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
        sub_eq_zero] at hv1 hv2
    have hz : ∀ i : Fin 8, i ≠ 0 → i ≠ 7 → v i = 0 := by
      intro i hi0 hi7
      have e1 := congrFun hv1 i
      have e2 := congrFun hv2 i
      fin_cases i <;>
        simp_all (config := { decide := true })
          [S1, S2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_eight,
           zsign] <;>
        (first | linear_combination (-1/2 : ℂ) * e1 | linear_combination (-1/2 : ℂ) * e2)
    have key : v = v 0 • (Pi.single (0 : Fin 8) (1 : ℂ) : Fin 8 → ℂ)
                 + v 7 • (Pi.single (7 : Fin 8) (1 : ℂ) : Fin 8 → ℂ) := by
      funext i
      rcases eq_or_ne i 0 with rfl | h0
      · simp [Pi.single_apply]
      · rcases eq_or_ne i 7 with rfl | h7
        · simp [Pi.single_apply]
        · rw [hz i h0 h7]; simp [Pi.single_apply, h0, h7]
    rw [key]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨mem_codeSpace_zero, mem_codeSpace_seven⟩

end Stabilizer
