/-
  QSVT.GateSemantics
  ------------------
  **Connecting the cost model to the algorithm.**

  `GateCompile.qsvtGates` counts gates in a list, and `qsvtGates_length` proves
  the count. But `qsvtGates` appears nowhere else in the development and no
  theorem relates it to `qspSequence` or `qsvtCircuit` — so the counts are
  counts of an object with no proved connection to what is being costed.

  That is the defect `AUDIT_4.md` §4b identifies in Lean-QuantumAlg's
  `Circuit.abstract`, present here in our own resource layer. It survived the
  earlier audits because they read the proof files and took the cost files at
  their word.

  This file fixes it, additively — the existing `qsvtGates` and its theorems are
  left untouched, so nothing breaks:

  * `qspGates` is the corrected construction: `d + 1` phases, `d` queries,
    matching the repaired `qspSequence` (see `CORRECTNESS_AUDIT.md` §0). The old
    `qsvtGates` emits one query too many.
  * `denote_qspGates` proves the gate list **denotes the QSP sequence**. This is
    what turns a gate count into a gate count *of something*.
  * `qspGates_length` then costs the corrected circuit.

  The connection theorem takes the gates as parameters constrained by their `U`
  fields, so it applies to any labelling scheme.
-/
import QSVT.GateCompile
import QSVT.QSP

namespace QSVT

open Polynomial

/-- **The corrected QSP gate list**: `d + 1` phases interleaved with `d`
    queries, ending on a phase. -/
noncomputable def qspGates {N : ℕ} (query : Gate N) (phase : ℝ → Gate N) :
    List ℝ → Circuit N
  | []        => []
  | [φ]       => [phase φ]
  | (φ :: φs) => phase φ :: query :: qspGates query phase φs

@[simp] theorem qspGates_nil {N : ℕ} (query : Gate N) (phase : ℝ → Gate N) :
    qspGates query phase [] = [] := rfl

@[simp] theorem qspGates_singleton {N : ℕ} (query : Gate N) (phase : ℝ → Gate N)
    (φ : ℝ) : qspGates query phase [φ] = [phase φ] := rfl

@[simp] theorem qspGates_cons_cons {N : ℕ} (query : Gate N) (phase : ℝ → Gate N)
    (φ ψ : ℝ) (φs : List ℝ) :
    qspGates query phase (φ :: ψ :: φs)
      = phase φ :: query :: qspGates query phase (ψ :: φs) := rfl

/-- **The gate list denotes the QSP sequence.**

    Stated over arbitrary gates whose matrices are the signal and phase
    operators, so it is independent of the labelling used for resource
    accounting. -/
theorem denote_qspGates {x : ℝ} (query : Gate 2) (phase : ℝ → Gate 2)
    (hq : query.U = W x) (hp : ∀ φ, (phase φ).U = phaseOp φ) :
    ∀ φs : List ℝ, denote (qspGates query phase φs) = qspSequence x φs
  | []        => by simp
  | [φ]       => by simp [hp, qspSequence]
  | (φ :: ψ :: φs) => by
      rw [qspGates_cons_cons, denote_cons, denote_cons, hp, hq,
        denote_qspGates query phase hq hp (ψ :: φs), qspSequence_cons_cons,
        mul_assoc]

/-- **Gate count of the corrected circuit.** Stated without truncated
    subtraction: a length-`k` phase list gives `2k − 1` gates. -/
theorem qspGates_length {N : ℕ} (query : Gate N) (phase : ℝ → Gate N) :
    ∀ φs : List ℝ, φs ≠ [] →
      (qspGates query phase φs).length + 1 = 2 * φs.length
  | [], h => absurd rfl h
  | [_], _ => by simp
  | (φ :: ψ :: φs), _ => by
      rw [qspGates_cons_cons]
      have ih := qspGates_length query phase (ψ :: φs) (by simp)
      simp only [List.length_cons] at *
      omega

end QSVT
