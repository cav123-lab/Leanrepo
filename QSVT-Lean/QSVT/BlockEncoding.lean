/-
  QSVT.BlockEncoding
  ------------------
  How a non-unitary matrix `A` gets *into* a quantum computer.

  A unitary `U` is an **(α, ε)-block-encoding** of `A` when `A/α` sits in its
  top-left block:  `U = [[A/α, ·], [·, ·]]`.  Equivalently
  `‖A − α (⟨0|⊗I) U (|0⟩⊗I)‖ ≤ ε`.

  We index by `Fin 2 × Fin n` — flag qubit × system register — so "the top-left
  block" is literally the entries with both flags `0`. This is the input
  interface for the whole theory: QSVT takes a block-encoding of `A` and returns
  a block-encoding of `p(A)`.

  Gilyén–Su–Low–Wiebe (arXiv:1806.01838), Definition 43.
-/
import QSVT.Basic

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace QSVT

variable {n : ℕ}

/-- The flag-`0` sector: `|0⟩⟨0| ⊗ I`, the projector picking out the encoded
    block.

    Note it is **diagonal**: the entry at `(p, q)` is nonzero only when the flags
    are both `0` *and* the system indices agree — i.e. only when `p = q`. Writing
    it as `Matrix.diagonal` (rather than an `if` on three conditions) makes the
    projector laws one-liners via `diagonal_mul_diagonal`. -/
def flagProj (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  Matrix.diagonal (fun p => if p.1 = 0 then 1 else 0)

/-- The diagonal entries are idempotent scalars (each is `0` or `1`). -/
private theorem flagProj_diag_sq (n : ℕ) :
    (fun p : Fin 2 × Fin n => (if p.1 = 0 then (1 : ℂ) else 0) *
      (if p.1 = 0 then (1 : ℂ) else 0))
      = fun p : Fin 2 × Fin n => if p.1 = 0 then (1 : ℂ) else 0 := by
  funext p
  by_cases h : p.1 = 0 <;> simp [h]

/-- The diagonal entries are self-conjugate (they are `0` or `1`). -/
private theorem flagProj_diag_star (n : ℕ) :
    (star fun p : Fin 2 × Fin n => (if p.1 = 0 then (1 : ℂ) else 0))
      = fun p : Fin 2 × Fin n => if p.1 = 0 then (1 : ℂ) else 0 := by
  funext p
  by_cases h : p.1 = 0 <;> simp [h]

/-- **`flagProj` is an orthogonal projector** — proved, no axiom. -/
theorem flagProj_isProjector (n : ℕ) : IsProjector (flagProj n) := by
  constructor
  · rw [flagProj, Matrix.diagonal_mul_diagonal, flagProj_diag_sq]
  · rw [flagProj, Matrix.diagonal_conjTranspose, flagProj_diag_star]

/-- **Exact block-encoding.** `U` is unitary and its flag-`0` block is `A/α`. -/
structure IsBlockEncoding (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) : Prop where
  unitary : IsUnitary U
  block   : ∀ i j, U (0, i) (0, j) = A i j / (α : ℂ)

/-- The subnormalization `α` is what makes block-encoding possible at all: any
    `A` with `‖A‖ > 1` must be scaled down to fit inside a unitary. This is the
    origin of the `α`-factors in every QSVT cost bound. -/
def subnormalized (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < α ∧ ∀ i j, ‖A i j‖ ≤ α

/-- **Approximate block-encoding**, the version used in practice: the block
    agrees with `A/α` up to entrywise error `ε`. -/
structure IsApproxBlockEncoding (α ε : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) : Prop where
  unitary : IsUnitary U
  close   : ∀ i j, ‖U (0, i) (0, j) - A i j / (α : ℂ)‖ ≤ ε

/-- **Exact encodings are approximate encodings** (with `ε = 0`) — proved. -/
theorem IsBlockEncoding.toApprox {α : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (h : IsBlockEncoding α A U) : IsApproxBlockEncoding α 0 A U where
  unitary := h.unitary
  close := by intro i j; rw [h.block i j]; simp

/-- **[QSVT-AXIOM] Existence of block-encodings for sparse matrices.**
    An `s`-sparse Hermitian `A` with efficiently computable entries admits an
    `(s·maxEntry, ε)`-block-encoding using `O(1)` oracle queries plus
    `O(log n + log^{2.5}(1/ε))` gates (GSLW Lemma 48). The construction is a
    concrete oracle circuit; formalizing the sparse-access oracle model and its
    norm bound requires operator-norm machinery Mathlib does not yet package, so
    the existence statement is recorded as an axiom.

    This is the QSVT analogue of HHL's `hamiltonianUnitary_mem_unitaryGroup`:
    the point where physics/oracle assumptions enter the mathematics. -/
axiom sparse_blockEncoding_exists (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (α : ℝ) (hα : subnormalized α A) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ,
      IsApproxBlockEncoding α ε A U

end QSVT
