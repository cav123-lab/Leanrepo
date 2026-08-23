/-
  QSVT.Qubitization
  -----------------
  Why single-qubit QSP lifts to matrices.

  Given a block-encoding `U` of `A`, the **walk operator** `W = (2Π − I)·U`
  decomposes the whole Hilbert space into 2-dimensional invariant subspaces — one
  per singular value `σ` of `A` — and inside each, `W` acts as a single-qubit
  rotation by `arccos σ`. So a QSP sequence run on `W` applies the *same*
  polynomial to every singular value at once. That is QSVT.

  Provable here: the reflection is unitary and involutive, the walk operator is
  unitary, and its powers are unitary. The 2-D decomposition itself (Jordan's
  lemma) is a flagged axiom.
-/
import QSVT.BlockEncoding
import QSVT.QSP

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace QSVT

variable {n : ℕ}

/-- **The walk operator** `W = (2Π − I)·U` — the reflection about the flag-`0`
    sector, composed with the block-encoding. -/
noncomputable def walkOp (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  reflection (flagProj n) * U

/-- **The walk operator is unitary** — proved, no axiom. It is the product of a
    reflection (unitary, from `Basic`) and a block-encoding (unitary by
    definition). -/
theorem walkOp_unitary {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : IsUnitary U) : IsUnitary (walkOp U) :=
  isUnitary_mul (reflection_unitary (flagProj_isProjector n)) hU

/-- **Powers of the walk operator are unitary** — proved by induction. The
    `k`-th power is what implements the Chebyshev polynomial `T_k`. -/
theorem walkOp_pow_unitary {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : IsUnitary U) (k : ℕ) : IsUnitary ((walkOp U) ^ k) := by
  induction k with
  | zero => simpa using isUnitary_one
  | succ m ih =>
      rw [pow_succ]
      exact isUnitary_mul ih (walkOp_unitary hU)

/-- The rotation angle attached to a singular value: `θ(σ) = arccos σ`. Inside
    the 2-D invariant subspace for `σ`, the walk operator rotates by `θ(σ)`. -/
noncomputable def walkAngle (σ : ℝ) : ℝ := Real.arccos σ

/-- **The angle is a genuine `arccos`**: for `σ ∈ [0,1]`, `cos (θ σ) = σ`.
    Proved — this is the hinge that lets `chebT_cos` transfer from angles to
    singular values. -/
theorem cos_walkAngle {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    Real.cos (walkAngle σ) = σ :=
  Real.cos_arccos (by linarith) h1

/-- **The Chebyshev action, at the level of angles** — proved by combining
    `cos_walkAngle` with `chebT_cos`. Reading it: the `k`-th power of the walk
    operator applies `T_k` to the singular value. This is the *statement* of
    qubitization, in the one form that needs no axiom. -/
theorem chebT_walkAngle {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (k : ℕ) :
    chebT k σ = Real.cos (k * walkAngle σ) := by
  -- Rewrite forwards in the hypothesis: rewriting the goal with
  -- `← cos_walkAngle` would also replace the `σ` *inside* `walkAngle σ`.
  have h := chebT_cos k (walkAngle σ)
  rw [cos_walkAngle h0 h1] at h
  exact h

/-  The geometric content of qubitization — that the space splits into 2-D
    invariant subspaces, one per singular value, and the circuit acts on each as
    a scalar QSP sequence — is stated once, as `qubitization_lifting` in
    `QSVT.lean`, in the exact form the QSVT theorem consumes. Stating it here as
    well (in a `walkOp`-powers form) would add a second axiom that nothing
    depends on; `chebT_walkAngle` above already records the Chebyshev content in
    the form that needs no axiom at all. -/

end QSVT
