/-
  HHL.CircuitSem
  --------------
  **Tier-E step 2: a semantics of circuits.**

  `Measurement.lean` gave the project a way to talk about *measuring*. This module
  gives it a way to talk about *circuits* — the other half of what was missing.

  The problem it solves: axioms of the form

      ∃ U, IsUnitary U ∧ applyGate U Ψₐ = Ψ_b

  assert almost nothing. Between any two vectors of equal norm such a `U` exists,
  so the statement cannot distinguish the intended circuit from an arbitrary
  rotation. To say something real you must be able to *name* a circuit, state what
  it computes, and reason about running it backwards. That is what this file adds.

  The payoff is `inverse_uncomputes`: **running a circuit backwards undoes it**,
  proved from unitarity alone. Uncomputation stops being a physical assumption and
  becomes mathematics. What remains assumable is only the *forward* behaviour of a
  specific named circuit — a far more honest place for an axiom to sit.

  Representation: a circuit is a **list of gates**, applied right-to-left (matrix
  order). Its inverse reverses the list and daggers each gate — the standard
  `(AB)ᴴ = BᴴAᴴ` fact, which is exactly why uncomputation works.
-/
import HHL.Basic
import HHL.Gates
import Mathlib

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace HHL.Sem

open HHL

variable {N : ℕ}

/-! ### 1. Syntax and denotation -/

/-- **A circuit**: a finite sequence of gates. Unlike an anonymous `∃ U`, this is
    a nameable object whose behaviour can be stated and proved. -/
abbrev Circuit (N : ℕ) : Type := List (Matrix (Fin N) (Fin N) ℂ)

/-- **What a circuit computes**: the product of its gates (rightmost acts first). -/
noncomputable def denote (c : Circuit N) : Matrix (Fin N) (Fin N) ℂ := c.prod

@[simp] theorem denote_nil : denote ([] : Circuit N) = 1 := List.prod_nil

@[simp] theorem denote_cons (U : Matrix (Fin N) (Fin N) ℂ) (c : Circuit N) :
    denote (U :: c) = U * denote c := List.prod_cons

@[simp] theorem denote_append (c d : Circuit N) :
    denote (c ++ d) = denote c * denote d := List.prod_append

/-- A circuit is **well formed** when every gate in it is unitary. -/
def WellFormed (c : Circuit N) : Prop := ∀ U ∈ c, IsUnitary U

@[simp] theorem wellFormed_nil : WellFormed ([] : Circuit N) := by
  intro U hU; cases hU

@[simp] theorem wellFormed_cons {U : Matrix (Fin N) (Fin N) ℂ} {c : Circuit N} :
    WellFormed (U :: c) ↔ IsUnitary U ∧ WellFormed c := by
  constructor
  · intro h
    exact ⟨h U (by simp), fun V hV => h V (by simp [hV])⟩
  · rintro ⟨hU, hc⟩ V hV
    rcases List.mem_cons.mp hV with rfl | hV'
    · exact hU
    · exact hc V hV'

/-! ### 2. Every well-formed circuit is unitary -/

/-- The conjugate transpose of a unitary is unitary. -/
theorem isUnitary_conjTranspose {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnitary U) :
    IsUnitary Uᴴ := by
  rw [isUnitary_iff] at hU ⊢
  rw [Matrix.conjTranspose_conjTranspose]
  exact ⟨hU.2, hU.1⟩

/-- **Every well-formed circuit denotes a unitary** — proved by induction. -/
theorem denote_unitary : ∀ (c : Circuit N), WellFormed c → IsUnitary (denote c) := by
  intro c
  induction c with
  | nil => intro _; simpa using isUnitary_one
  | cons U l ih =>
      intro h
      rw [wellFormed_cons] at h
      rw [denote_cons]
      exact isUnitary_mul h.1 (ih h.2)

/-! ### 3. Inversion -/

/-- **The inverse circuit**: reverse the gate order and dagger each gate. -/
def dagger (c : Circuit N) : Circuit N := (c.map (fun U => Uᴴ)).reverse

@[simp] theorem dagger_nil : dagger ([] : Circuit N) = [] := by simp [dagger]

@[simp] theorem dagger_cons (U : Matrix (Fin N) (Fin N) ℂ) (c : Circuit N) :
    dagger (U :: c) = dagger c ++ [Uᴴ] := by
  simp [dagger]

/-- **The inverse circuit denotes the conjugate transpose** — proved by induction.
    This is `(AB)ᴴ = BᴴAᴴ` lifted to a whole circuit, and it is the structural
    reason uncomputation works. -/
theorem denote_dagger (c : Circuit N) : denote (dagger c) = (denote c)ᴴ := by
  induction c with
  | nil => simp
  | cons U l ih =>
      -- LHS: (denote l)ᴴ * Uᴴ   RHS: (U * denote l)ᴴ — the same, by `(AB)ᴴ = BᴴAᴴ`.
      -- Unfold *both* sides with `simp` rather than rewriting only the left.
      rw [dagger_cons, denote_append, ih]
      simp [Matrix.conjTranspose_mul]

/-- Well-formedness is preserved by inversion — proved. -/
theorem wellFormed_dagger {c : Circuit N} (h : WellFormed c) :
    WellFormed (dagger c) := by
  intro U hU
  rw [dagger, List.mem_reverse, List.mem_map] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  exact isUnitary_conjTranspose (h V hV)

/-! ### 4. Uncomputation — the point of the module -/

theorem applyGate_one (ψ : QState N) :
    applyGate (1 : Matrix (Fin N) (Fin N) ℂ) ψ = ψ := by
  funext i
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ]

/-- **Running a circuit then its inverse is the identity** — proved. -/
theorem denote_dagger_append {c : Circuit N} (h : WellFormed c) :
    denote (dagger c ++ c) = 1 := by
  rw [denote_append, denote_dagger]
  exact ((isUnitary_iff _).mp (denote_unitary c h)).1

/-- **Running the inverse then the circuit is the identity** — proved. -/
theorem denote_append_dagger {c : Circuit N} (h : WellFormed c) :
    denote (c ++ dagger c) = 1 := by
  rw [denote_append, denote_dagger]
  exact ((isUnitary_iff _).mp (denote_unitary c h)).2

/-- **UNCOMPUTATION — proved, not assumed.**
    Applying a circuit and then its inverse returns the original state. This is
    the mathematical content of "running the circuit backwards uncomputes it",
    and it needs no physical postulate: it follows from unitarity alone. -/
theorem inverse_uncomputes {c : Circuit N} (h : WellFormed c) (ψ : QState N) :
    applyGate (denote (dagger c)) (applyGate (denote c) ψ) = ψ := by
  rw [← applyGate_mul, denote_dagger]
  rw [((isUnitary_iff _).mp (denote_unitary c h)).1, applyGate_one]

/-- **If a circuit takes `ψ` to `φ`, its inverse takes `φ` back to `ψ`** —
    proved. This is the form the HHL pipeline needs: the *forward* behaviour of a
    circuit is worth assuming; the backward direction is then a consequence, not
    a second independent assumption. -/
theorem inverse_maps_back {c : Circuit N} (h : WellFormed c) (ψ φ : QState N)
    (hc : applyGate (denote c) ψ = φ) :
    applyGate (denote (dagger c)) φ = ψ := by
  rw [← hc, inverse_uncomputes h]

/-- Double inversion returns the original denotation — proved. -/
@[simp] theorem denote_dagger_dagger (c : Circuit N) :
    denote (dagger (dagger c)) = denote c := by
  rw [denote_dagger, denote_dagger, Matrix.conjTranspose_conjTranspose]

/-- Well-formed circuits preserve norms — proved. -/
theorem denote_preserves_norm {c : Circuit N} (h : WellFormed c) (ψ : QState N) :
    ‖applyGate (denote c) ψ‖ = ‖ψ‖ :=
  applyGate_preserves_norm _ (denote_unitary c h) ψ

/-- Well-formed circuits map unit states to unit states — proved. -/
theorem denote_preserves_normalized {c : Circuit N} (h : WellFormed c)
    {ψ : QState N} (hψ : IsNormalized ψ) :
    IsNormalized (applyGate (denote c) ψ) := by
  rw [IsNormalized, denote_preserves_norm h]
  exact hψ

/-! ### 5. Implementing a transition

    The reusable interface for stating what a circuit *does*. An axiom of the form
    `Implements c ψ φ` names a circuit and asserts its forward behaviour — unlike
    `∃ U, applyGate U ψ = φ`, which any equal-norm pair satisfies. -/

/-- `c` **implements** the transition `ψ ↦ φ`: it is well formed, and running it
    on `ψ` produces `φ`. -/
structure Implements (c : Circuit N) (ψ φ : QState N) : Prop where
  wf : WellFormed c
  fwd : applyGate (denote c) ψ = φ

/-- An implementing circuit denotes a unitary — proved. -/
theorem Implements.unitary {c : Circuit N} {ψ φ : QState N} (h : Implements c ψ φ) :
    IsUnitary (denote c) := denote_unitary c h.wf

/-- **Implementations compose** — proved. Sequencing circuits is list append, and
    the transitions chain: `ψ ↦ φ` then `φ ↦ χ` gives `ψ ↦ χ`. -/
theorem Implements.append {c d : Circuit N} {ψ φ χ : QState N}
    (hd : Implements d ψ φ) (hc : Implements c φ χ) : Implements (c ++ d) ψ χ where
  wf := by
    intro U hU
    rcases List.mem_append.mp hU with h | h
    · exact hc.wf U h
    · exact hd.wf U h
  fwd := by
    rw [denote_append, applyGate_mul, hd.fwd, hc.fwd]

/-- **The inverse circuit implements the reverse transition** — PROVED.
    Uncomputation, in the packaged form the HHL pipeline consumes: assume the
    forward direction only, and get the backward one for free. -/
theorem Implements.dagger {c : Circuit N} {ψ φ : QState N} (h : Implements c ψ φ) :
    Implements (dagger c) φ ψ where
  wf := wellFormed_dagger h.wf
  fwd := inverse_maps_back h.wf ψ φ h.fwd

/-! ### 6. Size, for cost estimation -/

/-- **Inversion costs the same as the forward circuit** — proved. -/
@[simp] theorem length_dagger (c : Circuit N) : (dagger c).length = c.length := by
  simp [dagger]

/-- **Uncomputation doubles the gate count** — proved. The folklore
    "uncomputation costs as much as the computation", as arithmetic. -/
theorem length_compute_uncompute (c : Circuit N) :
    (dagger c ++ c).length = 2 * c.length := by
  rw [List.length_append, length_dagger]
  omega

end HHL.Sem
