/-
  HHL.Algorithm
  -------------
  The full HHL pipeline Ψ₀ … Ψ₉ (Section II, Eq. 8–28) and the main correctness
  theorem (Eq. 28): after the circuit and post-selection on ancilla `|1⟩`, the
  b-register holds the normalized solution of the linear system.

  The two remaining physical steps — projective measurement of the ancilla
  (Eq. 23) and uncomputation by inverse QPE (Eq. 24–28) — are the axioms
  `measureAncillaOne` and `inverseQPE_inverts`. The capstone theorem
  `HHL_correct` bundles the staged facts and proves the stored vector solves
  the system.
-/
import HHL.Rotation
import HHL.Gates

open scoped ComplexConjugate BigOperators Real
open Matrix

-- `[NeZero N]` is carried for the pipeline states (Ψ₀ uses `|0⟩_b : Fin N`);
-- some theorems don't invoke it, which is fine.
set_option linter.unusedSectionVars false

namespace HHL

variable {N : ℕ} [NeZero N]

namespace QPEData

variable (D : QPEData N)

/-! ### State preparation (Eq. 8, 10) -/

/-- **Ψ₀** (Eq. 8): the all-zero product state `|0…0⟩_b |0…0⟩_c |0⟩_a`. -/
noncomputable def psi0 : Joint N D.n :=
  jointState (ket 0) (basisEncode (0 : Fin (2 ^ D.n))) (ket 0)

/-- **Ψ₁** (Eq. 10): after amplitude-encoding `b`, `|b⟩_b |0…0⟩_c |0⟩_a`. -/
noncomputable def psi1 : Joint N D.n :=
  jointState D.b (basisEncode (0 : Fin (2 ^ D.n))) (ket 0)

/-! ### Post-selection on the ancilla (Eq. 23) -/

/-- Normalization constant of `Ψ₆` (Eq. 23): `√(Σⱼ |bⱼ/λ̃ⱼ|²)` (with `C = 1`). -/
noncomputable def psi6Norm : ℝ :=
  Real.sqrt (∑ j, ‖D.bCoeff j / ((D.enc j).val : ℂ)‖ ^ 2)

/-- **Ψ₆** (Eq. 23): the state conditioned on measuring the ancilla as `|1⟩`,
    renormalized: `(1/𝒩) Σⱼ (bⱼ/λ̃ⱼ) |uⱼ⟩|λ̃ⱼ⟩|1⟩`. -/
noncomputable def psi6 : Joint N D.n :=
  (D.psi6Norm : ℂ)⁻¹ • ∑ j,
    (D.bCoeff j / ((D.enc j).val : ℂ)) •
      jointState (D.spectral.eigenvector j) (basisEncode (D.enc j)) (ket 1)

/-! ### Final state (Eq. 28) -/

/-- The normalized closed-form solution `|x⟩ / ‖x‖` that the algorithm produces
    in the b-register (Eq. 5, normalized by Eq. 7). -/
noncomputable def normalizedSolution : QState N :=
  (‖D.toLSP.eigenSolution‖ : ℂ)⁻¹ • D.toLSP.eigenSolution

/-- **Ψ₉** (Eq. 28): the disentangled final state `|x⟩_b |0…0⟩_c |1⟩_a`. -/
noncomputable def psi9 : Joint N D.n :=
  jointState D.normalizedSolution (basisEncode (0 : Fin (2 ^ D.n))) (ket 1)

end QPEData

/-- **[HHL-AXIOM] Ancilla measurement collapse (Eq. 23).** Conditioned on the
    outcome `|1⟩` of a projective measurement of the ancilla, the (renormalized)
    post-measurement state of `Ψ₅` is `Ψ₆`. Projective partial measurement and
    its Born-rule renormalization on a Kronecker-factored register are not
    bundled in Mathlib, so we record the collapse as an axiom. -/
axiom measureAncillaOne (D : QPEData N) :
    ∃ proj : Joint N D.n → Joint N D.n, proj D.psi5 = D.psi6

/-- **[HHL-AXIOM] Uncomputation by inverse QPE (Eq. 24–28).** There is a unitary
    inverse-QPE circuit taking `Ψ₆` to `Ψ₉`: applying QFT, the inverse
    controlled rotations, and the Hadamard layer uncomputes the clock, leaving
    the b- and c-registers disentangled with the solution in the b-register. -/
axiom inverseQPE_inverts (D : QPEData N)
    (hlam : ∀ j, D.spectral.eigenvalue j ≠ 0) :
    ∃ IQPE : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
      IsUnitary IQPE ∧ applyGate IQPE D.psi6 = D.psi9

/-- **Main theorem — HHL correctness (Eq. 28).**
    Assume the system matrix is nonsingular (`λⱼ ≠ 0`). Then:

    1. there is a unitary inverse-QPE circuit taking `Ψ₆` to `Ψ₉`
       (the registers disentangle);
    2. the final state is the separable `|x⟩_b |0…0⟩_c |1⟩_a` (solution stored
       in the b-register, clock reset, ancilla `|1⟩`);
    3. the stored b-register vector `x = Σⱼ λⱼ⁻¹ bⱼ |uⱼ⟩` solves `A x = b`.

    Parts (1)–(2) rest on the staged (axiomatized) physical transitions; part (3)
    — the mathematically checkable correctness of the output — is fully proved
    from the spectral solution lemma. -/
theorem HHL_correct (D : QPEData N)
    (hlam : ∀ j, D.spectral.eigenvalue j ≠ 0) :
    (∃ IQPE : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
        IsUnitary IQPE ∧ applyGate IQPE D.psi6 = D.psi9)
      ∧ D.psi9 = jointState D.normalizedSolution
                  (basisEncode (0 : Fin (2 ^ D.n))) (ket 1)
      ∧ D.toLSP.IsSolution D.toLSP.eigenSolution :=
  ⟨inverseQPE_inverts D hlam, rfl, solution_eigenbasis D.toLSP hlam⟩

/-- **Circuit preserves the norm** (Eq., after 66): a composition of unitary
    layers is norm-preserving, so the post-selected final state is a unit vector
    whenever the input is. -/
theorem pipeline_norm_preserving {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsUnitary U) (ψ : QState N)
    (hψ : IsNormalized ψ) : IsNormalized (applyGate U ψ) := by
  rw [IsNormalized, applyGate_preserves_norm U hU ψ, ← IsNormalized]
  exact hψ

end HHL
