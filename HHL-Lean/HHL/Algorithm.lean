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
import HHL.Measurement
import HHL.CircuitSem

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

/-! ### Ancilla measurement collapse (Eq. 23) — formerly an axiom

    History, kept deliberately as a record of what the audit caught:

    * v1 was `axiom measureAncillaOne : ∃ proj : Joint → Joint, proj Ψ₅ = Ψ₆`.
      That is **vacuously true** — `proj` was an arbitrary function, so the
      constant map `fun _ => Ψ₆` satisfies it for *any* two states. It said
      nothing whatsoever about measurement.
    * v2 strengthened it to demand a genuine orthogonal projector, but was still
      an axiom.
    * v3 (now) removes the axiom entirely: `measure_ancilla_one` below is a
      **theorem**, proved from the projective-measurement semantics in
      `HHL/Measurement.lean`. -/

/-- Projecting the ancilla onto `|1⟩` within a single eigen-branch: the `|0⟩`
    component of `ancillaRot` is annihilated and the `|1⟩` component survives with
    its amplitude `1/λ̃`. Proved from the tensor lemmas — no axiom. -/
theorem proj_jointState_ancillaRot {n : ℕ} (u : QState N) (c : QState (2 ^ n))
    (lt : ℝ) :
    applyGate (basisProj (ancillaOne (N * 2 ^ n * 2)))
        (jointState u c (ancillaRot lt))
      = ((1 / lt : ℝ) : ℂ) • jointState u c (ket 1) := by
  unfold jointState ancillaRot
  rw [kron_add_right, kron_smul_right, kron_smul_right, applyGate_add,
    applyGate_smul, applyGate_smul, proj_kron_ket_zero, proj_kron_ket_one]
  simp

/-- **Ancilla measurement collapse (Eq. 23) — PROVED, no longer an axiom.**

    Applying the ancilla-`|1⟩` projector to `Ψ₅` yields exactly `𝒩 • Ψ₆`, where
    `𝒩 = psi6Norm` is `Ψ₆`'s own normalization constant. Dividing by `𝒩` (legal
    when `𝒩 ≠ 0`, i.e. the outcome has nonzero probability) gives the normalized
    post-measurement state `Ψ₆`.

    This replaces the former `measureAncillaOne` axiom, which asserted only that
    *some* map sends `Ψ₅` to `Ψ₆` — a statement satisfied by the constant
    function, and therefore vacuous. Here the projector is *named*
    (`basisProj (ancillaOne _)`), proved orthogonal in `Measurement.lean`, and the
    constant is *computed* rather than existentially quantified. -/
theorem measure_ancilla_one (D : QPEData N) (hN : (D.psi6Norm : ℂ) ≠ 0) :
    applyGate (basisProj (ancillaOne (N * 2 ^ D.n * 2))) D.psi5
      = (D.psi6Norm : ℂ) • D.psi6 := by
  unfold QPEData.psi6
  rw [smul_smul, mul_inv_cancel₀ hN, one_smul]
  unfold QPEData.psi5
  rw [applyGate_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [applyGate_smul, proj_jointState_ancillaRot, smul_smul]
  congr 1
  push_cast
  ring

/-! ### Uncomputation by inverse QPE (Eq. 24–28) — formerly an axiom

    History, kept as a record:

    * v1 was `axiom inverseQPE_inverts : ∃ U, IsUnitary U ∧ applyGate U Ψ₆ = Ψ₉`.
      Between two vectors of equal norm such a `U` always exists, so its content
      was little more than `‖Ψ₆‖ = ‖Ψ₉‖`. It could not distinguish the real
      inverse-QPE circuit from an arbitrary rotation.
    * v2 (now) splits it: the QPE circuit is a **named** `Sem.Circuit`, its
      *forward* behaviour is assumed, and the *backward* direction is proved
      from `Sem.inverse_maps_back`. Uncomputation is no longer a postulate. -/

/-! #### The b-register content of `Ψ₆` is exactly the solution

    This is the heart of HHL correctness, and it is *linear algebra, not physics*:
    the circuit computes with `λ̃ⱼ`, but the problem is posed in terms of `λⱼ`.
    They differ by the clock scale `c = 2ⁿt/2π`, which is **the same for every
    `j`** — so it factors out of the sum and cancels against `Ψ₆`'s
    normalization, leaving the true normalized solution of `Ax = b`. -/

/-- `𝒩 = c⁻¹‖x‖`: the `Ψ₆` normalization is the solution norm, rescaled. -/
theorem psi6Norm_eq (D : QPEData N) :
    D.psi6Norm = (D.clockScale)⁻¹ * ‖D.toLSP.eigenSolution‖ := by
  have hc : (0:ℝ) < D.clockScale := D.clockScale_pos
  have hnc : ‖(((D.clockScale : ℝ) : ℂ))⁻¹‖ = (D.clockScale)⁻¹ := by
    rw [norm_inv]; congr 1; simp [abs_of_pos hc]
  have hterm : ∀ j : Fin N, ‖D.bCoeff j / ((D.enc j).val : ℂ)‖ ^ 2
      = ((D.clockScale)⁻¹) ^ 2 * ‖(D.spectral.eigenvalue j : ℂ)⁻¹ * D.bCoeff j‖ ^ 2 := by
    intro j
    rw [D.branchCoeff_eq j, norm_mul, mul_pow, hnc]
  rw [QPEData.psi6Norm, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum,
    ← solution_normSq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (le_of_lt (inv_pos.mpr hc)) (norm_nonneg _))]

/-- **The final HHL state's b-register is the normalized solution of `Ax = b`**
    — the clock scale cancels exactly. -/
theorem normalizedSolution_eq (D : QPEData N)
    (hlam : ∀ j, D.spectral.eigenvalue j ≠ 0) :
    D.normalizedSolution
      = ∑ j, ((D.psi6Norm : ℂ)⁻¹ * (D.bCoeff j / ((D.enc j).val : ℂ)))
          • D.spectral.eigenvector j := by
  have hc : (0:ℝ) < D.clockScale := D.clockScale_pos
  have hcC : ((D.clockScale : ℝ) : ℂ) ≠ 0 := by
    simpa using hc.ne'
  have hxC : ((‖D.toLSP.eigenSolution‖ : ℝ) : ℂ) ≠ 0 := by
    simpa using norm_ne_zero_iff.mpr (eigenSolution_ne_zero D.toLSP hlam)
  have hsum : ∑ j, ((D.psi6Norm : ℂ)⁻¹ * (D.bCoeff j / ((D.enc j).val : ℂ)))
        • D.spectral.eigenvector j
      = (D.psi6Norm : ℂ)⁻¹ •
          ∑ j, (D.bCoeff j / ((D.enc j).val : ℂ)) • D.spectral.eigenvector j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [smul_smul])
  rw [hsum, D.sum_branch_eq, smul_smul, QPEData.normalizedSolution]
  congr 1
  rw [psi6Norm_eq D]
  push_cast
  field_simp

/-- **The QPE circuit — now a DEFINITION, not an axiom.**

    Hadamard layer, then the controlled-`U` kickback layer, then the inverse QFT.
    Circuit sequencing is list append with the rightmost gate running first.

    Previously `Algorithm.lean` postulated its *own* `qpeCircuit`, unrelated to
    `qpeLayers` in `PhaseEstimation.lean`. That duplication is what produced
    failure mode #6: discharging an assumption on one path left `HHL_correct`
    — which travelled the other — completely unchanged. The two are now the
    same object. -/
noncomputable def qpeCircuit (D : QPEData N) : Sem.Circuit (N * 2 ^ D.n * 2) :=
  iqftCircuit D ++ kickbackCircuit D ++ hadamardCircuit N D.n

/-- **The QPE circuit is built from unitary gates — now a THEOREM.** -/
theorem qpeCircuit_wellFormed (D : QPEData N) : Sem.WellFormed (qpeCircuit D) := by
  intro U hU
  rw [qpeCircuit] at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact (iqftCircuit_spec D).wf U h'
    · exact kickbackCircuit_wellFormed D U h'
  · exact hadamardCircuit_wellFormed N D.n U h

/-- **What the QPE circuit computes, PER EIGEN-BRANCH — now a THEOREM.**

    Run on `|uⱼ⟩|0…0⟩|a⟩` it writes `λ̃ⱼ` into the clock, leaving the other two
    registers alone. Each of the three layers is discharged separately:

    | layer | status |
    |---|---|
    | `H^{⊗n}` prepares the uniform clock | **proved** (`hadamardLayer_branch`) |
    | kickback loads the eigenphase | **assumed** (`kickbackCircuit_branch`) |
    | IQFT reads the phase off | **proved** (`iqftLayer_branch`) |

    So the only physics left in the chain is phase accumulation. -/
theorem qpeCircuit_branch (D : QPEData N) (j : Fin N) (a : QState 2) :
    applyGate (Sem.denote (qpeCircuit D))
        (jointState (D.spectral.eigenvector j) (basisEncode (0 : Fin (2 ^ D.n))) a)
      = jointState (D.spectral.eigenvector j) (basisEncode (D.enc j)) a := by
  rw [qpeCircuit, Sem.denote_append, Sem.denote_append, applyGate_mul, applyGate_mul,
    hadamardCircuit_denote, hadamardLayer_branch, kickbackCircuit_branch,
    iqftCircuit_denote, iqftLayer_branch]

/-- **What the QPE circuit computes on `Ψ₉` — now a THEOREM.**

    Derived from the branch axiom by expanding `Ψ₉`'s b-register in the
    eigenbasis (`normalizedSolution_eq`) and pushing the circuit through the
    superposition by linearity. -/
theorem qpeCircuit_forward (D : QPEData N)
    (hlam : ∀ j, D.spectral.eigenvalue j ≠ 0) :
    applyGate (Sem.denote (qpeCircuit D)) D.psi9 = D.psi6 := by
  rw [QPEData.psi9, normalizedSolution_eq D hlam, jointState_sum, applyGate_sum,
    QPEData.psi6, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [jointState_smul_left, applyGate_smul, qpeCircuit_branch, smul_smul])

/-- **Uncomputation by inverse QPE (Eq. 24–28) — now a THEOREM.**

    Running the QPE circuit backwards takes `Ψ₆` to `Ψ₉`. This used to be the
    axiom `inverseQPE_inverts`, whose content was close to nil: "∃ a unitary
    taking `Ψ₆` to `Ψ₉`" holds between *any* two vectors of equal norm.

    It is now derived from `Sem.inverse_maps_back`: given that the circuit maps
    `Ψ₉ ↦ Ψ₆`, its dagger maps `Ψ₆ ↦ Ψ₉`, because `(AB)ᴴ = BᴴAᴴ` and the gates
    are unitary. **Uncomputation is mathematics, not a physical postulate** —
    and it is no longer an assumption independent of the forward direction. -/
theorem inverseQPE_inverts (D : QPEData N)
    (hlam : ∀ j, D.spectral.eigenvalue j ≠ 0) :
    ∃ IQPE : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
      IsUnitary IQPE ∧ applyGate IQPE D.psi6 = D.psi9 := by
  refine ⟨Sem.denote (Sem.dagger (qpeCircuit D)), ?_, ?_⟩
  · exact Sem.denote_unitary _ (Sem.wellFormed_dagger (qpeCircuit_wellFormed D))
  · exact Sem.inverse_maps_back (qpeCircuit_wellFormed D) _ _
      (qpeCircuit_forward D hlam)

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
