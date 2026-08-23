/-
  VERIFY.lean  —  independent self-check of the whole project.

  Run it from the project root (after `lake build` has succeeded):

      lake env lean Verify.lean

  `#print axioms X` asks the Lean *kernel* for the COMPLETE list of axioms that
  theorem X ultimately rests on. It cannot be fooled by comments, by proof
  style, or by anything I claimed — if a proof secretly used `sorry`, the token
  `sorryAx` appears in its list. So the pass/fail rule is simple:

    PASS  if every list below contains ONLY
            • Lean's three standard axioms:  propext, Classical.choice, Quot.sound
            • the documented [HHL-AXIOM]s    (e.g. qft_exact_synthesis,
              hamiltonianUnitary_mem_unitaryGroup, logical_error_suppressed, …)
    FAIL  if the token `sorryAx` appears anywhere.

  The error-correction block is the strong claim: those three theorems should
  depend on the standard axioms ONLY — no HHL axioms at all — i.e. they are
  proved from first principles.
-/
import HHL

/- ── 1. Main algorithm ─────────────────────────────────────────────
   Expect: the standard 3 + the documented HHL axioms it uses. No sorryAx. -/
#print axioms HHL.HHL_correct
#print axioms HHL.pipeline_norm_preserving

/- ── 2. Error correction (the strong claim) ────────────────────────
   Expect: propext / Classical.choice / Quot.sound ONLY.
   No HHL axiom, no sorryAx — fully proved. -/
#print axioms Stabilizer.S1_comm_S2
#print axioms Stabilizer.error_detected_q2      -- a bit-flip provably flips the syndrome
#print axioms Stabilizer.codeSpace_eq_span      -- code space = exactly the logical qubit

/- ── 3. Measurement semantics (Tier E, step 1) ─────────────────────
   Expect: standard 3 ONLY. `measure_ancilla_one` was an AXIOM until now;
   it is the first step of the quantum pipeline to become a theorem. -/
#print axioms HHL.basisProj_idem
#print axioms HHL.prob_add_compl
#print axioms HHL.postMeasure_normalized
#print axioms HHL.proj_kron_ket_one
#print axioms HHL.proj_kron_ket_zero
#print axioms HHL.measure_ancilla_one

/- ── 4. Cost layer ─────────────────────────────────────────────────
   The dollar/qubit tables in COST_ANALYSIS.md rest on this formula. -/
#print axioms HHL.hhl_clock_qft_cost

/- ── 5. QPE step 3: the IQFT half ──────────────────────────────────
   THE STRONGEST NEW CLAIM IN THE REPO, and the one most worth attacking.

   Every line below should print the standard 3 and NOTHING ELSE. If any HHL
   axiom appears here, the claim "the IQFT half of phase estimation is proved
   rather than assumed" is FALSE, and this is where it shows up.

   `qpe_interference` is the payoff: it was an axiom, then an axiom in disguise
   (`iqftCircuit_spec`), and should now be free of both. -/
#print axioms HHL.rootOfUnity_orthogonality   -- ∑ₖ ω^{k(l−j)} = N·δⱼₗ
#print axioms HHL.iqft_extracts_phase         -- U_I·(1/√N)Σₖω^{ek}|k⟩ = |e⟩
#print axioms HHL.applyGate_kronGate          -- (A⊗B)(φ⊗χ) = Aφ⊗Bχ
#print axioms HHL.kronGate_unitary            -- tensor of gates is a gate
#print axioms HHL.phaseReg_eq_omegaForm       -- exact encoding ⇒ ω-form
#print axioms HHL.iqftLayer_maps_psi3         -- Ψ₃ ↦ Ψ₄, joint register
#print axioms HHL.iqftCircuit_spec            -- was an axiom; now a theorem
#print axioms HHL.qpe_interference            -- ⇐ the headline

/- ── 6. THE HEADLINE CHECK ─────────────────────────────────────────
   Every line in this section — INCLUDING `HHL_correct` in section 1 — should
   now show ONLY:

     propext, Classical.choice, Quot.sound

   That is: **the HHL correctness theorem has zero domain axioms.** The whole
   pipeline — Hadamard layer, phase kickback, interference, uncomputation,
   measurement, and that the b-register holds the solution of `Ax = b` — is
   proved.

   `kickbackCircuit` is now a definition (`ctrlPow (e^{iAt}) 2ⁿ ⊗ 1`), its
   unitarity a theorem, and its action a theorem resting on `exp_apply_eigvec`
   — itself now proved from the exponential series. -/
#print axioms HHL.phaseKickback
#print axioms HHL.qpe_encodes_eigenvalue
#print axioms HHL.qpeLayers_spec
#print axioms HHL.qpeWritesBranch        -- was an axiom; now a theorem
#print axioms HHL.qpeCircuit_branch      -- was an axiom; now a theorem
#print axioms HHL.qpeCircuit_wellFormed  -- was an axiom; now a theorem
#print axioms HHL.inverseQPE_inverts

/- ── 8. The Hadamard layer ─────────────────────────────────────────
   Expect: standard 3 ONLY. AXIOM_ROADMAP.md previously recorded this step as
   PROVED while citing a theorem about norms that says nothing about Hadamards.
   `H^{⊗n}|0…0⟩ = uniformSuperposition n` is now actually proved. -/
#print axioms HHL.hadamardPow_unitary
#print axioms HHL.hadamardPow_col_zero
#print axioms HHL.hadamardPow_ket_zero   -- the claim that was misreported
#print axioms HHL.hadamardLayer_branch

/- ── 9. APPROXIMATE phase estimation ───────────────────────────────
   Expect: standard 3 ONLY.

   This is the theorem Shor needs and the exact-case QPE proof cannot supply.
   `PhaseEstimation.lean` assumes `henc` — the eigenphase is exactly k/2ⁿ — and
   gets exact cancellation. Here the phase is ARBITRARY and the conclusion is a
   probability bound: the nearest grid point is measured with probability at
   least 4/π² ≈ 0.405, a constant independent of N, δ, and the phase. -/
#print axioms HHL.normSq_exp_sub_one      -- chord identity, absent from Mathlib
#print axioms HHL.stepPhase_ne_one        -- when the geometric form applies
#print axioms HHL.normSq_dirichletSum     -- |Σₖe^{2πikδ}|² = sin²(πNδ)/sin²(πδ)
#print axioms HHL.four_div_pi_sq_le_prob  -- ⇐ the 4/π² bound
#print axioms HHL.iqft_amplitude          -- connects it to the actual IQFT
#print axioms HHL.exists_int_near         -- the bound's hypothesis is reachable
#print axioms HHL.dirichletSum_int_add    -- detuning matters only mod 1
#print axioms HHL.exists_outcome_prob_ge  -- ⇐ APPROXIMATE QPE SUCCEEDS

/- ── 10. Permutation gates and orbit eigenstates (Shor, section A) ──
   Expect: standard 3 ONLY.

   Shor's eigenanalysis, proved generically: for ANY permutation with a
   period-r orbit, the Fourier states over that orbit are eigenvectors with
   eigenvalue ω_r^s, and their uniform superposition is a basis state. Modular
   multiplication is one instance. Nothing here assumes arithmetic. -/
#print axioms HHL.permMatrix_unitary      -- classical-reversible gates are gates
#print axioms HHL.permMatrix_ket          -- P_σ|k⟩ = |σ k⟩
#print axioms HHL.pow_orbit_mod           -- exponent matters only mod r
#print axioms HHL.permMatrix_orbitState   -- ⇐ P_σ|uₛ⟩ = ω_r^s |uₛ⟩
#print axioms HHL.sum_orbitState          -- ⇐ Σₛ|uₛ⟩ ∝ |x₀⟩: no eigenstate prep

/- ── 11. Shor's classical halves (sections C and D) ────────────────
   Expect: standard 3 ONLY. No quantum content in either.

   C: the measured y/N determines s/r by continued fractions, given r² < N —
      which is why Shor needs 2n clock qubits.
   D: an even order with a nondegenerate half-power yields a factor. -/
#print axioms Shor.eq_convergent_of_near  -- ⇐ post-processing (Legendre)
#print axioms Shor.nontrivial_factor      -- nontrivial √1 splits N (and divides it)
#print axioms Shor.factor_of_even_order   -- ⇐ order-finding ⟹ factoring

/- ── 12. The chain, assembled ──────────────────────────────────────
   Expect: standard 3 ONLY.

   `order_recovered` is the join: ONE measurement outcome that is both likely
   (≥ 4/π²) and sufficient to recover the rational by continued fractions.
   `shift_eq_zero` is the wrap-around argument that makes the join legal —
   the interference sum only sees the detuning mod 1, but Legendre needs it
   directly. -/
#print axioms HHL.exists_outcome_near     -- strengthened: returns the detuning
#print axioms Shor.shift_eq_zero          -- no wrap-around under Shor's bounds
#print axioms Shor.order_recovered        -- ⇐ THE CHAIN

/- ── 13. Phase kickback is not physics ─────────────────────────────
   Expect: standard 3 ONLY.

   `kickbackCircuit_branch` is still an axiom in the pipeline, but it need not
   be: define the layer as Σₖ Uᵏ ⊗ |k⟩⟨k| and its action on an eigenvector is a
   THEOREM. What remains irreducible is `exp_apply_eigvec` — that e^{iAt} has
   eigenvalue e^{iλt} — which is the exponential series, not a physical
   postulate. -/
#print axioms HHL.projK_action            -- |k⟩⟨k| χ = χₖ|k⟩
#print axioms HHL.pow_apply_eigen         -- U u = λu ⟹ Uᵏu = λᵏu
#print axioms HHL.ctrlPow_eigen           -- ⇐ PHASE KICKBACK, PROVED
#print axioms HHL.ctrlPow_unitary         -- and it is a legal gate

/- ── 14. The matrix exponential ────────────────────────────────────
   Expect: standard 3 ONLY. Both of these were axioms, and BOTH were blamed on
   a "Mathlib matrix-exp instance diamond". There is no diamond: Mathlib
   registers no canonical matrix norm and documents that applications should
   pick one with `attribute [local instance]`. One line discharged both. -/
#print axioms HHL.applyGate_exp_eigvec               -- e^M u = e^μ u
#print axioms HHL.exp_apply_eigvec                   -- was an axiom
#print axioms HHL.hamiltonianUnitary_mem_unitaryGroup -- was an axiom
#print axioms HHL.kickbackCircuit_wellFormed         -- was an axiom
#print axioms HHL.kickbackCircuit_branch             -- was an axiom

/- ── 7. The solution really is the solution ────────────────────────
   Expect: standard 3 ONLY. This is the linear-algebra heart of HHL —
   the circuit computes with λ̃ⱼ, the problem is posed in λⱼ, and the clock
   scale c = 2ⁿt/2π cancels exactly because it does not depend on j. -/
#print axioms HHL.eigenSolution_ne_zero
#print axioms HHL.QPEData.branchCoeff_eq
#print axioms HHL.QPEData.sum_branch_eq
#print axioms HHL.psi6Norm_eq
#print axioms HHL.normalizedSolution_eq   -- b-register = normalized A⁻¹b
#print axioms HHL.qpeCircuit_forward      -- was an axiom; now a theorem
