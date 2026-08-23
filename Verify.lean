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

/- ── 3. Cost layer ─────────────────────────────────────────────────
   The dollar/qubit tables in COST_ANALYSIS.md rest on this formula. -/
#print axioms HHL.hhl_clock_qft_cost

/- ── 4. The QPE interference chain — step 3 of the QPE proof ────────
   THE STRONGEST NEW CLAIM IN THE REPO, and the one most worth attacking.

   Every line below should print the standard 3 (propext, Classical.choice,
   Quot.sound) and NOTHING ELSE. If any HHL axiom appears here, the claim
   "the IQFT half of phase estimation is proved rather than assumed" is FALSE
   and this file is where that shows up.

   `qpe_interference` is the payoff: it used to be an axiom, then an axiom in
   disguise (`iqftCircuit_spec`), and should now be free of both. -/
#print axioms HHL.rootOfUnity_orthogonality   -- ∑ₖ ω^{k(l−j)} = N·δⱼₗ
#print axioms HHL.iqft_extracts_phase         -- U_I·(1/√N)Σₖω^{ek}|k⟩ = |e⟩
#print axioms HHL.applyGate_kronGate          -- (A⊗B)(φ⊗χ) = Aφ⊗Bχ
#print axioms HHL.kronGate_unitary            -- tensor of gates is a gate
#print axioms HHL.phaseReg_eq_omegaForm       -- exact encoding ⇒ ω-form
#print axioms HHL.iqftLayer_maps_psi3         -- Ψ₃ ↦ Ψ₄ on the joint register
#print axioms HHL.iqftCircuit_spec            -- was an axiom; now a theorem
#print axioms HHL.qpe_interference            -- ⇐ the headline

/- ── 5. What is still ASSUMED, stated honestly ──────────────────────
   The other half of QPE. `phaseKickback` should still show
   `kickbackCircuit` / `kickbackCircuit_spec` — that is expected and correct,
   not a defect. Printing it here keeps the asymmetry visible: half of phase
   estimation is proved, half is not. -/
#print axioms HHL.phaseKickback
#print axioms HHL.qpe_encodes_eigenvalue
