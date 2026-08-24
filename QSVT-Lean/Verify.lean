/-
  VERIFY.lean  —  independent self-check of the QSVT project.

  Run from the project root, after `lake build` succeeds:

      lake env lean Verify.lean

  `#print axioms X` asks the Lean *kernel* for the COMPLETE list of axioms that
  theorem X rests on. It cannot be fooled by comments or proof style. Rule:

    PASS  if every list contains ONLY
            • Lean's three standard axioms: propext, Classical.choice, Quot.sound
            • documented [QSVT-AXIOM]s (qsp_characterization,
              inverse_poly_exists, jacobi_anger_poly, cliffordT_synthesis, …)
    FAIL  if `sorryAx` appears anywhere.

  Sections 2–4 are the strong claims: they should show the standard three ONLY.

  NOTE — `qubitization_lifting` is no longer on that list. It was an axiom
  through five versions, four of them refutable; it is now a THEOREM
  (`QSVT/Theorem.lean`, proved via `Block2D.svtEntry_eq_qspPoly_all`). The QSVT
  trust boundary is one axiom, not two.
-/
import QSVT

/- ── 1. The unification: algorithms as polynomial choices ──────────
   `qsvt_theorem` is DERIVED. It should now list exactly ONE non-standard
   axiom, `qsp_characterization`. If `qubitization_lifting` reappears here,
   something has regressed to the axiomatic version. -/
#print axioms QSVT.qsvt_theorem
#print axioms QSVT.algorithm_realizable
#print axioms QSVT.qsvt_matrix_inversion
#print axioms QSVT.chebT_qsvt_realizable

/- ── 2. Chebyshev layer — the mathematical core (strong claim) ─────
   Expect: standard 3 ONLY. This is why QSP works. -/
#print axioms QSVT.chebT_cos
#print axioms QSVT.chebT_abs_le_one
#print axioms QSVT.chebT_neg

/- ── 3. Circuit layer — everything is a real unitary (strong claim)
   Expect: standard 3 ONLY. -/
#print axioms QSVT.W_unitary
#print axioms QSVT.phaseOp_unitary
#print axioms QSVT.qspSequence_unitary
#print axioms QSVT.reflection_involutive
#print axioms QSVT.walkOp_unitary
#print axioms QSVT.flagProj_isProjector
#print axioms QSVT.projPhase_unitary
#print axioms QSVT.qsvtCircuit_unitary
#print axioms QSVT.qsvtCircuit_isBlockEncoding

/- ── 4. The proved correctness core (strong claim) ─────────────────
   Expect: standard 3 ONLY. The QSVT output genuinely solves the system —
   this is the counterpart of HHL_correct's proved part. -/
#print axioms QSVT.inverse_solves
#print axioms QSVT.solution_unique
#print axioms QSVT.grover_degree_sqrt

/- ── 5. Error correction, ported from HHL-Lean (strong claim) ──────
   Expect: standard 3 ONLY. -/
#print axioms Stabilizer.error_detected_q2
#print axioms Stabilizer.codeSpace_eq_span

/- ── 6. Cost layer, and the end-to-end QEC chain ───────────────────
   degree → gates → T-count → physical qubits, composed. Expect standard
   axioms only: the cost model is derived, not asserted. -/
#print axioms QSVT.physicalEstimate_eq
#print axioms QSVT.physicalEstimate_mono_distance
#print axioms QSVT.qsvtPhysicalQubits_eq
#print axioms QSVT.qsvtPhysicalQubits_split
#print axioms QSVT.qsvtPhysicalQubits_mono_degree
#print axioms QSVT.qsvtPhysicalQubits_degree_zero
#print axioms QSVT.inversionPhysicalQubits_eq

/- ── 7. Cost-model semantics, recovered into the build graph ───────
   `denote_qspGates` is what makes a gate count a count *of the circuit*.
   Expect standard 3 ONLY. -/
#print axioms QSVT.denote_qspGates
#print axioms QSVT.qspGates_length

/- ── 8. Nonnegative polynomials — the Mathlib contribution ─────────
   Expect standard 3 ONLY. -/
#print axioms QSVT.isSumSq_of_nonneg
#print axioms QSVT.isSumSq_iff_nonneg

/- ── 9. Jordan's lemma, algebraic core (toward qubitization_lifting)
   The identity Π₁Π₂Π₁ = (Π₂Π₁)ᴴ(Π₂Π₁) and invariance of the
   two-dimensional blocks. Expect standard 3 ONLY. -/
#print axioms QSVT.Jordan.jordanOp_eq_conj
#print axioms QSVT.Jordan.jordanOp_herm
#print axioms QSVT.Jordan.jordanOp_posSemidef_witness
#print axioms QSVT.Jordan.proj_apply_eigen
#print axioms QSVT.Jordan.block_invariant

/- ── 10. Qubitization prerequisites ────────────────────────────────
   `walkOp_conj_eq_conjTranspose` is why `qubitization_lifting` carries
   `Uᴴ = U`: for Hermitian `U` the walk operator is a product of two
   reflections, hence a rotation on each block, hence satisfies the
   Chebyshev recurrence. Expect standard 3 ONLY. -/
#print axioms QSVT.Jordan.reflection_herm
#print axioms QSVT.Jordan.walkOp_conj_eq_conjTranspose

/- ── 11. Soundness regressions ─────────────────────────────────────
   These guard the two conventions whose mismatch made
   `qubitization_lifting` inconsistent. Expect standard 3 ONLY. -/
#print axioms QSVT.UnsoundQubitization.singleton_has_no_query
#print axioms QSVT.UnsoundQubitization.recursion_uses_walkOp
#print axioms QSVT.UnsoundQubitization.witness_now_agrees

/- ── 12. The counterexample forcing `hHerm`, formalized ────────────
   `Urot = R·S` exactly block-encodes `A = 0` but is not Hermitian; its
   walk operator is an involution, so the flag-0 diagonal of its square
   is 1 where the Chebyshev value T₂(0) = −1 is required.
   Expect standard 3 ONLY. -/
#print axioms QSVT.UnsoundQubitization.flagSwap_mul_self
#print axioms QSVT.UnsoundQubitization.Urot_isUnitary
#print axioms QSVT.UnsoundQubitization.Urot_blockEncoding
#print axioms QSVT.UnsoundQubitization.walkOp_Urot_sq
#print axioms QSVT.UnsoundQubitization.hHerm_is_necessary

/- ── 13. Jordan's lemma: block orthogonality ───────────────────────
   Blocks belonging to orthogonal eigenvectors of the Jordan operator
   are mutually orthogonal. With `block_invariant` this is Jordan's
   lemma for a pair of eigenvectors. Expect standard 3 ONLY. -/
#print axioms QSVT.Jordan.dotProduct_star_mulVec
#print axioms QSVT.Jordan.apply_orthogonal_left
#print axioms QSVT.Jordan.apply_orthogonal_right
#print axioms QSVT.Jordan.apply_apply_orthogonal
#print axioms QSVT.Jordan.block_orthogonal

/- ── 14. Jordan's lemma: spectral assembly ─────────────────────────
   The spectral theorem supplies an orthonormal eigenbasis of the
   Jordan operator. Eigenvectors with nonzero eigenvalue are fixed by
   Π₁ automatically, so each generates an invariant block, and distinct
   ones generate orthogonal blocks. Expect standard 3 ONLY. -/
#print axioms QSVT.Jordan.proj_fixes_eigenvector
#print axioms QSVT.Jordan.jordanOp_isHermitian
#print axioms QSVT.Jordan.jordanOp_mulVec_eigvec
#print axioms QSVT.Jordan.proj_fixes_eigvec
#print axioms QSVT.Jordan.eigvec_block_invariant
#print axioms QSVT.Jordan.eigvec_orthogonal
#print axioms QSVT.Jordan.eigvec_blocks_orthogonal

/- ── 15. Jordan's lemma, complete ──────────────────────────────────
   Spanning, and the four clauses bundled. Mathlib has no Jordan's
   lemma; this is a self-contained proof of it for two projectors on a
   finite-dimensional complex space. Expect standard 3 ONLY. -/
#print axioms QSVT.Jordan.iSup_block_eq_top
#print axioms QSVT.Jordan.jordan_decomposition

/- ── 16. Singular values ───────────────────────────────────────────
   Mathlib has no notion of singular value. Defined here directly as
   √(eigenvalues of AᴴA), which needs only the spectral theorem and
   positive semidefiniteness — not an SVD. Expect standard 3 ONLY. -/
#print axioms QSVT.singularValues_nonneg
#print axioms QSVT.singularValues_sq
#print axioms QSVT.conjTranspose_mul_self_mulVec_eigenvectorBasis
#print axioms QSVT.singularValues_eq_zero_iff

/- ── 17. The singular-value bound ──────────────────────────────────
   BᴴB + CᴴC = I from unitarity, hence I − BᴴB ⪰ 0, hence every
   eigenvalue of BᴴB is ≤ 1, hence σⱼ(A/α) ∈ [0,1] for a
   block-encoding. Expect standard 3 ONLY. -/
#print axioms QSVT.flagBlock_eq_of_blockEncoding
#print axioms QSVT.flagBlock_add_offBlock
#print axioms QSVT.one_sub_flagBlock_posSemidef
#print axioms QSVT.eigenvalues_le_one_of_posSemidef_sub
#print axioms QSVT.singularValues_flagBlock_le_one
#print axioms QSVT.singularValues_mem_unitInterval_of_blockEncoding

/- ── 18. The bridge: Jordan angles are singular angles ─────────────
   jordanOp Π (UᴴΠU) has flag-0 block exactly BᴴB, whose eigenvalues
   are σⱼ² by singularValues_sq. First proof-level connection between
   Jordan.lean and SingularValues.lean. Expect standard 3 ONLY. -/
#print axioms QSVT.pullbackProj_isProjector
#print axioms QSVT.jordanOp_flagProj_apply
#print axioms QSVT.jordanOp_pullback_eq_gram
#print axioms QSVT.jordanOp_pullback_submatrix

/- ── 19. The bridge does NOT strengthen the axiom ──────────────────
   The obvious use of §18 is to replace the existential `σs` in
   `qubitization_lifting` with the defined `singularValues (flagBlock
   U)`, removing the slack that let the axiom be wrong three times.

   That is refuted here. `jordanOp_flagProj_eq_zero` completes §18 (the
   operator is BᴴB on the encoded sector and 0 off it), and then
   `singularValues_cannot_replace_sigma` shows the strengthening is
   FALSE: at U = −1 the circuit entry at φs = [0,0] is −1, while
   σ₀ = +1, because singular values are nonnegative by construction.

   The axiom's σ is a SIGNED computational-basis diagonal entry;
   singular values live in the singular-vector basis. The bridge is a
   correct theorem about principal angles that this axiom, as phrased,
   cannot consume. Expect standard 3 ONLY — this is a proved negative
   result, not an assumption. -/
#print axioms QSVT.jordanOp_flagProj_eq_zero
#print axioms QSVT.qsvtCircuit_negOne_pair_entry
#print axioms QSVT.singularValues_cannot_replace_sigma

/- ── 20. The signed spectrum: what the σ slot actually holds ───────
   §19 showed the quantity must be signed, so it is not a singular
   value. `hHerm` supplies the answer: it forces the encoded block B
   to be Hermitian, and a Hermitian B has a real SIGNED spectrum whose
   absolute values are its singular values.

   `rayleigh_gram_eq_sq_eigenvalue` is stated as a Rayleigh quotient
   rather than as `singularValues B j = |eigenvalues j|` on purpose:
   `hB.eigenvectorBasis` and `(isHermitian_transpose_mul_self B)
   .eigenvectorBasis` are two independent applications of the spectral
   theorem and Mathlib fixes no common ordering, so the tidier form
   would assert an index coincidence we have not earned.

   `abs_eigenvalues_flagBlock_le_one` replaces what used to be an
   ASSUMED field of the axiom (`∀ j, |σs j| ≤ 1`) with a theorem.
   Expect standard 3 ONLY. -/
#print axioms QSVT.flagBlock_isHermitian
#print axioms QSVT.rayleigh_gram_eq_sq_eigenvalue
#print axioms QSVT.abs_eigenvalues_le_one_of_isHermitian
#print axioms QSVT.abs_eigenvalues_flagBlock_le_one

/- ── 21. The FIFTH defect: the entrywise statement was in the wrong
        basis ────────────────────────────────────────────────────────
   Even with `hHerm`, every previous version of `qubitization_lifting`
   spoke of the computational-basis entry (0,j),(0,j). That entry is a
   MIXTURE ∑ₖ |vₖ(j)|² p(λₖ) over the eigenbasis, not p of any single
   value. It collapses to p(λⱼ) exactly when the eigenvectors align
   with the computational basis.

   That is why the defect survived two repairs: every witness used to
   probe the axiom had n = 1, where the encoded block is 1×1 and its
   eigenvector IS the basis vector. A basis error is invisible at n = 1.

   `Umix` is the smallest witness that can tell the two bases apart:
   n = 2, B = [[0,3/5],[3/5,0]], eigenvectors at 45°. It is Hermitian,
   unitary and an exact block-encoding, so it satisfies every hypothesis
   the previous repair imposed. Expect standard 3 ONLY — this is a
   proved refutation, not an assumption. -/
#print axioms QSVT.UnsoundQubitization.Umix_isUnitary
#print axioms QSVT.UnsoundQubitization.Umix_blockEncoding
#print axioms QSVT.UnsoundQubitization.Umix_pair_entry
#print axioms QSVT.UnsoundQubitization.Umix_triple_entry
#print axioms QSVT.UnsoundQubitization.qspPoly_triple_zero
#print axioms QSVT.UnsoundQubitization.mixture_refutes_entrywise_lifting

/- ── 22. The corrected projector pair ──────────────────────────────
   §19 showed the σ slot holds a SIGNED quantity, so it is not a
   singular value. The pair (Π, UᴴΠU) cannot supply one: its Jordan
   operator is BᴴB, and `gram_is_sign_blind` proves the Rayleigh
   quotient there is literally unchanged under λ ↦ −λ. No argument
   routed through that pair can ever determine the sign.

   `hHerm` supplies a better pair. A Hermitian unitary satisfies
   U² = 1, so U is itself a reflection and P_U = (I+U)/2 is a
   projector. The Jordan operator of (Π, P_U) is (I+B)/2 — affine in
   B, so `plusProj_recovers_sign` gives λⱼ = 2⟪vⱼ,·vⱼ⟫ − 1.
   Expect standard 3 ONLY. -/
#print axioms QSVT.sq_eq_one_of_herm_unitary
#print axioms QSVT.plusProj_isProjector
#print axioms QSVT.jordanOp_plusProj_eq_shifted
#print axioms QSVT.rayleigh_shifted_eq_eigenvalue
#print axioms QSVT.plusProj_recovers_sign
#print axioms QSVT.gram_is_sign_blind

/- ── 23. The two-dimensional block, and the QSP frame ──────────────
   For each eigenvector vⱼ of B, the frame {v, w₀} with
   w₀ = ½(Uv − λⱼv) is orthogonal, split by Π, and closed under both
   circuit factors. `wvec_eq_plusProj_sub` proves it IS the Jordan
   block of (Π, P_U) at v — so this is an instance of Jordan's lemma,
   not a parallel construction.

   Rescaled to g = (2i/sig λⱼ)·w₀ the walk operator acts as the QSP
   signal operator W λⱼ and projPhase as phaseOp: the two
   `walkOp_mulVec_*_qsp` lemmas ARE the columns of W.
   Expect standard 3 ONLY. -/
#print axioms QSVT.Block2D.dotProduct_embed
#print axioms QSVT.Block2D.wvec_eq_plusProj_sub
#print axioms QSVT.Block2D.flagProj_mulVec_wvec
#print axioms QSVT.Block2D.dotProduct_vvec_wvec
#print axioms QSVT.Block2D.dotProduct_wvec_wvec
#print axioms QSVT.Block2D.walkOp_mulVec_vvec
#print axioms QSVT.Block2D.walkOp_mulVec_wvec
#print axioms QSVT.Block2D.projPhase_mulVec_vvec
#print axioms QSVT.Block2D.projPhase_mulVec_wvec
#print axioms QSVT.Block2D.walkOp_mulVec_vvec_qsp
#print axioms QSVT.Block2D.walkOp_mulVec_gvec_qsp

/- ── 24. QUBITIZATION LIFTING IS NO LONGER AN AXIOM ────────────────
   The induction on the phase list, its degenerate counterpart at
   |λⱼ| = 1 (where the frame collapses to one dimension and every
   result of §23 is unavailable, since `gvec` divides by sig λⱼ), and
   the two combined.

   `svtEntry_eq_qspPoly_all` is GSLW Theorem 17, the geometric half —
   the statement that was `[QSVT-AXIOM] qubitization_lifting` through
   five versions. Expect standard 3 ONLY.

   `QSVT.qubitization_lifting` is now a theorem with the same content.
   Note its hypotheses: `IsUnitary U` and `Uᴴ = U`, and nothing else.
   The axiom also took α, A and `IsBlockEncoding α A U`; the proof
   needs none of them, because the statement only ever spoke about the
   flag block of U itself. Three parameters that looked load-bearing
   were decoration, and proving the thing is what revealed it. -/
#print axioms QSVT.Block2D.circuit_mulVec_vvec
#print axioms QSVT.Block2D.svtEntry_eq_qspPoly
#print axioms QSVT.Block2D.wvec_eq_zero
#print axioms QSVT.Block2D.circuit_mulVec_vvec_degenerate
#print axioms QSVT.Block2D.svtEntry_eq_qspPoly_all
#print axioms QSVT.qubitization_lifting

/- ── 25. QSP completeness: the constructive half, PROVED ───────────
   `qsp_characterization` also splits in two, and the halves share no
   machinery:

     • COMPLETION — given real p bounded by 1 on [-1,1], produce a
       partner q with p² + (1-x²)q² = 1. This is Markov–Lukács, a
       classical fact about real polynomials with no quantum content.
     • PEELING — turn the completed pair into a phase list. This is
       the part that is actually about QSP.

   The peeling half is proved here. `leading_norm_eq` reads the
   normalisation in top degree to get ‖p_{d+1}‖ = ‖q_d‖, which is
   exactly the condition for a REAL phase to exist cancelling the top
   coefficient; `peelS_degree` then drops the degree, using parity at
   m = d, the phase at m = d+1, and plain degree above.

   Note that one phase cannot kill two coefficients, and does not have
   to: the m = d+1 coefficient dies from PARITY. The parity fields of
   `QSPPair` are load-bearing, not bookkeeping.
   Expect standard 3 ONLY. -/
#print axioms QSVT.QSPPeel.QSPPair.normalise_poly
#print axioms QSVT.QSPPeel.coeff_mul_of_degree_le
#print axioms QSVT.QSPPeel.QSPPair.leading_norm_eq
#print axioms QSVT.QSPPeel.exp_two_peelPhase
#print axioms QSVT.QSPPeel.peelS_degree
#print axioms QSVT.QSPPeel.peelP_degree
#print axioms QSVT.QSPPeel.peelQ_degree
#print axioms QSVT.QSPPeel.peel_normalise
#print axioms QSVT.QSPPeel.peel_isQSPPair
#print axioms QSVT.QSPPeel.qspCol_step
#print axioms QSVT.QSPPeel.qspCol_base
#print axioms QSVT.QSPPeel.qspCol_of_pair

/- ── 26. THE TRUST BOUNDARY — now empty on the QSVT path ───────────
   `qsp_characterization` is a THEOREM, and so is the completion it
   rests on. `qsp_completion` is no longer an axiom of this
   development; see section 36.

   `qsvt_theorem` and `chebT_qsvt_realizable` should now report the
   standard 3 and NOTHING else. If `qsp_completion`,
   `qubitization_lifting`, or any `[QSVT-AXIOM]` name appears in these
   traces, something has regressed.

   `qsvt_matrix_inversion` is no longer an exception: `inverse_poly_exists`
   became a theorem too (section 38), so it should ALSO report the
   standard 3. Every capstone in this file is now axiom-free. -/
#print axioms QSVT.qsp_characterization
#print axioms QSVT.qsvt_theorem
#print axioms QSVT.chebT_qsvt_realizable
#print axioms QSVT.algorithm_realizable
#print axioms QSVT.qsvt_matrix_inversion

/- ── 27. Toward closing the last axiom: Fejér–Riesz step 3 ─────────
   `qsp_completion` is Markov–Lukács WITH degree bounds and parity.
   `IntervalSumSq.isSumSqI_degree_underdetermined` shows the bare
   representation class cannot supply either — X² has two
   representations disagreeing on deg A — so the Lukács roadmap
   (#67–71) does not reach the target as scoped. The Fejér–Riesz route
   does, because both properties fall out of the spectral factor.

   `SelfInversive.lean` carried that route as far as algebra allows:
   the functional equation, the root pairing α ↦ 1/ᾱ, and reality of
   Q(z)/z^N on the circle. It states plainly that non-negativity — and
   the even multiplicity of circle roots that follows — is the missing
   analytic input.

   This is that input. Reality gives Im R' = 0 for free (the imaginary
   part is identically zero); non-negativity gives Re R' = 0 via
   MinArg, whose own header names this as its fourth intended use.
   Neither half suffices alone, which is exactly why the algebra /
   analysis split in SelfInversive.lean lands where it does.
   Expect standard 3 ONLY. -/
#print axioms QSVT.hasDerivAt_circ
#print axioms QSVT.hasDerivAt_circVal
#print axioms QSVT.circVal_deriv_eq_zero
#print axioms QSVT.derivative_isRoot_of_circle
#print axioms QSVT.sq_dvd_of_circle_root

/- ── 28. Why the OTHER roadmap does not reach the target ───────────
   Machine-checked: the same polynomial X² admits representations
   A² + (1−X²)B² with deg A = 1 and with deg A = 2, because the
   leading terms cancel against the weight. So `IsSumSqI` membership
   carries no degree information, and proving
   `nonneg on [−1,1] → IsSumSqI p` would not discharge
   `qsp_completion`. Recorded so the finding is checkable rather than
   asserted. Expect standard 3 ONLY. -/
#print axioms QSVT.isSumSqI_X_sq_small
#print axioms QSVT.isSumSqI_X_sq_large
#print axioms QSVT.isSumSqI_degree_underdetermined

/- ── 29. Fejér–Riesz step 4a: one factor for both root types ───────
   The textbook peels circle roots and off-circle roots by separate
   arguments. `pairFactor α = (X − α)(1 − ᾱX)` does both:

     • on the circle it evaluates to z·‖z − α‖², a POSITIVE REAL
       multiple of z, for every α without exception — so the quotient
       loses exactly one power of z and stays non-negative, which is
       what the induction hypothesis needs;
     • off the circle it divides because 1 − ᾱX is a unit multiple of
       X − 1/ᾱ, whose root is step 2 (`isRoot_inv_conj`), and the two
       linear factors are coprime;
     • on the circle it divides because ᾱα = 1 collapses it to a unit
       multiple of (X − α)², which is step 3.

   Two different reasons, one object — so the induction does not fork
   into parallel developments with separate degree bookkeeping.
   Expect standard 3 ONLY. -/
#print axioms QSVT.pairFactor_eval_circle
#print axioms QSVT.dvd_of_C_mul_dvd
#print axioms QSVT.one_sub_conj_mul_X
#print axioms QSVT.pairFactor_dvd_of_norm_ne_one
#print axioms QSVT.pairFactor_dvd_of_norm_one
#print axioms QSVT.pairFactor_dvd

/- ── 30. Step 4b: the peel transports its own hypotheses ───────────
   Two formulation choices did the work here.

   SELF-INVERSIVENESS. Showing the quotient Q/pairFactor α is again
   self-inversive looks like a coefficient chase through polynomial
   division. It is not: `SelfInversive N Q` is EXACTLY
   `reflAt (2N) Q = Q` once deg Q ≤ 2N, and in that form the transport
   is one cancellation in the domain ℂ[X], because pairFactor is its
   own reflection (`reflAt_pairFactor`).

   THE CIRCLE HYPOTHESES. The natural statement
   `circVal N Q₁ = circVal (N+1) Q / ‖z − α‖²` is undefined exactly
   where α sits on the circle — the case circle roots exist for.
   Stated multiplicatively (`circVal_pairFactor`) there is no division
   and no side condition: it holds at every θ, and at the bad points
   it is still true rather than meaningless.

   Expect standard 3 ONLY. -/
#print axioms QSVT.reflAt_mul
#print axioms QSVT.reflAt_natDegree_le
#print axioms QSVT.reflAt_reflAt
#print axioms QSVT.pairFactor_eq_mul_reflAt
#print axioms QSVT.selfInversive_iff_reflAt
#print axioms QSVT.reflAt_pairFactor
#print axioms QSVT.selfInversive_quotient
#print axioms QSVT.natDegree_pairFactor_le
#print axioms QSVT.circVal_pairFactor
#print axioms QSVT.circVal_quotient_of_ne

/- ── 31. Step 4b-iv: only one hypothesis actually needed analysis ──
   Of the two circle hypotheses the peel must carry, REALITY IS FREE.
   `selfInversive_quotient` already transports self-inversiveness, and
   step 1's `conj_eval_div_pow_of_norm_one` says a self-inversive
   polynomial's circle value is real — so `circVal_im_eq_zero` needs
   no analysis at all. Half of what looked like analytic work was
   algebra already in hand from the first Fejér–Riesz file.

   That leaves non-negativity, and only at the θ where e^{iθ} = α,
   since `circVal_quotient_of_ne` covers everything else. Those θ are
   the discrete set θ₀ + 2πℤ (`eventually_exp_ne`), so the value is a
   limit from a punctured neighbourhood.

   Note the symmetry with `IntervalQuotient.lean`: that file recovers
   the value at an interior root in x-coordinates, this one at a
   circle root in z-coordinates, and both are `ge_of_tendsto`.
   Expect standard 3 ONLY. -/
#print axioms QSVT.circVal_eq_div
#print axioms QSVT.circVal_im_eq_zero
#print axioms QSVT.eventually_exp_ne
#print axioms QSVT.circVal_re_nonneg_quotient

/- ── 32. FEJÉR–RIESZ ───────────────────────────────────────────────
   A self-inversive polynomial whose circle value is non-negative
   factors as Q = h · reflAt N h with deg h ≤ N — on the circle,
   Q(z)/z^N = ‖h(z)‖². Mathlib does not have this.

   Reality is NOT a hypothesis: it follows from self-inversiveness.

   Two facts the informal proof does not mention, both found only by
   formalising, and both consequences of the SAME symmetry read at
   j = 0 (`Q.coeff 0 = conj (Q.coeff 2N)`):

     • a nonzero self-inversive Q at index N ≥ 1 cannot be constant,
       which is what guarantees a root exists to peel — without it the
       induction has no step at all;
     • pairFactor 0 = X has degree ONE, not two, so the accounting
       deg Q₁ = deg Q − 2 is false at α = 0. It is rescued because a
       root at the origin forces the top coefficient to vanish, giving
       deg Q ≤ 2N+1 — exactly compensating.

   Expect standard 3 ONLY. -/
#print axioms QSVT.zero_lt_degree_of_selfInversive
#print axioms QSVT.natDegree_le_of_root_zero
#print axioms QSVT.natDegree_pairFactor_of_ne
#print axioms QSVT.fejer_riesz

/- ── 33. Fejér–Riesz, connected to its analytic meaning ────────────
   `fejer_riesz` on its own is a POLYNOMIAL identity. What makes it
   worth having is what it says on the circle: Q(z)/z^N = ‖h(z)‖².
   Until that is proved, `fejer_riesz` is a true theorem with no
   proved link to the thing it supports — the same disconnected-island
   defect this project documents for the cost model (§sec:costmodel)
   and for Jordan's lemma before `Bridge.lean`.

   `reflAt_eval_circle` is the bridge: Mathlib's
   `eval₂_reflect_mul_pow` gives the coefficient reversal evaluated at
   z⁻¹, and on the circle z⁻¹ = conj z, which turns reversal into
   CONJUGATION. That one fact is what makes `reflAt` — defined purely
   combinatorially — mean what its name says.
   Expect standard 3 ONLY. -/
#print axioms QSVT.reflAt_eval_circle
#print axioms QSVT.circVal_mul_reflAt
#print axioms QSVT.fejer_riesz_circle

/- ── 34. The transfer: lifting `1 − p²` to the circle ──────────────
   To feed `fejer_riesz` we need a self-inversive complex polynomial
   whose circle value is R(cos θ), where R = 1 − p². The textbook
   route is the Chebyshev expansion of R plus a Laurent polynomial in
   z — substantial machinery.

   IT IS NOT NEEDED. Because p has definite parity, R is EVEN, so
   R = S(X²). Working with S replaces cos θ by

       cos²θ = (w + 1)² / (4w)   at w = e^{2iθ},

   which is already rational in w. Clearing w^d gives

       evenLift d S = ∑_{j≤d} (S_j/4^j)·(X+1)^{2j}·X^{d−j},

   with no Chebyshev coefficients anywhere. Self-inversiveness is then
   mechanical (X+1 is palindromic, reflAt M (X^m) = X^{M−m}), and the
   circle value holds by construction.

   The evenness was sitting unused in the parity hypothesis the whole
   time — the same pattern as `plusProj` and `pairFactor`: the
   obstruction dissolves in the right coordinates.
   Expect standard 3 ONLY. -/
#print axioms QSVT.reflAt_X_pow
#print axioms QSVT.reflAt_X_add_one
#print axioms QSVT.reflAt_C_mul
#print axioms QSVT.reflAt_pow_one
#print axioms QSVT.natDegree_evenLift_le
#print axioms QSVT.selfInversive_evenLift
#print axioms QSVT.evenLift_eval
#print axioms QSVT.circ_add_inv
#print axioms QSVT.circ_cos_sq
#print axioms QSVT.circVal_evenLift
#print axioms QSVT.circVal_evenLift_nonneg
#print axioms QSVT.evenLift_eq_sq_modulus

/- ── 35. Fejér–Riesz with a REAL factor ────────────────────────────
   `qsp_completion` needs P = p + iA with Re P = p, which forces A —
   and hence the Fejér–Riesz factor it is read off from — to have REAL
   coefficients. `fejer_riesz` does not give that: it peels whatever
   root `Complex.exists_root` returns.

   The repair peels CONJUGATE PAIRS, and needs no new machinery. If α
   is not real then ᾱ ∉ {α, 1/ᾱ} — the second because ᾱ = 1/ᾱ forces
   ᾱ = ±1, a fixed point of conjugation — so ᾱ is not a root of
   pairFactor α and survives the first peel. Peeling twice with the
   existing single-root lemmas accumulates pairFactor α · pairFactor ᾱ,
   which IS real, so the quotient is real by cancellation.

   The index bound also comes free: a non-real root is nonzero, so both
   factors have degree two, giving deg E ≥ 3 after the first peel —
   enough to recurse.

   Note `evenLift_eq_sq_modulus` now uses `fejer_riesz_circle_real`.
   Leaving it on the plain version would have made `fejer_riesz_real` a
   proved-but-unreferenced theorem, i.e. another disconnected island.
   Expect standard 3 ONLY. -/
#print axioms QSVT.isRoot_conj_of_isRealPoly
#print axioms QSVT.pairFactor_map_conj
#print axioms QSVT.isRealPoly_pairFactor_of_real
#print axioms QSVT.isRealPoly_pairFactor_mul_conj
#print axioms QSVT.isRealPoly_quotient
#print axioms QSVT.natDegree_quotient_le
#print axioms QSVT.fejer_riesz_real
#print axioms QSVT.fejer_riesz_circle_real
#print axioms QSVT.isRealPoly_evenLift

/- ── 36. THE LAST AXIOM IS GONE: qsp_completion is proved ──────────
   Mathlib develops the Chebyshev recurrences and `T_real_cos` /
   `U_real_cos`, but ships NO degree lemma and NO parity lemma for
   either family. `ChebyshevAux` supplies both, indexed by
   `Int.natAbs` so that a single sum over frequencies `j − d`,
   `j ∈ [0,2d]`, covers negative indices without splitting.

   The chain, all theorems:

     R = 1 − p²        even for ANY d — the parity sign is squared away
     S = halve R       R = S(X²), deg S ≤ d          (EvenPart)
     evenLift d S      self-inversive, nonneg on the circle
     fejer_riesz_real  k REAL, deg ≤ d               (FejerRiesz)
     h = k(X²)         even, real, deg ≤ 2d
     chebA / chebB     A² + (1−X²)B² = R             (ChebFit)
     P = q + iA, Q = B a QSPPair                     (Completion)

   Two hypotheses of `qsp_completion` do work that is easy to miss.
   `hparity` is used TWICE for different purposes: to make R even so
   `halve` applies, and to kill q's wrong-parity coefficients so that
   `parP` holds. Only the second use needs the sign to be `(−1)^d`;
   the first would accept any sign. So parity cannot be weakened to
   "p² is even" — it is a real constraint on QSP.

   And `IsRealPoly k` is why `fejer_riesz_real` had to exist: `A` is
   read off `k`, and `Re (p + iA) = p` fails if `A` is complex.

   Expect standard 3 ONLY, throughout. -/
#print axioms QSVT.natDegree_T_le
#print axioms QSVT.natDegree_U_le
#print axioms QSVT.natDegree_U_le_pred
#print axioms QSVT.coeff_T_eq_zero
#print axioms QSVT.coeff_U_eq_zero
#print axioms QSVT.oddCoeffZero_of_even_fun
#print axioms QSVT.coeff_eq_zero_of_parity
#print axioms QSVT.expand_halve
#print axioms QSVT.eval_halve_sq
#print axioms QSVT.degree_chebA_le
#print axioms QSVT.degree_chebB_lt
#print axioms QSVT.coeff_chebA_eq_zero
#print axioms QSVT.coeff_chebB_eq_zero
#print axioms QSVT.chebA_eval
#print axioms QSVT.chebB_eval
#print axioms QSVT.circle_norm_sq
#print axioms QSVT.qsp_completion_proof

/- ── 37. SIXTH DEFECT: the inversion statement was vacuous ─────────
   Found by asking a question the axiom trace cannot answer:
   `#print axioms` said `qsvt_matrix_inversion` DEPENDED on
   `inverse_poly_exists`, and that was true — but only because the
   proof called it. The STATEMENT did not need it.

   The proof bound the approximation clause to `_happrox` and threw it
   away, and the conclusion quantified `p` existentially, so nothing
   ever tied `p` to `inverseTarget`. The theorem called "QSVT solves
   linear systems" was satisfied by `p = 0`.

   `weak_inversion_statement_needs_no_axiom` is the old conclusion
   verbatim, proved with the zero polynomial. It must report the
   STANDARD 3 — that is the whole point, and it is what shows the
   axiom was decorative.

   `zero_poly_fails_inverse_approx` shows the repaired clause has
   content: at x = 1/κ the target is exactly 1, so p = 0 misses by 1.

   At the time of the repair `qsvt_matrix_inversion` genuinely depended
   on `inverse_poly_exists`, because its final clause constrains the
   circuit entry rather than an existential `p`. That axiom has since
   been discharged (section 38), so the trace is now the standard 3 —
   but the dependency was real in between, which is the point.

   LESSON, and it generalizes: an axiom appearing in a trace proves
   the proof used it, NOT that the statement requires it. The trace is
   a lower bound on assumptions, never an upper bound on content. To
   check content you must attack the statement — here, by trying to
   prove it a cheaper way. -/
#print axioms QSVT.weak_inversion_statement_needs_no_axiom
#print axioms QSVT.zero_poly_fails_inverse_approx
#print axioms QSVT.qsvt_matrix_inversion

/- ── 38. The last two application axioms, discharged ───────────────
   `inverse_poly_exists` and `jacobi_anger_poly` are now theorems, and
   the reason is a finding rather than an achievement.

   Both docstrings described sharp approximation-theory results — the
   Childs–Kothari–Somma degree bound O(κ log(κ/ε)) for 1/x, and the
   Bessel/Jacobi–Anger bound O(t + log(1/ε)/log log(1/ε)) for e^{ixt}.
   NEITHER STATEMENT ASKS FOR A DEGREE BOUND. In both, `d` is
   bare-existentially quantified and tied to neither parameter. So both
   are Weierstrass-type claims, and plain Stone–Weierstrass discharges
   them.

   `exists_parity_poly_near` is the shared argument: approximate, then
   symmetrise to fix the parity, then rescale to restore |p| ≤ 1.
   Inversion is that lemma at parity 1, simulation at parity 0. The
   only extra ingredient is `clampedInv`, needed solely because 1/(κx)
   blows up near zero; cos is already bounded, so simulation needs no
   analogue.

   WHAT THIS DOES NOT ESTABLISH: the degree bounds. Query counts in
   `ResourceEstimate` — `inversionDegree`, and the additive-vs-
   multiplicative contrast between simulation and inversion — are
   asserted by definition, with no proved link to the `d` these
   theorems produce. Removing an axiom is not the same as grounding the
   claim its docstring made. Expect standard 3 throughout. -/
#print axioms QSVT.exists_parity_poly_near
#print axioms QSVT.clampedInv_eq_target
#print axioms QSVT.abs_clampedInv_le_one
#print axioms QSVT.inverse_poly_exists_proof
#print axioms QSVT.jacobi_anger_poly_proof
#print axioms QSVT.inverse_poly_exists
#print axioms QSVT.jacobi_anger_poly
#print axioms QSVT.qsvt_hamiltonian_simulation
#print axioms QSVT.zero_poly_fails_jacobi_anger
