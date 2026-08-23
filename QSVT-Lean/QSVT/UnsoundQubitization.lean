/-
  QSVT.UnsoundQubitization
  ------------------------
  **NEGATIVE RESULT (repaired) — `qubitization_lifting` was inconsistent.**

  This is the second axiom in this development found to be refutable. Unlike the
  first (`Unsound.lean`), it was not wrong from the start: it was *broken by the
  repair of the first*. That is the finding worth carrying away.

  ## The original refutation (no longer type-checks)

  ```lean
  theorem qubitization_lifting_inconsistent : False := by
    obtain ⟨σs, _hbounds, h⟩ :=
      qubitization_lifting (n := 1) 1 (-1) (-1) negOne_blockEncoding
    have h0 := h [0] 0
    rw [qsvtCircuit_cons, qsvtCircuit_nil, projPhase_zero, one_mul, mul_one] at h0
    simp only [qspPoly, qspSequence_singleton, phaseOp_zero, Matrix.one_apply_eq,
      Matrix.neg_apply] at h0
    norm_num at h0
  ```

  With `A = −1`, `α = 1`, `U = −1` — a legitimate exact block-encoding — the
  phase list `[0]` gave `−1` on the circuit side and `1` on the scalar side.

  ## Three defects, all of which had to be fixed

  1. **Query convention.** Repairing `qsp_characterization` gave `qspSequence` a
     singleton case, so a length-`k` list denotes `k − 1` queries. `qsvtCircuit`
     was never updated and still denoted `k`. The axiom equated the two sides at
     the *same* list, hence at different circuit depths.

  2. **Wrong operator.** The circuit applied `U` where `walkOp U = (2Π − I)·U`
     belongs. The scalar signal operator `W x` is the restriction of the *walk*
     operator to a Jordan block. With `U` in that slot and all phases zero the
     circuit is `U^k`, whose flag-`0` diagonal does not track `T_k(σ)`.

  3. **Wrong bound.** `0 ≤ σ ≤ 1` was too strong. The quantity occupying that
     slot is a signed diagonal entry of the walk operator, not a singular value
     in the textbook sense. `|σ| ≤ 1` is correct, and is exactly what
     `W_unitary` (`x^2 ≤ 1`) and `qsp_characterization` (`|x| ≤ 1`) consume.

  Fixing only (1) is not enough: the list `[0,0]` then forces `σ = −1` against
  the `0 ≤ σ` bound. All three are needed.

  ## Two further defects, found later

  4. **Hermiticity.** The three-part repair was *still* refutable: `walkOp U`
     must satisfy `W² = 2aW − I`, which needs `Uᴴ = U`. See
     `hHerm_is_necessary`.

  5. **Wrong basis.** Even with `hHerm`, the statement was about
     computational-basis entries, and those are *mixtures*
     `∑ₖ |vₖ(j)|² p(λₖ)` over the eigenbasis. See
     `mixture_refutes_entrywise_lifting`. The axiom is now stated over the
     eigenbasis via `svtEntry`.

  ## Methodological note

  A soundness repair is an edit like any other and can introduce a soundness
  bug. The regression added when `qsp_characterization` was fixed guarded the
  axiom that was repaired — it did not guard its *consumers*, and the consumer
  is where the new inconsistency landed. A regression test should cover
  everything that depends on the convention being changed, not just the
  statement being changed.

  A second note, from defect 5. Every witness used to probe this axiom before
  that point had `n = 1`, where the encoded block is `1 × 1` and its eigenvector
  is necessarily the computational basis vector. A basis error is *invisible* at
  `n = 1`. Two successive repairs passed their regressions for that reason. When
  the property under test is a claim about a basis, the witness must be large
  enough for two bases to disagree — here `n = 2` with the block's diagonal
  zero, so the eigenvectors sit at 45°.
-/
import QSVT.QSVT
import QSVT.Chebyshev

namespace QSVT
namespace UnsoundQubitization

open Matrix

/-- **Zero phase is the identity**: `e^{i·0}Π + e^{-i·0}(I − Π) = Π + (I − Π)`.
    This is why the witness needs no arithmetic — the phase layer vanishes. -/
@[simp] theorem projPhase_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : projPhase 0 P = 1 := by
  simp only [projPhase, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
    one_smul]
  abel

/-- `−1` is unitary. -/
theorem negOne_isUnitary :
    IsUnitary (-1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) := by
  rw [isUnitary_iff]
  constructor <;> simp

/-- `U = −1` is an exact block-encoding of `A = −1` with subnormalization `1`.
    This is the witness that refuted the original axiom; it is kept so that the
    regressions below are stated about a block-encoding that genuinely exists. -/
theorem negOne_blockEncoding :
    IsBlockEncoding (1 : ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℂ)
      (-1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) where
  unitary := negOne_isUnitary
  block := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.neg_apply, Matrix.one_apply]

/-! ### Regressions

    These fail if the query convention or the operator choice regresses. -/

/-- **Regression 1 — the query convention.** A singleton phase list denotes a
    phase and *no* query, matching `qspSequence_singleton`. If `qsvtCircuit`
    reverts to consuming one query per phase, this stops being `rfl`. -/
theorem singleton_has_no_query (U : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)
    (φ : ℝ) : qsvtCircuit U [φ] = projPhase φ (flagProj 1) := rfl

/-- **Regression 2 — the walk operator.** The recursion steps by `walkOp U`, not
    by `U`. If it reverts, this stops being `rfl`. -/
theorem recursion_uses_walkOp (U : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)
    (φ ψ : ℝ) (φs : List ℝ) :
    qsvtCircuit U (φ :: ψ :: φs)
      = projPhase φ (flagProj 1) * walkOp U * qsvtCircuit U (ψ :: φs) := rfl

/-- **Regression 3 — the witness is now satisfied, not refuted.** At the exact
    instance that produced `False`, the two sides agree. -/
theorem witness_now_agrees :
    (qsvtCircuit (-1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) [0]) (0, 0) (0, 0)
      = qspPoly [0] (-1) := by
  simp only [qsvtCircuit_singleton, projPhase_zero, qspPoly, qspSequence_singleton,
    phaseOp_zero, Matrix.one_apply_eq]

/-- **Regression 4 — the bound admits the witness.** `σ = −1` satisfies
    `|σ| ≤ 1`; it did not satisfy the old `0 ≤ σ ∧ σ ≤ 1`. -/
theorem witness_bound_holds : |(-1 : ℝ)| ≤ 1 := by norm_num

/-! ### Why `hHerm` is necessary — the counterexample, formalized

    The repair above (singleton case, `walkOp`, `|σ| ≤ 1`) was *still* refutable.
    This section builds the witness that forced the Hermiticity hypothesis onto
    `qubitization_lifting`.

    The construction avoids entry-level matrix arithmetic wherever possible by
    building the non-Hermitian block-encoding as `R · S`, a product of two
    reflections. Then `walkOp (R · S) = R · (R · S) = S` collapses by
    `reflection_involutive`, and `S² = 1` is all that must be computed. -/

/-- The flag flip on `Fin 2 × Fin 1`, i.e. `![![0,1],![1,0]]`. -/
def flagSwap : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then 0 else 1

theorem flagSwap_mul_self : flagSwap * flagSwap = 1 := by
  ext p q
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Matrix.mul_apply, flagSwap, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.one_apply, Prod.mk.injEq]
  fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;> norm_num

theorem flagSwap_herm : flagSwapᴴ = flagSwap := by
  ext p q
  simp only [Matrix.conjTranspose_apply, flagSwap, Matrix.of_apply]
  by_cases h : q.1 = p.1
  · rw [if_pos h, if_pos h.symm, star_zero]
  · rw [if_neg h, if_neg fun hc => h hc.symm, star_one]

theorem flagSwap_isUnitary : IsUnitary flagSwap := by
  rw [isUnitary_iff, flagSwap_herm]
  exact ⟨flagSwap_mul_self, flagSwap_mul_self⟩

/-- **The witness**: `U = R · S`, a product of two reflections. It is unitary and
    exactly block-encodes `A = 0`, but it is *not* Hermitian — `R` and `S` do not
    commute. -/
noncomputable def Urot : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  reflection (flagProj 1) * flagSwap

theorem Urot_isUnitary : IsUnitary Urot :=
  isUnitary_mul (reflection_unitary (flagProj_isProjector 1)) flagSwap_isUnitary

/-- **Its walk operator is an involution, not a rotation.**
    `walkOp (R·S) = R·(R·S) = (R·R)·S = S`, and `S² = 1`. -/
theorem walkOp_Urot : walkOp Urot = flagSwap := by
  rw [walkOp, Urot, ← Matrix.mul_assoc,
    reflection_involutive (flagProj_isProjector 1), Matrix.one_mul]

theorem walkOp_Urot_sq : walkOp Urot * walkOp Urot = 1 := by
  rw [walkOp_Urot]; exact flagSwap_mul_self

/-- `Urot` exactly block-encodes the zero matrix with subnormalization `1`. -/
theorem Urot_blockEncoding :
    IsBlockEncoding (1 : ℝ) (0 : Matrix (Fin 1) (Fin 1) ℂ) Urot where
  unitary := Urot_isUnitary
  block := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Urot, flagSwap, reflection, flagProj, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.diagonal_apply, Matrix.one_apply, Prod.ext_iff, Fin.ext_iff]

/-- **The contradiction, in numbers.**

    `Urot` block-encodes `A = 0`. Under the repair *without* `hHerm`, the phase
    list `[0,0]` forces `σ = A₀₀/α = 0`, and then `[0,0,0]` requires the flag-`0`
    diagonal of `(walkOp Urot)²` to equal `T₂(0) = −1`. It is `1`.

    So the pre-`hHerm` statement is refuted, and `hHerm` is load-bearing rather
    than decorative. See `Jordan.walkOp_conj_eq_conjTranspose` for the positive
    side: with `Uᴴ = U` the walk operator *is* a rotation, which is exactly what
    makes the Chebyshev recurrence available. -/
theorem hHerm_is_necessary :
    (walkOp Urot * walkOp Urot) (0, 0) (0, 0) = 1 ∧ chebT 2 0 = -1 := by
  refine ⟨?_, ?_⟩
  · rw [walkOp_Urot_sq, Matrix.one_apply_eq]
  · norm_num [chebT]

/-! ### The basis mixture — why the entrywise statement was in the wrong basis

    Adding `hHerm` was still not enough. Every version of `qubitization_lifting`
    up to this point asserted something about the *computational-basis* entry
    `(qsvtCircuit U φs) (0,j) (0,j)`. That entry is not `p` of anything:
    expanding in the eigenbasis `{vₖ}` of the encoded block gives

        (qsvtCircuit U φs) (0,j) (0,j)  =  ∑ₖ |vₖ(j)|² · p(λₖ),

    a *mixture* over the whole spectrum. It collapses to `p(λⱼ)` exactly when the
    eigenvectors line up with the computational basis — which the two previous
    witnesses (`U = −1`, `Urot`) both did, being `1 × 1` on the encoded block.
    That is why the defect survived two repairs: every witness used to probe the
    axiom was too small to distinguish the two bases.

    This section uses `n = 2` with eigenvectors at 45° to the computational
    basis, which is the smallest witness that can tell them apart.

    Everything is rational: `b = 3/5`, `s = 4/5`, `b² + s² = 1`. -/

/-- The encoded block `B = [[0, 3/5], [3/5, 0]]`. Hermitian, with eigenvalues
    `±3/5` and eigenvectors `(1, ±1)/√2` — deliberately *not* computational
    basis vectors. -/
noncomputable def Bmix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 3 / 5

/-- The witness `U = [[B, sI], [sI, −B]]` with `s = 4/5`.

    Hermitian and unitary because `B² = b²I` and `s² + b² = 1`; an exact
    block-encoding of `B` because its flag-`0` block is `B` by construction. -/
noncomputable def Umix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      (if p.2 = q.2 then 0 else (if p.1 = 0 then 3 / 5 else -(3 / 5)))
    else
      (if p.2 = q.2 then 4 / 5 else 0)

theorem Umix_herm : Umixᴴ = Umix := by
  ext p q
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;>
    simp [Umix, Matrix.conjTranspose_apply]

theorem Umix_mul_self : Umix * Umix = 1 := by
  ext p q
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Matrix.mul_apply, Umix, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq]
  fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;> norm_num

theorem Umix_isUnitary : IsUnitary Umix := by
  rw [isUnitary_iff, Umix_herm]
  exact ⟨Umix_mul_self, Umix_mul_self⟩

/-- `Umix` is Hermitian, so it satisfies the `hHerm` hypothesis that the previous
    repair added. The defect below is therefore not fixed by Hermiticity. -/
theorem Umix_blockEncoding : IsBlockEncoding (1 : ℝ) Bmix Umix where
  unitary := Umix_isUnitary
  block := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Umix, Bmix]

/-- The circuit at `[0,0]` is `walkOp Umix`, whose encoded `(0,0)` entry is `0`.
    (`B₀₀ = 0`: the diagonal of `B` is zero, which is exactly what makes the
    eigenvectors point away from the computational basis.) -/
theorem Umix_pair_entry :
    (qsvtCircuit Umix [0, 0]) (0, 0) (0, 0) = 0 := by
  rw [qsvtCircuit_cons_cons, qsvtCircuit_singleton, projPhase_zero]
  simp only [one_mul, mul_one]
  -- `Prod.ext_iff`/`Fin.ext_iff` are needed to decide the `flagProj` diagonal
  -- conditions: simp normalizes the index `(0,0)` to the numeral `0`, and
  -- `0 = (0,1)` will not reduce without unfolding the pair equality.
  norm_num [walkOp, reflection, flagProj, Umix, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Prod.ext_iff, Fin.ext_iff]

/-- The circuit at `[0,0,0]` is `(walkOp Umix)²`, whose encoded `(0,0)` entry is
    `b² − s² = 9/25 − 16/25 = −7/25`. -/
theorem Umix_triple_entry :
    (qsvtCircuit Umix [0, 0, 0]) (0, 0) (0, 0) = -(7 / 25) := by
  -- One `one_mul` suffices: `rw` rewrites every occurrence of the *same*
  -- instantiation, and both `1 * walkOp Umix` factors are that instantiation.
  rw [qsvtCircuit_cons_cons, qsvtCircuit_cons_cons, qsvtCircuit_singleton,
    projPhase_zero]
  simp only [one_mul, mul_one]
  norm_num [walkOp, reflection, flagProj, Umix, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Prod.ext_iff, Fin.ext_iff]

/-- `sig 0 = √(1 − 0) = 1`. -/
theorem sig_zero : sig 0 = 1 := by simp [sig]

/-- The scalar side at `[0,0]` is the signal operator's own entry, i.e. `x`. -/
theorem qspPoly_pair (x : ℝ) : qspPoly [0, 0] x = (x : ℂ) := by
  simp [qspPoly, W]

/-- The scalar side at `[0,0,0]` is `T₂(x) = 2x² − 1`, which at `x = 0` is `−1`.
    (`(W 0)² ₀₀ = 0·0 + i·i = −1`, the Cayley–Hamilton identity at a point.) -/
theorem qspPoly_triple_zero : qspPoly [0, 0, 0] (0 : ℝ) = -1 := by
  simp only [qspPoly, qspSequence_cons_cons, qspSequence_singleton, phaseOp_zero,
    one_mul, mul_one, Matrix.mul_apply, Fin.sum_univ_two, W, sig_zero]
  norm_num [Complex.ext_iff]

/-- **THE FIFTH DEFECT, MACHINE-CHECKED.**

    No entrywise lifting statement can hold at `Umix`, even though `Umix` is
    Hermitian, unitary, and an exact block-encoding — so it satisfies every
    hypothesis the previous repair imposed.

    The list `[0,0]` forces `σ₀ = 0`, since the encoded entry there is `0`. The
    list `[0,0,0]` then demands `T₂(σ₀) = T₂(0) = −1`, while the true encoded
    entry is `−7/25`. The gap is exactly the difference between `p` of one
    eigenvalue and the *average* of `p` over both: here
    `½·T₂(3/5) + ½·T₂(−3/5) = −7/25`, whereas `T₂(0) = −1`.

    This is why `qubitization_lifting` is now stated over the eigenbasis
    (`svtEntry`) rather than over computational-basis entries. -/
theorem mixture_refutes_entrywise_lifting :
    ¬ (∃ σs : Fin 2 → ℝ, (∀ j, |σs j| ≤ 1) ∧
        ∀ (φs : List ℝ) (j : Fin 2),
          (qsvtCircuit Umix φs) (0, j) (0, j) = qspPoly φs (σs j)) := by
  rintro ⟨σs, -, h⟩
  -- `[0,0]` pins the witness to zero.
  have h1 := h [0, 0] 0
  rw [Umix_pair_entry, qspPoly_pair] at h1
  have hz : σs 0 = 0 := by
    have := congrArg Complex.re h1.symm
    simpa using this
  -- `[0,0,0]` then demands `−1` where the circuit gives `−7/25`.
  have h2 := h [0, 0, 0] 0
  rw [Umix_triple_entry, hz, qspPoly_triple_zero] at h2
  have := congrArg Complex.re h2
  norm_num at this

end UnsoundQubitization
end QSVT
