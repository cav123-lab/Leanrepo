/-
  QSVT.Theorem
  ------------
  **QSVT, and the qubitization lifting it rests on.**

  This module exists for a single structural reason: `qubitization_lifting` is
  no longer an axiom, and its proof lives in `Block2D.lean`, which imports the
  circuit definitions in `QSVT/QSVT.lean`. Stating the theorem in the same file
  as those definitions would be an import cycle. So the definitions stay there
  and the *results* moved here, downstream of the proof.

  ## What changed

  `qubitization_lifting` was `[QSVT-AXIOM]` through five successive versions,
  four of which were refutable (see `UnsoundQubitization.lean` and §5 of the
  paper). It is now a theorem, with axiom trace `propext`, `Classical.choice`,
  `Quot.sound` and nothing else.

  The proof is the programme of `Bridge.lean` and `Block2D.lean`:

    1. `Uᴴ = U` plus unitarity gives `U² = 1`, so `U` is a reflection and
       `P_U = (I+U)/2` is a projector (`Bridge.plusProj_isProjector`).
    2. The Jordan operator of the pair `(Π, P_U)` is `(I+B)/2` — affine in `B`,
       hence sign-preserving, unlike the `BᴴB` of the earlier pair
       (`Bridge.jordanOp_plusProj_eq_shifted`, `Bridge.gram_is_sign_blind`).
    3. For each eigenvector `vⱼ` of `B`, the frame `{v, w₀}` with
       `w₀ = ½(Uv − λⱼv)` is orthogonal, `Π`-split, and closed under both
       circuit factors (`Block2D`, §2–4).
    4. Rescaled to `g = (2i/sig λⱼ)·w₀`, the walk operator acts as the QSP
       signal operator `W λⱼ` and `projPhase` as `phaseOp` (§5).
    5. Induction on the phase list, plus the degenerate case `|λⱼ| = 1` where
       the frame collapses to one dimension (§6).

  ## One thing the axiom carried and the theorem does not

  The axiom took `(α : ℝ) (A : Matrix …) (hbe : IsBlockEncoding α A U)`. The
  proof needs none of them — only `IsUnitary U`. The subnormalisation and the
  encoded matrix never entered the statement, which quantified over the *flag
  block of `U`* throughout. Three parameters that looked load-bearing were
  decoration. We state the theorem in its actual generality and let
  `qsvt_theorem` supply `hbe.unitary`.
-/
import QSVT.Block2D
-- `qsp_characterization` now lives in `Completion` (it is a theorem there, resting
-- on `qsp_completion`), so this module has to reach it from downstream.
import QSVT.Completion

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace QSVT

variable {n : ℕ}

/-- **Qubitization lifting** (GSLW Thm 17, the geometric half) — **PROVED**.

    For a Hermitian unitary `U`, every phase list and every index `j`, the
    QSVT circuit's matrix element at the `j`-th eigenvector of the encoded block
    equals the scalar QSP polynomial evaluated at the `j`-th eigenvalue.

    This is the statement that "the space splits into two-dimensional invariant
    subspaces, one per singular value, and the circuit acts on each exactly as
    the single-qubit QSP sequence acts on a scalar". It was an axiom for five
    versions; it is now a theorem.

    Note the hypotheses: `IsUnitary U` and `Uᴴ = U`, and nothing else. Earlier
    versions also took `α`, `A` and `IsBlockEncoding α A U`; the proof shows
    those were never needed, because the statement only ever spoke about the
    flag block of `U` itself. -/
theorem qubitization_lifting {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hU : IsUnitary U) (hHerm : Uᴴ = U) (φs : List ℝ) (j : Fin n) :
    svtEntry (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) j
      = qspPoly φs ((flagBlock_isHermitian hHerm).eigenvalues j) :=
  Block2D.svtEntry_eq_qspPoly_all hU hHerm j φs

/-- **QSVT.**

    For any degree-`d` polynomial `p` with parity matching `d` and `|p| ≤ 1` on
    `[−1,1]`, and any Hermitian block-encoding `U` of `A`, there is a phase list
    of `d + 1` phases whose QSVT circuit applies `p` to every eigenvalue of the
    encoded block.

    **The trust boundary is now one axiom, not two.** `qubitization_lifting` is
    proved above; what remains is `qsp_characterization`, the QSP completeness
    theorem, whose obstruction is the Fejér–Riesz/Lukács completion step that
    Mathlib lacks. A reader who wants QSVT must still trust that one — but the
    geometric half of GSLW is no longer assumed.

    The values transformed are `(flagBlock_isHermitian hHerm).eigenvalues` —
    determined by `U`, with no existential quantifier. -/
theorem qsvt_theorem (d : ℕ) (p : ℝ → ℝ)
    (hpoly : ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x)
    (hbound : ∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1)
    (hparity : ∀ x : ℝ, p (-x) = (-1) ^ d * p x)
    (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (hbe : IsBlockEncoding α A U) (hHerm : Uᴴ = U) :
    ∃ φs : List ℝ, φs.length = d + 1 ∧
      IsSVT p (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) := by
  obtain ⟨φs, hlen, hqsp⟩ := qsp_characterization d p hpoly hbound hparity
  have hbd : ∀ j : Fin n, |(flagBlock_isHermitian hHerm).eigenvalues j| ≤ 1 :=
    fun j => abs_eigenvalues_flagBlock_le_one
      (((isUnitary_iff U).mp hbe.unitary).1) hHerm j
  refine ⟨φs, hlen, ⟨hbd, ?_⟩⟩
  intro j
  rw [qubitization_lifting hbe.unitary hHerm φs j]
  exact hqsp _ (hbd j)

/-- **Chebyshev transforms are realizable** — corollary, inheriting the bound and
    parity proofs from `Chebyshev.lean`. -/
theorem chebT_qsvt_realizable (d : ℕ) (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hbe : IsBlockEncoding α A U)
    (hHerm : Uᴴ = U) :
    ∃ φs : List ℝ, φs.length = d + 1 ∧
      IsSVT (chebT d) (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) :=
  qsvt_theorem d (chebT d)
    ⟨chebTPoly d, chebTPoly_natDegree d, fun x => (chebTPoly_eval d x).symm⟩
    (fun _ hx => chebT_abs_le_one hx d)
    (fun x => chebT_neg d x) α A U hbe hHerm

end QSVT
