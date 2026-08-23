/-
  QSVT.Block2D
  ------------
  **The explicit two-dimensional block, one per eigenvector.**

  This is step 2 of the programme toward discharging `qubitization_lifting`.
  `Bridge.lean` established that the right projector pair is `(Π, P_U)`, whose
  Jordan operator is affine in `B = flagBlock U` and therefore keeps the sign of
  the spectrum. This file builds, for each eigenvector `vⱼ` of `B`, the concrete
  two-dimensional subspace on which the circuit acts.

  ## What the block is

  Write `v = |0⟩⊗vⱼ` for the encoded-sector vector. Then

      w₀ = ½·(U v − λⱼ v)

  is the part of `U v` orthogonal to `v`. Equivalently `w₀ = P_U v − ½(1+λⱼ)v`,
  which is exactly the second generator of the Jordan block of `(Π, P_U)` at `v`
  — recorded as `wvec_eq_plusProj_sub`, so the connection to `Jordan.lean` is a
  theorem rather than a remark.

  The four facts that make `{v, w₀}` a usable frame:

    * `Π v = v`                      — `v` lives in the encoded sector;
    * `Π w₀ = 0`                     — `w₀` lives entirely outside it;
    * `⟪v, w₀⟫ = 0`                  — orthogonal;
    * `⟪w₀, w₀⟫ = (1 − λⱼ²)/4`       — so `‖w₀‖ = sig(λⱼ)/2`.

  The last is why the degenerate case `|λⱼ| = 1` must be split off: there `w₀`
  vanishes and the block collapses to one dimension.

  ## Why `hHerm` is used twice

  Hermiticity of `U` enters in two distinct ways, and it is worth keeping them
  apart. It makes `B` Hermitian, hence gives a real spectrum to speak of at all
  (`flagBlock_isHermitian`). And it lets `U` move across the pairing
  (`Jordan.dotProduct_star_mulVec`), which is what makes the orthogonality and
  norm computations below go through.
-/
import QSVT.Bridge

namespace QSVT
namespace Block2D

open Matrix

-- `dotProduct_star_self_eq_zero` needs `StarOrderedRing ℂ`, which lives behind
-- the `ComplexOrder` scope.
open scoped ComplexOrder

variable {n : ℕ}

/-! ## 1. Embedding the encoded sector -/

/-- `embed e = |0⟩⊗e`: the vector supported on the flag-`0` sector. -/
def embed (e : Fin n → ℂ) : Fin 2 × Fin n → ℂ :=
  fun p => if p.1 = 0 then e p.2 else 0

@[simp] theorem embed_apply_zero (e : Fin n → ℂ) (i : Fin n) :
    embed e (0, i) = e i := by simp [embed]

@[simp] theorem embed_apply_one (e : Fin n → ℂ) (i : Fin n) :
    embed e (1, i) = 0 := by simp [embed]

theorem embed_smul (c : ℂ) (e : Fin n → ℂ) : embed (c • e) = c • embed e := by
  funext p
  obtain ⟨p1, p2⟩ := p
  fin_cases p1 <;> simp [embed]

/-- **The ambient pairing on embedded vectors is the flag-block pairing.**
    This is what will turn `svtEntry` — defined on `Fin n` — into a statement
    about the ambient `2n`-dimensional circuit. -/
theorem dotProduct_embed (V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (e f : Fin n → ℂ) :
    dotProduct (star (embed e)) (V *ᵥ embed f)
      = dotProduct (star e) (flagBlock V *ᵥ f) := by
  simp [dotProduct, Matrix.mulVec, embed, flagBlock, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- The same with no matrix in the middle. -/
theorem dotProduct_embed_embed (e f : Fin n → ℂ) :
    dotProduct (star (embed e)) (embed f) = dotProduct (star e) f := by
  simp [dotProduct, embed, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- `Π` fixes embedded vectors. -/
@[simp] theorem flagProj_mulVec_embed (e : Fin n → ℂ) :
    flagProj n *ᵥ embed e = embed e := by
  funext p
  obtain ⟨p1, p2⟩ := p
  rw [flagProj, Matrix.mulVec_diagonal]
  fin_cases p1 <;> simp [embed]

/-- **Applying `U` and projecting back is `flagBlock U`.**
    `Π U (|0⟩⊗e) = |0⟩⊗(B e)`. This is the link between the ambient action and
    the `n`-dimensional block the eigenvectors live in. -/
theorem flagProj_mulVec_mulVec_embed
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (e : Fin n → ℂ) :
    flagProj n *ᵥ (U *ᵥ embed e) = embed (flagBlock U *ᵥ e) := by
  funext p
  obtain ⟨p1, p2⟩ := p
  rw [flagProj, Matrix.mulVec_diagonal]
  fin_cases p1
  · simp [Matrix.mulVec, dotProduct, embed, flagBlock, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  · simp [embed]

/-! ## 2. The frame `{v, w₀}` -/

section Frame

variable {U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}

/-- `v = |0⟩⊗vⱼ`, the `j`-th singular vector sitting in the encoded sector. -/
noncomputable def vvec (hHerm : Uᴴ = U) (j : Fin n) : Fin 2 × Fin n → ℂ :=
  embed ⇑((flagBlock_isHermitian hHerm).eigenvectorBasis j)

/-- `w₀ = ½·(U v − λⱼ v)`, the component of `U v` orthogonal to `v`. -/
noncomputable def wvec (hHerm : Uᴴ = U) (j : Fin n) : Fin 2 × Fin n → ℂ :=
  (2⁻¹ : ℂ) • (U *ᵥ vvec hHerm j
    - (((flagBlock_isHermitian hHerm).eigenvalues j : ℂ)) • vvec hHerm j)

/-- **`w₀` is the second generator of the Jordan block of `(Π, P_U)` at `v`.**
    `w₀ = P_U v − ½(1+λⱼ)·v`, so `span{v, w₀} = span{v, P_U v}` — the block
    `Jordan.block` produces. This is what makes the frame below an instance of
    Jordan's lemma rather than an unrelated construction. -/
theorem wvec_eq_plusProj_sub (hHerm : Uᴴ = U) (j : Fin n) :
    wvec hHerm j
      = plusProj U *ᵥ vvec hHerm j
        - ((2⁻¹ : ℂ) * (1 + ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ)))
            • vvec hHerm j := by
  -- `mul_smul` is ambiguous here (`Matrix.mul_smul` vs `MulAction.mul_smul`
  -- under `open Matrix`), so distribute the scalar by hand instead.
  rw [wvec, plusProj, Matrix.smul_mulVec_assoc, Matrix.add_mulVec,
    Matrix.one_mulVec, smul_add, smul_sub, smul_smul, mul_add, mul_one, add_smul]
  abel

/-- `Π v = v`. -/
@[simp] theorem flagProj_mulVec_vvec (hHerm : Uᴴ = U) (j : Fin n) :
    flagProj n *ᵥ vvec hHerm j = vvec hHerm j :=
  flagProj_mulVec_embed _

/-- **`U` maps `v` back into the encoded sector with weight `λⱼ`**:
    `Π U v = λⱼ v`. Immediate from `flagProj_mulVec_mulVec_embed` and the
    eigenvector equation for `B`. -/
theorem flagProj_mulVec_mulVec_vvec (hHerm : Uᴴ = U) (j : Fin n) :
    flagProj n *ᵥ (U *ᵥ vvec hHerm j)
      = (((flagBlock_isHermitian hHerm).eigenvalues j : ℂ)) • vvec hHerm j := by
  -- The ℝ-smul from `mulVec_eigenvectorBasis` and the ℂ-smul in the statement
  -- agree definitionally (`Complex.real_smul`), so `rw` may close this outright;
  -- `all_goals` keeps the proof valid either way.
  rw [vvec, flagProj_mulVec_mulVec_embed,
    (flagBlock_isHermitian hHerm).mulVec_eigenvectorBasis j, ← embed_smul]
  all_goals simp [Complex.real_smul, embed]

/-- **`w₀` lies entirely outside the encoded sector**: `Π w₀ = 0`.
    The two terms of `w₀` project to `λⱼ v` and `λⱼ v` and cancel. -/
@[simp] theorem flagProj_mulVec_wvec (hHerm : Uᴴ = U) (j : Fin n) :
    flagProj n *ᵥ wvec hHerm j = 0 := by
  rw [wvec, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    flagProj_mulVec_mulVec_vvec, flagProj_mulVec_vvec, sub_self, smul_zero]

/-- `v` is a unit vector, inherited from the orthonormal eigenbasis. -/
theorem dotProduct_vvec_vvec (hHerm : Uᴴ = U) (j : Fin n) :
    dotProduct (star (vvec hHerm j)) (vvec hHerm j) = 1 := by
  rw [vvec, dotProduct_embed_embed]
  have h := orthonormal_iff_ite.mp
    (flagBlock_isHermitian hHerm).eigenvectorBasis.orthonormal j j
  simpa [EuclideanSpace.inner_eq_star_dotProduct] using h

/-- `⟪v, U v⟫ = λⱼ`: the Rayleigh quotient of `U` at `v` is the eigenvalue. -/
theorem dotProduct_vvec_mulVec_vvec (hHerm : Uᴴ = U) (j : Fin n) :
    dotProduct (star (vvec hHerm j)) (U *ᵥ vvec hHerm j)
      = ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) := by
  rw [vvec, dotProduct_embed, (flagBlock_isHermitian hHerm).mulVec_eigenvectorBasis j,
    dotProduct_smul]
  have h := orthonormal_iff_ite.mp
    (flagBlock_isHermitian hHerm).eigenvectorBasis.orthonormal j j
  have hnorm : dotProduct (star ⇑((flagBlock_isHermitian hHerm).eigenvectorBasis j))
      ⇑((flagBlock_isHermitian hHerm).eigenvectorBasis j) = 1 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using h
  rw [hnorm, Complex.real_smul, mul_one]

/-- `⟪U v, U v⟫ = 1`: unitarity, moved across the pairing by Hermiticity. -/
theorem dotProduct_mulVec_vvec_self (hU : IsUnitary U) (hHerm : Uᴴ = U)
    (j : Fin n) :
    dotProduct (star (U *ᵥ vvec hHerm j)) (U *ᵥ vvec hHerm j) = 1 := by
  rw [← Jordan.dotProduct_star_mulVec hHerm, Matrix.mulVec_mulVec,
    sq_eq_one_of_herm_unitary hU hHerm, Matrix.one_mulVec]
  exact dotProduct_vvec_vvec hHerm j

/-- **`v ⊥ w₀`.** The subtraction in `w₀` is exactly Gram–Schmidt against `v`. -/
theorem dotProduct_vvec_wvec (hHerm : Uᴴ = U) (j : Fin n) :
    dotProduct (star (vvec hHerm j)) (wvec hHerm j) = 0 := by
  rw [wvec, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_vvec_mulVec_vvec, dotProduct_vvec_vvec, smul_eq_mul, smul_eq_mul,
    mul_one, sub_self, mul_zero]

/-- **`‖w₀‖² = (1 − λⱼ²)/4`**, i.e. `‖w₀‖ = sig(λⱼ)/2`.

    Expanding, `⟪Uv,Uv⟫ = 1`, `⟪Uv,v⟫ = ⟪v,Uv⟫ = λⱼ`, and `⟪v,v⟫ = 1`, so the
    four terms are `1 − λ² − λ² + λ²`. The vanishing at `|λⱼ| = 1` is the
    degenerate case: there `w₀ = 0` and the block is one-dimensional. -/
theorem dotProduct_wvec_wvec (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n) :
    dotProduct (star (wvec hHerm j)) (wvec hHerm j)
      = (1 - ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) ^ 2) / 4 := by
  have hvv := dotProduct_vvec_vvec hHerm j
  have hvUv := dotProduct_vvec_mulVec_vvec hHerm j
  have hUvv : dotProduct (star (U *ᵥ vvec hHerm j)) (vvec hHerm j)
      = ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) := by
    rw [← Jordan.dotProduct_star_mulVec hHerm]; exact hvUv
  have hUU := dotProduct_mulVec_vvec_self hU hHerm j
  simp only [wvec, star_smul, star_sub, smul_dotProduct, dotProduct_smul,
    sub_dotProduct, dotProduct_sub, smul_eq_mul, RCLike.star_def,
    Complex.conj_ofReal, map_inv₀, Complex.conj_ofNat]
  rw [hvv, hvUv, hUvv, hUU]
  ring

/-! ## 3. The reflection, and the action of `U`

    Both `R = 2Π − I` and `U` are reflections. `R` acts on the frame by its
    definition (`+1` on `v`, `−1` on `w₀`); `U` acts by the decomposition
    `U v = λⱼ v + 2 w₀`, which is just `w₀`'s definition read backwards. The
    walk operator is their product, so its action follows. -/

/-- `R v = v`: `v` is in the range of `Π`. -/
@[simp] theorem reflection_mulVec_vvec (hHerm : Uᴴ = U) (j : Fin n) :
    reflection (flagProj n) *ᵥ vvec hHerm j = vvec hHerm j := by
  rw [reflection, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    flagProj_mulVec_vvec]
  abel

/-- `R w₀ = −w₀`: `w₀` is in the kernel of `Π`. -/
@[simp] theorem reflection_mulVec_wvec (hHerm : Uᴴ = U) (j : Fin n) :
    reflection (flagProj n) *ᵥ wvec hHerm j = - wvec hHerm j := by
  rw [reflection, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    flagProj_mulVec_wvec]
  abel

/-- **`U v = λⱼ v + 2 w₀`.** This is `w₀`'s definition rearranged, and it is what
    makes the frame closed under `U`: no third direction appears. -/
theorem mulVec_vvec_eq (hHerm : Uᴴ = U) (j : Fin n) :
    U *ᵥ vvec hHerm j
      = ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • vvec hHerm j
        + (2 : ℂ) • wvec hHerm j := by
  have h2 : (2 : ℂ) • wvec hHerm j
      = U *ᵥ vvec hHerm j
        - ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • vvec hHerm j := by
    rw [wvec, smul_smul]
    norm_num
  rw [h2]
  abel

/-- **`U w₀ = ((1−λⱼ²)/2)·v − λⱼ·w₀`.** Uses `U² = 1` to collapse `U(U v)` back
    to `v`; the frame is closed under `U` in this direction too. -/
theorem mulVec_wvec_eq (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n) :
    U *ᵥ wvec hHerm j
      = ((1 - ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) ^ 2) / 2)
          • vvec hHerm j
        - ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • wvec hHerm j := by
  have hUw : U *ᵥ wvec hHerm j
      = (2⁻¹ : ℂ) • (vvec hHerm j
          - ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ)
              • (U *ᵥ vvec hHerm j)) := by
    rw [wvec, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, sq_eq_one_of_herm_unitary hU hHerm, Matrix.one_mulVec]
  rw [hUw, mulVec_vvec_eq hHerm j]
  -- Now a formal identity in the two vectors; check it pointwise in ℂ.
  funext p
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- **The walk operator acts as a rotation on the frame**, first column:
    `walkOp U · v = λⱼ v − 2 w₀`. -/
theorem walkOp_mulVec_vvec (hHerm : Uᴴ = U) (j : Fin n) :
    walkOp U *ᵥ vvec hHerm j
      = ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • vvec hHerm j
        - (2 : ℂ) • wvec hHerm j := by
  rw [walkOp, ← Matrix.mulVec_mulVec, mulVec_vvec_eq hHerm j, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, reflection_mulVec_vvec,
    reflection_mulVec_wvec, smul_neg, ← sub_eq_add_neg]

/-- **The walk operator acts as a rotation on the frame**, second column:
    `walkOp U · w₀ = ((1−λⱼ²)/2)·v + λⱼ·w₀`.

    In the *normalised* frame `{v, w₀/‖w₀‖}` this pair reads
    `[[λⱼ, sig λⱼ], [−sig λⱼ, λⱼ]]` — a genuine rotation by the angle whose
    cosine is `λⱼ`. Conjugating by `diag(1, −i)` turns it into the QSP signal
    operator `W λⱼ`, and fixes the `(0,0)` entry, which is the only entry the
    final statement reads. -/
theorem walkOp_mulVec_wvec (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n) :
    walkOp U *ᵥ wvec hHerm j
      = ((1 - ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) ^ 2) / 2)
          • vvec hHerm j
        + ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • wvec hHerm j := by
  rw [walkOp, ← Matrix.mulVec_mulVec, mulVec_wvec_eq hU hHerm j,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    reflection_mulVec_vvec, reflection_mulVec_wvec, smul_neg, sub_neg_eq_add]

/-! ## 4. The phase layer

    `projPhase φ Π` is diagonal in the frame, because `v` is in the range of `Π`
    and `w₀` is in its kernel. This is `phaseOp φ` exactly. -/

/-- `projPhase φ Π · v = e^{iφ} v`. -/
theorem projPhase_mulVec_vvec (hHerm : Uᴴ = U) (φ : ℝ) (j : Fin n) :
    projPhase φ (flagProj n) *ᵥ vvec hHerm j
      = Complex.exp (Complex.I * φ) • vvec hHerm j := by
  rw [projPhase, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, Matrix.one_mulVec,
    flagProj_mulVec_vvec, sub_self, smul_zero, add_zero]

/-- `projPhase φ Π · w₀ = e^{−iφ} w₀`. -/
theorem projPhase_mulVec_wvec (hHerm : Uᴴ = U) (φ : ℝ) (j : Fin n) :
    projPhase φ (flagProj n) *ᵥ wvec hHerm j
      = Complex.exp (-(Complex.I * φ)) • wvec hHerm j := by
  rw [projPhase, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, Matrix.one_mulVec,
    flagProj_mulVec_wvec, smul_zero, zero_add, sub_zero]

/-! ## 5. The QSP frame, and the induction

    Rescaling `w₀` to `g = (2i / sig λⱼ)·w₀` puts the walk operator in exactly
    the form of the QSP signal operator:

        walkOp U · v = λⱼ·v + (i·sig λⱼ)·g,
        walkOp U · g = (i·sig λⱼ)·v + λⱼ·g,

    which is `W λⱼ` read off column by column. The factor `i` is the conjugation
    by `diag(1, i)` that converts the real rotation of §3 into `W`; the factor
    `2/sig` is the normalisation. Both require `sig λⱼ ≠ 0`, i.e. `|λⱼ| < 1` —
    the degenerate case is genuinely separate. -/

section QSPFrame

-- `U` is already bound by the enclosing `Frame` section.

/-- `sig λⱼ` squared, over `ℂ`. Uses `|λⱼ| ≤ 1`, which is a theorem
    (`abs_eigenvalues_flagBlock_le_one`) rather than a hypothesis. -/
theorem sig_sq_complex (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n) :
    ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) ^ 2
      = 1 - ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) ^ 2 := by
  have habs := abs_eigenvalues_flagBlock_le_one
    (((isUnitary_iff U).mp hU).1) hHerm j
  have hle : ((flagBlock_isHermitian hHerm).eigenvalues j) ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg ((flagBlock_isHermitian hHerm).eigenvalues j),
      sq_abs ((flagBlock_isHermitian hHerm).eigenvalues j)]
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (sig_sq hle)

/-- The QSP-adapted partner `g = (2i / sig λⱼ)·w₀`. -/
noncomputable def gvec (hHerm : Uᴴ = U) (j : Fin n) : Fin 2 × Fin n → ℂ :=
  (2 * Complex.I / ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ))
    • wvec hHerm j

/-- `g` is still orthogonal to `v`: it is a rescaling of `w₀`. -/
theorem dotProduct_vvec_gvec (hHerm : Uᴴ = U) (j : Fin n) :
    dotProduct (star (vvec hHerm j)) (gvec hHerm j) = 0 := by
  rw [gvec, dotProduct_smul, dotProduct_vvec_wvec, smul_zero]

/-- `g` is still killed by `Π`, so the phase layer is unchanged on it. -/
theorem projPhase_mulVec_gvec (hHerm : Uᴴ = U) (φ : ℝ) (j : Fin n) :
    projPhase φ (flagProj n) *ᵥ gvec hHerm j
      = Complex.exp (-(Complex.I * φ)) • gvec hHerm j := by
  rw [gvec, Matrix.mulVec_smul, projPhase_mulVec_wvec, smul_comm]

/-- **First column of `W λⱼ`.** `(i·sig)·g = −2·w₀`, so this is §3's
    `walkOp U · v = λⱼ v − 2 w₀` in the rescaled frame. -/
theorem walkOp_mulVec_vvec_qsp (hHerm : Uᴴ = U) (j : Fin n)
    (hsig : ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) ≠ 0) :
    walkOp U *ᵥ vvec hHerm j
      = ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • vvec hHerm j
        + (Complex.I * ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ))
            • gvec hHerm j := by
  -- `(i·sig)·(2i/sig) = −2`. Note `ring` cannot do this alone: `I*I = −1` is
  -- not a ring identity, and the cancellation needs `sig ≠ 0`.
  have hscal :
      (Complex.I * ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ))
        * (2 * Complex.I
            / ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ))
      = -2 := by
    have h : (Complex.I * ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ))
        * (2 * Complex.I
            / ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ))
        = 2 * (Complex.I * Complex.I)
            * (((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ)
                / ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ)) := by
      -- No `field_simp`: it clears the denominator and leaves an `I ^ 2` that
      -- `ring` cannot discharge. `ring` handles field division directly, and
      -- both sides normalise to `2 · I² · S · S⁻¹`.
      ring
    rw [h, Complex.I_mul_I, div_self hsig]
    ring
  rw [walkOp_mulVec_vvec hHerm j, gvec, smul_smul, hscal, neg_smul]
  abel

/-- **Second column of `W λⱼ`.** Uses `sig² = 1 − λ²`. -/
theorem walkOp_mulVec_gvec_qsp (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n)
    (hsig : ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) ≠ 0) :
    walkOp U *ᵥ gvec hHerm j
      = (Complex.I * ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ))
            • vvec hHerm j
        + ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • gvec hHerm j := by
  have hsq := sig_sq_complex hU hHerm j
  rw [gvec, Matrix.mulVec_smul, walkOp_mulVec_wvec hU hHerm j, smul_add,
    smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [← hsq]
    field_simp
    ring
  · rw [mul_comm]

/-! The two entries of the QSP sequence's first column, under the recursion.
    Isolated as lemmas so the `!![…]` destructuring happens in a small goal —
    inlining them into the induction leaves the matrix literals unreduced. -/

theorem qspSequence_entry_00 (x φ ψ : ℝ) (φs : List ℝ) :
    qspSequence x (φ :: ψ :: φs) 0 0
      = Complex.exp (Complex.I * φ)
          * ((x : ℂ) * qspSequence x (ψ :: φs) 0 0
              + Complex.I * (sig x : ℂ) * qspSequence x (ψ :: φs) 1 0) := by
  rw [qspSequence_cons_cons]
  simp [Matrix.mul_apply, Fin.sum_univ_two, phaseOp, W]
  all_goals ring

theorem qspSequence_entry_10 (x φ ψ : ℝ) (φs : List ℝ) :
    qspSequence x (φ :: ψ :: φs) 1 0
      = Complex.exp (-(Complex.I * φ))
          * (Complex.I * (sig x : ℂ) * qspSequence x (ψ :: φs) 0 0
              + (x : ℂ) * qspSequence x (ψ :: φs) 1 0) := by
  rw [qspSequence_cons_cons]
  simp [Matrix.mul_apply, Fin.sum_univ_two, phaseOp, W]
  all_goals ring

/-- **THE INDUCTION.** The circuit's action on `v` is the first column of the
    scalar QSP sequence, in the frame `{v, g}`.

    Each of the three cases mirrors one case of `qspSequence`: the empty list
    gives the identity, a singleton gives a phase and no query, and the cons-cons
    case is one phase, one query, and the recursion. That the two recursions have
    the *same shape* is the repaired convention of `qsvtCircuit`; if it ever
    regresses, this proof stops type-checking. -/
theorem circuit_mulVec_vvec (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n)
    (hsig : ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) ≠ 0) :
    ∀ φs : List ℝ,
      qsvtCircuit U φs *ᵥ vvec hHerm j
        = (qspSequence ((flagBlock_isHermitian hHerm).eigenvalues j) φs) 0 0
              • vvec hHerm j
          + (qspSequence ((flagBlock_isHermitian hHerm).eigenvalues j) φs) 1 0
              • gvec hHerm j
  | [] => by
      rw [qsvtCircuit_nil, qspSequence_nil, Matrix.one_mulVec]
      simp [Matrix.one_apply]
  | [φ] => by
      rw [qsvtCircuit_singleton, qspSequence_singleton,
        projPhase_mulVec_vvec hHerm φ j]
      simp [phaseOp]
  | (φ :: ψ :: φs) => by
      rw [qsvtCircuit_cons_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        circuit_mulVec_vvec hU hHerm j hsig (ψ :: φs)]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
        walkOp_mulVec_vvec_qsp hHerm j hsig,
        walkOp_mulVec_gvec_qsp hU hHerm j hsig,
        projPhase_mulVec_vvec, projPhase_mulVec_gvec, smul_add, smul_smul]
      rw [qspSequence_entry_00, qspSequence_entry_10]
      -- Both sides are now explicit scalar combinations of `v` and `g`;
      -- the coefficient identities are ring identities, so check pointwise.
      funext p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- **`qubitization_lifting`, proved — in the non-degenerate case.**

    Pair `v` against the induction: `⟪v,v⟫ = 1` and `⟪v,g⟫ = 0`, so only the
    first coefficient survives, and that coefficient is `qspPoly φs λⱼ` by
    definition. -/
theorem svtEntry_eq_qspPoly (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n)
    (hsig : ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) ≠ 0)
    (φs : List ℝ) :
    svtEntry (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) j
      = qspPoly φs ((flagBlock_isHermitian hHerm).eigenvalues j) := by
  have hamb : svtEntry (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) j
      = dotProduct (star (vvec hHerm j)) (qsvtCircuit U φs *ᵥ vvec hHerm j) := by
    rw [svtEntry, vvec, dotProduct_embed]
  rw [hamb, circuit_mulVec_vvec hU hHerm j hsig φs, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_vvec_vvec,
    dotProduct_vvec_gvec, smul_zero, add_zero, smul_eq_mul, mul_one, qspPoly]

/-! ## 6. The degenerate case `|λⱼ| = 1`

    When `sig λⱼ = 0` the frame collapses: `⟪w₀,w₀⟫ = (1−λⱼ²)/4 = sig²/4 = 0`,
    so `w₀` is the zero vector. The block is one-dimensional, `v` is an
    honest eigenvector of `walkOp U`, and `W λⱼ = λⱼ·I` is diagonal — so the
    QSP sequence degenerates in exactly the same way and the two scalar
    recursions still agree.

    This case is not a technicality to be waved through: `gvec` divides by
    `sig λⱼ`, so every result of §5 is unavailable here. It needs its own
    induction, which is why the axiom could not have been discharged by §5
    alone. -/

/-- `svtEntry` is the ambient pairing at `v`. -/
theorem svtEntry_eq_ambient (hHerm : Uᴴ = U)
    (V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (j : Fin n) :
    svtEntry (flagBlock_isHermitian hHerm) V j
      = dotProduct (star (vvec hHerm j)) (V *ᵥ vvec hHerm j) := by
  rw [svtEntry, vvec, dotProduct_embed]

/-- **At `|λⱼ| = 1` the partner vanishes.** Its squared norm is `sig²/4 = 0`,
    and a vector with zero self-pairing is zero. -/
theorem wvec_eq_zero (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n)
    (hsig : ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) = 0) :
    wvec hHerm j = 0 := by
  rw [← dotProduct_star_self_eq_zero, dotProduct_wvec_wvec hU hHerm j,
    ← sig_sq_complex hU hHerm j, hsig]
  norm_num

/-- With `w₀ = 0`, `v` is an eigenvector of the walk operator. -/
theorem walkOp_mulVec_vvec_degenerate (hU : IsUnitary U) (hHerm : Uᴴ = U)
    (j : Fin n)
    (hsig : ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) = 0) :
    walkOp U *ᵥ vvec hHerm j
      = ((flagBlock_isHermitian hHerm).eigenvalues j : ℂ) • vvec hHerm j := by
  rw [walkOp_mulVec_vvec hHerm j, wvec_eq_zero hU hHerm j hsig, smul_zero,
    sub_zero]

/-- **The degenerate induction.** Same three cases, one dimension. -/
theorem circuit_mulVec_vvec_degenerate (hU : IsUnitary U) (hHerm : Uᴴ = U)
    (j : Fin n)
    (hsig : ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) = 0) :
    ∀ φs : List ℝ,
      qsvtCircuit U φs *ᵥ vvec hHerm j
        = (qspSequence ((flagBlock_isHermitian hHerm).eigenvalues j) φs) 0 0
            • vvec hHerm j
  | [] => by
      rw [qsvtCircuit_nil, qspSequence_nil, Matrix.one_mulVec]
      simp [Matrix.one_apply]
  | [φ] => by
      rw [qsvtCircuit_singleton, qspSequence_singleton,
        projPhase_mulVec_vvec hHerm φ j]
      simp [phaseOp]
  | (φ :: ψ :: φs) => by
      rw [qsvtCircuit_cons_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        circuit_mulVec_vvec_degenerate hU hHerm j hsig (ψ :: φs)]
      simp only [Matrix.mulVec_smul,
        walkOp_mulVec_vvec_degenerate hU hHerm j hsig,
        projPhase_mulVec_vvec, smul_smul]
      rw [qspSequence_entry_00, hsig]
      funext p
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- **QUBITIZATION LIFTING, PROVED.**

    For every Hermitian block-encoding, every phase list and every index, the
    circuit's matrix element at the `j`-th singular vector is the scalar QSP
    polynomial evaluated at the `j`-th eigenvalue of the encoded block.

    This is GSLW Theorem 17 (the geometric half), and it is exactly the
    statement `QSVT.qubitization_lifting` assumes. Nothing here is axiomatic
    beyond Lean's standard three. -/
theorem svtEntry_eq_qspPoly_all (hU : IsUnitary U) (hHerm : Uᴴ = U) (j : Fin n)
    (φs : List ℝ) :
    svtEntry (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) j
      = qspPoly φs ((flagBlock_isHermitian hHerm).eigenvalues j) := by
  by_cases hsig :
      ((sig ((flagBlock_isHermitian hHerm).eigenvalues j) : ℝ) : ℂ) = 0
  · rw [svtEntry_eq_ambient hHerm _ j,
      circuit_mulVec_vvec_degenerate hU hHerm j hsig φs, dotProduct_smul,
      dotProduct_vvec_vvec, smul_eq_mul, mul_one, qspPoly]
  · exact svtEntry_eq_qspPoly hU hHerm j hsig φs

end QSPFrame

end Frame

end Block2D
end QSVT
