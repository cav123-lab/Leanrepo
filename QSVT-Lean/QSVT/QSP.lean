/-
  QSVT.QSP
  --------
  **Quantum Signal Processing** — the single-qubit engine underneath everything.

  Interleave a fixed "signal" rotation `W(x)` with tunable `Z`-rotations `e^{iφZ}`:

      U(φ⃗, x) = e^{iφ₀Z} · Π_{k=1..d} [ W(x) · e^{iφₖZ} ]

  The QSP theorem says the top-left entry of this product ranges over *exactly*
  the degree-`d` polynomials with definite parity and modulus ≤ 1 on `[−1,1]`.
  Choosing `φ⃗` therefore *chooses a polynomial* — that is the whole trick, and
  QSVT is this construction lifted to singular values.

  Provable here: the operators are unitary, the sequence is unitary, and the
  `d = 0, 1` cases compute explicitly. The characterization theorem itself
  (a completion/Fejér–Riesz argument) is a flagged axiom.

  Martyn–Rossi–Tan–Chuang (arXiv:2105.02859) §II; GSLW Theorem 3.
-/
import QSVT.Basic
import QSVT.Chebyshev

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace QSVT

/-- `σ(x) = √(1 − x²)`, the off-diagonal weight of the signal operator. -/
noncomputable def sig (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

theorem sig_sq {x : ℝ} (hx : x ^ 2 ≤ 1) : sig x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by linarith)

/-- **The signal operator** `W(x) = [[x, i√(1−x²)], [i√(1−x²), x]]` — an
    `x`-dependent rotation. Reading `x = cos θ`, this is a rotation by `θ`, which
    is exactly why Chebyshev polynomials appear. -/
noncomputable def W (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), Complex.I * (sig x : ℂ); Complex.I * (sig x : ℂ), (x : ℂ)]

/-- **The signal operator is unitary** for `|x| ≤ 1` — proved, no axiom.
    The computation is `x² + σ(x)² = 1`. -/
theorem W_unitary {x : ℝ} (hx : x ^ 2 ≤ 1) : IsUnitary (W x) := by
  have hs : ((sig x : ℝ) : ℂ) ^ 2 = 1 - ((x : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sig_sq hx]
    push_cast
    ring
  -- `ring` cannot know `I² = −1`, so feed it explicitly as a linear combination
  -- alongside `x² + σ² = 1`; the residual on each diagonal entry is
  -- `−σ²(I² + 1) = 0`.
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  rw [isUnitary_iff]
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply, mul_comm, mul_assoc, mul_left_comm] <;>
        -- The two diagonal entries reduce to `x² − I²σ² = 1`; the certificate is
        -- `σ² = 1 − x²` together with `−σ²(I² + 1) = 0`.
        -- (NOTE: do not use `ring` in a `first | …` chain — on failure it
        -- degrades to `ring_nf`, which *succeeds* without closing the goal.)
        linear_combination hs - ((sig x : ℝ) : ℂ) ^ 2 * hI

/-- **The phase operator** `e^{iφZ} = diag(e^{iφ}, e^{−iφ})` — the tunable knob. -/
noncomputable def phaseOp (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * φ), 0; 0, Complex.exp (-(Complex.I * φ))]

/-- **The phase operator is unitary** — proved. -/
theorem phaseOp_unitary (φ : ℝ) : IsUnitary (phaseOp φ) := by
  have h1 : conj (Complex.exp (Complex.I * φ)) * Complex.exp (Complex.I * φ) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_add_cancel]
  have h2 : Complex.exp (Complex.I * φ) * conj (Complex.exp (Complex.I * φ)) = 1 := by
    rw [mul_comm]; exact h1
  have h3 : conj (Complex.exp (-(Complex.I * φ))) * Complex.exp (-(Complex.I * φ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_I, Complex.conj_ofReal, neg_mul, add_neg_cancel]
  have h4 : Complex.exp (-(Complex.I * φ)) * conj (Complex.exp (-(Complex.I * φ))) = 1 := by
    rw [mul_comm]; exact h3
  rw [isUnitary_iff]
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [phaseOp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply, h1, h2, h3, h4]

/-- **The QSP sequence** for a phase list `φ⃗` at signal value `x`:
    `e^{iφ₀Z} · W(x) · e^{iφ₁Z} · W(x) · …`. A list of length `d + 1` has degree `d`.

    **Convention (corrected).** Standard QSP is

        U(φ⃗, x) = e^{iφ₀Z} · Π_{k=1..d} [ W(x) · e^{iφₖZ} ]

    — `d + 1` phases interleaved with `d` signal operators, *ending on a phase*.
    An earlier version of this definition recursed straight to `1`, producing
    `d` phases and `d` signal operators and ending on a `W`. That dropped the
    free trailing phase, so a length-`0` list gave the identity rather than
    `e^{iφ₀Z}` — and it is half the reason `qsp_characterization` was
    inconsistent (see `QSVT/Unsound.lean` and `CORRECTNESS_AUDIT.md` §0). -/
noncomputable def qspSequence (x : ℝ) : List ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | []        => 1
  | [φ]       => phaseOp φ
  | (φ :: φs) => phaseOp φ * W x * qspSequence x φs

@[simp] theorem qspSequence_nil (x : ℝ) : qspSequence x [] = 1 := rfl

@[simp] theorem qspSequence_singleton (x : ℝ) (φ : ℝ) :
    qspSequence x [φ] = phaseOp φ := rfl

/-- The recursion step, valid only when a phase remains after `φ`. -/
@[simp] theorem qspSequence_cons_cons (x : ℝ) (φ ψ : ℝ) (φs : List ℝ) :
    qspSequence x (φ :: ψ :: φs) = phaseOp φ * W x * qspSequence x (ψ :: φs) := rfl

/-- **Every QSP sequence is unitary** — proved. A QSP circuit is a legitimate
    quantum circuit for any phase list whatsoever. -/
theorem qspSequence_unitary {x : ℝ} (hx : x ^ 2 ≤ 1) :
    ∀ φs : List ℝ, IsUnitary (qspSequence x φs)
  | []            => by simpa using isUnitary_one
  | [φ]           => by simpa using phaseOp_unitary φ
  | (φ :: ψ :: φs) => by
      rw [qspSequence_cons_cons]
      exact isUnitary_mul (isUnitary_mul (phaseOp_unitary φ) (W_unitary hx))
        (qspSequence_unitary hx (ψ :: φs))

/-- **Degree-0 case, computed exactly:** the empty phase list gives the identity,
    whose top-left entry is the constant polynomial `1 = T₀(x)`. -/
theorem qspSequence_nil_entry (x : ℝ) :
    qspSequence x [] 0 0 = (chebT 0 x : ℂ) := by
  simp [Matrix.one_apply]

/-- **The polynomial a QSP sequence realizes**: its top-left matrix entry. -/
noncomputable def qspPoly (φs : List ℝ) (x : ℝ) : ℂ := qspSequence x φs 0 0

/-! ### Chebyshev polynomials as `Polynomial ℝ`

    `chebT` is a *function* `ℕ → ℝ → ℝ`. The corrected characterization below
    quantifies over polynomials, so the polynomial form is needed to feed it. -/

/-- `chebT` as an honest `Polynomial ℝ`. -/
noncomputable def chebTPoly : ℕ → Polynomial ℝ
  | 0       => 1
  | 1       => Polynomial.X
  | (n + 2) => 2 * Polynomial.X * chebTPoly (n + 1) - chebTPoly n

theorem chebTPoly_eval : ∀ (n : ℕ) (x : ℝ), (chebTPoly n).eval x = chebT n x
  | 0,       x => by simp [chebTPoly]
  | 1,       x => by simp [chebTPoly]
  | (n + 2), x => by
      rw [chebTPoly, chebT]
      simp [chebTPoly_eval (n + 1) x, chebTPoly_eval n x]

theorem chebTPoly_natDegree : ∀ n : ℕ, (chebTPoly n).natDegree ≤ n
  | 0       => by simp [chebTPoly]
  | 1       => by simp [chebTPoly]
  | (n + 2) => by
      have h1 := chebTPoly_natDegree (n + 1)
      have h2 := chebTPoly_natDegree n
      have hx : ((2 : Polynomial ℝ) * Polynomial.X).natDegree ≤ 1 :=
        le_trans Polynomial.natDegree_mul_le (by simp)
      rw [chebTPoly]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
      exact le_trans Polynomial.natDegree_mul_le (by omega)

/-! ### Small phase lists, computed exactly -/

theorem exp_I_mul_re (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

/-- One phase: the achievable set is `{cos φ}`, i.e. all of `[−1,1]`. -/
theorem qspPoly_singleton_re (φ x : ℝ) :
    (qspPoly [φ] x).re = Real.cos φ := by
  simp [qspPoly, Matrix.one_apply, phaseOp]
  exact exp_I_mul_re φ

/-- Two phases: `cos(φ₀+φ₁)·x`. -/
theorem qspPoly_pair_re (φ₀ φ₁ x : ℝ) :
    (qspPoly [φ₀, φ₁] x).re = Real.cos (φ₀ + φ₁) * x := by
  have h : qspPoly [φ₀, φ₁] x
      = ((x : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ₀ + φ₁ : ℝ) : ℂ)) := by
    simp [qspPoly, phaseOp, W, Matrix.mul_apply, Fin.sum_univ_two]
    rw [mul_add, Complex.exp_add]
    ring
  rw [h, Complex.re_ofReal_mul, exp_I_mul_re]
  ring

/-! ### The characterization at `d = 0` and `d = 1` — PROVED

    The general theorem needs Fejér–Riesz. The two base cases do not: with one
    phase the sequence is `e^{iφZ}` and the top-left real part is `cos φ`; with
    two it is `cos(φ₀+φ₁)·x`. Both hit their whole target range via `arccos`,
    so the axiom below is pinned at its base. -/

theorem qsp_characterization_zero (p : ℝ → ℝ)
    (hpoly : ∃ q : Polynomial ℝ, q.natDegree ≤ 0 ∧ ∀ x : ℝ, p x = q.eval x)
    (hbound : ∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1) :
    ∃ φs : List ℝ, φs.length = 0 + 1 ∧
      ∀ x : ℝ, |x| ≤ 1 → (qspPoly φs x).re = p x := by
  obtain ⟨q, hdeg, hq⟩ := hpoly
  have hconst : ∀ x : ℝ, p x = p 0 := by
    intro x
    rw [hq x, hq 0, Polynomial.eq_C_of_natDegree_le_zero hdeg]
    simp
  have hb : |p 0| ≤ 1 := hbound 0 (by norm_num)
  refine ⟨[Real.arccos (p 0)], rfl, fun x _ => ?_⟩
  rw [qspPoly_singleton_re, Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2]
  exact (hconst x).symm

theorem qsp_characterization_one (p : ℝ → ℝ)
    (hpoly : ∃ q : Polynomial ℝ, q.natDegree ≤ 1 ∧ ∀ x : ℝ, p x = q.eval x)
    (hbound : ∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1)
    (hparity : ∀ x : ℝ, p (-x) = (-1) ^ 1 * p x) :
    ∃ φs : List ℝ, φs.length = 1 + 1 ∧
      ∀ x : ℝ, |x| ≤ 1 → (qspPoly φs x).re = p x := by
  obtain ⟨q, hdeg, hq⟩ := hpoly
  have hlin : ∀ x : ℝ, p x = q.coeff 1 * x + q.coeff 0 := by
    intro x
    rw [hq x]
    conv_lhs =>
      rw [Polynomial.eq_X_add_C_of_degree_le_one
        (Polynomial.natDegree_le_iff_degree_le.mp hdeg)]
    simp
  -- odd parity kills the constant term
  have h0 : p 0 = 0 := by
    have h := hparity 0
    simp at h
    linarith
  have hc0 : q.coeff 0 = 0 := by
    have h := hlin 0
    rw [h0] at h
    simpa using h.symm
  have hb : |q.coeff 1| ≤ 1 := by
    have h := hbound 1 (by norm_num)
    rw [hlin 1, hc0] at h
    simpa using h
  refine ⟨[Real.arccos (q.coeff 1), 0], rfl, fun x _ => ?_⟩
  rw [qspPoly_pair_re, add_zero,
    Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2, hlin x, hc0]
  ring

/-! ### The QSP characterization theorem (GSLW Thm 3; MRTC Thm 1)

    For every real polynomial `p` of degree `≤ d` with parity matching `d` and
    `|p(x)| ≤ 1` on `[−1,1]`, there is a phase list of **`d + 1`** phases whose
    QSP sequence realizes `p` in the real part of its top-left entry.

    ## Corrected — the previous statement was inconsistent

    It read `(p : ℝ → ℝ)` with only boundedness and parity: an arbitrary
    *function*, with no polynomiality and no degree bound. Combined with the
    old `qspSequence` (which gave `d` phases and `d` signal operators, so a
    length-`0` list was the identity), it asserted that every bounded even
    function equals the constant `1`. Taking `p = 0` gave `1 = 0`; see
    `QSVT/Unsound.lean` and `CORRECTNESS_AUDIT.md` §0.

    Both defects are fixed here: `hpoly` constrains `p` to a polynomial of
    degree `≤ d`, and the phase list has length `d + 1` to match the corrected
    `qspSequence`.

    **MOVED — no longer an axiom, and no longer stated here.**

    The proof has two halves that share no machinery: a *completion* step
    (build `q` with `|p|² + (1−x²)|q|² = 1`) and a *peeling* step (turn the
    completed pair into a phase list). The peeling half is proved in
    `QSVT/QSPPeel.lean`, so `qsp_characterization` is now a theorem there,
    resting on the completion alone.

    That residual assumption is the Markov–Lukács theorem: a classical statement
    about real polynomials, with no quantum content. It is a much better thing to
    have at a trust boundary than a claim about circuits, and it is a known
    Mathlib gap that `NonnegSumSq.lean`, `IntervalQuotient.lean` and
    `EndpointPair.lean` are partial progress toward. -/

/-! ### Chebyshev is achievable — PROVED, not assumed

    `chebT_achievable` used to be a corollary of `qsp_characterization`. It does
    not need it. The signal operator satisfies its own characteristic equation

        W(x)² − 2x·W(x) + I = 0        (`tr W = 2x`, `det W = x² + σ² = 1`)

    which *is* the Chebyshev recurrence. So the all-zero phase list — for which
    every `phaseOp 0 = I`, leaving a bare power `W(x)^d` — realizes `T_d`
    directly. No completion argument, no Fejér–Riesz.

    This matters out of proportion to its length: Chebyshev is the basis every
    other QSVT polynomial is expanded in, and it is now the one concrete family
    that is proved rather than assumed. -/

/-- **Cayley–Hamilton for the signal operator**: `W² = 2x·W − I`. -/
theorem W_mul_W {x : ℝ} (hx : x ^ 2 ≤ 1) :
    W x * W x = (2 * (x : ℂ)) • W x - 1 := by
  have hs : ((sig x : ℝ) : ℂ) ^ 2 = 1 - ((x : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sig_sq hx]; push_cast; ring
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  ext i j
  -- The residuals differ by a factor of 2 between diagonal and off-diagonal
  -- entries, so no single `linear_combination` certificate covers all four.
  -- Substituting `σ² = 1 − x²` and `I² = −1` outright is uniform.
  fin_cases i <;> fin_cases j <;>
    simp [W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    ring_nf <;>
    simp only [hs, hI] <;>
    ring

/-- The Chebyshev three-term recurrence, at the level of matrices. -/
theorem W_pow_succ_succ {x : ℝ} (hx : x ^ 2 ≤ 1) (d : ℕ) :
    W x ^ (d + 2) = (2 * (x : ℂ)) • W x ^ (d + 1) - W x ^ d := by
  have h : W x ^ (d + 2) = W x ^ d * (W x * W x) := by
    rw [pow_succ, pow_succ, mul_assoc]
  rw [h, W_mul_W hx, mul_sub, mul_smul_comm, mul_one, ← pow_succ]

/-- **The top-left entry of `W(x)^d` is `T_d(x)`.** -/
theorem W_pow_entry {x : ℝ} (hx : x ^ 2 ≤ 1) :
    ∀ d : ℕ, (W x ^ d) 0 0 = (chebT d x : ℂ)
  | 0 => by simp [Matrix.one_apply]
  | 1 => by simp [W]
  | (d + 2) => by
      rw [W_pow_succ_succ hx d]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        W_pow_entry hx (d + 1), W_pow_entry hx d, chebT]
      push_cast
      ring

@[simp] theorem phaseOp_zero : phaseOp 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseOp, Matrix.one_apply]

/-- The all-zero phase list leaves a bare power of the signal operator. -/
theorem qspSequence_replicate_zero (x : ℝ) :
    ∀ d : ℕ, qspSequence x (List.replicate (d + 1) 0) = W x ^ d
  | 0 => by simp [qspSequence]
  | (d + 1) => by
      rw [List.replicate_succ, List.replicate_succ, qspSequence_cons_cons,
        ← List.replicate_succ, qspSequence_replicate_zero x d,
        phaseOp_zero, one_mul, ← pow_succ']

/-- **Chebyshev polynomials are QSP-achievable — PROVED.**
    Witness: `d + 1` zero phases. Independent of `qsp_characterization`. -/
theorem chebT_achievable (d : ℕ) :
    ∃ φs : List ℝ, φs.length = d + 1 ∧
      ∀ x : ℝ, |x| ≤ 1 → (qspPoly φs x).re = chebT d x := by
  refine ⟨List.replicate (d + 1) 0, by simp, fun x hx => ?_⟩
  have hx2 : x ^ 2 ≤ 1 := by
    rcases abs_le.mp hx with ⟨h1, h2⟩; nlinarith
  rw [qspPoly, qspSequence_replicate_zero x d, W_pow_entry hx2 d]
  simp

end QSVT
