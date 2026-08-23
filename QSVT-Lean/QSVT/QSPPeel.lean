/-
  QSVT.QSPPeel
  ------------
  **The constructive half of QSP completeness.**

  `qsp_characterization` is the last axiom on the QSVT path. It splits cleanly
  into two halves that share no machinery:

    * **Completion** — given real `p` with `|p| ≤ 1` on `[−1,1]`, produce a
      partner `q` with `p² + (1−x²)q² = 1`. This is the Markov–Lukács theorem,
      a classical fact about real polynomials with no quantum content. Mathlib
      does not have it; `IntervalQuotient.lean`, `EndpointPair.lean` and the
      Fejér–Riesz files are partial progress toward it.

    * **Peeling** — given the completed pair, construct the phase list. This is
      the part that is actually about quantum signal processing, and it is what
      this file proves.

  Separating them is worth doing even before both are finished: it turns the
  remaining assumption from "a theorem about quantum circuits" into "a theorem
  about real polynomials", which is a much easier thing for a reader to audit
  and a much better candidate for upstreaming.

  ## The pair

  A QSP pair of order `d` is `(P, Q)` over `ℂ` with `deg P ≤ d`, `deg Q < d`,
  parities `d` and `d−1`, and the normalisation
  `‖P(x)‖² + (1−x²)‖Q(x)‖² = 1` on the reals. The associated matrix

      qspMat P Q x = !![P(x),           i·sig x·Q(x);
                        i·sig x·Q(x)*,  P(x)*      ]

  is unitary exactly when the normalisation holds, and the claim to be proved is
  that every such matrix is `qspSequence x φs` for some `φs` of length `d + 1`.

  Note that `P` must be allowed to be *complex* even though the target `p` is
  real: the completion produces `P = p + iA`, and only `Re P` is constrained.
  A real-only development would not be able to state the induction hypothesis.
-/
import QSVT.QSP
import QSVT.DegreeAux

open scoped ComplexConjugate BigOperators Matrix
open Matrix Polynomial

namespace QSVT
namespace QSPPeel

/-! ## 1. Coefficientwise conjugation

    `starPoly P` conjugates every coefficient. On a *real* argument it computes
    the conjugate of the value, which is what lets a statement about `‖P(x)‖²`
    become a polynomial identity. -/

/-- Conjugate the coefficients of a complex polynomial. -/
noncomputable def starPoly (P : Polynomial ℂ) : Polynomial ℂ :=
  P.map (starRingEnd ℂ)

@[simp] theorem starPoly_zero : starPoly 0 = 0 := by simp [starPoly]

@[simp] theorem starPoly_one : starPoly 1 = 1 := by simp [starPoly]

theorem starPoly_eval (P : Polynomial ℂ) (z : ℂ) :
    (starPoly P).eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.eval z) := by
  rw [starPoly, Polynomial.eval_map, Polynomial.eval₂_hom]

/-- On a real argument, `starPoly` conjugates the value. -/
theorem starPoly_eval_ofReal (P : Polynomial ℂ) (x : ℝ) :
    (starPoly P).eval (x : ℂ) = (starRingEnd ℂ) (P.eval (x : ℂ)) := by
  have h := starPoly_eval P (x : ℂ)
  rwa [Complex.conj_ofReal] at h

theorem starPoly_degree (P : Polynomial ℂ) : (starPoly P).degree = P.degree := by
  rw [starPoly]
  exact Polynomial.degree_map_eq_of_injective (starRingEnd ℂ).injective P

/-! ## 2. Real points are Zariski-dense in `ℂ`

    The normalisation hypothesis is stated on `ℝ`, but the induction needs it as
    an identity of polynomials over `ℂ`. A complex polynomial vanishing on all
    of `ℝ` has infinitely many roots, hence is zero. -/

theorem eq_zero_of_eval_ofReal_eq_zero {P : Polynomial ℂ}
    (h : ∀ x : ℝ, P.eval (x : ℂ) = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono (s := Set.range ((↑) : ℝ → ℂ))
  · rintro z ⟨x, rfl⟩
    exact h x
  · exact Set.infinite_range_of_injective Complex.ofReal_injective

theorem eq_of_eval_ofReal_eq {P R : Polynomial ℂ}
    (h : ∀ x : ℝ, P.eval (x : ℂ) = R.eval (x : ℂ)) : P = R := by
  have hz : P - R = 0 := by
    apply eq_zero_of_eval_ofReal_eq_zero
    intro x
    rw [Polynomial.eval_sub, h x, sub_self]
  exact sub_eq_zero.mp hz

/-! ## 3. QSP pairs -/

/-- **A QSP pair of order `d`.**

    `degQ` is stated with `Polynomial.degree` rather than `natDegree` on
    purpose: `degree 0 = ⊥`, so `Q.degree < 0` correctly forces `Q = 0` at
    `d = 0`, where `natDegree` would wrongly permit a nonzero constant. -/
structure QSPPair (d : ℕ) (P Q : Polynomial ℂ) : Prop where
  /-- `deg P ≤ d` -/
  degP : P.degree ≤ (d : WithBot ℕ)
  /-- `deg Q < d`, i.e. `deg Q ≤ d − 1` without ℕ-subtraction -/
  degQ : Q.degree < (d : WithBot ℕ)
  /-- `P` has the parity of `d`, stated on coefficients -/
  parP : ∀ k : ℕ, k % 2 ≠ d % 2 → P.coeff k = 0
  /-- `Q` has the parity of `d − 1`, stated on coefficients -/
  parQ : ∀ k : ℕ, k % 2 ≠ (d + 1) % 2 → Q.coeff k = 0
  /-- the QSP normalisation, on the reals -/
  normalise : ∀ x : ℝ, ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1

/-- **The normalisation as an identity of polynomials.**

    `‖z‖² = z · conj z`, so the hypothesis on `ℝ` upgrades to
    `P·P* + (1 − X²)·Q·Q* = 1` over `ℂ[X]` — which is the form the degree
    bookkeeping in the induction needs. -/
theorem QSPPair.normalise_poly {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair d P Q) :
    P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 := by
  apply eq_of_eval_ofReal_eq
  intro x
  have hP : P.eval (x : ℂ) * (starPoly P).eval (x : ℂ)
      = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [starPoly_eval_ofReal, Complex.mul_conj, Complex.normSq_eq_abs]
    norm_cast
  have hQ : Q.eval (x : ℂ) * (starPoly Q).eval (x : ℂ)
      = ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [starPoly_eval_ofReal, Complex.mul_conj, Complex.normSq_eq_abs]
    norm_cast
  have hx := h.normalise x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, hP, hQ]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, hx]

/-! ## 4. The matrix of a pair -/

/-- The `2 × 2` matrix a QSP pair denotes. -/
noncomputable def qspMat (P Q : Polynomial ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![P.eval (x : ℂ), Complex.I * (sig x : ℂ) * Q.eval (x : ℂ);
     Complex.I * (sig x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ)),
       (starRingEnd ℂ) (P.eval (x : ℂ))]

/-- **The `(0,0)` entry is what `qspPoly` reads.** -/
@[simp] theorem qspMat_zero_zero (P Q : Polynomial ℂ) (x : ℝ) :
    qspMat P Q x 0 0 = P.eval (x : ℂ) := by simp [qspMat]

/-! ## 5. The base case `d = 0`

    `deg Q < 0` forces `Q = 0`, and `deg P ≤ 0` makes `P` a constant of modulus
    one. A single phase `φ = arg P` realises it, and `qspSequence x [φ]` is
    `phaseOp φ` — a phase with no query, which is the convention repaired in
    `Unsound.lean`. -/

theorem QSPPair.eq_zero_of_order_zero {P Q : Polynomial ℂ} (h : QSPPair 0 P Q) :
    Q = 0 := by
  have hd : Q.degree < (0 : WithBot ℕ) := by simpa using h.degQ
  by_contra hne
  have hge : (0 : WithBot ℕ) ≤ Q.degree := by
    rw [Polynomial.degree_eq_natDegree hne]
    exact_mod_cast Nat.zero_le _
  exact absurd hd (not_lt.mpr hge)

/-- At order `0`, `P` is a constant of modulus one. -/
theorem QSPPair.const_of_order_zero {P Q : Polynomial ℂ} (h : QSPPair 0 P Q) :
    ‖P.coeff 0‖ = 1 ∧ P = Polynomial.C (P.coeff 0) := by
  have hPc : P = Polynomial.C (P.coeff 0) :=
    Polynomial.eq_C_of_degree_le_zero (by simpa using h.degP)
  refine ⟨?_, hPc⟩
  have hQ := h.eq_zero_of_order_zero
  have h0 := h.normalise 0
  -- Deliberately not `norm_num`: it solves `y ^ 2 = 1` into the disjunction
  -- `y = 1 ∨ y = -1` and rewrites `‖·‖` to `Complex.abs`, after which
  -- `nlinarith` has neither an equation nor a matching `norm_nonneg`.
  rw [hQ, Polynomial.eval_zero, norm_zero] at h0
  have hz : (1 - (0 : ℝ) ^ 2) * (0 : ℝ) ^ 2 = 0 := by norm_num
  have hsq : ‖P.eval ((0 : ℝ) : ℂ)‖ ^ 2 = 1 := by linarith [h0, hz]
  have hev : P.eval ((0 : ℝ) : ℂ) = P.coeff 0 := by
    rw [Complex.ofReal_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  rw [hev] at hsq
  nlinarith [norm_nonneg (P.coeff 0), hsq]

/-! ## 6. The leading-coefficient relation

    Everything about the descent is controlled by one scalar identity. Reading
    the normalisation `P·P* + (1−X²)·Q·Q* = 1` in top degree gives
    `‖p_{d+1}‖ = ‖q_d‖`, which is exactly the condition for a *real* phase to
    exist that cancels the top coefficient.

    We index by `d + 1` rather than `d` throughout, so that `deg Q ≤ d` is stated
    without ℕ-subtraction. -/

/-- The coefficient of a product at the sum of two degree bounds. Only the
    extremal term of the convolution survives. -/
theorem coeff_mul_of_degree_le {A B : Polynomial ℂ} {m n : ℕ}
    (hA : A.degree ≤ (m : WithBot ℕ)) (hB : B.degree ≤ (n : WithBot ℕ)) :
    (A * B).coeff (m + n) = A.coeff m * B.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    have hij' : i + j = m + n := by simpa using Finset.mem_antidiagonal.mp hij
    show A.coeff i * B.coeff j = 0
    rcases lt_trichotomy i m with hi | hi | hi
    · -- `i < m` forces `j > n`, so `B.coeff j = 0`
      have hj : n < j := by omega
      rw [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hB (by exact_mod_cast hj)), mul_zero]
    · exfalso
      apply hne
      have hjn : j = n := by omega
      rw [hi, hjn]
    · -- `i > m`, so `A.coeff i = 0`
      rw [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hA (by exact_mod_cast hi)), zero_mul]
  · intro hmem
    simp at hmem

theorem coeff_starPoly (P : Polynomial ℂ) (k : ℕ) :
    (starPoly P).coeff k = (starRingEnd ℂ) (P.coeff k) := by
  simp [starPoly, Polynomial.coeff_map]

/-- **`‖p_{d+1}‖ = ‖q_d‖`.**

    Take the coefficient at degree `2d + 2` of the normalisation. On the left
    `P·P*` contributes `‖p_{d+1}‖²`; on the right `(1−X²)·Q·Q*` contributes
    `−‖q_d‖²`, because `Q·Q*` has degree at most `2d` so only the `−X²` term
    reaches that high. The right-hand side is `1`, whose coefficient there is
    zero. -/
theorem QSPPair.leading_norm_eq {d : ℕ} {P Q : Polynomial ℂ}
    (h : QSPPair (d + 1) P Q) : ‖P.coeff (d + 1)‖ = ‖Q.coeff d‖ := by
  have hnp := h.normalise_poly
  have hdP : P.degree ≤ ((d + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast h.degP
  have hdsP : (starPoly P).degree ≤ ((d + 1 : ℕ) : WithBot ℕ) := by
    rw [starPoly_degree]; exact hdP
  have hdQ : Q.degree ≤ (d : WithBot ℕ) :=
    Order.le_of_lt_succ (by exact_mod_cast h.degQ)
  have hdsQ : (starPoly Q).degree ≤ (d : WithBot ℕ) := by
    rw [starPoly_degree]; exact hdQ
  -- the two extremal coefficients
  have hPP : (P * starPoly P).coeff ((d + 1) + (d + 1))
      = P.coeff (d + 1) * (starRingEnd ℂ) (P.coeff (d + 1)) := by
    rw [coeff_mul_of_degree_le hdP hdsP, coeff_starPoly]
  have hQQ : (Q * starPoly Q).coeff (d + d)
      = Q.coeff d * (starRingEnd ℂ) (Q.coeff d) := by
    rw [coeff_mul_of_degree_le hdQ hdsQ, coeff_starPoly]
  have hQQtop : (Q * starPoly Q).degree ≤ ((d + d : ℕ) : WithBot ℕ) := by
    refine le_trans (Polynomial.degree_mul_le _ _) ?_
    exact_mod_cast add_le_add hdQ hdsQ
  have hQQzero : (Q * starPoly Q).coeff ((d + 1) + (d + 1)) = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hQQtop (by exact_mod_cast (by omega : d + d < (d+1) + (d+1))))
  -- read off the coefficient at `2d + 2`
  have hcoeff := congrArg (fun R : Polynomial ℂ => R.coeff ((d + 1) + (d + 1))) hnp
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, sub_mul, one_mul,
    Polynomial.coeff_sub] at hcoeff
  rw [hPP, hQQzero] at hcoeff
  have hX2 : (X ^ 2 * (Q * starPoly Q)).coeff ((d + 1) + (d + 1))
      = (Q * starPoly Q).coeff (d + d) := by
    have : (d + 1) + (d + 1) = (d + d) + 2 := by omega
    rw [this, Polynomial.coeff_X_pow_mul]
  rw [hX2, hQQ] at hcoeff
  -- `‖p‖² − ‖q‖² = 0` in `ℂ`; take real parts
  have hz : ((‖P.coeff (d + 1)‖ ^ 2 : ℝ) : ℂ) = ((‖Q.coeff d‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : P.coeff (d + 1) * (starRingEnd ℂ) (P.coeff (d + 1))
        = ((‖P.coeff (d + 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs]; norm_cast
    have e2 : Q.coeff d * (starRingEnd ℂ) (Q.coeff d)
        = ((‖Q.coeff d‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs]; norm_cast
    rw [e1, e2] at hcoeff
    have hone : (if ((d + 1) + (d + 1)) = 0 then (1 : ℂ) else 0) = 0 := by
      rw [if_neg]; omega
    simp only [hone] at hcoeff
    linear_combination hcoeff
  have hr : ‖P.coeff (d + 1)‖ ^ 2 = ‖Q.coeff d‖ ^ 2 := by exact_mod_cast hz
  nlinarith [norm_nonneg (P.coeff (d + 1)), norm_nonneg (Q.coeff d), hr]

/-! ## 7. The extracted phase

    The descent needs `e^{2iφ}·conj(q_d) = p_{d+1}` with `φ` **real**. Setting
    `φ = arg(p_{d+1}·q_d)/2` works uniformly, including the degenerate case
    where both coefficients vanish: `arg 0 = 0`, and the identity reads
    `0 = 0`. -/

/-- The phase peeled off at the top of the list. -/
noncomputable def peelPhase (P Q : Polynomial ℂ) (d : ℕ) : ℝ :=
  Complex.arg (P.coeff (d + 1) * Q.coeff d) / 2

theorem exp_two_peelPhase {d : ℕ} {P Q : Polynomial ℂ}
    (h : QSPPair (d + 1) P Q) :
    Complex.exp (Complex.I * (2 * peelPhase P Q d : ℝ))
        * (starRingEnd ℂ) (Q.coeff d)
      = P.coeff (d + 1) := by
  have hnorm := h.leading_norm_eq
  set p := P.coeff (d + 1) with hpdef
  set q := Q.coeff d with hqdef
  by_cases hq : q = 0
  · have hp : p = 0 := by
      rw [hq, norm_zero] at hnorm
      exact norm_eq_zero.mp hnorm
    rw [hq, hp, map_zero, mul_zero]
  · have hp : p ≠ 0 := by
      intro hp0
      rw [hp0, norm_zero] at hnorm
      exact hq (norm_eq_zero.mp hnorm.symm)
    have hpq : p * q ≠ 0 := mul_ne_zero hp hq
    have h2 : Complex.I * ((2 * peelPhase P Q d : ℝ) : ℂ)
        = ((Complex.arg (p * q) : ℝ) : ℂ) * Complex.I := by
      rw [peelPhase, ← hpdef, ← hqdef]; push_cast; ring
    rw [h2]
    -- `exp(i·arg z) = z / |z|`, from `abs_mul_exp_arg_mul_I`
    have hane : (Complex.abs (p * q) : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero, map_eq_zero]; exact hpq
    have hexp : Complex.exp (((Complex.arg (p * q) : ℝ) : ℂ) * Complex.I)
        = (p * q) / (Complex.abs (p * q) : ℂ) :=
      eq_div_of_mul_eq hane (by
        rw [mul_comm]; exact Complex.abs_mul_exp_arg_mul_I (p * q))
    rw [hexp]
    have hqq : q * (starRingEnd ℂ) q = ((Complex.abs q ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs]
    -- `_root_.map_mul`: bare `map_mul` is ambiguous with `Matrix.map_mul`
    -- under `open Matrix`.
    have habs2 : (Complex.abs (p * q) : ℂ)
        = (Complex.abs p : ℂ) * (Complex.abs q : ℂ) := by
      rw [_root_.map_mul, Complex.ofReal_mul]
    have hpa : Complex.abs p = Complex.abs q := by
      simpa [Complex.norm_eq_abs] using hnorm
    have hqa : (Complex.abs q : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero, map_eq_zero]; exact hq
    rw [div_mul_eq_mul_div, mul_assoc, hqq, habs2, hpa,
      div_eq_iff (mul_ne_zero hqa hqa)]
    push_cast
    ring

/-! ## 8. Parity algebra

    Parity is stated on coefficients rather than by `P(−z) = (−1)^d P(z)`
    because that is the form the degree argument consumes: the descent needs to
    know that a *particular* coefficient vanishes, and going from the functional
    equation to that fact costs a `comp (-X)` coefficient expansion each time.

    It is also the stronger reading. The functional equation follows
    (`HasParity.eval_neg`); the converse needs Zariski density. -/

/-- All coefficients off the residue class of `r` vanish. -/
def HasParity (r : ℕ) (P : Polynomial ℂ) : Prop :=
  ∀ k : ℕ, k % 2 ≠ r % 2 → P.coeff k = 0

/-- Parity only depends on the residue: `HasParity (d+2)` and `HasParity d` are
    the same statement. Needed because `X_mul` increments the index literally,
    so two applications land on `d + 1 + 1` where the target says `d`. -/
theorem HasParity.of_mod_eq {r r' : ℕ} {P : Polynomial ℂ} (hP : HasParity r P)
    (h : r % 2 = r' % 2) : HasParity r' P := by
  intro k hk
  exact hP k (by omega)

theorem HasParity.add {r : ℕ} {P R : Polynomial ℂ}
    (hP : HasParity r P) (hR : HasParity r R) : HasParity r (P + R) := by
  intro k hk; simp [hP k hk, hR k hk]

theorem HasParity.sub {r : ℕ} {P R : Polynomial ℂ}
    (hP : HasParity r P) (hR : HasParity r R) : HasParity r (P - R) := by
  intro k hk; simp [hP k hk, hR k hk]

theorem HasParity.C_mul {r : ℕ} (c : ℂ) {P : Polynomial ℂ}
    (hP : HasParity r P) : HasParity r (Polynomial.C c * P) := by
  intro k hk; simp [Polynomial.coeff_C_mul, hP k hk]

/-- Multiplying by `X` shifts the parity by one. -/
theorem HasParity.X_mul {r : ℕ} {P : Polynomial ℂ}
    (hP : HasParity r P) : HasParity (r + 1) (X * P) := by
  intro k hk
  cases k with
  | zero => simp
  | succ j =>
      rw [Polynomial.coeff_X_mul]
      exact hP j (by omega)

theorem HasParity.starPoly {r : ℕ} {P : Polynomial ℂ}
    (hP : HasParity r P) : HasParity r (starPoly P) := by
  intro k hk
  rw [coeff_starPoly, hP k hk, map_zero]

/-- The functional equation follows from the coefficient statement. -/
theorem HasParity.eval_neg {r : ℕ} {P : Polynomial ℂ} (hP : HasParity r P)
    (z : ℂ) : P.eval (-z) = (-1) ^ r * P.eval z := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k % 2 = r % 2
  · have hk2 : ((-1 : ℂ)) ^ k = (-1) ^ r := by
      rcases Nat.even_or_odd k with he | ho
      · have hr : Even r := by rw [Nat.even_iff] at he ⊢; omega
        rw [he.neg_one_pow, hr.neg_one_pow]
      · have hr : Odd r := by rw [Nat.odd_iff] at ho ⊢; omega
        rw [ho.neg_one_pow, hr.neg_one_pow]
    rw [neg_pow, hk2]; ring
  · rw [hP k hk]; ring

/-! ## 9. The descent

    Write `a = e^{−iφ}`, `b = e^{iφ}`. The descent is

        P' = X·a·P + (1 − X²)·b·Q*,     Q' = X·a·Q − b·P*.

    `P'` is packaged through an auxiliary `S = a·P − X·b·Q*`, so that
    `P' = X·S + b·Q*`: the degree drop for `P'` then reduces to `deg S < d`,
    which is a single statement instead of two coefficient conditions on a
    three-term sum. -/

/-- `a = e^{−iφ}`. -/
noncomputable def coA (φ : ℝ) : ℂ := Complex.exp (-(Complex.I * φ))

/-- `b = e^{iφ}`. -/
noncomputable def coB (φ : ℝ) : ℂ := Complex.exp (Complex.I * φ)

theorem coA_mul_coB (φ : ℝ) : coA φ * coB φ = 1 := by
  rw [coA, coB, ← Complex.exp_add]; simp

/-- The auxiliary polynomial `S = a·P − X·b·Q*`. -/
noncomputable def peelS (P Q : Polynomial ℂ) (φ : ℝ) : Polynomial ℂ :=
  Polynomial.C (coA φ) * P - X * (Polynomial.C (coB φ) * starPoly Q)

/-- `P' = X·S + b·Q*`, which expands to `X·a·P + (1 − X²)·b·Q*`. -/
noncomputable def peelP (P Q : Polynomial ℂ) (φ : ℝ) : Polynomial ℂ :=
  X * peelS P Q φ + Polynomial.C (coB φ) * starPoly Q

/-- `Q' = X·a·Q − b·P*`. -/
noncomputable def peelQ (P Q : Polynomial ℂ) (φ : ℝ) : Polynomial ℂ :=
  X * (Polynomial.C (coA φ) * Q) - Polynomial.C (coB φ) * starPoly P

theorem peelP_expand (P Q : Polynomial ℂ) (φ : ℝ) :
    peelP P Q φ
      = X * (Polynomial.C (coA φ) * P)
        + (1 - X ^ 2) * (Polynomial.C (coB φ) * starPoly Q) := by
  rw [peelP, peelS]
  ring

/-! ### Parities of the descent -/

theorem peelS_parity {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair (d + 1) P Q)
    (φ : ℝ) : HasParity (d + 1) (peelS P Q φ) := by
  refine HasParity.sub (HasParity.C_mul _ h.parP) ?_
  have hQ : HasParity d Q := by
    intro k hk; exact h.parQ k (by omega)
  exact HasParity.X_mul (HasParity.C_mul _ hQ.starPoly)

theorem peelP_parity {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair (d + 1) P Q)
    (φ : ℝ) : HasParity d (peelP P Q φ) := by
  have hQ : HasParity d Q := by
    intro k hk; exact h.parQ k (by omega)
  exact HasParity.add
    ((HasParity.X_mul (peelS_parity h φ)).of_mod_eq (by omega))
    (HasParity.C_mul _ hQ.starPoly)

theorem peelQ_parity {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair (d + 1) P Q)
    (φ : ℝ) : HasParity (d + 1) (peelQ P Q φ) := by
  have hQ : HasParity d Q := by
    intro k hk; exact h.parQ k (by omega)
  exact HasParity.sub (HasParity.X_mul (HasParity.C_mul _ hQ))
    (HasParity.C_mul _ (HasParity.starPoly h.parP))

/-! ### The degree drop

    Three cases, and each is discharged by a different hypothesis of `QSPPair`.
    At `m = d` it is **parity**; at `m = d + 1` it is the **phase**, via
    `exp_two_peelPhase`; above that it is plain **degree**. One parameter `φ`
    could not kill two coefficients, and does not have to. -/

theorem coA_mul_exp_two (φ : ℝ) :
    coA φ * Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) = coB φ := by
  rw [coA, coB, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem coB_mul_exp_neg_two (φ : ℝ) :
    coB φ * Complex.exp (-(Complex.I * ((2 * φ : ℝ) : ℂ))) = coA φ := by
  rw [coA, coB, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_exp_I (w : ℂ) :
    (starRingEnd ℂ) (Complex.exp w) = Complex.exp ((starRingEnd ℂ) w) :=
  (Complex.exp_conj w).symm

/-- **`deg S < d`.** This is the whole degree content of the descent for `P'`,
    since `P' = X·S + b·Q*` and `deg (b·Q*) ≤ d`. -/
theorem peelS_degree {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair (d + 1) P Q) :
    (peelS P Q (peelPhase P Q d)).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hmd : d ≤ m := by exact_mod_cast hm
  rw [peelS, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases m with
  | zero =>
      have hd0 : d = 0 := Nat.le_zero.mp hmd
      subst hd0
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        h.parP 0 (by omega)]
      ring
  | succ j =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_starPoly]
      rcases Nat.lt_or_ge (j + 1) (d + 1) with hlt | hge
      · -- `d ≤ j + 1 < d + 1` forces `j + 1 = d`: pure parity
        have hjd : j + 1 = d := by omega
        subst hjd
        rw [h.parP (j + 1) (by omega), h.parQ j (by omega), map_zero]
        ring
      · rcases Nat.lt_or_ge (j + 1) (d + 2) with hlt2 | hge2
        · -- `j = d`: the phase condition
          have hjd : j = d := by omega
          subst hjd
          rw [← exp_two_peelPhase h, ← mul_assoc, coA_mul_exp_two]
          ring
        · -- above both degrees
          have hP0 : P.coeff (j + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_le_of_lt h.degP (by exact_mod_cast (by omega : d + 1 < j + 1)))
          have hQ0 : Q.coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le h.degQ (by exact_mod_cast (by omega : d + 1 ≤ j)))
          rw [hP0, hQ0, map_zero]
          ring

/-- **`deg P' ≤ d`.** -/
theorem peelP_degree {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair (d + 1) P Q) :
    (peelP P Q (peelPhase P Q d)).degree ≤ (d : WithBot ℕ) := by
  -- Coefficientwise rather than by `degree_mul_le`: the additive bound would
  -- give `1 + deg S`, and turning `deg S < d` into `deg S ≤ d - 1` needs
  -- ℕ-subtraction that misbehaves at `d = 0`.
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  have hmd : d < m := by exact_mod_cast hm
  have hS := peelS_degree h
  rw [Polynomial.degree_lt_iff_coeff_zero] at hS
  rw [peelP, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_starPoly]
  cases m with
  | zero => omega
  | succ j =>
      rw [Polynomial.coeff_X_mul]
      have h1 : (peelS P Q (peelPhase P Q d)).coeff j = 0 :=
        hS j (by exact_mod_cast (by omega : d ≤ j))
      have h2 : Q.coeff (j + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le h.degQ (by exact_mod_cast (by omega : d + 1 ≤ j + 1)))
      rw [h1, h2, map_zero]
      ring

/-- **`deg Q' < d`.** Same three cases; the phase step uses the *conjugate* of
    `exp_two_peelPhase`. -/
theorem peelQ_degree {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair (d + 1) P Q) :
    (peelQ P Q (peelPhase P Q d)).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hmd : d ≤ m := by exact_mod_cast hm
  rw [peelQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_starPoly]
  cases m with
  | zero =>
      have hd0 : d = 0 := Nat.le_zero.mp hmd
      subst hd0
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        h.parP 0 (by omega), map_zero]
      ring
  | succ j =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge (j + 1) (d + 1) with hlt | hge
      · have hjd : j + 1 = d := by omega
        subst hjd
        rw [h.parQ j (by omega), h.parP (j + 1) (by omega), map_zero]
        ring
      · rcases Nat.lt_or_ge (j + 1) (d + 2) with hlt2 | hge2
        · have hjd : j = d := by omega
          -- `rw`, not `subst`: `subst` eliminates `d` in favour of `j`, and the
          -- explicit `peelPhase P Q d` below would then be out of scope.
          rw [hjd]
          -- conjugate `exp(2iφ)·conj(q_d) = p_{d+1}` to get `conj(p) = e^{-2iφ}·q`
          have hph := exp_two_peelPhase h
          have hc := congrArg (starRingEnd ℂ) hph
          rw [_root_.map_mul, conj_exp_I, Complex.conj_conj] at hc
          have hw : (starRingEnd ℂ)
              (Complex.I * ((2 * peelPhase P Q d : ℝ) : ℂ))
              = -(Complex.I * ((2 * peelPhase P Q d : ℝ) : ℂ)) := by
            rw [_root_.map_mul, Complex.conj_I, Complex.conj_ofReal]
            ring
          rw [hw] at hc
          rw [← hc, ← mul_assoc, coB_mul_exp_neg_two]
          ring
        · have hP0 : P.coeff (j + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_le_of_lt h.degP (by exact_mod_cast (by omega : d + 1 < j + 1)))
          have hQ0 : Q.coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le h.degQ (by exact_mod_cast (by omega : d + 1 ≤ j)))
          rw [hP0, hQ0, map_zero]
          ring

/-! ## 10. The normalisation survives the descent

    Writing `p, q` for the values and `a, b` for the phases, the descent sends

        P' = x·a·p + (1−x²)·b·q̄,      Q' = x·a·q − b·p̄.

    Expanding `‖P'‖² + (1−x²)‖Q'‖²` the two cross terms
    `±x(1−x²)(a²pq + b²p̄q̄)` cancel exactly, and what is left factors as
    `ab·(‖p‖² + (1−x²)‖q‖²)`. So the identity follows from the old
    normalisation together with `ab = 1`, and needs no bound on `x`. -/

theorem conj_coA (φ : ℝ) : (starRingEnd ℂ) (coA φ) = coB φ := by
  rw [coA, coB, conj_exp_I]
  congr 1
  rw [map_neg, _root_.map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem conj_coB (φ : ℝ) : (starRingEnd ℂ) (coB φ) = coA φ := by
  rw [coA, coB, conj_exp_I]
  congr 1
  rw [_root_.map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem peelP_eval (P Q : Polynomial ℂ) (φ : ℝ) (x : ℝ) :
    (peelP P Q φ).eval (x : ℂ)
      = (x : ℂ) * coA φ * P.eval (x : ℂ)
        + (1 - (x : ℂ) ^ 2) * (coB φ * (starRingEnd ℂ) (Q.eval (x : ℂ))) := by
  rw [peelP_expand]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, starPoly_eval_ofReal]
  ring

theorem peelQ_eval (P Q : Polynomial ℂ) (φ : ℝ) (x : ℝ) :
    (peelQ P Q φ).eval (x : ℂ)
      = (x : ℂ) * coA φ * Q.eval (x : ℂ)
        - coB φ * (starRingEnd ℂ) (P.eval (x : ℂ)) := by
  rw [peelQ]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, starPoly_eval_ofReal]
  ring

/-- The normalisation, as an equation in `ℂ` rather than about norms. -/
theorem normalise_iff (P Q : Polynomial ℂ) (x : ℝ) :
    (‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1)
    ↔ (P.eval (x : ℂ) * (starRingEnd ℂ) (P.eval (x : ℂ))
        + (1 - (x : ℂ) ^ 2)
            * (Q.eval (x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))) = 1) := by
  have hP : P.eval (x : ℂ) * (starRingEnd ℂ) (P.eval (x : ℂ))
      = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_abs]; norm_cast
  have hQ : Q.eval (x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))
      = ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_abs]; norm_cast
  rw [hP, hQ]
  constructor
  · intro hr
    have hc : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)
        = ((1 : ℝ) : ℂ) := by rw [hr]
    push_cast at hc ⊢
    linear_combination hc
  · intro hc
    have hr2 : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)
        = ((1 : ℝ) : ℂ) := by
      push_cast
      push_cast at hc
      linear_combination hc
    exact_mod_cast hr2

/-- **The descent preserves the normalisation.** -/
theorem peel_normalise {P Q : Polynomial ℂ} (φ : ℝ) (x : ℝ)
    (hn : ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    ‖(peelP P Q φ).eval (x : ℂ)‖ ^ 2
      + (1 - x ^ 2) * ‖(peelQ P Q φ).eval (x : ℂ)‖ ^ 2 = 1 := by
  rw [normalise_iff] at hn ⊢
  rw [peelP_eval, peelQ_eval]
  -- Every `map_*` needs `_root_.`: `open Matrix` puts `Matrix.map_one`,
  -- `Matrix.map_mul` etc. in scope, and an ambiguous name is silently dropped
  -- from `simp only`, which is what left a stray `conj 1` in the `ring` goal.
  simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_one,
    _root_.map_pow, Complex.conj_ofReal, Complex.conj_conj, conj_coA, conj_coB]
  linear_combination (coA φ * coB φ) * hn + coA_mul_coB φ

/-- **The descended pair is a QSP pair of order `d`.** -/
theorem peel_isQSPPair {d : ℕ} {P Q : Polynomial ℂ} (h : QSPPair (d + 1) P Q) :
    QSPPair d (peelP P Q (peelPhase P Q d)) (peelQ P Q (peelPhase P Q d)) where
  degP := peelP_degree h
  degQ := peelQ_degree h
  parP := peelP_parity h _
  parQ := (peelQ_parity h _).of_mod_eq (by omega)
  normalise := fun x => peel_normalise _ x (h.normalise x)

/-! ## 11. The induction

    The recursion `qspSequence x (φ :: φs) = phaseOp φ * W x * qspSequence x φs`
    multiplies on the *left*, and `(A · M)` reads only column `0` of `M` when
    computing column `0`. So the induction can carry two entries instead of the
    whole matrix, which halves the algebra: the `(0,1)` and `(1,1)` entries of
    the QSP matrix never need to be mentioned. -/

theorem conj_peelP_eval (P Q : Polynomial ℂ) (φ : ℝ) (x : ℝ) :
    (starRingEnd ℂ) ((peelP P Q φ).eval (x : ℂ))
      = (x : ℂ) * coB φ * (starRingEnd ℂ) (P.eval (x : ℂ))
        + (1 - (x : ℂ) ^ 2) * (coA φ * Q.eval (x : ℂ)) := by
  rw [peelP_eval]
  simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_one,
    _root_.map_pow, Complex.conj_ofReal, Complex.conj_conj, conj_coA, conj_coB]
  all_goals ring

theorem conj_peelQ_eval (P Q : Polynomial ℂ) (φ : ℝ) (x : ℝ) :
    (starRingEnd ℂ) ((peelQ P Q φ).eval (x : ℂ))
      = (x : ℂ) * coB φ * (starRingEnd ℂ) (Q.eval (x : ℂ))
        - coA φ * P.eval (x : ℂ) := by
  rw [peelQ_eval]
  simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_one,
    _root_.map_pow, Complex.conj_ofReal, Complex.conj_conj, conj_coA, conj_coB]
  all_goals ring

/-- Column `0` of the QSP matrix: `(P(x), i·sig x·conj Q(x))`. -/
def QSPCol (P Q : Polynomial ℂ) (x : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 0 0 = P.eval (x : ℂ) ∧
    M 1 0 = Complex.I * ((sig x : ℝ) : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))

theorem phaseOp_eq (φ : ℝ) : phaseOp φ = !![coB φ, 0; 0, coA φ] := rfl

/-- **One step of the peel.** Prepending the extracted phase to a realisation of
    the descended pair realises the original pair. -/
theorem qspCol_step (P Q : Polynomial ℂ) (φ : ℝ) {x : ℝ} (hx : x ^ 2 ≤ 1)
    {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : QSPCol (peelP P Q φ) (peelQ P Q φ) x M) :
    QSPCol P Q x (phaseOp φ * W x * M) := by
  obtain ⟨hM0, hM1⟩ := hM
  have hs : ((sig x : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sig_sq hx]; push_cast; ring
  have hab := coA_mul_coB φ
  -- `ring` does not know `I * I = -1`, so it has to be supplied explicitly.
  have hIs : (Complex.I * ((sig x : ℝ) : ℂ)) * (Complex.I * ((sig x : ℝ) : ℂ))
      = -(1 - (x : ℂ) ^ 2) := by
    have e : (Complex.I * ((sig x : ℝ) : ℂ)) * (Complex.I * ((sig x : ℝ) : ℂ))
        = (Complex.I * Complex.I) * ((sig x : ℝ) : ℂ) ^ 2 := by ring
    rw [e, Complex.I_mul_I, hs]; ring
  constructor
  · show (phaseOp φ * W x * M) 0 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, phaseOp_eq, W,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_fin_const, Matrix.of_apply, hM0, hM1]
    rw [peelP_eval, conj_peelQ_eval]
    linear_combination
      (coB φ * ((x : ℂ) * coB φ * (starRingEnd ℂ) (Q.eval (x : ℂ))
        - coA φ * P.eval (x : ℂ))) * hIs
      + (P.eval (x : ℂ)) * hab
  · show (phaseOp φ * W x * M) 1 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, phaseOp_eq, W,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_fin_const, Matrix.of_apply, hM0, hM1]
    rw [peelP_eval, conj_peelQ_eval]
    linear_combination
      (Complex.I * ((sig x : ℝ) : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))) * hab

/-- **The base case.** `deg Q < 0` forces `Q = 0` and `deg P ≤ 0` makes `P` a
    unit-modulus constant, realised by the single phase `arg (P.coeff 0)`. -/
theorem qspCol_base {P Q : Polynomial ℂ} (h : QSPPair 0 P Q) (x : ℝ) :
    QSPCol P Q x (qspSequence x [Complex.arg (P.coeff 0)]) := by
  obtain ⟨hnorm, hPc⟩ := h.const_of_order_zero
  have hQ := h.eq_zero_of_order_zero
  rw [qspSequence_singleton]
  constructor
  · show phaseOp _ 0 0 = _
    rw [phaseOp_eq]
    simp only [Matrix.cons_val_zero, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [coB]
    have habs := Complex.abs_mul_exp_arg_mul_I (P.coeff 0)
    rw [Complex.norm_eq_abs] at hnorm
    rw [hnorm] at habs
    rw [hPc, Polynomial.eval_C]
    rw [mul_comm Complex.I]
    simpa using habs
  · show phaseOp _ 1 0 = _
    rw [phaseOp_eq, hQ]
    simp

/-- **THE PEELING THEOREM.** Every QSP pair of order `d` is realised by a phase
    list of length `d + 1`. -/
theorem qspCol_of_pair : ∀ (d : ℕ) (P Q : Polynomial ℂ), QSPPair d P Q →
    ∃ φs : List ℝ, φs.length = d + 1 ∧
      ∀ x : ℝ, x ^ 2 ≤ 1 → QSPCol P Q x (qspSequence x φs)
  | 0, P, Q, h => ⟨[Complex.arg (P.coeff 0)], rfl, fun x _ => qspCol_base h x⟩
  | d + 1, P, Q, h => by
      obtain ⟨φs, hlen, hcol⟩ :=
        qspCol_of_pair d _ _ (peel_isQSPPair h)
      refine ⟨peelPhase P Q d :: φs, by simp [hlen], fun x hx => ?_⟩
      -- `φs` is nonempty, so the recursion is the cons-cons case
      cases φs with
      | nil => simp at hlen
      | cons ψ rest =>
          rw [qspSequence_cons_cons]
          exact qspCol_step P Q _ hx (hcol x hx)

end QSPPeel

/-! ## 12. `qsp_completion` was here, and is now a theorem

    This section used to hold the last assumption on the QSVT path: the
    **Markov–Lukács theorem**, that a real polynomial nonnegative on `[−1,1]`
    splits as `A² + (1−x²)B²`. Applied to `1 − p²` it produces the completion,
    and `P = p + iA`, `Q = B` is the QSP pair.

    It is now `QSVT.qsp_completion_proof` in `Completion.lean`, proved from
    Fejér–Riesz — and note the route taken was NOT Markov–Lukács. That was the
    plan for a long time; `IntervalSumSq.isSumSqI_degree_underdetermined` shows
    why it was abandoned (the interval sum-of-squares predicate carries no
    degree or parity information, so it cannot deliver `deg A ≤ d`).
    `qsp_characterization` moved there with it, because `Completion.lean` has
    to import this file for `QSPPair` and `qspCol_of_pair`, so stating the
    consequence here would be a cycle — the same reason `Theorem.lean` exists.

    The docstring that stood here argued the axiom was *plausible*: a numerical
    search over `d ≤ 5` had found the completion every time, and the spectral
    factor of `1 − p²` is unique up to a unimodular constant which evenness
    pins to `±1`. That argument was correct in outline and is worth recording
    as a caution: it is exactly the kind of reasoning that also accompanied
    `qubitization_lifting`, which was false in four successive versions. The
    difference is not the quality of the argument but that this one has now
    been checked by the kernel.

### Regressions: explicit `QSPPair`s at small degree

    Retained from when this was an axiom. They no longer establish
    satisfiability — the theorem does that — but they are cheap, they pin the
    conventions (phase count, parity residue) to concrete objects, and they
    would catch a later refactor that silently changed what `QSPPair` means. -/

/-- `d = 0`, `p = 0`: take `P = i`, `Q = 0`. -/
example : QSPPeel.QSPPair 0 (Polynomial.C Complex.I) 0 where
  degP := le_trans Polynomial.degree_C_le (by norm_num)
  degQ := by simp [Polynomial.degree_zero]
  parP := by
    intro k hk
    rw [Polynomial.coeff_C]
    rw [if_neg]
    omega
  parQ := by intro k _; simp
  normalise := by intro x; simp

/-- `d = 1`, `p = (3/5)·x`: take `P = ((3+4i)/5)·X`, `Q = 1`. The completion is
    exactly the `3-4-5` triangle — `A = (4/5)x`, `B = 1`. -/
example :
    QSPPeel.QSPPair 1
      (Polynomial.C (((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I)
        * Polynomial.X) 1 where
  degP := by
    refine le_trans (Polynomial.degree_mul_le _ _) ?_
    refine le_trans (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) ?_
    norm_num
  degQ := by
    refine lt_of_le_of_lt Polynomial.degree_one_le ?_
    exact_mod_cast (by norm_num : (0 : WithBot ℕ) < 1)
  parP := by
    intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero]
  parQ := by
    intro k hk
    rw [Polynomial.coeff_one, if_neg (by omega)]
  normalise := by
    intro x
    have hns : Complex.normSq (((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I)
        = 1 := by
      rw [Complex.normSq_add_mul_I]; norm_num
    have hn : ‖((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I‖ = 1 := by
      rw [Complex.norm_eq_abs, ← Real.sqrt_one, ← hns, Complex.abs_apply]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, norm_mul, hn, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_one]
    rw [sq_abs]
    ring

end QSVT
