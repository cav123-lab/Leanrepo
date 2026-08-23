import QSVT.ChebFit
import QSVT.EvenPart
import QSVT.EvenLift
import QSVT.QSPPeel

/-!
# The QSP completion lemma

This discharges `qsp_completion`: every real `p` of degree `≤ d`, bounded by 1
on `[−1,1]`, with the parity of `d`, extends to a `QSPPair`.

The chain, end to end:

    R = 1 − p²                     even, degree ≤ 2d, nonneg on [−1,1]
    S = halve R                    R = S(X²),  deg S ≤ d
    evenLift d S                   self-inversive, nonneg on the circle
    fejer_riesz_real               k real, deg ≤ d, ‖k(e^{iφ})‖² = S(cos²(φ/2))
    h = k(X²)                      even, real, deg ≤ 2d
    chebA / chebB                  A(x)² + (1−x²)B(x)² = R(x)
    P = q + iA,  Q = B             a QSPPair

Every arrow is now a theorem. Nothing in this file is assumed.

## Where each hypothesis is actually used

* `hbound` gives `R ≥ 0` on `[−1,1]`, which is what Fejér–Riesz needs.
* `hparity` is used **twice, for different things**: once to make `R` even so
  `halve` applies, and once to make `q`'s odd coefficients vanish so `P` has the
  parity `QSPPair.parP` demands. The first use survives replacing `(−1)^d` by
  any sign — it only needs `p(−x)² = p(x)²` — but the second does not. That
  asymmetry is why the parity hypothesis cannot be weakened to "`p²` is even",
  and it is the precise sense in which parity is essential to QSP rather than
  an artifact of the proof.
* `IsRealPoly k` (from `fejer_riesz_real`, not plain `fejer_riesz`) is what
  makes `A` real, hence `Re P = q = p` rather than something with an imaginary
  contamination.
-/

namespace QSVT

open Polynomial

/-- Evaluating a real polynomial pushed into ℂ at a real point. -/
theorem eval_map_ofReal (f : Polynomial ℝ) (x : ℝ) :
    (f.map (algebraMap ℝ ℂ)).eval ((x : ℝ) : ℂ) = ((f.eval x : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- `‖a + i b‖² = a² + b²` for real `a`, `b`. -/
theorem normSq_ofReal_add_I_mul (a b : ℝ) :
    ‖((a : ℝ) : ℂ) + Complex.I * ((b : ℝ) : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  simp
  ring

theorem normSq_ofReal (a : ℝ) : ‖((a : ℝ) : ℂ)‖ ^ 2 = a ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **QSP completion.** Formerly the axiom `qsp_completion`. -/
theorem qsp_completion_proof (d : ℕ) (p : ℝ → ℝ)
    (hpoly : ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x)
    (hbound : ∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1)
    (hparity : ∀ x : ℝ, p (-x) = (-1) ^ d * p x) :
    ∃ P Q : Polynomial ℂ, QSPPeel.QSPPair d P Q ∧
      ∀ x : ℝ, (P.eval (x : ℂ)).re = p x := by
  classical
  obtain ⟨q, hqdeg, hq⟩ := hpoly
  -- `R = 1 − q²`
  set R : Polynomial ℝ := 1 - q ^ 2 with hRdef
  have hRdeg : R.natDegree ≤ 2 * d := by
    rw [hRdef]
    refine le_trans (natDegree_sub_le _ _) ?_
    refine max_le (by simp) ?_
    exact le_trans (natDegree_pow_le) (by omega)
  have hReval : ∀ x : ℝ, R.eval x = 1 - p x ^ 2 := by
    intro x; rw [hRdef]; simp [hq x]
  -- `R` is even, whatever the parity of `d`: the sign is squared away.
  have hReven : OddCoeffZero R := by
    refine oddCoeffZero_of_even_fun (fun x => ?_)
    have hs : ((-1 : ℝ) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hReval, hReval, hparity x, mul_pow, hs, one_mul]
  -- `S` with `S(X²) = R`
  set S : Polynomial ℝ := halve R with hSdef
  have hSdeg : S.natDegree ≤ d := le_trans (natDegree_halve_le R) (by omega)
  have hSeval : ∀ x : ℝ, S.eval (x ^ 2) = R.eval x := eval_halve_sq R hReven
  have hSnn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ S.eval (x ^ 2) := by
    intro x hx
    rw [hSeval, hReval]
    nlinarith [hbound x hx, sq_abs (p x), abs_nonneg (p x)]
  -- Fejér–Riesz, real form
  obtain ⟨k, hkdeg, hkRe, hkval⟩ := evenLift_eq_sq_modulus hSdeg hSnn
  have hkRe' : k.map (starRingEnd ℂ) = k := hkRe
  have hkconj : ∀ n : ℕ, (starRingEnd ℂ) (k.coeff n) = k.coeff n := by
    intro n
    have := congrArg (fun P => Polynomial.coeff P n) hkRe'
    simpa [Polynomial.coeff_map] using this
  -- `h = k(X²)`
  set hp : Polynomial ℂ := expand ℂ 2 k with hhdef
  have hhdeg : hp.natDegree ≤ 2 * d := by
    rw [hhdef, natDegree_expand]; omega
  have hhconj : ∀ n : ℕ, (starRingEnd ℂ) (hp.coeff n) = hp.coeff n := by
    intro n
    rw [hhdef, coeff_expand (by norm_num : 0 < 2)]
    by_cases hd2 : 2 ∣ n
    · rw [if_pos hd2]; exact hkconj _
    · rw [if_neg hd2]; simp
  have hhreal : ∀ j : ℕ, ((rc hp j : ℝ) : ℂ) = hp.coeff j := by
    intro j
    have him : (hp.coeff j).im = 0 := by
      have hcj := hhconj j
      rw [Complex.ext_iff] at hcj
      have := hcj.2
      simp only [Complex.conj_im] at this
      linarith
    refine Complex.ext ?_ ?_
    · simp [rc]
    · simp [him]
  have hheven : ∀ j : ℕ, j % 2 = 1 → rc hp j = 0 := by
    intro j hj
    rw [rc, hhdef, coeff_expand (by norm_num : 0 < 2), if_neg (by omega)]
    simp
  -- the trigonometric identity
  have hchain : ∀ θ : ℝ, R.eval (Real.cos θ)
      = (chebA d hp).eval (Real.cos θ) ^ 2
        + (1 - Real.cos θ ^ 2) * (chebB d hp).eval (Real.cos θ) ^ 2 := by
    intro θ
    have h2 := hkval (2 * θ)
    rw [show (2 * θ) / 2 = θ by ring] at h2
    have h2' : S.eval (Real.cos θ ^ 2)
        = ‖k.eval (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))‖ ^ 2 :=
      Complex.ofReal_inj.mp h2
    have hev : hp.eval (Complex.exp ((θ : ℂ) * Complex.I))
        = k.eval (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) := by
      rw [hhdef, expand_eval]
      congr 1
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h3 := circle_norm_sq d hp hhdeg hhreal θ
    rw [hev] at h3
    calc R.eval (Real.cos θ) = S.eval (Real.cos θ ^ 2) := (hSeval _).symm
      _ = ‖k.eval (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))‖ ^ 2 := h2'
      _ = (∑ j ∈ Finset.range (2 * d + 1), rc hp j * Real.cos (((j : ℝ) - (d : ℝ)) * θ)) ^ 2
          + (∑ j ∈ Finset.range (2 * d + 1),
              rc hp j * Real.sin (((j : ℝ) - (d : ℝ)) * θ)) ^ 2 := h3
      _ = (chebA d hp).eval (Real.cos θ) ^ 2
          + ((chebB d hp).eval (Real.cos θ) * Real.sin θ) ^ 2 := by
            rw [chebA_eval, chebB_eval]
      _ = (chebA d hp).eval (Real.cos θ) ^ 2
          + (1 - Real.cos θ ^ 2) * (chebB d hp).eval (Real.cos θ) ^ 2 := by
            have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
              have := Real.sin_sq_add_cos_sq θ; linarith
            rw [mul_pow, hs]; ring
  -- promote to a polynomial identity: agreement on `[−1,1]` is enough
  have hpolyid : R = (chebA d hp) ^ 2 + (1 - X ^ 2) * (chebB d hp) ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.Infinite.mono ?_ (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)))
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hc := hchain (Real.arccos x)
    rw [Real.cos_arccos hx1 hx2] at hc
    simp only [Set.mem_setOf_eq, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    exact hc
  -- parity of `q`
  have hqpar : ∀ n : ℕ, n % 2 ≠ d % 2 → q.coeff n = 0 := by
    refine coeff_eq_zero_of_parity (fun x => ?_)
    rw [← hq, ← hq, hparity x]
  -- assemble
  refine ⟨q.map (algebraMap ℝ ℂ) + C Complex.I * (chebA d hp).map (algebraMap ℝ ℂ),
          (chebB d hp).map (algebraMap ℝ ℂ), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- degP
    refine le_trans (degree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans degree_map_le (natDegree_le_iff_degree_le.mp hqdeg)
    · refine le_trans (degree_mul_le _ _) ?_
      have h1 : (C Complex.I).degree ≤ 0 := degree_C_le
      have h2 : ((chebA d hp).map (algebraMap ℝ ℂ)).degree ≤ (d : WithBot ℕ) :=
        le_trans degree_map_le (degree_chebA_le d hp)
      calc (C Complex.I).degree + ((chebA d hp).map (algebraMap ℝ ℂ)).degree
          ≤ 0 + (d : WithBot ℕ) := add_le_add h1 h2
        _ = (d : WithBot ℕ) := zero_add _
  · -- degQ
    exact lt_of_le_of_lt degree_map_le (degree_chebB_lt d hp)
  · -- parP
    intro m hm
    rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, hqpar m hm,
      coeff_chebA_eq_zero d hp hheven m hm]
    simp
  · -- parQ
    intro m hm
    rw [coeff_map, coeff_chebB_eq_zero d hp hheven m hm]
    simp
  · -- normalise
    intro x
    rw [eval_add, eval_mul, eval_C, eval_map_ofReal, eval_map_ofReal, eval_map_ofReal,
      normSq_ofReal_add_I_mul, normSq_ofReal]
    have hid := congrArg (fun P => Polynomial.eval x P) hpolyid
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X] at hid
    rw [hReval] at hid
    -- rewrite `eval x q` to `p x` FIRST: with both spellings present the goal
    -- needs `p x ^ 2 = (eval x q) ^ 2`, which is nonlinear; after the rewrite
    -- it is linear in the squares.
    rw [← hq x]
    linarith [hid]
  · -- the real part is `p`
    intro x
    rw [eval_add, eval_mul, eval_C, eval_map_ofReal, eval_map_ofReal]
    simp [hq x]

/-- **The QSP characterization theorem** (GSLW Thm 3; MRTC Thm 1) — now proved
    outright.

    Every real polynomial of degree `≤ d` with parity matching `d` and
    `|p| ≤ 1` on `[−1,1]` is realised, in the real part of the top-left entry,
    by a phase list of `d + 1` phases.

    Both halves are theorems: the completion (`qsp_completion_proof`, via
    Fejér–Riesz) and the peeling (`QSPPeel.qspCol_of_pair`). This statement
    lives here rather than in `QSPPeel` because the completion needs `QSPPair`,
    so the other arrangement is an import cycle. -/
theorem qsp_characterization (d : ℕ) (p : ℝ → ℝ)
    (hpoly : ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x)
    (hbound : ∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1)
    (hparity : ∀ x : ℝ, p (-x) = (-1) ^ d * p x) :
    ∃ φs : List ℝ, φs.length = d + 1 ∧
      ∀ x : ℝ, |x| ≤ 1 → (qspPoly φs x).re = p x := by
  obtain ⟨P, Q, hpair, hre⟩ := qsp_completion_proof d p hpoly hbound hparity
  obtain ⟨φs, hlen, hcol⟩ := QSPPeel.qspCol_of_pair d P Q hpair
  refine ⟨φs, hlen, fun x hx => ?_⟩
  have hx2 : x ^ 2 ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    nlinarith
  rw [qspPoly, (hcol x hx2).1, hre x]

end QSVT
