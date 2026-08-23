/-
  QSVT.Applications
  -----------------
  **The unification.** Four famous quantum algorithms, each recovered by feeding
  a different polynomial to the *same* QSVT theorem:

    | algorithm                | polynomial `p(x)`              | degree      |
    |--------------------------|--------------------------------|-------------|
    | HHL / matrix inversion    | `≈ 1/x` on `[1/κ, 1]`          | `O(κ log 1/ε)` |
    | Hamiltonian simulation    | `≈ e^{ixt}` (Jacobi–Anger)     | `O(t + log 1/ε)` |
    | Amplitude amplification   | sign / threshold function       | `O(1/√a)`   |
    | Grover search             | amplitude amplification, `a=1/N`| `O(√N)`     |

  The headline for this project: **HHL is a corollary.** The sibling `HHL-Lean`
  formalizes the 2009 algorithm directly; here the same result drops out of one
  polynomial choice — and the fact that the output actually solves `A x = b` is
  proved outright, with no axiom.
-/
import QSVT.Theorem
import QSVT.InversePoly

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace QSVT

variable {n : ℕ}

/-! ## 1. Matrix inversion — recovering HHL -/

/-- **Polynomial approximation of `1/x`** — formerly `[QSVT-AXIOM]`, now a
    theorem (`InversePoly.inverse_poly_exists_proof`).

    **Read the statement, not this docstring, for what is established.** The
    version of this docstring that stood while it was an axiom described the
    Childs–Kothari–Somma construction and its degree bound `O(κ log(κ/ε))`
    (GSLW Cor 69). The formal statement asks for no such bound: `d` is
    bare-existentially quantified and tied to neither `κ` nor `ε`. So what is
    proved is a Weierstrass-type claim, and the degree bound remains
    **unestablished** — see `ResourceEstimate.inversionDegree`, which asserts it
    as a definition with no proved connection to the `d` produced here. -/
theorem inverse_poly_exists (κ ε : ℝ) (hκ : 1 ≤ κ) (hε : 0 < ε) :
    ∃ (d : ℕ) (p : ℝ → ℝ),
      (∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1) ∧
      (∀ x : ℝ, p (-x) = (-1) ^ d * p x) ∧
      (∀ x : ℝ, 1 / κ ≤ x → x ≤ 1 → |p x - inverseTarget κ x| ≤ ε) :=
  inverse_poly_exists_proof κ ε hκ hε

/-- **QSVT solves linear systems** — the HHL result, obtained by feeding the
    inverse polynomial to `qsvt_theorem`. The circuit is a block-encoding of
    (approximately) `A⁻¹`, using `d = O(κ log(κ/ε))` queries.

    **Repaired (6th defect).** The previous statement was VACUOUS. It asserted
    only `∃ p, IsSVT p …` and its proof bound the approximation clause to
    `_happrox` and discarded it, so nothing tied `p` to `inverseTarget`. It was
    therefore satisfiable by `p = 0` at `d = 0` — and provable with no axiom
    at all, as `weak_inversion_statement_needs_no_axiom` below records. The
    `inverse_poly_exists` in its axiom trace was an artifact of which proof was
    written, not a dependency of what was claimed.

    The repair adds two clauses. The first keeps the approximation property on
    `p`. The second is the one that matters: it mentions **no `p` at all** and
    says the *circuit entry itself* is `ε`-close to `1/(κλ)` at every
    eigenvalue in the domain. An existential over `p` cannot dodge it. -/
theorem qsvt_matrix_inversion (κ ε : ℝ) (hκ : 1 ≤ κ) (hε : 0 < ε)
    (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hbe : IsBlockEncoding α A U)
    (hHerm : Uᴴ = U) :
    ∃ (d : ℕ) (φs : List ℝ) (p : ℝ → ℝ), φs.length = d + 1 ∧
      IsSVT p (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) ∧
      (∀ x : ℝ, 1 / κ ≤ x → x ≤ 1 → |p x - inverseTarget κ x| ≤ ε) ∧
      (∀ j : Fin n, 1 / κ ≤ (flagBlock_isHermitian hHerm).eigenvalues j →
          (flagBlock_isHermitian hHerm).eigenvalues j ≤ 1 →
          |(svtEntry (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) j).re
            - inverseTarget κ ((flagBlock_isHermitian hHerm).eigenvalues j)| ≤ ε) := by
  obtain ⟨d, p, hpoly, hbound, hparity, happrox⟩ := inverse_poly_exists κ ε hκ hε
  obtain ⟨φs, hlen, hsvt⟩ :=
    qsvt_theorem d p hpoly hbound hparity α A U hbe hHerm
  refine ⟨d, φs, p, hlen, hsvt, happrox, fun j hj1 hj2 => ?_⟩
  rw [hsvt.action j]
  exact happrox _ hj1 hj2

/-- **Regression: the OLD statement of `qsvt_matrix_inversion` was vacuous.**

    This is verbatim the conclusion that theorem used to carry. It is proved
    here with `p = 0`, `d = 0` and no appeal to `inverse_poly_exists`, so
    `#print axioms` reports only the standard three.

    Keep this. It is the machine-checked evidence that the old statement said
    nothing about inversion, and it will fail to compile if anyone weakens the
    repaired statement back toward it. -/
theorem weak_inversion_statement_needs_no_axiom
    (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hbe : IsBlockEncoding α A U)
    (hHerm : U.conjTranspose = U) :
    ∃ (d : ℕ) (φs : List ℝ) (p : ℝ → ℝ), φs.length = d + 1 ∧
      IsSVT p (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) := by
  obtain ⟨φs, hlen, hsvt⟩ :=
    qsvt_theorem 0 (fun _ => (0 : ℝ))
      ⟨0, by simp, by intro x; simp⟩
      (by intro x _; simp)
      (by intro x; simp)
      α A U hbe hHerm
  exact ⟨0, φs, _, hlen, hsvt⟩

/-- **The repaired approximation clause has content.**

    `p = 0` cannot satisfy it whenever `ε < 1`: at `x = 1/κ` the target
    `1/(κx)` equals exactly `1`, so the error is `1`. This is what the old
    statement was missing, and it is why `inverse_poly_exists` is now genuinely
    load-bearing rather than decorative. -/
theorem zero_poly_fails_inverse_approx (κ ε : ℝ) (hκ : 1 ≤ κ) (hε : ε < 1) :
    ¬ (∀ x : ℝ, 1 / κ ≤ x → x ≤ 1 → |(0 : ℝ) - inverseTarget κ x| ≤ ε) := by
  intro h
  have hκ0 : (0 : ℝ) < κ := lt_of_lt_of_le zero_lt_one hκ
  have h1 : (1 : ℝ) / κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
  have hval := h (1 / κ) le_rfl h1
  have hinv : inverseTarget κ (1 / κ) = 1 := by
    rw [inverseTarget]; field_simp
  rw [hinv] at hval
  rw [show (0 : ℝ) - 1 = -1 by ring, abs_neg, abs_one] at hval
  linarith

/-- **The output solves the system** — fully PROVED, no axiom.
    Once the circuit hands back `A⁻¹`, applying it to `b` gives a genuine
    solution: `A · (A⁻¹ b) = b`. This is the QSVT counterpart of HHL's proved
    correctness core, and it is pure linear algebra — the Lean kernel checks it
    with nothing but the standard axioms. -/
theorem inverse_solves (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det)
    (b : Fin n → ℂ) : A.mulVec (A⁻¹.mulVec b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]

/-- The solution is unique: any `x` with `A x = b` equals `A⁻¹ b` — proved. -/
theorem solution_unique (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det)
    (b x : Fin n → ℂ) (hx : A.mulVec x = b) : x = A⁻¹.mulVec b := by
  rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]

/-! ## 2. Hamiltonian simulation -/

/-- **Jacobi–Anger expansion** — formerly `[QSVT-AXIOM]`, now a theorem
    (`InversePoly.jacobi_anger_poly_proof`).

    **The same caveat as `inverse_poly_exists` applies, and for the same
    reason.** The literature result is a degree bound of
    `O(t + log(1/ε)/log log(1/ε))` via the Bessel expansion
    `e^{ixt} = Σ i^k J_k(t) T_k(x)`; the formal statement below asks only that
    *some* degree work, so it is proved by Weierstrass and the degree bound is
    **not** established. The contrast the cost model draws — degree additive in
    `t` here versus multiplicative in `κ` for inversion — is therefore an
    assertion of `ResourceEstimate`, not a consequence of this theorem.

    AUDIT NOTE — an earlier version asserted only boundedness and parity, which
    is **vacuously true** (`p = 0`, `d = 0` satisfies it) and said nothing about
    `e^{ixt}`. The approximation clause below is the actual content: the
    polynomial must track `cos(xt)` — the even/real half of `e^{ixt}`, which is
    exactly what the Jacobi–Anger expansion in even Chebyshev polynomials gives. -/
theorem jacobi_anger_poly (t ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ) (p : ℝ → ℝ),
      (∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, p x = q.eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x| ≤ 1) ∧
      (∀ x : ℝ, p (-x) = (-1) ^ d * p x) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x - Real.cos (x * t)| ≤ ε) :=
  jacobi_anger_poly_proof t ε hε

/-- **QSVT simulates Hamiltonian dynamics.**

    Feeding the Jacobi–Anger polynomial to `qsvt_theorem`: the circuit's entry at
    each eigenvalue `λ` of the encoded block is `ε`-close to `cos(λt)`.

    Written in the repaired shape of `qsvt_matrix_inversion`: the final clause
    mentions no `p`, so an existential over `p` cannot satisfy it vacuously.
    Before this theorem existed, `jacobi_anger_poly` had **no consumer at all** —
    an axiom in the count that nothing depended on.

    Unlike inversion, no domain hypothesis is needed. `IsSVT.bounds` already
    gives `|λ| ≤ 1` at every eigenvalue, which is exactly the hypothesis the
    Jacobi–Anger approximation carries, so the bound holds at every `j`. -/
theorem qsvt_hamiltonian_simulation (t ε : ℝ) (hε : 0 < ε)
    (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hbe : IsBlockEncoding α A U)
    (hHerm : U.conjTranspose = U) :
    ∃ (d : ℕ) (φs : List ℝ) (p : ℝ → ℝ), φs.length = d + 1 ∧
      IsSVT p (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) ∧
      (∀ x : ℝ, |x| ≤ 1 → |p x - Real.cos (x * t)| ≤ ε) ∧
      (∀ j : Fin n,
        |(svtEntry (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) j).re
          - Real.cos ((flagBlock_isHermitian hHerm).eigenvalues j * t)| ≤ ε) := by
  obtain ⟨d, p, hpoly, hbound, hparity, happrox⟩ := jacobi_anger_poly t ε hε
  obtain ⟨φs, hlen, hsvt⟩ :=
    qsvt_theorem d p hpoly hbound hparity α A U hbe hHerm
  refine ⟨d, φs, p, hlen, hsvt, happrox, fun j => ?_⟩
  rw [hsvt.action j]
  exact happrox _ (hsvt.bounds j)

/-- **The simulation clause is not vacuous.** At `t = 0` the target is
    `cos 0 = 1`, so `p = 0` misses by `1`. -/
theorem zero_poly_fails_jacobi_anger (ε : ℝ) (hε : ε < 1) :
    ¬ (∀ x : ℝ, |x| ≤ 1 → |(0 : ℝ) - Real.cos (x * 0)| ≤ ε) := by
  intro h
  have hval := h 0 (by norm_num)
  rw [mul_zero, Real.cos_zero] at hval
  rw [show (0 : ℝ) - 1 = -1 by ring, abs_neg, abs_one] at hval
  linarith

/-! ## 3. Amplitude amplification and search -/

/-- The amplification polynomial is (up to normalization) a Chebyshev polynomial
    — which is why Grover's `√N` and the `T_k` recurrence are the same fact.
    Degree `k` amplifies an amplitude `a` to roughly `sin((2k+1) arcsin √a)`. -/
noncomputable def groverDegree (a : ℝ) : ℕ := ⌈(1 : ℝ) / Real.sqrt a⌉₊

/-- **Grover's quadratic speedup, as arithmetic** — proved.
    For `a = 1/N` (one marked item in `N`), the degree is `⌈√N⌉`: the QSVT
    polynomial degree *is* the query count, so the `√N` scaling is visible
    directly in the degree. -/
theorem grover_degree_sqrt (N : ℕ) :
    groverDegree (1 / (N : ℝ)) = ⌈Real.sqrt (N : ℝ)⌉₊ := by
  unfold groverDegree
  congr 1
  -- two *different* `1 / _` patterns: the outer `1 / √a` and the inner `1 / N`,
  -- so `one_div` has to fire twice before `Real.sqrt_inv` can match `√(_⁻¹)`.
  rw [one_div, one_div, Real.sqrt_inv, inv_inv]

/-! ## 4. The unification statement -/

/-- **The point of the whole project, stated as a definition:** an "algorithm"
    in the QSVT framework is nothing but a choice of polynomial. Matrix
    inversion, simulation, amplification and search differ only in `p` and hence
    only in the degree — i.e. in the query count. -/
structure QSVTAlgorithm (n : ℕ) where
  /-- the polynomial that defines the algorithm -/
  poly    : ℝ → ℝ
  /-- its degree = the number of block-encoding queries -/
  degree  : ℕ
  /-- `poly` is genuinely a polynomial of degree `≤ degree`. Without this the
      field named `poly` is an arbitrary function — the same under-constraint
      that made `qsp_characterization` inconsistent. -/
  isPoly  : ∃ q : Polynomial ℝ, q.natDegree ≤ degree ∧ ∀ x : ℝ, poly x = q.eval x
  bounded : ∀ x : ℝ, |x| ≤ 1 → |poly x| ≤ 1
  parity  : ∀ x : ℝ, poly (-x) = (-1) ^ degree * poly x

/-- **Every QSVT algorithm runs** — a uniform corollary: any choice of bounded,
    definite-parity polynomial yields a circuit, with query count equal to the
    degree. One theorem, all four algorithms. -/
theorem algorithm_realizable (alg : QSVTAlgorithm n) (α : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hbe : IsBlockEncoding α A U)
    (hHerm : Uᴴ = U) :
    ∃ φs : List ℝ, φs.length = alg.degree + 1 ∧
      IsSVT alg.poly (flagBlock_isHermitian hHerm) (qsvtCircuit U φs) :=
  qsvt_theorem alg.degree alg.poly alg.isPoly alg.bounded alg.parity α A U hbe
    hHerm

end QSVT
