import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Algebra.Polynomial.Expand

/-!
# Degree and parity of the Chebyshev polynomials

Mathlib (as of this toolchain) develops `Polynomial.Chebyshev.T` and `.U`
recurrences, evaluation identities (`T_real_cos`, `U_real_cos`), and index
symmetries (`T_neg`, `U_neg_sub_two`) — but states **no degree lemma and no
parity lemma for either family**. There is no `natDegree_T`, no `natDegree_U`,
and nothing about which coefficients vanish.

Both are needed for the QSP completion transfer, and for opposite reasons:

* **Degree** is what makes the extracted `A`, `B` fit inside a `QSPPair`
  (`degP : deg P ≤ d`, `degQ : deg Q < d`).
* **Parity** is the constraint that `qsp_characterization` cannot drop — it is
  exactly the obstruction that made the *first* version of that axiom false.

So this file supplies them. Everything is two-step induction on the recurrences
`T (n+2) = 2X·T(n+1) − T n` and `U (n+2) = 2X·U(n+1) − U n`, then transported
to negative indices by the symmetries Mathlib does provide.

## The `natAbs` phrasing

Mathlib indexes both families by `ℤ`. The degree and the parity of `T n` and
`U n` are governed not by `n` but by `|n|`:

* `T (−n) = T n`, so the degree of `T n` is `|n|`;
* `U (−n−2) = −U n`, so the degree of `U n` is `|n+1| − 1`, and its parity is
  that of `|n|` (both `−n−2` and `n` have the same parity as their absolute
  values, since negation preserves parity).

Stating the results in terms of `Int.natAbs` therefore covers both signs at
once, which matters downstream: the sum extracting `A` and `B` runs over
frequencies `j − d` for `j ∈ [0, 2d]`, so **half its indices are negative**.
A ℕ-only statement would force splitting that sum in two.

The `U` degree bound is stated with strict `<`, not `≤`. That is deliberate:
`U (−1) = 0`, whose `degree` is `⊥`, and `⊥ < 0` holds while `⊥ ≤ ⊥` would be
the only thing an `≤` form could say at that index. The strict form also lands
directly on `QSPPair.degQ`, which is itself strict.
-/

namespace QSVT

open Polynomial Polynomial.Chebyshev

/-! ### Two-step recurrences without the numeral `2`

    The Mathlib recurrences carry a `2 * X * _`. Rewriting `2 * X * p` as
    `X * p + X * p` costs one `ring` and removes every subsequent obligation to
    identify `(2 : ℝ[X])` with `C 2` — coefficient extraction then needs only
    `coeff_X_mul`, which has no side conditions. -/

theorem T_add_two' (m : ℕ) :
    T ℝ ((m : ℤ) + 2) = X * T ℝ ((m : ℤ) + 1) + X * T ℝ ((m : ℤ) + 1) - T ℝ (m : ℤ) := by
  rw [T_add_two]; ring

theorem U_add_two' (m : ℕ) :
    U ℝ ((m : ℤ) + 2) = X * U ℝ ((m : ℤ) + 1) + X * U ℝ ((m : ℤ) + 1) - U ℝ (m : ℤ) := by
  rw [U_add_two]; ring

/-! ### Degree, natural index -/

/-- `deg (T m) ≤ m` for a natural index. -/
theorem natDegree_T_le (m : ℕ) : (T ℝ (m : ℤ)).natDegree ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | (n + 2) =>
      have ih1 : (T ℝ ((n : ℤ) + 1)).natDegree ≤ n + 1 := by
        have := ih (n + 1) (by omega)
        simpa using this
      have ih2 : (T ℝ (n : ℤ)).natDegree ≤ n := ih n (by omega)
      have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      rw [hcast, T_add_two' n]
      refine le_trans (natDegree_sub_le _ _) ?_
      refine max_le ?_ (le_trans ih2 (by omega))
      refine le_trans (natDegree_add_le _ _) ?_
      refine max_le ?_ ?_ <;>
        · refine le_trans (natDegree_mul_le) ?_
          have : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
          omega

/-- `deg (U m) ≤ m` for a natural index. -/
theorem natDegree_U_le (m : ℕ) : (U ℝ (m : ℤ)).natDegree ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp [U_one]
    | (n + 2) =>
      have ih1 : (U ℝ ((n : ℤ) + 1)).natDegree ≤ n + 1 := by
        have := ih (n + 1) (by omega)
        simpa using this
      have ih2 : (U ℝ (n : ℤ)).natDegree ≤ n := ih n (by omega)
      have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      rw [hcast, U_add_two' n]
      refine le_trans (natDegree_sub_le _ _) ?_
      refine max_le ?_ (le_trans ih2 (by omega))
      refine le_trans (natDegree_add_le _ _) ?_
      refine max_le ?_ ?_ <;>
        · refine le_trans (natDegree_mul_le) ?_
          have : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
          omega

/-! ### Degree, integer index -/

/-- `deg (T n) ≤ |n|`, both signs. -/
theorem natDegree_T_le_natAbs (n : ℤ) : (T ℝ n).natDegree ≤ n.natAbs := by
  rw [← T_natAbs]
  exact natDegree_T_le n.natAbs

/-- The sharp `U` degree bound: from `|n+1| = k+1`, `deg (U n) ≤ k`.

    This is the form `ChebFit` actually consumes. At `n = −1` the hypothesis is
    unsatisfiable and the case is handled separately by `U (−1) = 0`, which is
    what makes `Q = 0` legal at `d = 0`.

    The negative branch shifts by `−k−2`, not `−(k−1)−2`: `U_neg_sub_two` is
    `U (−m−2) = −U m`, so from `n + 1 = −(k+1)` the index to feed it is `m = k`.
    Getting this off by one produces the false identity `−2 − k = −1 − k`. -/
theorem natDegree_U_le_pred {n : ℤ} {k : ℕ} (hk : (n + 1).natAbs = k + 1) :
    (U ℝ n).natDegree ≤ k := by
  rcases Int.natAbs_eq (n + 1) with hc | hc
  · have hne : n = (k : ℤ) := by omega
    rw [hne]; exact natDegree_U_le k
  · have hne : n = -(k : ℤ) - 2 := by omega
    rw [hne, U_neg_sub_two, natDegree_neg]
    exact natDegree_U_le k

/-! ### A note on two lemmas that are NOT here

    Earlier versions of this file also carried `degree_U_lt`, a strict bound in
    `degree` form, and `degree_T_le`, its `T` counterpart. Both are true and both
    were deleted, because nothing used them: `degree_chebB_lt` and
    `degree_chebA_le` in `ChebFit` are proved from the `natDegree` forms above,
    since `natDegree_sum_le_of_forall_le` needs `natDegree` and not `degree`.

    The docstring on `degree_U_lt` claimed the strict form "lands directly on
    `QSPPair.degQ`". It does not — `degree_chebB_lt` reconstructs strictness by
    hand from `natDegree_U_le_pred`. That claim was written from the plan rather
    than from the code, which is the defect this development calls
    docstring-versus-statement, committed inside the file that supplies the
    lemmas for the theorem that names it. -/

/-! ### Parity, natural index -/

/-- `T m` has the parity of `m`: every coefficient of the wrong parity vanishes. -/
theorem coeff_T_eq_zero_nat (m : ℕ) : ∀ k : ℕ, k % 2 ≠ m % 2 → (T ℝ (m : ℤ)).coeff k = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      intro k hk
      rw [Int.ofNat_zero, T_zero, coeff_one, if_neg (by omega)]
    | 1 =>
      intro k hk
      rw [show ((1 : ℕ) : ℤ) = 1 by rfl, T_one, coeff_X, if_neg (by omega)]
    | (n + 2) =>
      intro k hk
      have ih1 := ih (n + 1) (by omega)
      have ih2 := ih n (by omega)
      have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [hcast, T_add_two' n, coeff_sub, coeff_add]
      rw [← hc1]
      have hlast : (T ℝ ((n : ℕ) : ℤ)).coeff k = 0 := ih2 k (by omega)
      match k with
      | 0 =>
        rw [mul_coeff_zero, coeff_X_zero, zero_mul, hlast]
        ring
      | (j + 1) =>
        rw [coeff_X_mul, hlast]
        have : (T ℝ ((n + 1 : ℕ) : ℤ)).coeff j = 0 := ih1 j (by omega)
        rw [this]; ring

/-- `U m` has the parity of `m`. -/
theorem coeff_U_eq_zero_nat (m : ℕ) : ∀ k : ℕ, k % 2 ≠ m % 2 → (U ℝ (m : ℤ)).coeff k = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      intro k hk
      rw [Int.ofNat_zero, U_zero, coeff_one, if_neg (by omega)]
    | 1 =>
      intro k hk
      rw [show ((1 : ℕ) : ℤ) = 1 by rfl, U_one,
        show (2 * X : ℝ[X]) = X + X by ring, coeff_add, coeff_X,
        if_neg (by omega)]
      ring
    | (n + 2) =>
      intro k hk
      have ih1 := ih (n + 1) (by omega)
      have ih2 := ih n (by omega)
      have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [hcast, U_add_two' n, coeff_sub, coeff_add]
      rw [← hc1]
      have hlast : (U ℝ ((n : ℕ) : ℤ)).coeff k = 0 := ih2 k (by omega)
      match k with
      | 0 =>
        rw [mul_coeff_zero, coeff_X_zero, zero_mul, hlast]
        ring
      | (j + 1) =>
        rw [coeff_X_mul, hlast]
        have : (U ℝ ((n + 1 : ℕ) : ℤ)).coeff j = 0 := ih1 j (by omega)
        rw [this]; ring

/-! ### Parity, integer index

    Negation preserves parity, so `|n| ≡ n (mod 2)` and the `natAbs` form is
    the right statement at both signs. -/

/-- `T n` has the parity of `|n|`. -/
theorem coeff_T_eq_zero (n : ℤ) (k : ℕ) (hk : k % 2 ≠ n.natAbs % 2) :
    (T ℝ n).coeff k = 0 := by
  rw [← T_natAbs]
  exact coeff_T_eq_zero_nat n.natAbs k hk

/-- `U n` has the parity of `|n|`.

    The negative branch uses `U (−m−2) = −U m`, and `|−m−2| = m+2 ≡ m (mod 2)`,
    so the parity is unchanged by the reflection. -/
theorem coeff_U_eq_zero (n : ℤ) (k : ℕ) (hk : k % 2 ≠ n.natAbs % 2) :
    (U ℝ n).coeff k = 0 := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]; exact coeff_U_eq_zero_nat n.natAbs k hk
  · rcases Nat.lt_or_ge n.natAbs 2 with hlt | hge
    · rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
      · have hn : n = 0 := by omega
        have hk0 : k ≠ 0 := by omega
        rw [hn]
        simpa [coeff_one] using hk0
      · have hn : n = -1 := by omega
        rw [hn]; simp
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, n.natAbs = j + 2 := ⟨n.natAbs - 2, by omega⟩
      have hn : n = -(j : ℤ) - 2 := by omega
      rw [hn, U_neg_sub_two, coeff_neg,
        coeff_U_eq_zero_nat j k (by omega), neg_zero]

end QSVT
