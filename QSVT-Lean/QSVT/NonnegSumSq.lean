/-
  QSVT.NonnegSumSq
  ----------------
  **Mathlib contribution, step 3d-iv — the theorem.**

      A real polynomial nonnegative on all of `ℝ` is a sum of two squares.

  Confirmed absent from Mathlib (Loogle: zero `Polynomial` declarations
  mentioning both "sq" and "nonneg"; nothing matching "Fejer"). Classical, no
  quantum content. It is the prerequisite for Lukács' theorem — nonnegativity on
  `[−1,1]` as `A² + (1−x²)B²` — which is in turn the QSP completion lemma.

  Strong induction on `natDegree`. Constants are handled by `isSumSq_C`;
  otherwise the complexification has a root, and the two extraction steps
  (`ExtractReal`, `ExtractComplex`) return the same tuple — a factor that is
  itself a sum of two squares, a quotient still nonnegative, and a degree drop
  of exactly two — so the two branches differ only in which factor they name.
  `IsSumSq.mul` recombines.
-/
import QSVT.ExtractReal
import QSVT.ExtractComplex

namespace QSVT

open Polynomial

private theorem isSumSq_aux :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n → (∀ x, 0 ≤ p.eval x) → IsSumSq p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp
    by_cases hp0 : p = 0
    · exact ⟨0, 0, by rw [hp0]; ring⟩
    by_cases hdeg : p.natDegree = 0
    · -- constant, and nonnegative
      have hc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hnn : 0 ≤ p.coeff 0 := by
        have h := hp 0
        rwa [hc, eval_C] at h
      rw [hc]
      exact isSumSq_C hnn
    -- positive degree: the complexification has a root
    have hdeg1 : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
    have hPdeg : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact Polynomial.natDegree_pos_iff_degree_pos.mp hdeg1
    obtain ⟨z, hz⟩ := Complex.exists_root hPdeg
    have hzaeval : Polynomial.aeval z p = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hz
    by_cases him : z.im = 0
    · -- the root is real
      have hzre : z = ((z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hroot : p.IsRoot z.re := by
        have h := hzaeval
        rw [hzre, aeval_ofReal] at h
        exact_mod_cast h
      obtain ⟨q, hq, hqnn, hqdeg⟩ := exists_factor_of_isRoot hp0 hp hroot
      have hlt : q.natDegree < n := by omega
      rw [hq]
      exact (isSumSq_X_sub_C_sq z.re).mul (ih q.natDegree hlt q rfl hqnn)
    · -- the root is non-real: pair it with its conjugate
      obtain ⟨q, hq, hqnn, hqdeg⟩ := exists_factor_of_im_ne_zero hp0 hp hzaeval him
      have hlt : q.natDegree < n := by omega
      rw [hq]
      exact (isSumSq_posQuad_of_im_ne_zero him).mul (ih q.natDegree hlt q rfl hqnn)

/-- **A real polynomial nonnegative on `ℝ` is a sum of two squares.** -/
theorem isSumSq_of_nonneg {p : ℝ[X]} (hp : ∀ x, 0 ≤ p.eval x) : IsSumSq p :=
  isSumSq_aux p.natDegree p rfl hp

/-- **…and conversely**, so this is a characterisation. -/
theorem isSumSq_iff_nonneg {p : ℝ[X]} : IsSumSq p ↔ ∀ x, 0 ≤ p.eval x :=
  ⟨fun h => h.eval_nonneg, isSumSq_of_nonneg⟩

end QSVT
