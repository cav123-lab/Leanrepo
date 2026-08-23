/-
  QSVT.Unsound
  ------------
  **Regression record — `qsp_characterization` WAS inconsistent, and is now fixed.**

  This file used to contain a machine-checked proof of `False`. It is kept, with
  the proof turned into a regression test, because a repaired inconsistency that
  leaves no trace in the build is one nobody will remember to avoid reintroducing.

  ## What was wrong

  The axiom's docstring promised "for every real *polynomial* `p` of degree
  `≤ d`". Its statement quantified over an arbitrary `p : ℝ → ℝ`. Separately,
  `qspSequence` recursed straight to `1`, so a length-`d` list gave `d` phases
  and `d` signal operators — one phase short of standard QSP, and a length-`0`
  list was the identity rather than a free phase `e^{iφ₀Z}`.

  Together, at `d = 0`: parity degenerates to "`p` is even", `hbound` to "`p` is
  bounded", `φs.length = 0` forces `φs = []`, and `qspPoly [] x = 1` always. The
  axiom therefore equated every bounded even function with the constant `1`.
  Taking `p = 0` gave `1 = 0`.

  The old proof, for the record:

  ```lean
  theorem qsp_characterization_inconsistent : False := by
    obtain ⟨φs, hlen, h⟩ :=
      qsp_characterization 0 (fun _ => (0 : ℝ))
        (fun _ _ => by norm_num) (fun _ => by norm_num)
    have hnil : φs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    have h0 := h 0 (by norm_num)
    simp [qspPoly, Matrix.one_apply] at h0
  ```

  It no longer type-checks: the axiom now demands a polynomial witness, and
  `φs.length = 0 + 1` does not force `φs = []`.

  ## Why it survived four audits

  Every audit read the docstring — including one whose task was literally
  "audit axioms for over-strength" — and checked whether *that* claim was too
  strong. None checked whether the docstring described the statement.

  **General rule extracted (see `CORRECTNESS_AUDIT.md` §0):** an
  under-constrained type in a *universally* quantified position is a soundness
  risk; in an *existentially* quantified position it is merely a weakness. That
  is why `inverse_poly_exists` and `jacobi_anger_poly`, which have the same
  missing-polynomiality flaw, were sound all along.
-/
import QSVT.QSP

namespace QSVT

/-- **Regression test.** The instance that used to prove `False` is now
    well-formed: the polynomiality obligation must be discharged (here by the
    zero polynomial), and the conclusion asks for one phase rather than none.

    This used to be stated with `qsp_characterization`, which was then an axiom.
    It now goes through `qsp_characterization_zero`, which is *proved* — so the
    regression no longer inherits any assumption, and a reader checking it is
    checking the statement rather than trusting it. -/
example :
    ∃ φs : List ℝ, φs.length = 0 + 1 ∧
      ∀ x : ℝ, |x| ≤ 1 → (qspPoly φs x).re = 0 :=
  qsp_characterization_zero (fun _ => (0 : ℝ))
    ⟨0, by simp, by simp⟩
    (fun _ _ => by norm_num)

/-- **And the conclusion is satisfiable, not vacuous.** At `d = 0` the QSP
    sequence is the bare phase `e^{iφZ}`, whose top-left real part is `cos φ`
    (`qspPoly_singleton_re`, now in `QSP.lean`); `φ = π/2` realizes the zero
    polynomial. So the repaired axiom asks for something that exists, rather
    than being unfalsifiable in the other direction. -/
example (x : ℝ) : (qspPoly [Real.pi / 2] x).re = 0 := by
  rw [qspPoly_singleton_re, Real.cos_pi_div_two]

end QSVT
