/-
  NEGATIVE CONTROL — proof that the checker can say "no".
  =============================================================================
  Every other check in this project confirms that Lean ACCEPTS our work. That is
  only meaningful if Lean also REJECTS false work. A verifier that says "verified"
  to everything is worthless — that is precisely the bug we found and fixed in
  `leanverify` (a broken regex made it rubber-stamp every input on Windows).

  So: this file states things that are FALSE, or "proves" true things with gaps.
  It is NOT imported by `QSVT.lean`, so it never affects `lake build`.

  Run it deliberately:

      lake env lean NegativeControl.lean

  EXPECTED RESULT: **several errors.** That is a PASS.
  If this file ever compiles silently, the verification setup is broken and
  nothing else in the project should be trusted.

  Expected, roughly:
    · Test 1 — "unsolved goals" or "ring failed"    (a false arithmetic claim)
    · Test 2 — "unsolved goals"                     (a false claim about our defs)
    · Test 3 — "declaration uses 'sorry'"           (a gap is reported, not hidden)
    · Test 4 — type error / unknown identifier      (nonsense is rejected)
-/
import QSVT

namespace NegativeControl
open QSVT

/-! ### Test 1 — a plainly false arithmetic statement.
    Chebyshev `T₂(x) = 2x² − 1`, so `T₂(1) = 1`, NOT 2.
    EXPECT: error. -/
theorem test1_false_arithmetic : chebT 2 1 = 2 := by
  norm_num [chebT]

/-! ### Test 2 — a false statement about our own definitions.
    The signal operator `W 0` has `0` on the diagonal, not `1`.
    EXPECT: error. -/
theorem test2_false_about_defs : (W 0) 0 0 = 1 := by
  norm_num [W]

/-! ### Test 3 — a TRUE statement with a deliberate gap.
    This one is actually true, but we refuse to prove it. Lean must still flag it
    rather than let it pass silently.
    EXPECT: "declaration uses 'sorry'" warning — the gap is REPORTED. -/
theorem test3_true_but_unproved (x : ℝ) : chebT 1 x = x := by
  sorry

/-! ### Test 4 — nonsense that should not typecheck at all.
    `sig` takes a real, not a matrix.
    EXPECT: type error. -/
-- theorem test4_type_nonsense : sig (W 0) = 0 := by rfl

end NegativeControl
