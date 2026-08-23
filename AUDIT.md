# Adversarial audit — HHL-Lean and QSVT-Lean

*Conducted before any publication attempt, on the assumption that a hostile
reviewer will read every statement rather than the axiom counts.*

**Scope:** 194 theorems and 21 axioms across both projects, checked for
(A) vacuous statements, (B) statements weaker than their docstrings claim,
(C) axioms that assume nothing, and (D) axioms that assume too much.

**Headline: `#print axioms` had been reporting a clean bill of health on five
axioms that were literally vacuous.** No proof was wrong; nothing was hidden.
But five assumptions that looked deep were satisfiable by trivial witnesses, so
every theorem citing them inherited no content from them. This is the single
most damaging class of finding for credibility, and none of our previous checks
could see it.

---

## Finding 1 — five VACUOUS axioms (fixed)

An existential with no constraints on the witness proves nothing.

| axiom | old statement | trivial witness | status |
|---|---|---|---|
| `HHL.measureAncillaOne` | `∃ proj : Joint → Joint, proj Ψ₅ = Ψ₆` | `fun _ => Ψ₆` — works for *any* two states | **fixed** |
| `HHL.logical_error_suppressed` | `∃ pL, 0 ≤ pL ∧ pL ≤ (p/pth)^k` | `pL = 0` | **fixed** |
| `QSVT.logical_error_suppressed` | `∃ pL, pL ≤ (p/pth)^k` | `pL = −1` | **fixed** |
| `QSVT.jacobi_anger_poly` | `∃ d p, bounded ∧ parity` | `p = 0, d = 0` — never mentions `e^{ixt}` | **fixed** |
| `QSVT.cliffordT_synthesis` | `∃ c, tCount c ≤ tSynthCost ε` | the empty circuit, T-count 0 | **fixed** |

### How each was repaired

- **`measureAncillaOne`** now demands a genuine orthogonal projector
  (`P·P = P`, `Pᴴ = P`) with `P·Ψ₅ = c • Ψ₆` for some `c > 0` — projection plus
  Born-rule renormalization, which is the actual physical claim.
- **Both `logical_error_suppressed`** now bound a *declared* quantity
  `logicalErrorRate : ℕ → ℝ → ℝ` instead of asserting that some real number
  exists. Downstream users now cite a constraint on a named object.
- **`jacobi_anger_poly`** gained `|p x − cos(xt)| ≤ ε`, the approximation clause
  that makes it about Hamiltonian simulation at all.
- **`QSVT.cliffordT_synthesis`** gained the operator-norm approximation clause,
  matching the sibling `HHL.cliffordT_synthesis` (which was already correct — the
  QSVT copy had been degraded).

**Note the asymmetry:** the HHL version of `cliffordT_synthesis` was fine and the
QSVT copy was vacuous. Copying axioms between projects is how this class of bug
propagates.

---

## Finding 2 — three WEAK axioms (documented, not fixable by restatement)

| axiom | issue |
|---|---|
| `HHL.inverseQPE_inverts` | asserts *some* unitary maps `Ψ₆ → Ψ₉`; between equal-norm vectors one always exists, so the content is barely more than `‖Ψ₆‖ = ‖Ψ₉‖` |
| `HHL.phaseKickback` | same shape: *some* unitary maps `Ψ₂ → Ψ₃` |
| `HHL.qpe_interference` | same shape: *some* unitary maps `Ψ₃ → Ψ₄` |

These cannot be strengthened by rewording. Saying "the inverse-QPE **circuit**
does this" requires a formal circuit semantics in which to name that circuit —
Tier E of `AXIOM_ROADMAP.md`. Each is now flagged in-source with an explicit
audit warning rather than left to look stronger than it is.

**Consequence for the headline theorem.** `HHL_correct` parts (1)–(2) rest on
`inverseQPE_inverts` and therefore inherit this weakness; part (3) — that the
stored vector solves `A x = b` — is fully proved but is elementary linear algebra
with no quantum content. **A reviewer would be correct to say the quantum
content of the main theorem is assumed rather than proved.** That is a
structural limitation of the current design, not a bug, and it is the strongest
argument for doing the Tier-E semantics work before publication.

---

## Finding 3 — decorative axioms (stated, depended on by nothing)

`logical_error_suppressed` (both projects) and `jacobi_anger_poly` have **zero
use sites**. They are documentation, not load-bearing assumptions. This is not
unsound, but a reader counting axioms overestimates what is being assumed *and*
what is being used. Retained deliberately (they document the intended model) but
now labelled.

Previously fixed instance of the same pattern: `jordan_decomposition` and
`qsp_characterization` were decorative until `qsvt_theorem` was changed from an
axiom into a derived theorem.

---

## Finding 4 — content-free theorems

Checked all 194 theorem statements for the form `X = X`. **None found** — the
two known tautologies (`φs.length = φs.length := rfl`, in `QSVT.lean` and
`GateCompile.lean`) had already been removed and replaced by `qsvtGates_length`,
a genuine induction.

Eleven theorems have `:= rfl` proofs. Ten are legitimate API/base-case lemmas
(`denote_nil`, `chebT_zero`, `qspSequence_nil`, `qsvtCircuit_nil`, …) used in
inductions. The remainder are **definitional restatements** whose docstrings
should not oversell them:

| theorem | reality |
|---|---|
| `QSVT.uniform_cost_law` | `qsvtGateCountL1 d = 2*d` — unfolds the definition |
| `QSVT.qsvtGateCountL1_linear` | identical claim; duplicate of the above |
| `QSVT.qsvtTCount_eq` | unfolds `qsvtTCount` |
| `HHL.qftFTCost_gates` | unfolds `qftFTCost` |
| `QSVT.applyGate_eq` / `HHL.applyGate_eq` | unfolds `applyGate` |

These are fine as API lemmas. They are **not evidence of anything**, and
"depends on no axioms" for such a lemma indicates low content rather than high
assurance.

---

## Finding 5 — no over-strong axioms

Checked every axiom against the result it cites. None assumes its own
conclusion, and none is stated more strongly than the published theorem it
stands in for. `qsp_characterization`, `qubitization_lifting`,
`inverse_poly_exists`, `sparse_blockEncoding_exists`, `qft_exact_synthesis`,
`trotter_error_bound` and `spectral_decomposition` all carry genuine content.

---

## What this audit means

Three checks were already in place and all three passed while five axioms were
vacuous:

1. `lake build` green — vacuous axioms compile fine.
2. `#print axioms` clean — a vacuous axiom shows up as a normal named axiom.
3. `NegativeControl.lean` rejecting falsehoods — tests the *checker*, not the
   *statements*.

**Only reading the statements catches this.** Any future claim that these
projects are "verified" should be accompanied by a statement-level audit, not an
axiom count.

## Post-audit state (both projects rebuilt green)

| | theorems | axioms | `sorry` |
|---|---|---|---|
| HHL-Lean | 103 | 16 | 0 |
| QSVT-Lean | 63 | 9 | 0 |

**The axiom counts did not fall, and that is the honest outcome.** HHL went
16 → 14 (discharging `ry_unitary` and `uniformSuperposition_normalized`, both now
real proofs) → 16 again, because the threshold theorem split into a *declaration*
(`logicalErrorRate`) plus a *bound on it* (`logical_error_suppressed`) plus a
non-negativity fact. QSVT went 7 → 9 for the same reason.

This is the right direction even though the number went up: **a count of
assumptions is only meaningful if each assumption says something.** Before the
audit, five of those "assumptions" were satisfiable by `0`, `−1`, the empty
circuit, or a constant function. Nine meaningful axioms is a stronger position
than seven, two of which were empty.

Any future summary of these projects should quote *what is assumed*, not how many
axioms there are.
