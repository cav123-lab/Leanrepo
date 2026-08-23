# Correctness audit — did we actually autoformalize HHL and QSVT?

*Not "is it publishable" — that is settled. This asks the original question:
are the two developments correct, non-circular, and do they establish what they
claim to establish?*

## Verdict

| | |
|---|---|
| **HHL** | **Yes.** Substantively formalized, axiom-free on the correctness path, hypotheses honest and demonstrably satisfiable. One documented restriction (exact encoding) and one open hypothesis (forward circuit). |
| **QSVT** | **No — and worse than "no".** `qsp_characterization` is **inconsistent**. Every QSVT result is vacuous. |
| **Circular reasoning** | **None found** in either development. |
| **Errors** | **One, fatal, in QSVT.** See §0. |

---

## 0. CORRECTION — this document's first verdict was wrong

> **STATUS: REPAIRED.** `qsp_characterization` now requires `p` to be a
> polynomial of degree `≤ d`, and `qspSequence` carries the trailing phase so a
> length-`d+1` list gives `d+1` phases and `d` signal operators (standard QSP).
> The `False` proof no longer type-checks; `QSVT/Unsound.lean` is retained as a
> regression record and additionally checks that the corrected statement is
> *satisfiable* (`(qspPoly [φ] x).re = cos φ`, so `φ = π/2` realizes `p = 0`) —
> guarding against over-correcting into an unfalsifiable axiom.
>
> Post-repair trust boundary, machine-checked:
>
> | endpoint | QSVT axioms |
> |---|---|
> | `chebT_achievable` | `qsp_characterization` |
> | `qsvt_theorem` | `qsp_characterization`, `qubitization_lifting` |
> | `qsvt_matrix_inversion` | those two + `inverse_poly_exists` |
> | `qspSequence_unitary`, `qsvtCircuit_unitary`, `chebTPoly_natDegree`, `qspPoly_singleton_re` | **none** |
>
> Three latent instances of the same defect were fixed alongside it:
> `inverse_poly_exists`, `jacobi_anger_poly` and `QSVTAlgorithm.poly` all named
> something "polynomial" while typing it as an arbitrary function. All three
> were *sound* — existential positions and a structure field, not universals —
> but each would have blocked every downstream use once the main axiom began
> demanding polynomiality.
>
> §4's assessment of QSVT is otherwise unchanged: it remains a proof that QSVT
> *follows from* its two main lemmas, both axiomatized.

**The paragraph below was added after the audit was written, on re-reading the
axiom statements rather than their docstrings. The original verdict said "no
errors found". That was wrong, and it was wrong for exactly the reason this
project keeps rediscovering: I read the docstring.**

`QSVT.qsp_characterization` is **inconsistent**. Machine-checked:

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

`#print axioms` confirms the inconsistency is isolated to that one axiom:

```
'QSVT.qsp_characterization_inconsistent' depends on axioms:
  [propext, Classical.choice, QSVT.qsp_characterization, Quot.sound]
'QSVT.qsvt_theorem' depends on axioms:
  [propext, Classical.choice, QSVT.qsp_characterization,
   QSVT.qubitization_lifting, Quot.sound]
'QSVT.chebT_achievable' depends on axioms:
  [propext, Classical.choice, QSVT.qsp_characterization, Quot.sound]
```

**Two independent defects produced it.**

1. **The missing hypothesis.** The docstring promises "for every real
   *polynomial* `p` of degree `≤ d`". The statement takes `p : ℝ → ℝ`, an
   arbitrary function, with no polynomiality and no degree bound.
2. **The phase-count convention is off by one.** Standard QSP is
   `e^{iφ₀Z} · Π_{k=1..d} [W(x)·e^{iφₖZ}]` — **`d+1` phases, `d` signal
   operators.** But `qspSequence x (φ :: φs) = phaseOp φ * W x * qspSequence x φs`
   gives `d` phases and `d` signal operators for a length-`d` list, so it ends
   on a `W` and has no free trailing phase. At `d = 0` standard QSP gives
   `e^{iφ₀Z}`; this gives `1`.

Together: at `d = 0`, parity degenerates to "even", `hbound` to "bounded",
`φs.length = 0` forces `φs = []`, and `qspPoly [] x = 1` always. The axiom
therefore equates every bounded even function with the constant `1`. Taking
`p = 0` yields `1 = 0`.

**Adding the polynomial hypothesis alone does not repair it** — defect 2 would
still make the corrected statement claim `1 = c` for every constant `|c| ≤ 1`.
A correct repair needs `p : Polynomial ℝ` with `p.natDegree ≤ d`, *and* the
phase list carrying `d + 1` entries (or `qspSequence` restructured to emit a
trailing phase).

### Why the other axioms are safe, and the general lesson

The two application axioms have the same missing-polynomiality flaw and are
nevertheless **sound**:

```lean
axiom inverse_poly_exists … : ∃ (d : ℕ) (p : ℝ → ℝ), …
axiom jacobi_anger_poly   … : ∃ (d : ℕ) (p : ℝ → ℝ), …
```

They quantify **existentially**. Asserting "some function exists with these
properties" is *weaker* than asserting "some polynomial exists", so an
under-constrained type makes them weaker than intended, not false.
`qsp_characterization` quantifies **universally** over `p`, so the same
under-constraint makes it stronger than intended — and it overshot into
inconsistency.

> **An under-constrained type in a universally quantified position is a
> soundness risk. In an existential position it is merely a weakness.**

This distinction is not in our six-mode catalogue. It should be, and it is the
one check that would have caught this in a single pass.

### How it survived four audits

AUDIT_1 included a task named, verbatim, *"audit axioms for over-strength"*. It
missed this. So did AUDIT_2, AUDIT_3, and §4 of this document. The cause is the
same each time: the docstring says "polynomial of degree ≤ d", and every audit
read the docstring and checked whether *that* claim was too strong. Nobody
checked whether the docstring described the statement.

**The catalogue's failure mode #2 (docstring/statement mismatch) was recorded as
a documentation defect. It is not. It is a soundness-audit blind spot, because
the mismatch is what makes the audit read the wrong claim.**

---

## 1. Mechanical

| | HHL-Lean | QSVT-Lean |
|---|---|---|
| files | 26 | 11 |
| theorems | 256 | 81 |
| definitions | 110 | 40 |
| axioms | 6 | 9 |
| `sorry` | **0** | **0** |

Both compile. Neither has `sorry`. That is necessary and, as this project has
documented at length, nowhere near sufficient.

---

## 2. Circularity — none

Logical circularity would require a theorem `T` proved from axiom `A` where `A`
is in turn justified by `T`. Axioms are assumed, not derived, so this cannot
arise structurally, and no docstring claims a theorem justifies an axiom it
depends on. `#print axioms` on each capstone reports the expected dependency set.

**No circular reasoning in either development.**

The interesting failure mode is not circularity. It is *what the axioms do*.

---

## 3. HHL — passes

**`HHL_correct` depends on `[propext, Classical.choice, Quot.sound]` and nothing
else.** Zero domain axioms. The six surviving axioms (`qft_exact_synthesis`,
`cliffordT_synthesis`, `trotter_error_bound`, and three `SurfaceCode`) are all
off the correctness path; they gate the *cost model* only.

**The hypotheses are honest.** `QPEData.henc` says the clock register holds the
exactly-encoded scaled eigenvalue, `λ̃ⱼ = 2ⁿλⱼt/2π`. This constrains the *input
data*; it does not assert the conclusion. The conclusion — that the b-register
holds `x/‖x‖` — comes from the eigen-decomposition and the fact that the clock
scale is independent of `j`. And the restriction is documented at the point it
bites:

> "This is the one place the exactness hypothesis `henc` does real work… Without
> exact encoding the two forms differ and the IQFT output is only *peaked* at
> `λ̃ⱼ` rather than equal to it — that is the approximate-QPE analysis, which
> this does not cover."

**The hypotheses are satisfiable, concretely.** `Example.lean` exhibits
`exA = [[...]]` with eigenvalues `2/3` and `4/3`, verifies `exA·exx = exb`,
verifies both eigenvector equations, and checks `lambdaTilde (2/3) exT 2 = 1`
and `lambdaTilde (4/3) exT 2 = 2` — i.e. that `henc` is actually achievable at
`n = 2`. A theorem nobody can instantiate proves nothing; this one can be.

**Two caveats, both already documented:**

1. **Axiom-free is not hypothesis-free.** The forward behaviour of the QPE
   circuit is a hypothesis (`hC` in the port; the named `Sem.Circuit`'s forward
   spec in the source). `HHL_correct` proves the *backward* direction and the
   eigenbasis content, not that the circuit does what it is said to do.

   **UPDATE — partially discharged.** `HHLPort/QPEForward.lean` proves

   ```lean
   theorem qpe_forward_exact … :
       ((invQFT t).tensor 1).applyVec
         ((ctrlPowOp U t).applyVec ((clockHadamard n t).applyVec (ket 0 ⊗ u)))
       = ket j ⊗ u
   ```

   i.e. Hadamards → controlled powers → inverse QFT carry `|0…0⟩ ⊗ |u⟩` to
   `|j⟩ ⊗ |u⟩`, for exact dyadic phase. It chains `Ladder`'s
   `ladder_produces_phaseState` (ours — the step absent from their library) with
   their `main_exact_dyadic`.

   So `hC` no longer covers phase estimation. What it still assumes is the
   **ancilla rotation and post-selection** layers. The mathematically
   substantial part of the forward direction is now proved.

   **`HHLPort/RotGate.lean`** then supplies the rotation as an actual unitary —
   `rotOp lam`, the real rotation `[[c, −s], [s, c]]` with `c = √(1 − λ⁻²)`,
   `s = λ⁻¹` — proved unitary under `1 ≤ |λ|` (the same hypothesis
   `ancillaRot_normalized` already carried) and proved to send `|0⟩` to
   `ancillaRot λ`. Before this, `ancillaRot` was a *target state* with no
   operation producing it.

### `hC` is one design decision from being a theorem

The remaining argument is short and known:

    psi9  = ∑ⱼ cⱼ • |1⟩ₐ ⊗ |uⱼ⟩ₛ ⊗ |0⟩_c          (psi9_eq_branchSum)
    apply QPE to (system, clock) branchwise         (qpe_forward_exact)
    ⇒ ∑ⱼ cⱼ • |1⟩ₐ ⊗ |uⱼ⟩ₛ ⊗ |enc j⟩_c  =  psi6    (jointState_sum)

**What blocks it is register ordering, not mathematics.** `jointState` is
`a ⊗ (u ⊗ c)` — system before clock — while `ctrlPowOp` (via `blockOp`) requires
the *control* register first. Two ways out:

| option | what it costs | dependency |
|---|---|---|
| **(a) reorder the pipeline** so the clock leads | invasive: touches `Pipeline`, `Algorithm`, `Example`; `probQubit0` no longer measures the ancilla, so post-selection must be restated | none |
| (b) conjugate by a swap gate | local | needs `BitPerm` + `castGate` **and the unfinished general-`s` addressing derivation** |

**Decision: take (a).** Option (b) takes a dependency on work that does not
exist yet (`COMPLETION_ROADMAP.md`, general-`s` derivation); (a) is larger but
self-contained and removes the mismatch permanently rather than papering it.

Consequences to handle when doing it:

1. `jointState` becomes clock-leading, e.g. `c ⊗ (u ⊗ a)`.
2. `psi6`, `psi9`, `psi9_eq_branchSum` follow mechanically.
3. **Post-selection changes**: `probQubit0` measures the *first* qubit, which
   under the new order is a clock qubit, not the ancilla. Either use a different
   measurement lemma or place the ancilla first *within* the inner factor.
4. `Example.lean` instances need updating.

This is a mechanical job once (1)–(4) are settled, and a design job before then.
It should be done as one unit with the whole reordering in a single pass, not
incrementally — a half-reordered pipeline type-checks in confusing ways.
2. **The exact case only.** `henc` restricts to eigenvalues exactly
   representable in the clock register. The approximate case is `Approx.lean`'s
   `4/π²` bound, which is proved but not wired into `HHL_correct`.

**Assessment: HHL is substantively formalized.** The mathematical content — the
eigenbasis solution, the clock-scale cancellation, the normalization — is
*proved*, not assumed.

---

## 4. QSVT — does not pass

The main theorem:

```lean
theorem qsvt_theorem (d : ℕ) (p : ℝ → ℝ) (hbound …) (hparity …)
    (α : ℝ) (A …) (U …) (hbe : IsBlockEncoding α A U) :
    ∃ φs, φs.length = d ∧ ∃ σs, IsSVT p σs (qsvtCircuit U φs) := by
  obtain ⟨φs, hlen, hqsp⟩ := qsp_characterization d p hbound hparity
  obtain ⟨σs, hσ, hlift⟩ := qubitization_lifting α A U hbe
  refine ⟨φs, hlen, σs, ⟨hσ, ?_⟩⟩
  intro j
  rw [hlift φs j]
  exact hqsp (σs j) (abs_le.mpr ⟨by linarith [(hσ j).1], (hσ j).2⟩)
```

Both `qsp_characterization` and `qubitization_lifting` are **axioms**. They are
also **the two hard theorems of QSVT**: QSP completeness (which polynomials are
achievable) and GSLW Theorem 17 (the qubitization/Jordan-lemma geometry). The
proof is substitution: axiom 1 gives a phase list realizing `p` as a scalar
function, axiom 2 says the circuit's encoded entry equals that scalar function
at `σⱼ`, combine.

**The two axioms jointly are the theorem.**

This propagates. Every application is the same composition plus one more axiom:

| result | = |
|---|---|
| `qsvt_matrix_inversion` | `inverse_poly_exists` (axiom) + `qsvt_theorem` (2 axioms) |
| Grover / amplitude amplification | `jacobi_anger_poly` (axiom) + `qsvt_theorem` |
| `algorithm_realizable` | *literally a rename* of `qsvt_theorem` |

**What is genuinely proved in QSVT-Lean:** `projPhase_unitary`,
`qsvtCircuit_unitary` (by induction), `qsvtCircuit_isBlockEncoding`, the
Chebyshev bound and parity lemmas, and the QSP sequence's unitarity. That is
real work — the scaffolding is correct. But it is scaffolding.

### Update — the Chebyshev layer is now proved, not assumed

`chebT_achievable` was a corollary of `qsp_characterization`. It no longer is:

```
'QSVT.chebT_achievable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W(x)` has trace `2x` and determinant `x² + σ² = 1`, so Cayley–Hamilton gives

    W(x)² = 2x·W(x) − I

which *is* the Chebyshev three-term recurrence. The all-zero phase list collapses
every `phaseOp 0` to `I`, leaving a bare power `W(x)^d`, whose top-left entry is
`T_d(x)` by two-step induction (`W_mul_W`, `W_pow_succ_succ`, `W_pow_entry`,
`qspSequence_replicate_zero`). No completion argument, no Fejér–Riesz — that
machinery is needed only for *general* `p`, not for the Chebyshev family.

This matters out of proportion to its length: Chebyshev is the basis every other
QSVT polynomial is expanded in, so the one concrete family the theory is built
from is now a theorem. `qsp_characterization` remains an axiom, but its base
cases and its most important instance are no longer assumed.

### And the axiom is pinned at its base cases

`qsp_characterization_zero` and `qsp_characterization_one` are proved outright.
At `d = 0` the sequence is a bare phase with top-left real part `cos φ`, so
`arccos` realizes any constant in `[−1,1]`; at `d = 1` it is `cos(φ₀+φ₁)·x`,
and odd parity at `x = 0` forces the constant term to vanish, leaving `c₁·x`
with `|c₁| ≤ 1`.

Note the two statements are *not* parallel: `d = 0` takes no parity hypothesis
(parity degenerates to nothing there) while `d = 1` genuinely needs it. A
statement transcribed without understanding would not have that asymmetry — it
is a small faithfulness check that came free with the proofs.

**Current QSVT trust boundary:**

| result | QSVT axioms |
|---|---|
| `chebT_achievable`, `W_mul_W`, `W_pow_entry` | **none** |
| `qsp_characterization_zero`, `qsp_characterization_one` | **none** |
| `qspSequence_unitary`, `qsvtCircuit_unitary`, `chebTPoly_natDegree` | **none** |
| `qsvt_theorem` | `qsp_characterization`, `qubitization_lifting` |
| `qsvt_matrix_inversion` | those two + `inverse_poly_exists` |

**What `qsp_characterization` still asserts, after all of the above:** general
real polynomials of degree `≥ 2`. Its base cases are theorems and its most
important instance — the whole Chebyshev family, at every `d` — is a theorem.
The residue is exactly where Fejér–Riesz becomes unavoidable, and not one case
before.

**Not circular, not unsound, and honestly labelled at the axiom sites** — each
carries a `[QSVT-AXIOM]` tag, and `qubitization_lifting`'s docstring even
delimits what it does and does not assume. Concrete instances exist in
`Example.lean`, so the hypotheses are satisfiable.

### The one real defect: a docstring that oversells

`qsvt_theorem` is documented as:

> "**The QSVT theorem — DERIVED, not assumed.** … The proof is the actual
> argument of the theory, in three lines"

It *is* derived rather than stated as an axiom. But "the actual argument of the
theory" is not the three lines — it is the two axioms the three lines consume.
A reader scanning docstrings would conclude QSVT had been proved. It has not.

**This is failure mode #2 from our own catalogue — docstring/statement mismatch —
occurring in our own work, and it survived three prior audits.** It should be
rewritten to say: *the QSVT theorem follows from QSP completeness and
qubitization by substitution; both are axiomatized here.*

---

## 5. Answering the original question

> *Did we autoformalize the HHL and QSVT algorithms, without circular reasoning
> or errors?*

- **No circular reasoning.** Confirmed for both.
- **No errors.** No `sorry`, both build, no unsound axioms, no vacuous theorems
  found, hypotheses satisfiable by exhibited instances in both projects.
- **HHL: yes.** With two documented limits — exact encoding, and the forward
  circuit assumed.
- **QSVT: no.** The formalization is faithful and correct as far as it goes, but
  it does not establish QSVT; it establishes that QSVT follows from its two main
  lemmas, both of which are assumed. Calling this "an autoformalization of QSVT"
  overstates it. "A formalization of the QSVT *statement*, with the scaffolding
  proved and the two hard theorems axiomatized" is accurate.

## 6. Recommended fixes

1. **Rewrite `qsvt_theorem`'s docstring.** One sentence, no defence.
2. **Update QSVT's README and `AXIOM_ROADMAP.md`** to state plainly that the
   development does not prove QSVT.
3. **Consider renaming** `qsvt_theorem` → `qsvt_of_qsp_of_qubitization`. The
   name should carry the dependency, since names are what get skimmed.
4. **HHL needs no correctness fix.** Optionally wire `Approx.lean`'s `4/π²`
   bound into a stated approximate-HHL corollary, so the exact restriction is
   visible from the capstone rather than only from `henc`'s docstring.
