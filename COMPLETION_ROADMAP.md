# QSVT completion roadmap

*What "complete" actually costs, axiom by axiom. Estimates are deliberately
pessimistic — this project's estimates have been wrong optimistically six times.*

## The nine axioms

| # | axiom | blocks | needs | est. |
|---|---|---|---|---|
| 1 | `qsp_characterization` | `qsvt_theorem` | Fejér–Riesz-style completion + layer stripping | **~1500** |
| 2 | `qubitization_lifting` | `qsvt_theorem` | Jordan's lemma + SVD-indexed decomposition | **~1500** |
| 3 | `inverse_poly_exists` | matrix inversion | Chebyshev truncation error bounds (CKS) | ~600 |
| 4 | `jacobi_anger_poly` | Hamiltonian simulation | Bessel expansions + tail bounds | ~800 |
| 5 | `sparse_blockEncoding_exists` | block encodings | oracle model + construction | ~300 |
| 6 | `cliffordT_synthesis` | cost model | Solovay–Kitaev or Ross–Selinger (ℤ[ω]) | ~2000 |
| 7–9 | `logicalErrorRate`, `_nonneg`, `logical_error_suppressed` | cost model | surface-code threshold theorem | ~2000 |

**Total: order 10,000 lines**, several of which are unpublished-in-Lean results.
This is a multi-year program at one person's pace. Saying so is not pessimism —
arXiv:2605.16523 spent a paper on QEC alone, and Fejér–Riesz and Jordan's lemma
are both absent from Mathlib today.

## Three honest meanings of "complete"

**(A) Correctness-complete.** Discharge 1 and 2 — the only two that
`qsvt_theorem` depends on. After this, "QSVT is proved in Lean" is true without
qualification. Axioms 3–5 become *application* assumptions (which polynomial to
use), and 6–9 are cost-model only. **This is the meaningful milestone**, and the
one worth aiming at.

**(B) Algorithm-complete.** A–plus 3, 4, 5: every named algorithm derived, not
assumed. Adds ~1700 lines of approximation theory.

**(C) Fully complete.** Everything including gate synthesis and the surface-code
threshold. Each of 6–9 is its own research project and each has been done, or
partly done, elsewhere — the sane move is to *import* rather than reprove.

## Recommended path to (A)

### Stage 1 — `qsp_characterization` (already half-pinned)

Base cases `d = 0, 1` and the whole Chebyshev family are **done, zero axioms**.
Remaining:

1. **Degree helpers** (~40 lines) — `(C c * p).degree ≤ p.degree`,
   `(X * p).degree ≤ p.degree + 1`, `((1 - X^2) * p).degree ≤ p.degree + 2`.
   Prove standalone and `#check` before anything depends on them. *This is where
   the first attempt stalled; see `QSP_NECESSITY_PLAN.md`.*
2. **Necessity** (~200 lines) — the four-entry invariant induction.
3. **The completion lemma** (~600–1000 lines) — see below. **The hoped-for
   shortcut does not exist**; this step is Lukács' theorem.
4. **Layer stripping** (~500 lines) — the induction consuming 3.

### Stage 2 — `qubitization_lifting`

1. Jordan's lemma from Mathlib's spectral theorem (~400).
2. SVD-indexed direct sum for a block-encoded `A` (~600).
3. The circuit acts blockwise; combine (~400).

### Checked: the completion lemma is Lukács' theorem — no shortcut

*Recorded because the check was cheap and the wrong plan would have been
expensive.*

The conjecture was that `1 − P²` vanishes to even order at `±1`, so a
root-multiplicity argument would produce `Q` without spectral factorization.
**That reasoning is wrong.** `1 − p²` need not vanish at `±1` at all: at
`d = 0`, `p = 0` gives `1 − p² = 1`, and `1 = (1 − x²)Q²` has no polynomial
solution. The naive completion is *false*, not merely hard.

What makes the theorem true is that the axiom asks for `Re(qspPoly) = p`, not
equality — so `P` may be complex. At `d = 0, p = 0` the witness is
`P = e^{iπ/2} = i`: modulus one, real part zero. Writing `P = p + i·r` with `r`
real, the obligation becomes

    r² + (1 − x²) q² = 1 − p²

i.e. represent `1 − p²`, which is nonnegative on `[−1,1]` of even degree `≤ 2d`,
in that form. **This is Lukács' theorem** (even case): a polynomial nonnegative
on `[−1,1]` of degree `2m` equals `A² + (1−x²)B²` with `deg A ≤ m`,
`deg B ≤ m−1`. It is the interval analogue of Fejér–Riesz and equivalent to it
under `x = cos θ`.

Consequences for the plan:

- Estimate for step 3 **goes up**, to 600–1000 lines. It is not avoidable by
  cleverness at this level.
- The proof route is root manipulation over `ℂ` — factor, use nonnegativity to
  force even multiplicity for roots inside `(−1,1)`, pair conjugates. Mathlib
  has `Polynomial.roots` and splitting fields, so it is formalizable, but it is
  a project in its own right and would be **a genuine Mathlib contribution
  independent of QSVT**.
### Searched: nothing to build on — and that is the opportunity

| result | in Mathlib? |
|---|---|
| Fejér–Riesz | **no** — zero declarations matching "Fejer" |
| Lukács (nonneg on `[−1,1]` = `A² + (1−x²)B²`) | **no** |
| nonneg on `ℝ` = sum of two squares | **no** — zero `Polynomial` declarations matching "sq" + "nonneg" |

No Lean formalization of any of the three was found. Step 3 is therefore a
from-scratch build with no scaffolding.

**The stepping stone worth doing first.** The ℝ-line result — *a real polynomial
nonnegative on all of `ℝ` is a sum of two squares* — is strictly easier than
Lukács (factor over `ℂ`, pair conjugate roots, split into real and imaginary
parts; no interval bookkeeping, no `(1−x²)` factor) and is a genuine prerequisite
for it. It is also **absent from Mathlib**, has **no quantum content**, and is a
classical named result. Estimated ~300 lines.

**This is the one genuinely unoccupied space this project has found.** Every
other candidate contribution has been scooped — the `4/π²` bound by SQIR (2022),
Shor-in-Lean by QuAIR (2026), the failure-mode taxonomy by ICML (2026). A
Mathlib PR proving nonneg-implies-sum-of-squares, with Lukács to follow, is
wanted, uncontested, and useful far beyond QSVT.

Recommended re-ordering: **do the ℝ-line sum-of-squares result as a standalone
Mathlib contribution first.** It is the smallest useful unit, it is the
prerequisite for Lukács, and unlike the rest of Stage 1 it has value even if
QSVT is never completed.

### Ordering note

Stage 1 is strictly better to do first: it is further along, its base cases are
already theorems, and step 3 has a plausible shortcut that would materially
change the estimate. Stage 2 has no such shortcut and depends on Mathlib
infrastructure that may need building.

## ✅ DONE: nonneg ⟹ sum of two squares

```lean
theorem isSumSq_of_nonneg {p : ℝ[X]} (hp : ∀ x, 0 ≤ p.eval x) : IsSumSq p
theorem isSumSq_iff_nonneg {p : ℝ[X]} : IsSumSq p ↔ ∀ x, 0 ≤ p.eval x
```

`#print axioms` on every result in the chain: `[propext, Classical.choice,
Quot.sound]`. No QSVT axioms — self-contained classical mathematics.

Ten units, `QSVT/{SumSq, NonnegRoot, NonnegQuotient, PosQuad, Descent,
ExtractReal, ExtractComplex, NonnegSumSq}.lean` (+ `RealImagPart`, see note).

**Next: Lukács.** Nonnegativity on `[−1,1]` as `A² + (1−x²)B²`, which is the QSP
completion lemma.

*Step 1 done* (`QSVT/IntervalSumSq.lean`): the class `IsSumSqI`, closed under
multiplication by Brahmagupta twisted by `t = 1 − x²`,

    (A² + tB²)(C² + tD²) = (AC − tBD)² + t(AD + BC)²

(note the sign flip against the line case), plus squares, nonneg constants, the
weight itself, and nonnegativity on `[−1,1]`.

**Three ways Lukács is genuinely harder than the line case** — worth knowing
before starting the induction:

1. **Nonnegativity is only local.** `p ≥ 0` on `[−1,1]` says nothing off it, so
   the global-minimum argument that made `NonnegRoot` cheap does not apply to
   roots outside the interval. Interior roots still work (an interior minimum is
   still a minimum); roots outside need a different argument entirely.
2. **The endpoints are a separate case.** A simple root at `+1` is not
   representable alone — neither `1 − X` nor `1 + X` is in the class — but the
   *pair* is, since `1 − X² = 0² + (1−X²)·1²` (`isSumSqI_wt`). So endpoint roots
   must be matched up, and odd multiplicity at one endpoint forces odd
   multiplicity at the other.
3. **`IsSumSq → IsSumSqI` is not free.** It is true, but only as a consequence
   of Lukács — there is no uniform witness. See the comment in
   `IntervalSumSq.lean`; a plausible-looking one-line proof of it is false.

### Checked: the exterior-root case does NOT decompose — Fejér–Riesz is required

*Worked out before writing more units, and it changes what the remaining work
is.*

The pattern that carried the line case was: peel off a factor that is
**obviously** in the representation class, recurse on the quotient. That worked
because the factors were free — `(X−r)²` is a square, `posQuad` is a completed
square.

**It fails for roots outside `[−1,1]`.** A root at `s > 1` makes `(X − s)`
negative on the interval, so the factor to extract is `(s − X)`. Is that in
`IsSumSqI`? Yes — but solving `2 − X = (αX + β)² + (1−X²)γ²` gives
`α² = γ²`, `2αβ = −1`, `β² + γ² = 2`, hence `4u² − 8u + 1 = 0` for `u = α²`, so
`u = 1 + √3/2`. Irrational, with no closed form in the root.

So the factor one would extract is **exactly as hard as the theorem**. There is
no free witness, and therefore no extraction-and-recurse route.

**Consequence.** The remaining ~2/3 of Lukács is not more units of the kind
already written. It needs Fejér–Riesz proper — or the `x = cos θ` substitution:
turn `p` into a nonnegative trigonometric polynomial, factor as `|g(e^{iθ})|²`
on the circle, unwind. Estimate unchanged at 600–1000 lines, but the shape is
now known: one hard theorem, not a decomposition.

**What is genuinely done for Lukács:**

| branch | status |
|---|---|
| interior roots | **complete** — `IntervalRoot` + `IntervalQuotient` + `isSumSqI_sq` + `IsSumSqI.mul` |
| endpoint roots | divisibility only (`wt_dvd_of_isRoot_endpoints`); the **parity** argument is not done |
| exterior roots | **blocked on Fejér–Riesz** (above) |
| induction | not started |

Do not continue writing small units against this. The next productive step is
Fejér–Riesz on the circle, or a decision to leave Lukács and take the QSP
completion lemma as a flagged axiom while shipping
`isSumSq_of_nonneg` — which is complete, uncontested, and useful on its own.

### FOUND: Fejér–Riesz is already formalized in Lean 4

**[FourierBochnerLean](https://github.com/RoyGBivens137/Foundations)** — Mullaghy
& Romaelle, Apache 2.0, Lean `v4.28.0-rc1`, ~20,350 lines.

Verified from the source, not the README:

| check | result |
|---|---|
| `sorry` | **0** (two greps hit prose in comments only) |
| `axiom` | **0** |
| `native_decide` / `unsafe` / `opaque` / `implemented_by` / `partial def` | **0** |
| license | Apache 2.0 |

```lean
theorem fejer_riesz_analytic (R : TrigPolyℤ)
    (hR_real : ∀ θ : 𝕋, (R.toCircle θ).im = 0)
    (hR_nonneg : ∀ θ : 𝕋, 0 ≤ (R.toCircle θ).re) :
    ∃ (P : TrigPolyℤ), (∀ k ∈ P.support, 0 ≤ k) ∧ R = TrigPolyℤ.normSq P
```

`TrigPolyℤ := Finsupp ℤ ℂ`; `normSq P` is the autocorrelation
`k ↦ Σₙ conj(P n) · P (n+k)`. No cosine/interval bridge exists in their library —
that part is ours.

### The bridge is harder than first estimated — a real gap, not just plumbing

Substituting `x = cos θ`, `s = sin θ`, and `z^k = T_k(x) + i·s·U_{k−1}(x)`, an
analytic `P = Σ cₖ zᵏ` with `cₖ = aₖ + i bₖ` gives

    P    = (A − sB) + i(C + sD)
           A = Σaₖ T_k,  B = Σbₖ U_{k−1},  C = Σbₖ T_k,  D = Σaₖ U_{k−1}
    |P|² = [A² + C² + (1−x²)(B² + D²)] + 2s[CD − AB]

The `s`-linear part vanishes since `|P|²` is even in `θ`, leaving

    p(x) = A² + C² + (1−x²)(B² + D²)

**which is not the Lukács form.** A sum of two norm forms need not be a norm
form — `IsSumSqI.mul` closes products, not sums.

**The fix, and the remaining obstruction.** If `P` has *real* coefficients then
`bₖ = 0`, so `C = 0` and `|P|² = A² + (1−x²)D²` — Lukács exactly. For a real
cosine polynomial `R` such a `P` exists classically (roots pair as `{ρ, 1/ρ̄}`
and under conjugation; choose those inside the disc, closed under conjugation).

But `fejer_riesz_analytic` returns `∃ P` with **no reality claim**. So the
bridge needs one of:

1. a real-coefficient strengthening of their theorem — means working inside
   their ~10k-line `FejerRiesz.lean`;
2. an independent argument producing a real factorisation from an arbitrary one;
3. ~~a combination identity turning `A² + C² + t(B² + D²)` into `E² + tF²`~~
   — **TRIED, CIRCULAR, ELIMINATED** (see below).

#### Option 3 is circular — do not retry it

Over `ℝ(x)` the constraint `AB = CD` gives `A = λC`, `D = λB`, hence

    A² + C² + t(B² + D²) = (1 + λ²)(C² + tB²) = (1 + λ²) · N(C + B√(−t))

Norms are multiplicative, so the expression is a norm **iff `1 + λ²` is one**.
With `λ = P/Q` that asks whether `P² + Q²` has the form `E² + (1−x²)F²` — and a
sum of two squares is nonnegative on `[−1,1]`, so that question *is* Lukács.
The identity is equivalent to the theorem it was supposed to prove.

#### Option 2 is the live route, and reduces to one lemma

Let `P̃` be `P` with conjugated coefficients (`P̃(z) = conj(P(conj z))`). Since
`R` is even,

    |P̃(e^{iθ})|² = |P(e^{−iθ})|² = R(−θ) = R(θ)

so `P̃` also factors `R`. **If the Fejér–Riesz factor is unique up to a
unimodular constant**, then `P̃ = ωP`, and `P' := ω^{1/2}P` satisfies `P̃' = P'`
— i.e. `P'` has real coefficients. Then `C = 0` in the decomposition and

    p(x) = A² + (1 − x²)D²

which is Lukács exactly.

**…but uniqueness is FALSE. Counterexample, `|a| < 1`:**

    P₁ = z − a        P₂ = 1 − āz

On `|z| = 1` (so `z̄ = 1/z`) both give `1 − āz − az̄ + |a|²`. Both are analytic
(non-negative support). They are not unimodular multiples — their roots are `a`
and `1/ā`. **Option 2 is dead.**

#### A near miss worth recording: the squaring trick

Reflection `P ↦ P̃` is a multiplicative involution, and `normSq` is
multiplicative (`|PQ|² = |P|²|Q|²` pointwise). Hence `P·P̃` is *real*, and

    R² = normSq (P · P̃),   P · P̃ real

so **`p²` is in Lukács form, for free, from their theorem.** But the QSP
completion needs the form for `1 − p²` itself, not its square. Near miss.

#### Status: all three abstract routes are closed

| route | verdict |
|---|---|
| 3 — combination identity | **circular** (equivalent to Lukács) |
| 2 — factor uniqueness | **false** (counterexample above) |
| squaring trick | **insufficient** (gives `p²`, need `p`) |
| 1 — real-coefficient Fejér–Riesz | **the only route left** |

Option 1 needs the root-grouping construction: pair roots under `z ↦ 1/z̄` and
under conjugation, then select a conjugation-closed set inside the disc. That is
*inside* their proof, not on top of it — so it means either contributing a real
variant to `FourierBochnerLean`, or reproving that portion.

**Honest reassessment.** Importing `fejer_riesz` does not, by itself, unblock
Lukács. The analytic factorisation is the hard analytic content, but the
*reality* of the factor is a separate structural fact that their statement does
not expose, and three attempts to recover it from outside have failed for
distinct reasons. Budget the bridge as engaging with their construction, not as
a wrapper over it.

#### Good news: their construction is explicit root selection

Read from `FejerRiesz.lean`:

| lemma (all `private`) | role |
|---|---|
| `fejer_riesz_root_factorization` (9571) | factors `Q` through its root multiset |
| `nonzero_roots_self_paired` (9427) | **roots already paired under `α ↦ 1/ᾱ`** |
| `circle_factor_reflect`, `multiset_prod_circle_reflect` | reflection machinery |
| `polynomial_fejer_riesz_factor` (10016) | assembles `P` from a selected multiset |

This is *not* an abstract analytic argument. It is a root-multiset construction
with the circle-reflection pairing already proved. A real-coefficient variant
needs one further closure — for real `R` the roots are also closed under
**conjugation**, and the selection can be made conjugation-closed — which
*extends* `nonzero_roots_self_paired` rather than replacing it.

**Revised estimate: 200–400 lines on top of their machinery**, not a reproof.

**Practical catch: everything listed is `private`**, hence invisible downstream.
The work must happen inside `FejerRiesz.lean` — as a PR to
`FourierBochnerLean` — or by vendoring that module. It cannot be layered on from
a dependent project.

**Therefore the realistic route to Lukács is collaborative, not solo:** propose a
`fejer_riesz_real` variant upstream (real `R` ⟹ real `P`), which is a natural
strengthening they may want anyway, and build the interval bridge on top of it.

---

## Alternative, now underway: prove real Fejér–Riesz ourselves

Their 533 KB is largely *their route* — profinite lattices, spiral sampling,
discrete winding numbers, the argument principle. The classical proof needs none
of it, and proving the **real** case directly solves our problem without
requiring an upstream change.

Classical outline:

1. `Q(z) = z^N · R(z)`, degree `≤ 2N`, coefficients conjugate-symmetric about `N`.
2. `Q` self-inversive ⟹ roots pair as `{α, 1/ᾱ}`.
3. Roots on `|z| = 1` have **even** multiplicity, because `R ≥ 0` there makes a
   zero a minimum.
4. Select one root per off-circle pair, half of each circle root,
   conjugation-closed. Build `P`.
5. Verify `|P|² = R`.

### Done (`QSVT/SelfInversive.lean`, `QSVT/ConjRoots.lean`)

| step | result |
|---|---|
| 1–2 | `SelfInversive`, `eval_selfInversive` : `Q(z) = z^{2N}·conj(Q(1/z̄))` |
| 2 | `isRoot_inv_conj` : the pairing `α ↦ 1/ᾱ` |
| 3 (reality half) | `eval_eq_pow_mul_conj_of_norm_one`, `conj_eval_div_pow_of_norm_one` — on `‖z‖ = 1` the equation collapses to `Q(z) = z^{2N}·conj(Q z)`, i.e. **`Q(z)/z^N` is real**. This is `fejer_riesz`'s `hR_real`, derived rather than assumed. Pure algebra — no `θ`-parametrisation. |
| 4 (partial) | `isRoot_map_conj`, `norm_conj_eq`, `conj_comm_reflect` — conjugation closure and its compatibility with the reflection |
| tool | `QSVT/MinArg.lean` — the "zero of a non-negative function is a critical point" argument, factored out after being written inline three times. Ready for the even-multiplicity step. |

Both files are pure `ℂ[X]` / Mathlib — no trig-polynomial type, no quantum
content — so they transplant, including upstream.

**Why the pairing matters beyond bookkeeping:** off the unit circle a root and
its partner lie strictly inside and strictly outside, so "choose the inside one"
is well defined. That is precisely the structure missing in `x`-coordinates,
where exterior roots blocked the extraction argument (§ above).

### Next: step 3, and it is a change of kind

Steps 1–2 were coefficient algebra, self-contained. Step 3 needs the `R ↔ Q`
correspondence **as a function of `θ`**, then differentiation on the circle to
run the minimum argument. Concretely, set up:

- `Rfun : ℝ → ℝ`, `Rfun θ = (R.toCircle θ).re` (or an equivalent real form);
- the bridge `Q.eval (exp (iθ)) = exp (i·N·θ) · Rfun θ`;
- `Rfun ≥ 0` and `Rfun θ₀ = 0` ⟹ `θ₀` is a global min ⟹ `deriv Rfun θ₀ = 0`;
- transfer that to `Q.derivative.eval (exp (iθ₀)) = 0`, hence
  `rootMultiplicity ≥ 2` via `lt_rootMultiplicity_of_isRoot_iterate_derivative`.

The final two bullets are **the same argument as `NonnegRoot` and
`IntervalRoot`**, in a third coordinate system — expect them to transfer
quickly. The cost is the first two bullets, the `θ`-parametrised bridge.

Do that as its own unit, standalone, before anything depends on it.

**Revised estimate for the bridge: 400–700 lines**, up from 200–400, and it
contains a genuine mathematical step rather than only plumbing.

### Also: toolchain gap

They are on `v4.28.0-rc1` with unpinned Mathlib; QSVT-Lean is on `v4.15.0`.
Depending on this means moving QSVT-Lean forward or vendoring. Given what the
v4.15 → v4.31 port cost in this project, budget for it explicitly.

### Note: `RealImagPart` may be back on the critical path

It was written off as unused once the Brahmagupta route avoided the `p = |g|²`
factorisation. The bridge above is exactly a real/imaginary split of a complex
polynomial, so `reP`/`imP` and `normSq_eval` may be directly reusable.

## Progress detail: the Mathlib contribution (nonneg ⟹ sum of two squares)

Five green units, no `sorry`:

| unit | file | result |
|---|---|---|
| 1a | `RealImagPart` | `coeff_reP`, degree bounds |
| 1b | `RealImagPart` | `eval_reP`, `normSq_eval` |
| 2 | `SumSq` | `IsSumSq`, Brahmagupta closure, completed squares, `eval_nonneg` |
| 3a | `NonnegRoot` | a real root of a nonneg polynomial is a **double** root |
| 3b | `NonnegQuotient` | dividing out `(X−r)²` preserves `≥ 0` |
| 3c-i | `PosQuad` | positive-definite quadratic: positivity, `IsSumSq`, quotient, monic, degree |

**Two things learned that changed the shape of the proof.**

*The double root comes free.* No parity-of-multiplicity argument is needed: if
`p ≥ 0` and `p r = 0` then `r` is a **global** minimum, so `IsLocalMin` holds by
`Eventually.of_forall` with no neighbourhood reasoning, the derivative vanishes,
and `rootMultiplicity ≥ 2` follows. This was expected to be the hard step and
was the easiest.

*The harder-looking branch is the easier one.* Cancelling `(X−r)²` needs a
continuity argument, because the factor vanishes exactly where the information
is missing. Cancelling a positive-definite quadratic needs none — it is nowhere
zero, so the cancellation is pointwise.

### Remaining: 3c-ii and assembly

1. **`map_posQuad`**: `(posQuad z.re (z.im^2)).map (algebraMap ℝ ℂ)
   = (X − C z) * (X − C (conj z))`. Both sides expand to
   `X² − C(2 re z)·X + C(normSq z)`; the inputs are `Complex.add_conj`
   (`z + conj z = 2 re z`) and `Complex.mul_conj` (`z * conj z = normSq z`).
2. **Distinct roots divide**: `z ≠ conj z` (true iff `im z ≠ 0`, i.e. iff `p`
   has no real root there), both roots of `p.map`, so the product divides
   `p.map`. Then `Polynomial.map_dvd_map (algebraMap ℝ ℂ) injective
   (posQuad_monic ..)` descends it to `posQuad ∣ p`. Monicity is already proved.
3. **The induction**: strong induction on `natDegree p`. Degree 0 gives a
   nonneg constant (`isSumSq_C`). Otherwise either a real root exists — extract
   `(X−r)²` via 3a, quotient nonneg via 3b — or none does, in which case take a
   complex root and extract `posQuad` via 3c-ii, quotient nonneg via 3c-i.
   Recombine with `IsSumSq.mul`.

### Note: `RealImagPart` is probably not on the critical path

The Brahmagupta route extracts *real* quadratic factors directly and never needs
the global `p = |g|²` factorisation, so `normSq_eval` looks likely to go unused
by this proof. It remains a correct, self-contained result worth offering to
Mathlib on its own (`re_finset_sum`/`im_finset_sum` also appear to be missing
under those names) — but it should not be described as a dependency of the
sum-of-squares theorem unless assembly turns out to need it.

## Standing rules for this program

- **No `sorry` in the tree, ever.** A partial attempt gets deleted and its
  derivation recorded as a plan (as `QSP_NECESSITY_PLAN.md` was).
- **Prove helpers standalone first**, before the theorem that needs them.
  Both stalls so far were in supporting API, not in the mathematics.
- **Re-check prior art at each stage boundary.** Fejér–Riesz or Jordan's lemma
  may land in Mathlib meanwhile; either would remove hundreds of lines.
- **`#print axioms` after each discharge**, to confirm the boundary actually
  moved rather than relocated.
