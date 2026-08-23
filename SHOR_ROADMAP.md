# What it would take to verify Shor

*Written after finishing the IQFT half of QPE. Verdict first, evidence after.
Mathlib claims below were checked by reading Mathlib source, not recalled — each
is marked ✅ verified or ❓ unchecked.*

---

## Verdict

**Our QPE proof does not transfer to Shor.** The infrastructure does; the theorem
does not. The reason is specific and worth stating precisely, because it is easy
to assume the hard part is done when it is not.

Shor needs **approximate** phase estimation. We proved **exact** phase estimation.
These are different theorems with different proofs.

---

## The blocker, precisely

`phaseReg_eq_omegaForm` — the load-bearing step of our QPE proof — depends on the
`QPEData` field

```lean
henc : ∀ j, ((enc j).val : ℝ) = lambdaTilde (spectral.eigenvalue j) t n
```

which says `λ̃ⱼ = 2ⁿφⱼ` **exactly**, i.e. the eigenphase is exactly `k/2ⁿ` for an
integer `k`. That is what turns `e^{2πiφⱼk}` into an integer power `ω^{λ̃ⱼk}` and
lets `rootOfUnity_orthogonality` fire.

In Shor the phase is `s/r`, where `r` is the multiplicative order being searched
for. **`r` does not divide `2ⁿ` in general** — if it did, the problem would
already be solved. So the phase is *not* exactly representable and `henc` is
simply false in the Shor setting.

What changes mathematically:

| | exact QPE (what we proved) | approximate QPE (what Shor needs) |
|---|---|---|
| the sum | `∑ₖ ω^{k(l−j)} = N·δⱼₗ` | `∑ₖ e^{2πikδ}`, `δ ≠ 0` small |
| the tool | `geom_sum_eq` + `ζ^N = 1` → **exact cancellation** | Dirichlet kernel → **a bound** |
| the result | output `= |λ̃ⱼ⟩` | `P(nearest integer) ≥ 4/π²` |
| the character | an identity | an inequality + a probability |

`rootOfUnity_orthogonality` gives exact cancellation. Shor needs
`|sin(π2ⁿδ)/sin(πδ)|²` bounded below. The closed form `(ζ^N−1)/(ζ−1)` is common
to both — that groundwork is reusable — but everything after it is new.

**Consequence for the current paper:** our exact-encoding assumption is also
unrealistic for HHL. Real HHL has the same approximation error. So approximate
QPE is not a Shor detour; it is the honest version of what we already claim.

---

## What transfers

Reusable as-is, no changes:

- **`kronGate`, `applyGate_kronGate`, `kronGate_unitary`** — tensor gates acting
  factorwise. Essential for Shor and not available anywhere else.
- **`CircuitSem`** — `Implements`, `dagger`, `append`, `denote_unitary`.
- **Measurement layer** — `basisProj`, Born rule, collapse.
- **`iqftMatrix`, `iqft_unitary`, `qft_unitary`, `omega`, `omega_pow_card`** —
  the IQFT is literally the same operator in Shor.
- **The `Complex.exp_eq_one_iff` argument** inside `rootOfUnity_orthogonality` —
  reusable when identifying when a root of unity equals 1.

Does **not** transfer: `phaseReg_eq_omegaForm`, `iqft_maps_phaseReg`,
`iqftLayer_maps_psi3`, `iqftCircuit_spec`. All are conditioned on exact encoding.

Rough share of Shor already in place: **the plumbing, not the mathematics.**

---

## What must be built

### A. Modular arithmetic layer — 🟡 **EIGENANALYSIS PROVED**, instance remains

**Key design insight, and it made this section much cheaper than budgeted:
Shor's eigenvector structure has nothing to do with arithmetic.** The states
`|uₛ⟩` are eigenvectors because `y ↦ ay` is *a permutation with a period-`r`
orbit*; modular arithmetic only enters in exhibiting that orbit. So it is proved
once, generically, in `HHL/PermGate.lean` — all axiom-free:

| result | statement |
|---|---|
| `permMatrix` | `P_σ` with `(P_σ)_{ij} = [i = σ j]` |
| `permMatrix_ket` | `P_σ\|k⟩ = \|σ k⟩` |
| `permMatrix_unitary` | via `P_σP_τ = P_{στ}` and `(P_σ)ᴴ = P_{σ⁻¹}` |
| `pow_orbit_mod` | along an orbit the exponent matters only mod `r` |
| **`permMatrix_orbitState`** | **`P_σ\|uₛ⟩ = ω_r^s\|uₛ⟩`** |
| **`sum_orbitState`** | **`(1/√r) Σₛ\|uₛ⟩ = \|x₀⟩`** |

`permMatrix_orbitState` is a cyclic reindexing. It turns on the wrap-around at
`k = r−1`, where `σ^r x₀ = x₀` closes the orbit and `ω_r^r = 1` closes the phase
— *that* is why the period `r` appears in the eigenvalue and is therefore
measurable.

`sum_orbitState` is the reason Shor works at all: the `|uₛ⟩` depend on the
unknown `r` and cannot be prepared, but their uniform superposition is the free
state `|x₀⟩`. It reduces to `rootOfUnity_orthogonality` — the theorem proved
earlier for *exact* QPE, reused verbatim.

**Still to do for A:** the modular instance itself —
`mulPerm a : Equiv.Perm (Fin N)` from `y ↦ ay mod N` for `gcd(a,N) = 1`, and the
orbit fact `(mulPerm a)^(orderOf a) 1 = 1`. This is `ZMod`/`Fin` transport plus
`orderOf`, all of which Mathlib has (✅ verified: `ZMod`, `orderOf`,
`orderOf_dvd_iff_pow_eq_one`). It is bookkeeping, not new mathematics — but it is
not done, and until it is, nothing in this section mentions factoring.

### B. Approximate QPE — 🟡 **CORE PROVED**, bridge to the quantum layer remains

**Done — `HHL/Approx.lean`, all axiom-free:**

| result | statement |
|---|---|
| `normSq_exp_sub_one` | `\|e^{iθ}−1\|² = 4sin²(θ/2)` — the chord identity; **not in Mathlib** |
| `stepPhase_ne_one` | `e^{2πiδ} ≠ 1` for `0 < \|δ\| < 1` |
| `normSq_dirichletSum` | `\|Σ_{k<N} e^{2πikδ}\|² = sin²(πNδ)/sin²(πδ)` |
| **`four_div_pi_sq_le_prob`** | **`\|δ\| ≤ 1/(2N) ⟹ \|Σ\|²/N² ≥ 4/π²`** |

The two bounds meet exactly: Jordan (`Real.mul_le_sin`) gives
`sin²(πNδ) ≥ 4N²δ²`, and `Real.sin_sq_le_sq` gives `sin²(πδ) ≤ π²δ²`, so the
ratio is `4N²δ²/(π²δ²N²) = 4/π²` — every `N` and `δ` cancels, which is why the
constant is absolute.

Everything is stated in **squared** magnitudes, since probability is squared
amplitude. No `Real.sqrt` appears anywhere in the development.

**Bridge to the circuit — also done:**

| result | statement |
|---|---|
| `phaseState N φ` | the clock at an **arbitrary** phase; no `henc` |
| `iqft_amplitude` | `applyGate (iqftMatrix N) (phaseState N φ) y = (1/N)·dirichletSum N (φ − y/N)` |
| `exists_int_near` | `∃ j : ℤ, \|φ − j/N\| ≤ 1/(2N)` — take `j = round(Nφ)` |

`iqft_amplitude` is the approximate analogue of `iqft_extracts_phase`: same
structure, but nothing collapses to a delta. The physical detuning `δ` appears
via `omega_mul_stepPhase`, where the IQFT's `ω^{−ym}` and the loaded `e^{2πiφm}`
merge into `e^{2πim(φ−y/N)}`.

**The headline statement — done:**

```lean
theorem exists_outcome_prob_ge (N : ℕ) (hN : 0 < N) (φ : ℝ) :
    ∃ y : Fin N, 4 / Real.pi ^ 2 ≤ ‖applyGate (iqftMatrix N) (phaseState N φ) y‖ ^ 2
```

**For every phase `φ` there is a measurement outcome whose Born probability is at
least `4/π²`.** No hypothesis on `φ` at all — in particular it need not be a
dyadic rational, which is exactly what `PhaseEstimation.lean` cannot reach.
The outcome is `round(Nφ) mod N`; the `mod` is sound because
`dirichletSum_int_add` shows the interference sum sees the detuning only modulo
1 (`e^{2πi} = 1`).

**Section B is complete.** Remaining items are elsewhere in the plan:

- **Probability of a *set* of outcomes** in the measurement layer — needed if the
  statement is to quantify over several near-optimal `y` rather than exhibit one.
- **Multi-shot amplification**: `1 − (1 − 4/π²)^r → 1`. Elementary once the above
  exists.

Neither blocks C or D; both are packaging rather than new mathematics.

### C. Continued-fraction post-processing — ✅ **DONE**

```lean
theorem eq_convergent_of_near {ξ : ℝ} {q : ℚ} {N : ℕ} (hN : 0 < N)
    (hden : ((q.den : ℝ)) ^ 2 < N) (happ : |ξ - (q : ℝ)| ≤ 1 / (2 * N)) :
    ∃ k, q = ξ.convergent k
```

Legendre's theorem itself is Mathlib's `Real.exists_rat_eq_convergent`; the only
work was converting the measurement bound `1/(2N)` into Legendre's `1/(2·den²)`,
which needs exactly `r² < N`.

**That hypothesis is the reason Shor uses `2n` clock qubits** for an `n`-bit
modulus: one needs `N = 2^{2n} > r²`. It is not a technicality — it is what makes
`s/r` the *unique* fraction that close to `y/N`, hence recoverable.

### D. Classical reduction, order → factor — ✅ **DONE** (except the ≥ 1/2 bound)

```lean
theorem nontrivial_factor {N : ℕ} (hN : 1 < N) {x : ℤ}
    (hsq : (N:ℤ) ∣ x^2 - 1) (h1 : ¬((N:ℤ) ∣ x - 1)) (h2 : ¬((N:ℤ) ∣ x + 1)) :
    1 < Int.gcd (x - 1) (N:ℤ) ∧ Int.gcd (x - 1) (N:ℤ) < N

theorem factor_of_even_order {N : ℕ} (hN : 1 < N) {a : ℤ} {r : ℕ}
    (hord : (N:ℤ) ∣ a^r - 1) (heven : 2 ∣ r) (h1 : …) (h2 : …) : …
```

`N ∣ (x−1)(x+1)` while dividing neither factor, so the gcd can be neither `1`
(coprimality would force `N ∣ x+1`) nor `N` (that would give `N ∣ x−1`).

⚠ **Not proved: the probability bound.** `h1` and `h2` are the conditions that
hold with probability `≥ 1/2` over a uniformly random `a`; that is a separate
group-theoretic result (CRT plus the structure of `(ℤ/Nℤ)*`) and is **assumed as
a hypothesis, not derived**. So what is proved is "the good case factors `N`",
not "a random `a` factors `N` with probability ≥ 1/2".

### E. Modular exponentiation as a circuit — *very hard*

Controlled-`U_a^{2^j}` decomposed into gates. This dominates Shor's real cost and
is the hardest part to verify at gate level. SQIR did it. We have
`qft_exact_synthesis` still open, which is a strictly easier instance of the same
kind of problem — a fair warning about the scale here.

---

## Honest scale

Verified Shor exists: **SQIR/VOQC in Coq, published in PNAS**, by a research
group over multiple years. Nothing transfers mechanically to Lean.

Ordering by tractability, our position is:

| component | state |
|---|---|
| A. modular arithmetic | 🟡 **eigenanalysis proved generically**; modular instance remains |
| B. approximate QPE | ✅ **DONE** — amplitude, `4/π²` bound, wrap-around, all axiom-free |
| C. continued fractions | ✅ **DONE** |
| D. order → factor | ✅ **DONE** for the good case; the `≥ 1/2` probability bound is assumed |
| E. modexp circuit | ❌ not started; hardest; cf. still-open `qft_exact_synthesis` |

### The chain, assembled — `HHL/ShorChain.lean`

```lean
theorem order_recovered {N : ℕ} (hN : 0 < N) (q : ℚ)
    (hq0 : 0 ≤ (q:ℝ)) (hq1 : (q:ℝ) ≤ 1 - 1/(q.den:ℝ)) (hden : (q.den:ℝ)^2 < N) :
    ∃ (y : Fin N) (k : ℕ),
      4 / Real.pi^2 ≤ ‖applyGate (iqftMatrix N) (phaseState N (q:ℝ)) y‖^2
        ∧ q = ((y.val : ℝ)/N).convergent k
```

**One outcome `y` that is both likely and sufficient.** Measuring QPE on
eigenphase `q = s/r` yields, with probability ≥ `4/π²`, a value from which the
classical continued-fraction algorithm returns `q` — hence `r = q.den` — exactly.

**Assembly found three real defects**, which is the argument for doing it:

1. `exists_outcome_prob_ge` exposed only the *probability*, not which grid point
   was hit, so it could not feed Legendre. The information existed in the proof
   and was discarded by the statement. → strengthened to `exists_outcome_near`.
2. `nontrivial_factor` proved `1 < d < N` but **never that `d ∣ N`** — a
   factoring theorem missing its divisibility claim. → added.
3. The **wrap-around**: the interference sum only sees the detuning modulo 1,
   while Legendre needs `|y/N − s/r|` directly. → `shift_eq_zero`, which shows
   the shift vanishes precisely under Shor's own hypotheses (`s/r ≤ 1 − 1/r`,
   `y/N ≤ 1 − 1/N`, `r² < N`). This is a genuine physical constraint: a phase
   sitting at the wrap point would be ambiguous.

Each looked fine in isolation. None survived being connected.

---

**What this does and does not amount to.** Four of five components have their
mathematical content proved, axiom-free, and they now compose. But there is
**still no end-to-end Shor theorem**, and three things block one:

1. the modular instance (`mulPerm`, `orderOf`) closing A — so nothing yet says
   the phase `q` *is* `s/r` for the order of `a` mod `M`;
2. the `≥ 1/2` probability bound in D, currently a hypothesis;
3. **E — modular exponentiation as an actual circuit**, the dominant cost and
   the part SQIR spent years on.

Anyone reading "we formalized Shor" from this repo would be misreading it. The
accurate claim is: *quantum order-finding — the `4/π²` bound, its continued
-fraction post-processing, and the reduction to factoring — is verified in Lean 4
against an abstract oracle; the oracle's implementation is not.*

A realistic reading: **A + B + C + D is a substantial but finite project** —
"verified order-finding, given a modular-exponentiation oracle." **E is what makes
it Shor end-to-end**, and it is the part most likely to consume years.

**A defensible intermediate claim exists**: *verified quantum order-finding
relative to an oracle*, with the oracle's gate-level implementation assumed and
clearly labelled. That is honest, it is a real theorem, and it is reachable.

---

## Recommended next step

**Approximate QPE (B).** The reasoning:

1. It is required for Shor and is on the critical path.
2. It **fixes a weakness in the work we already have** — `henc` assumes exact
   encoding, which is unrealistic for HHL too. Proving the approximate version
   strengthens the current paper independently of whether Shor is ever finished.
3. It is self-contained: a bound on a geometric sum plus a probability statement.
4. Both required Mathlib inequalities have been **verified to exist**.
5. It reuses `omega`, `geom_sum_eq`, and the measurement layer we built.

Every other item is either downstream of it or independent of the quantum content.

### Smaller bounded items that finish HHL first

If the preference is to close the current artifact before opening Shor:

- **`H^⊗n|0…0⟩ = uniformSuperposition n`** — now tractable via `kronGate`; also
  corrects the false status claim recorded in `AXIOM_ROADMAP.md`.
- **Restate `kickbackCircuit_spec` per-branch**, mirroring `qpeCircuit_branch`.
- **Merge `qpeCircuit` with `qpeLayers`**, eliminating the duplication that
  produced failure mode #6.

Together these would leave `HHL_correct` resting on **one** physical assumption:
phase kickback on a single eigenvector.
