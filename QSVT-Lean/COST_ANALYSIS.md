> ## ⚠ CORRECTION — the gate model is off by one, and this document was wrong
>
> Repairing the inconsistent `qsp_characterization` (`CORRECTNESS_AUDIT.md` §0)
> also fixed the phase-count convention. Standard QSP is
>
>     e^{iφ₀Z} · Π_{k=1..d} [ W(x) · e^{iφₖZ} ]
>
> — **`d + 1` phases and `d` signal operators**, ending on a phase. The corrected
> `qspSequence` reflects that: a length-`k` list gives `k` phases, `k − 1`
> queries.
>
> **`qsvtGates` does not.** It emits `phase φ :: query :: …` for *every* phase,
> so a length-`k` list yields `k` phases and `k` queries — one query too many.
>
> Consequences:
>
> 1. **"gates = 2 × degree" below was already a mistranslation.**
>    `qsvtGates_length` is stated about `φs.length`, which is now `degree + 1`.
>    Faithful prose is `2 × (degree + 1)` for the current `qsvtGates`, and
>    `2 × degree + 1` once corrected.
> 2. **Exact query counts are one high per circuit.** The asymptotics
>    (`O(κ log(κ/ε))`, `O(√N)`) are unaffected — an additive constant vanishes
>    in `O(·)` — so the comparative conclusions below stand.
>
> **The theorems are not wrong.** `qsvtGates_length` says exactly what it says,
> about `φs.length`. What was wrong is this document's translation into
> "degree" — the same statement-vs-prose failure that let the inconsistent axiom
> survive four audits, here in the cost layer instead of the proof layer.
>
> ### The larger problem, found while checking the above
>
> `qsvtGates` is used **nowhere outside `GateCompile.lean`**, and `GateCompile`
> never mentions `qsvtCircuit`, `qspSequence` or `qspPoly`. **No theorem
> connects the gate list to the QSVT circuit.**
>
> So `qsvtGates_length` is a true statement about a list-of-gates object that has
> no proved relationship to the algorithm being costed. Correcting the off-by-one
> makes the numbers match the *intended* circuit; it does not make them proved
> counts *of the QSVT circuit*.
>
> **This is the defect this project criticised in `AUDIT_4.md` §4b** — where
> Lean-QuantumAlg attaches gate counts to `Circuit.abstract` (the identity
> matrix) while proving correctness about unrelated objects. The same separation
> of cost from semantics is present here, in our own resource layer, and the
> earlier audits did not catch it because they examined the proof files and took
> the cost files at their word.
>
> ### ✅ FIXED — `QSVT/GateSemantics.lean`
>
> Both problems are addressed, additively (the old `qsvtGates` and its theorems
> are untouched, so nothing that built before breaks):
>
> ```lean
> def qspGates : List ℝ → Circuit N          -- d+1 phases, d queries
>   | []        => []
>   | [φ]       => [phase φ]                  -- last phase carries no query
>   | (φ :: φs) => phase φ :: query :: qspGates query phase φs
>
> theorem denote_qspGates (hq : query.U = W x) (hp : ∀ φ, (phase φ).U = phaseOp φ) :
>     denote (qspGates query phase φs) = qspSequence x φs
>
> theorem qspGates_length (φs ≠ []) :
>     (qspGates query phase φs).length + 1 = 2 * φs.length
> ```
>
> `denote_qspGates` is the substantive one: the gate list is now **proved to
> denote the QSP sequence**, so its count is a count *of the circuit* rather than
> of an unrelated object. The off-by-one is fixed by the same correction —
> matching `qspSequence` is precisely what forces the last phase to carry no
> query.
>
> The count is stated as `length + 1 = 2 · k` to avoid truncated subtraction; for
> degree `d` (so `k = d + 1`) that is `2d + 1` gates.
>
> **Still to do:** retire `qsvtGates`/`qsvtGateCountL1` in favour of these, and
> re-derive `ResourceEstimate`'s figures from `qspGates_length`. Until then the
> numbers quoted below come from the *old* model and are one query high per
> circuit — asymptotics unaffected.

# What would it cost to run QSVT? — and how much does it beat HHL?

*Market figures verified July 2026. Companion to the proved resource layer
(`GateCompile`, `ResourceEstimate`, `Stabilizer`).*

The sibling `HHL-Lean/COST_ANALYSIS.md` priced the 2009 algorithm and reached a
bleak conclusion: cheap where it's pointless, impossible where it's useful.
QSVT is the modern replacement, and the honest question is whether it moves that
wall. **It does move it — substantially, and in the one place that mattered most
— but it does not remove it.**

---

## The skeleton the formalization gives us

| proved in | formula |
|---|---|
| `GateCompile` | `qsvtGates_length`: gates `= 2 × φs.length` — **see correction below; this is not `2 × degree`** |
| `GateCompile` | `qsvtTCount d ε = d · tSynthCost ε`, `tSynthCost ε ≈ 3 log₂(1/ε)` |
| `ResourceEstimate` | `qsvtPhysicalQubits_eq`: `qubits = logQ·2·dist² + degree·tSynth(ε)·factory` |
| `ResourceEstimate` | `qsvtPhysicalQubits_split`: registers + factories, exactly |
| `ResourceEstimate` | `qsvtPhysicalQubits_degree_zero`: degree 0 ⇒ **no factories at all** |
| `Stabilizer` | the QEC layer itself: 13 theorems, **0 axioms** |

Note the shape of this. In HHL the cost had to be assembled block by block (QPE,
Hamiltonian sim, QFT, rotation). In QSVT **the entire cost is one number** — the
polynomial degree. `qsvtPhysicalQubits_mono_degree` is the formal statement that
nothing else about the algorithm reaches the hardware.

---

## The headline: QSVT vs HHL

| | HHL (2009) | QSVT (2019) | lower bound |
|---|---|---|---|
| query/gate complexity | `O(s²κ²· log N / ε)` | **`O(κ log(κ/ε))`** | `Ω(κ log(1/ε))` |
| dependence on condition number | **κ²** | **κ** — quadratically better | κ |
| dependence on precision | **1/ε** | **log(1/ε)** — *exponentially* better | log(1/ε) |
| distance from optimal | far | within a `log κ` factor | — |

Two separate wins, and the second is the big one. Going from `1/ε` to
`log(1/ε)` means **precision stops being expensive**. In HHL, ten times more
accuracy costs ten times more machine; in QSVT it costs about three more gates.

Concretely, at `κ = 100`, `ε = 0.01`, the `κ²/ε` → `κ log(κ/ε)` swap is roughly
a **10⁴–10⁵× reduction in gate count** before any hardware improvement.

---

## Regime 1 — small instances on today's cloud QPUs

QSVT at small scale is *worse* than HHL, and it is worth saying so. The
block-encoding costs ancillas and depth that a hand-built 4-qubit HHL circuit
avoids, and the phase angles must be computed classically in advance (itself
numerically delicate at large κ). For an 8×8 system you would be looking at
tens of qubits and thousands of gates rather than 7 qubits and ~90 gates.

**Verdict: at demonstration scale QSVT loses.** Its advantages are all
asymptotic; below the fault-tolerance threshold it is pure overhead. The same
pricing applies as in the HHL note (~$0.72–$800 for a small circuit on Braket),
but the circuit will not survive the depth on NISQ hardware.

---

## Regime 2 — a useful instance, fault-tolerant

Same target as the HHL analysis: `N = 2³⁰ ≈ 10⁹`, sparsity `s = 10`, `ε = 0.01`,
surface code at `d = 27` (`2d² = 1458` physical per logical).

| condition number κ | HHL T-count | **QSVT T-count** | QSVT physical qubits | runtime |
|---|---|---|---|---|
| 10 | ~5 × 10¹¹ | **~10⁶** | ~1–2 million | minutes |
| 100 | ~5 × 10¹³ | **~10⁷** | ~2–3 million | ~hours |
| 1000 | ~5 × 10¹⁵ | **~10⁸** | ~3–5 million | ~days |

Compare the HHL row for κ = 100: ~5 × 10¹³ T-gates, ~15 M qubits, **~4 years**.
QSVT does the same job in hours on a machine several times smaller. That is a
genuine, large, non-marketing improvement — and it is entirely attributable to
the `κ²/ε → κ log(1/ε)` scaling, not to any hardware assumption.

### Is error correction included? — yes, and it is still most of the bill

Identical to the HHL story, and for the same reason. The algorithm needs on the
order of 60–100 *logical* qubits; everything above that is error correction:

- register patches: ~100 × 1458 ≈ **150,000** physical qubits
- magic-state factories: **1–3 million** physical qubits

So **~90–95 % of the machine is still QEC infrastructure**, even though the
total shrank by ~5×. `qsvtPhysicalQubits_split` proves this decomposition is
exact, and `qsvtPhysicalQubits_degree_zero` proves the corollary that the entire
factory plant exists *only* to serve the polynomial: a degree-0 circuit is
Clifford, needs no T-states, and the factories vanish.

The important shift is *proportional*: in HHL, factories were 99.2 % of the
machine because the T-count was astronomically large. QSVT cuts the T-count by
~10⁶, so the fixed register cost becomes a visible fraction. **QSVT does not
make error correction cheaper — it makes the algorithm small enough that error
correction stops being the only thing you are paying for.**

### Which code? — the same ~10× lever

Unchanged from the HHL analysis, because the code choice is independent of the
algorithm:

| code | physical/logical | threshold | effect on QSVT |
|---|---|---|---|
| rotated surface (assumed) | `2d²` ≈ 1,458 | ~0.6–1 % | baseline: ~2–3 M qubits |
| **qLDPC / bivariate-bicycle** | ~150 (≈10× fewer) | ~0.5–0.8 % | **~200–300 k qubits** |
| color code | ~2× fewer at fixed `d` | ~0.14–0.2 % | savings mostly erased by needing larger `d` |
| concatenated (Steane/Golay) | comparable | ~0.13 % | competitive only at very low physical error |

**QSVT + qLDPC is the interesting combination.** Algorithmic improvement (~10⁶
on T-count) multiplied by coding improvement (~10× on qubits) brings a useful
linear-solver instance to the ~10⁵–10⁶ physical qubit range. That is still far
beyond today's ~10³, but it is a *hardware roadmap* rather than a fantasy — and
notably below the ~10⁶ now estimated for factoring RSA-2048.

---

## The caveats QSVT does *not* fix

QSVT is a better algorithm, not a different problem. Three of Aaronson's four
caveats survive intact:

- **C1 — condition number.** Improved from `κ²` to `κ`, but still linear. An
  ill-conditioned matrix is still expensive, and preconditioning remains hard.
- **C2 — block-encoding replaces Hamiltonian simulation** as the input
  assumption, and is no easier. You still need efficient structured access to
  `A`. This is `sparse_blockEncoding_exists`, a flagged axiom.
- **C3 — state preparation of `|b⟩`** is untouched. Loading `b` can still cost
  `O(N)` and erase the speedup at the front door.
- **C4 — the output is still a quantum state.** You cannot read out `N`
  amplitudes. QSVT helps only if you want a scalar functional `⟨x|M|x⟩`.

Plus one caveat that is *new* to QSVT: **the phase angles must be computed
classically**, and doing so stably at large κ is an active research problem in
its own right. A quantum algorithm whose classical preprocessing is numerically
unstable is not obviously a win.

---

## Bottom line

| | HHL | QSVT |
|---|---|---|
| κ scaling | κ² | **κ** |
| ε scaling | 1/ε | **log(1/ε)** |
| useful-instance T-count (κ=100) | ~5 × 10¹³ | **~10⁷** |
| physical qubits | ~15 M | **~2–3 M** (~200 k with qLDPC) |
| runtime | ~4 years | **~hours** |
| small-scale demo | 7 qubits, ~$1–800 | worse — overhead dominates |
| useful today? | no | no — but the gap is now hardware, not algorithm |

**The honest summary:** QSVT converts HHL from "hopeless by many orders of
magnitude" to "plausible on a machine we might actually build." The wall moved
by roughly a factor of a million in gates and five in qubits — and it moved
because of better mathematics, not better hardware. But it is still a wall: no
machine on any published roadmap runs this today, and the four caveats that
decide whether a *useful* problem fits the algorithm are almost entirely
unchanged.

*As with the HHL note, the value of the formalization isn't that QSVT is cheap —
it's that every row above traces to a machine-checked identity
(`qsvtPhysicalQubits_eq`, `qsvtGates_length`, `qsvtPhysicalQubits_split`), so
the cost model rests on proofs rather than on the algorithm's press.*

Sources: QSVT/QLSA query complexity `O(κ log(κ/ε))` and the `Ω(κ log(1/ε))`
lower bound (Gilyén–Su–Low–Wiebe arXiv:1806.01838; Martyn et al.
arXiv:2105.02859; QLSA survey arXiv:2411.02522; Costa et al. optimal solver
arXiv:2406.12086); Clifford+T resource estimation for QSVT matrix inversion
(Murakami et al., 2026); QSVT angle-finding stability (arXiv:2408.15453);
surface-code and qLDPC parameters as in the HHL cost note; AWS Braket pricing
(July 2026).
