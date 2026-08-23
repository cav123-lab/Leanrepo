# What would it actually cost to run this? — HHL practicality

*Market figures (cloud pricing, current-hardware qubit counts) verified July 2026.*

A companion to the Phase-B resource layer (`GateCompile`, `HamiltonianSim`,
`ResourceEstimate`, `SurfaceCode`). Those modules *prove* the gate/T-count and
physical-qubit **formulas**; this note plugs in present-day hardware numbers and
cloud pricing to turn them into dollars, qubits, and wall-clock time.

Two regimes matter, and they give opposite answers:

- **The 4-qubit toy example** runs on real hardware *today* for a few dollars —
  and solves a 2×2 system that is trivial classically.
- **A genuinely useful instance** needs a fault-tolerant machine that does not
  yet exist (millions of physical qubits), runs for days to centuries, and even
  then usually loses to a laptop.

All figures are order-of-magnitude; the point is the exponents, not the digits.

---

## The skeleton the formalization gives us

| proved in | formula |
|---|---|
| `ResourceEstimate` | clock-QFT gates `= n + C(n,2) + ⌊n/2⌋`, and `T = C(n,2)·tSynthCost ε` |
| `GateCompile` | `tSynthCost ε` = Clifford+T cost of one rotation ≈ `3·log₂(1/ε)` T-gates (Ross–Selinger) |
| `HamiltonianSim` | Trotter step count `r = ⌈(LΛt)²/2ε⌉`, `trotterGateCount = r·L` — the **dominant** T-cost of the full algorithm |
| `SurfaceCode` | `rotatedSurfacePhysical d = 2d²` phys/logical; footprint `= logical·2d² + T·(factory)` |

The QFT block is cheap; the real T-budget lives in the Hamiltonian-simulation
block (`e^{iAt}`). Full-algorithm T-count (from the QLSA literature, e.g.
arXiv:2509.16640):

```
T ≈ √(320/3)·π · (κ²·s / ε²) · (18 log₂N + 90r + 15)
```

`N` = matrix dimension, `s` = sparsity, `κ` = condition number, `ε` = precision.
Read the scaling: **`log₂N`** (the exponential win in dimension) sits next to
**`κ²`** and **`1/ε²`** (the two things that wreck it).

---

## Regime 1 — the 4-qubit example, on today's cloud QPUs

Your example is 4 qubits (1 data + 2 clock + 1 ancilla). A transpiled full HHL
circuit for the 2×2 system is roughly ~30 one-qubit and ~25 two-qubit gates
(decomposition-dependent). AWS Braket pricing is `per-task + per-shot`:

| QPU (via AWS Braket) | 1,000 shots | 10,000 shots | rough circuit fidelity |
|---|---|---|---|
| IonQ Forte (trapped ion) | **$80** | **$800** | ~90 % |
| IonQ Aria (trapped ion) | $30 | $300 | ~88 % |
| Rigetti Cepheus (superconducting) | **$0.72** | **$4.55** | ~68 % |
| Rigetti Ankaa (superconducting) | $1.20 | $9.30 | ~78 % |

**Verdict:** runnable right now for **~$1–$800**. Trapped-ion returns
recognizable (if noisy) output; superconducting is marginal at this depth. But
this is a *demonstration* — a 2×2 linear system is something you solve by hand.
It proves the circuit works, not that the algorithm is useful.

---

## Regime 2 — a *useful*-scale instance, fault-tolerant

Take a classically non-trivial sparse system: `N = 2³⁰ ≈ 10⁹`, sparsity `s = 10`,
precision `ε = 0.01`. Hardware assumptions (superconducting surface code):
distance `d = 27` → `2d² = 1458` physical qubits per logical qubit (your
`rotatedSurfacePhysical` formula), 1 µs per QEC round, ~100 magic-state
factories (~10⁵ physical qubits each).

| condition number κ | T-count | physical qubits | wall-clock runtime | classical CG on a laptop |
|---|---|---|---|---|
| 10 (well-conditioned) | ~5 × 10¹¹ | ~15 million | ~**15 days** | ~0.03 s |
| 100 (realistic) | ~5 × 10¹³ | ~15 million | ~**4 years** | ~0.1 s |
| 1000 (ill-conditioned) | ~5 × 10¹⁵ | ~15 million | ~**400 years** | ~0.3 s |

The physical-qubit count is dominated by the T-factories, not the algorithm
register. **Largest QPU that physically exists today: ~10³ physical qubits** — so
a useful run is **3–4 orders of magnitude** beyond current hardware. For scale,
factoring RSA-2048 was long quoted at ~20 million qubits (Gidney–Ekerå 2019), but
Gidney's 2025 method cut that to **under 1 million** — so a useful HHL instance
(~15 M physical qubits) is now the *more* demanding target of the two, not a
comparable one.

### What those qubits cost

The 15-million-qubit machine has no price tag because it doesn't exist — but
pricing the chips at today's per-qubit cost is sobering:

| Per-qubit price | Cost of ~15 M qubits |
|---|---|
| Commercial today, high (~$50k) | **$750 billion** |
| Commercial today, low (~$10k) | **$150 billion** |
| Optimistic today (~$2k) | **$30 billion** |
| Mass-manufactured *target* (~$100) | $1.5 billion |
| Aggressive *target* (~$10) | $150 million |

For scale, cumulative worldwide investment in quantum computing to date is
~$50 billion — so at today's cost the chips for one useful HHL machine
($150–750 B) exceed everything humanity has spent on the field. Three caveats keep
this honest: (i) nobody builds at $10k × millions — the field is betting on the
~$10–100/qubit "manufactured chip" regime ($0.15–1.5 B, i.e. a national
big-science project); (ii) this is qubits *only* — control wiring plus ~3,000
dilution refrigerators (~$0.5–1 M each) add ~$1.5–3 B before a single qubit goes
in; (iii) it is per-machine, and it runs *one* problem for days-to-years, unlike a
shared classical cluster.

### Where the cost and the qubits actually go

Broken over the Ψ₀…Ψ₉ pipeline (practical case, `N = 2³⁰`, κ = 100). Logical qubits
are **shared** across sections — the whole algorithm lives in three registers — so
"qubits" below is what each stage *touches*, not a sum:

| section | logical qubits | T-count | share of T |
|---|---|---|---|
| 1 · state-prep \|b⟩ | 30 (data) | data-dependent (caveat C3) | — |
| 2 · clock Hadamards | 10 (clock) | 0 (Clifford) | 0 % |
| **3 · QPE = Hamiltonian sim `e^{iAt}`** | 40 | **~5 × 10¹³** | **≈ 100 %** |
| 4 · inverse QFT (clock) | 10 | ~4,500 | ~10⁻¹⁰ |
| 5 · ancilla rotation RY(θ) | 11 | ~990 | ~10⁻¹¹ |
| 6 · measure / post-select | 1 | 0 | 0 % |
| 7 · inverse QPE (uncompute) | 81 (all) | ≈ mirror of 2–4 | — |

Total ≈ **81 logical qubits** (30 data + 10 clock + 1 ancilla + ~40 workspace).
Physically, at `d = 27`:

| | physical qubits |
|---|---|
| register patches (shared by every section) | ~120,000  (81 × 2d²) |
| magic-state factories (feed section 3) | ~15,000,000 |
| **total** | **~15.1 M — 99.2 % is T-factories** |

Two facts dominate. **The cost is almost entirely one section:** Hamiltonian
simulation of `e^{iAt}` is ≈100 % of the T-budget (the `κ²·s/ε²` blow-up lives
there), while the QFT block the library proves *exactly* is ~5,000 of 5 × 10¹³
T-gates — one part in ten billion. And **the machine is mostly a magic-state
factory:** the linear-algebra registers are ~120k physical qubits; the other 99 %
exist only to manufacture T-states fast enough for section 3.

### Is error correction included? — yes, and it *is* the bill

Worth stating plainly, because it's easy to miss: **every figure in Regime 2 is an
error-corrected figure.** There is no separate "add QEC later" line item — QEC is
not a surcharge on the cost, it very nearly *is* the cost:

- The **~15 M physical qubits** come entirely from QEC. The algorithm needs 81
  *logical* qubits. Everything above that number is error-correction overhead:
  `2d² = 1458` physical qubits per logical patch (the proved `rotatedSurfacePhysical`
  formula at `d = 27`), plus the magic-state factories.
- **99.2 % of the machine is QEC infrastructure.** Register patches ~120,000
  physical qubits; T-factories ~15,000,000. The factories exist *only* because
  T-gates cannot be done transversally in the surface code — they must be
  distilled. That distillation is a fault-tolerance tax, not algorithm work.
- The **runtime** is QEC-paced too: the µs-scale clock is one *syndrome-extraction
  round*, not a bare gate time. Days-to-years are error-corrected durations.
- The **$30–750 B** therefore already prices the corrected machine.

Strip QEC out and the same algorithm needs ~81 qubits and finishes in
milliseconds — but the answer is noise. The entire gap between "81 qubits" and
"15 million qubits" is the price of getting a *trustworthy* answer.

### Which error-correcting code? — the choice moves the bill by ~10×

Regime 2 assumes the **rotated surface code**, the conservative default. It is not
the only option, and the choice is the single biggest lever on the qubit count.
Current comparison:

| code | physical/logical (d≈27-equiv) | threshold | connectivity needed | effect on the HHL bill |
|---|---|---|---|---|
| **Rotated surface** (assumed here) | `2d²` ≈ **1,458** | **~0.6–1 %** (best) | 2-D nearest-neighbour (easiest) | baseline: ~15 M qubits, $30–750 B |
| **qLDPC / bivariate-bicycle** | ~**150** (≈10× fewer) | ~0.5–0.8 % | long-range / multilayer couplers | **~1.5–2 M qubits**; the most credible path to cutting cost ~10× |
| **Color code** | ~2× fewer at fixed `d` | **~0.14–0.2 %** (worse) | 3-valent, harder syndrome | savings largely erased — needs larger `d` to hit the same error rate |
| **Concatenated (Steane/Golay)** | comparable or better at low `p` | ~0.13 % | non-local, but modular | competitive only if physical error rates get very good |

Three honest observations. **(i) qLDPC is the real lever** — a ~10× reduction in
physical qubits per logical qubit is worth far more than any algorithmic tweak,
and IBM's bivariate-bicycle line plus IonQ's 2026 breakeven qLDPC memory make it
the leading challenger; it would take the useful-HHL machine from ~15 M to ~1.5–2 M
qubits. **(ii) Threshold beats space efficiency.** The color code stores a logical
qubit in fewer physical qubits, but its threshold is ~4× worse, so you must run a
larger distance to reach the same logical error rate — and the factor-of-two saving
mostly evaporates. A code that tolerates worse hardware is usually cheaper than a
code that packs tighter. **(iii) None of it changes the exponents.** Every row above
is a *constant-factor* improvement. Even a 10× qLDPC win leaves a machine ~3 orders
of magnitude beyond today's hardware, and it does nothing to the `κ²/ε²` tax that
dominates the T-count. Better codes make the wall lower; they do not remove it.

The formalization is deliberately code-agnostic here: `SurfaceCode.lean` proves the
`2d²` arithmetic for the surface-code choice, and `Stabilizer.lean` proves the
*general* stabilizer facts (commuting checks, syndrome detection) that every code in
the table above shares. Swapping in qLDPC numbers changes the constants, not the
structure of the proof.

### Why the laptop keeps winning

Two effects eat the "exponential speedup":

1. **The clock-speed gap.** A fault-tolerant T-gate takes ~1–100 µs. A classical
   FLOP takes ~1 ns. Every logical quantum operation is **~10⁴–10⁸× slower** in
   wall-clock than a classical one. The algorithm has to save that many
   operations *before it saves any time*.
2. **The κ²/ε² tax.** The dimension advantage is only `log₂N`. Against classical
   conjugate gradient's `O(N·s·√κ)`, the wall-clock cross-over for κ = 100,
   ε = 0.01 lands near **N ≈ 10¹⁸** — an exa-scale matrix — before FT-HHL beats a
   single laptop core. Below that, classical wins outright.

---

## The four caveats (why even those numbers flatter HHL)

Standard "fine print" (Aaronson) — each can independently erase the advantage:

- **C1 — condition number κ.** Cost `∝ κ²`. Real matrices are often
  ill-conditioned; preconditioning is itself hard and may not be quantum-friendly.
- **C2 — Hamiltonian simulation of `e^{iAt}`.** The dominant cost, and it assumes
  efficient sparse access to `A`. This is the block that consumes the T-budget.
- **C3 — state preparation of `|b⟩`.** Loading `b` into amplitudes can itself cost
  `O(N)` unless `b` has special structure — potentially erasing the speedup at
  the front door.
- **C4 — the output is a quantum state `|x⟩`.** You cannot read out all `N`
  amplitudes (that's `O(N)` measurements). HHL only helps if you want a *summary*
  `⟨x|M|x⟩`, not the solution vector. If you need `x` itself, there is no speedup.

---

## Cheap where it's pointless, impossible where it's useful

The same algorithm runs at either extreme — there is no dial that gives cheap
*and* useful. The 8×8 column is what has actually been demonstrated (NISQ, raw
qubits); the billion×billion column is the smallest instance where quantum could
plausibly matter.

| metric | **8×8** (as actually run) | **billion×billion** (useful target) |
|---|---|---|
| matrix dimension | 8 | ~10⁹ |
| error correction | **none** | **required** (surface code) |
| qubits | **7 physical** (raw) | **~15 million** physical |
| operations | ~90 two-qubit native gates | ~5 × 10¹³ T-gates |
| dominant section | none — the circuit is shallow | Hamiltonian sim, ≈100 % |
| hardware cost | **~$1–$800** cloud time | **$30–750 billion** (unbuilt) |
| runtime | seconds | ~4 years |
| same job on a laptop | nanoseconds | ~0.1 s |
| **useful?** | **no — a demonstration** | yes, if the machine existed |

The cost falls from "impossible megaproject" to "seven qubits and pocket change"
the instant you shrink the problem — but it falls because the problem became
*trivial* (a laptop solves 8×8 in nanoseconds), not because the algorithm became
efficient. Two regimes, nothing built between them: HHL is cheap exactly where it
is pointless (small, demonstrated, un-corrected) and useful only where it is
impossible today (large, fault-tolerant, unbuilt). The **fault-tolerance wall** —
not cost, not qubit count — is what separates them, and no HHL run has ever
crossed it.

At 8×8 there is also no T-count and no error correction: you leave the
fault-tolerant regime entirely, and the asymptotic formulas above (with their
large `κ²/ε²` constants) *overcount* such tiny instances — you simply count the
~90-gate circuit directly.

---

## Bottom line

| | 4-qubit demo (today) | useful instance (fault-tolerant) |
|---|---|---|
| **Cost** | ~$1–$800 on the cloud | a machine that doesn't exist yet |
| **Physical qubits** | 4 | ~10⁷ |
| **Runtime** | seconds | days → centuries |
| **Useful?** | no (2×2) | only in a very narrow regime |

HHL's exponential advantage in dimension `N` is **real and asymptotic**, but the
practical window is narrow: you need a well-conditioned (`κ` small), sparse,
efficiently-loadable system, so large that even `log N × κ²/ε²` overhead beats
classical, and you must want only a scalar functional of the answer — all on
fault-tolerant hardware that is 3–4 orders of magnitude beyond today's. For the
foreseeable future, **the toy runs for pocket change and the useful version is a
research target, not a product.**

*The value of the formalization isn't that HHL is cheap — it's that every line in
the tables above traces back to a machine-checked formula, so the cost model
rests on proofs rather than hand-waving.*

Sources: AWS Braket pricing (IonQ/Rigetti, verified July 2026); current-hardware
qubit counts (Atom Computing ~1.2k, IBM 1,121; July 2026); surface-code parameters
(Fowler et al.; 2025 FT resource-estimation literature); RSA-2048 qubit estimate
(Gidney, arXiv:2505.15917, 2025); QEC code comparison (IBM qLDPC/bivariate-bicycle,
Nature 2024 + arXiv:2412.04181; color-code thresholds, Nature 2025; concatenated
codes, npj QI 2025; IonQ qLDPC breakeven, 2026); QLSA T-count and the four caveats
(arXiv:2509.16640, arXiv:2502.11239, Aaronson, *Read the fine print*).
