# QSVT-Lean

A MerLean-style Lean 4 formalization of the **Quantum Singular Value
Transformation** — the framework that unifies HHL, Grover search, amplitude
amplification, and Hamiltonian simulation into a single theorem.

Built as a deliberate mirror of the sibling **`HHL-Lean`** project: same module
ladder, same axiom policy, same self-verification story. HHL-Lean is untouched
and remains the reference implementation of the 2009 algorithm; this project
shows that result reappearing as *one corollary* of a more general theorem.

## The idea in one line

`A = Σ σⱼ |wⱼ⟩⟨vⱼ|` ⟼ `p^{SV}(A) = Σ p(σⱼ) |wⱼ⟩⟨vⱼ|`

Give QSVT a polynomial `p`, and it applies `p` to every singular value of a
matrix at once. **Choosing the algorithm is choosing the polynomial:**

| algorithm | polynomial | degree = query count |
|---|---|---|
| HHL / matrix inversion | `≈ 1/x` | `O(κ log 1/ε)` |
| Hamiltonian simulation | `≈ e^{ixt}` (Jacobi–Anger) | `O(t + log 1/ε)` |
| Amplitude amplification | threshold/sign | `O(1/√a)` |
| Grover search | same, with `a = 1/N` | `O(√N)` |

## Module ladder

```
QSVT/Basic.lean          -- states, unitarity, projectors, reflections
QSVT/Chebyshev.lean      -- Chebyshev polynomials  (fully proved, 0 axioms)
QSVT/BlockEncoding.lean  -- how A enters a unitary: (α, ε)-block-encodings
QSVT/QSP.lean            -- Quantum Signal Processing: the 1-qubit engine
QSVT/Qubitization.lean   -- the walk operator; why 1 qubit lifts to matrices
QSVT/QSVT.lean           -- the transformation itself
QSVT/Applications.lean   -- the four algorithms; HHL as a corollary
QSVT/GateCompile.lean    -- blocks → gates; cost = degree
QSVT/ResourceEstimate.lean -- query/T-count and fault-tolerant overhead
QSVT/Stabilizer.lean     -- proved QEC layer, ported from HHL-Lean (0 axioms)
```

## Axiom policy

No silent `sorry`. Anything Mathlib cannot yet support is an `axiom` tagged
`[QSVT-AXIOM]` with a written justification. The flagged set:

Seven axioms, none decorative — every one is load-bearing for something:

| axiom | why |
|---|---|
| `qsp_characterization` | Fejér–Riesz / polynomial completion — not in Mathlib |
| `qubitization_lifting` | two-projector normal form (Jordan's lemma) + SVD direct sum |
| `sparse_blockEncoding_exists` | sparse-access oracle model + operator norm |
| `inverse_poly_exists` | Chebyshev truncation error bound (approximation theory) |
| `jacobi_anger_poly` | Bessel-function expansion — no Bessel functions in Mathlib |
| `cliffordT_synthesis` | Ross–Selinger operator-norm synthesis |
| `logical_error_suppressed` | threshold theorem (probabilistic) |

**`qsvt_theorem` is NOT an axiom** — it is *derived* from `qsp_characterization`
and `qubitization_lifting`. An earlier draft assumed it directly, which made
those two axioms decorative (stated, but nothing depended on them). Deriving it
required first proving the QSVT circuit is unitary (`projPhase_unitary`,
`qsvtCircuit_unitary`), which the assumed version had quietly bundled in.
`#print axioms QSVT.qsvt_theorem` now reports its two real inputs — that is the
check that the derivation is genuine and not a rename.

**What is proved with no domain axiom at all:** the entire Chebyshev layer
(including `T n (cos θ) = cos nθ`, the reason QSP works), unitarity of every
circuit primitive (`W(x)`, `phaseOp`, QSP sequences, reflections, the walk
operator, the projector-controlled phase, and whole QSVT circuits), the projector
laws, the cost arithmetic, the QEC layer, and the correctness core — that the
returned inverse genuinely solves `A x = b`.

## Two caveats an axiom check cannot catch

Read these before trusting any summary of this project, including this README.

1. **Vacuous theorems.** A statement like `φs.length = φs.length := rfl` proves
   nothing yet shows a perfectly clean axiom list. Two such theorems existed here
   under docstrings claiming to prove "query count = degree"; they were replaced
   with `qsvtGates_length`, a real induction. Only reading *statements* catches
   this — `#print axioms` never will.
2. **Definitional lemmas look strongest.** `uniform_cost_law` reports "does not
   depend on any axioms" — because it is `rfl`, unfolding a definition. Zero
   axioms is a sign of low content there, not high assurance. The substantive
   verified results are the Chebyshev layer, the unitarity proofs, the QEC layer,
   and the correctness core.

## Verify it yourself

```bash
lake exe cache get      # fetch Mathlib build cache first (large)
lake build
lake env lean Verify.lean
```

`Verify.lean` prints, for each capstone, the complete axiom list straight from
the Lean kernel. **PASS** = only the standard three (`propext`,
`Classical.choice`, `Quot.sound`) plus documented `[QSVT-AXIOM]`s.
**FAIL** = the token `sorryAx` appears anywhere.

## Status

**Green.** `lake build` succeeds: 10 modules, 7 axioms, 0 `sorry`.
`Verify.lean` has been run and every strong claim reports only the three
standard Lean axioms. `NegativeControl.lean` has been run and correctly
*rejects* the false statements in it — so the checker demonstrably says "no",
not just "yes".

Not done: the axioms above are still assumptions. `qubitization_lifting` and
`qsp_characterization` are the two deepest and would each be a substantial
project to discharge (Fejér–Riesz completion; the two-projector normal form).
