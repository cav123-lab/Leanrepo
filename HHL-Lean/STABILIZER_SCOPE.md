# Scoping a real error-correction layer

*From "counting the overhead" to "proving the code works."*

Today the project's fault-tolerance story is one accounting module
(`SurfaceCode.lean`: physical-qubit and magic-state arithmetic) plus one axiom
(`logical_error_suppressed`, the threshold theorem). The gates are ideal
unitaries; nothing connects them to an encoded, error-corrected qubit. This
document scopes the module that would start to change that — and ships a first
concrete draft (`Stabilizer.lean`) and a verification path
(`stabilizer_statements.json`).

## The idea in one paragraph

A **stabilizer code** encodes `k` logical qubits into `n` physical ones by
choosing an abelian group `S` of commuting Pauli operators (the *stabilizers*),
with `−I ∉ S`. The **code space** is their joint `+1` eigenspace — the states
`|ψ⟩` with `s|ψ⟩ = |ψ⟩` for every `s ∈ S`. An error `E` is **detected** exactly
when it *anticommutes* with some stabilizer, because then `s(E|ψ⟩) = −E(s|ψ⟩) =
−(E|ψ⟩)` — the syndrome measurement flips from `+1` to `−1`. That single
anticommutation fact is the mathematical core of quantum error correction, and it
is fully provable — no axiom required.

## What is provable vs. what must stay an axiom

| Layer | Status |
|---|---|
| Stabilizers commute; are involutions (`S² = I`, eigenvalues `±1`) | **provable** (finite computation) |
| Logical basis states lie in the code space | **provable** |
| Single-qubit errors are detected (anticommute ⇒ syndrome flips) | **provable** — the heart of QEC |
| Code space `=` span of the logical states (dimension `= 2^k`) | **provable** (rank/support argument) |
| Logical operators act correctly and preserve the code space | **provable** |
| A *decoder* recovers the right error class from a syndrome | **provable** for small codes; combinatorial for the surface code |
| **Threshold theorem** — below `p_th`, logical error `≤ (p/p_th)^⌊(d+1)/2⌋` | **stays an axiom** (a hard analytic/probabilistic result absent from Mathlib) |

The key reframing: **error *detection* and the code-space structure are theorems;
only the quantitative *suppression rate* is genuinely axiom-worthy.** So this
work doesn't remove `logical_error_suppressed`, but it puts a proved foundation
underneath everything that axiom presupposes.

## Milestone ladder

**M1 — the 3-qubit bit-flip code `[[3,1,1]]`** *(drafted now, in `Stabilizer.lean`)*
The smallest genuine stabilizer code. Stabilizers `S₁ = Z₀Z₁`, `S₂ = Z₁Z₂`
(diagonal on ℂ⁸), logical `X = X₀X₁X₂`, `Z = Z₀`. Because the Z-stabilizers are
diagonal, every fact is a finite computation in the style that already works
elsewhere in this repo (`pauliX_unitary`, `ry_unitary`). The theorem ladder:

- `S1_comm_S2` — generators commute
- `S1_involutive`, `S2_involutive` — `S² = I`
- `mem_codeSpace_zero/seven` — `|000⟩, |111⟩` are stabilized
- `error_detected_q2` — `S₂|001⟩ = −|001⟩` (a bit-flip is caught)
- `codeSpace_eq_span` — **capstone**: code space is exactly `span{|000⟩,|111⟩}`
- `logX_zero`, `logX_comm_S1` — logical X maps `|000⟩↔|111⟩` and preserves the code

Effort: the first five are small (hours, via the compile-fix loop); the capstone
and the commutation-of-logical-X need a short support/rank argument (a day or so).

**M2 — a distance-3 code that corrects *any* single-qubit error.** Either the
phase-flip code's dual + concatenation (Shor `[[9,1,3]]`, ℂ⁵¹² — both `X`- and
`Z`-type stabilizers) or a distance-3 rotated surface code. This is where
"detect" becomes "correct" and where `d = 3` first means something. The matrices
get large, so brute `fin_cases` gives way to Kronecker-structured reasoning
(`Matrix.kroneckerProduct`, which the repo already uses in `Gates.controlled`).
Effort: 1–2 weeks; the main new ingredient is a small explicit decoder.

**M3 — the distance-`d` surface code.** The real target and genuinely
research-scale: a `d×d` lattice with plaquette (`Z`) and vertex (`X`) stabilizers,
commutation from geometry (adjacent operators share 0 or 2 qubits), and code
dimension from the count of independent stabilizers (`n − (n−1) = 1` logical
qubit). Realistic goal: prove the *structural* theorems (well-defined commuting
stabilizer group, `k = 1`, distance `= d` as minimum logical-operator weight) and
keep the threshold theorem axiomatic. Effort: months; a genuine contribution,
since Mathlib has essentially no stabilizer-code framework.

## Lean encoding choices (and why)

- **State space:** reuse `QReg n = QState (2^n)`; qubits are `Fin (2^n)` indices
  with the bit convention `i = Σ 2^(n−1−k)·q_k`. M1 works on plain `Fin 8 → ℂ` for
  the cleanest `mulVec` computations; production would move to `EuclideanSpace`.
- **Paulis:** `!![…]` 2×2 matrices; multi-qubit operators via `Matrix.diagonal`
  (for `Z`-type — diagonal, so trivial to compute) or `Matrix.kroneckerProduct`
  (general). Diagonal `Z`-stabilizers are the reason M1 is easy.
- **Code space:** `Submodule ℂ` as `⨅` of stabilizer `+1`-eigenspaces —
  `LinearMap.ker (mulVecLin S − id)`. Gives real subspace algebra (dimension,
  span) for the capstone.
- **Detection:** phrased as anticommutation `S·E = −E·S`, then the syndrome-flip
  corollary. This is the reusable lemma that generalizes to every code.

## Mathlib gaps

Mathlib has `Matrix`, `unitaryGroup`, `kroneckerProduct`, `Submodule`, and
eigenspace machinery — enough for M1–M2. It has **no** Pauli group, stabilizer
formalism, code, or decoder. M3 would essentially build that framework; even a
clean M1–M2 `Stabilizer` namespace could be upstreamed.

## How to run it

```bash
# 1. type-check the M1 draft on its own (it is NOT wired into HHL.lean):
lake env lean Stabilizer.lean

# 2. or drive the proofs through the (now-fixed) leanverify loop:
python -m leanverify run --statements "C:\Users\Machi\Downloads\leanverify\stabilizer_statements.json" \
    --project "C:\Users\Machi\Downloads\HHL-Lean\HHL-Lean" --out .\stab_out --max-attempts 8
```

`Stabilizer.lean`'s proof bodies are best-effort and **unverified** against the
toolchain — that's exactly what the loop is for. Two proofs (`codeSpace_eq_span`,
`logX_comm_S1`) are deliberately left as `sorry`/targets; per the project's
policy they'd become either real proofs or flagged axioms, never silent `sorry`.
When M1 is green, wire `Stabilizer.lean` into `HHL.lean` and it joins the build.

## Why this is the right first step

It converts the vaguest part of the fault-tolerance story — "and then error
correction happens" — into concrete, checkable mathematics, at the smallest scale
where that mathematics is still *real*. The 3-qubit code genuinely detects a
bit-flip, and proving `S₂|001⟩ = −|001⟩` is proving that detection works. From
there the ladder to the surface code is long but each rung is the same kind of
object, so the effort is bounded and the payoff — a machine-checked bridge from
ideal gates to encoded, corrected qubits — is exactly what `SurfaceCode.lean`
currently assumes.
