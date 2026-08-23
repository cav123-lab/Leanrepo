# QSP necessity — worked plan, not yet formalized

**Status: NOT PROVED.** An attempt was made and abandoned mid-write; the partial
file contained `sorry` and was deleted rather than committed. This document
records the derivation so the work is resumable without re-deriving it.

## What this would establish

The necessity half of GSLW Thm 3 / MRTC Thm 1: *every* QSP sequence already has
the normal form, with sharp degree bounds. This is the direction saying QSP
**cannot** exceed degree `d` — the one that gives the query counts in
`ResourceEstimate.lean` their meaning. The converse (layer stripping) needs the
Fejér–Riesz completion and is a separate job.

## The invariant

All four entries must be carried; one layer mixes them.

```
M = [[P, iσQ], [iσR, S]]        deg P, S ≤ d        deg Q, R < d
```

## The induction step

`phaseOp φ · W x · M` gives, using `(iσ)² = −σ² = −(1 − x²)` (this is where
`x² ≤ 1` enters, via `sig_sq`, exactly as in `W_mul_W`):

| new | value | degree |
|---|---|---|
| `P'` | `e^{iφ}(xP − (1−x²)R)` | `≤ max(1 + d, 2 + (d−1)) = d + 1` |
| `Q'` | `e^{iφ}(xQ + S)` | `≤ max(1 + (d−1), d) = d` |
| `R'` | `e^{−iφ}(P + xR)` | `≤ max(d, 1 + (d−1)) = d` |
| `S'` | `e^{−iφ}(xS − (1−x²)Q)` | `≤ max(1 + d, 2 + (d−1)) = d + 1` |

which is the invariant at `d + 1`. Base case `[φ]`: `P = C e^{iφ}`, `S = C e^{−iφ}`,
`Q = R = 0`, `d = 0`.

## The formalization trap — read before retrying

**Do not state the bounds with `natDegree` and `d - 1`.** Truncated subtraction
makes `natDegree Q ≤ 0 - 1 = 0` true of any *constant*, but the base case needs
`Q = 0` outright and the induction needs that sharpness: a merely-constant `R`
lets `deg P'` grow by two per layer instead of one, and the whole bound
collapses.

Use `Polynomial.degree` with strict `<`:

```lean
P.degree ≤ (d : WithBot ℕ)    Q.degree < (d : WithBot ℕ)
```

`degree 0 = ⊥` and `⊥ < (0 : WithBot ℕ)`, so `degree Q < d` says the right thing
at every `d` including zero.

**This is also where the attempt stalled.** `WithBot ℕ` arithmetic is the real
cost of the proof, not the algebra above. Budget for it specifically:

- `degree_mul_le`, `degree_add_le`, `degree_sub_le`, `degree_C_le`, `degree_X`,
  `degree_X_pow`
- helpers worth proving first, in isolation, before the main induction:
  - `(C c * p).degree ≤ p.degree`
  - `(X * p).degree ≤ p.degree + 1`
  - `((1 - X^2) * p).degree ≤ p.degree + 2`
- the `≤ d + 1` goals need `add_le_add_right` against `WithBot` coercions, which
  do not always fire under `simp`; `Nat.cast_withBot` / `WithBot.coe_add`
  normalization is likely needed explicitly

## Suggested order for a retry

1. Prove the three degree helpers standalone, with `#check` on each. Confirm the
   `WithBot` coercions behave before building anything on them.
2. State `IsQSPForm` and prove the base case `[φ]` only. Build.
3. Add the step, one entry at a time — `Q'` first (simplest bound), then `R'`,
   then `P'` and `S'` (which need the `(1 − x²)` factor).
4. Only then connect it to `qspSequence`.

Estimated 150–250 lines, dominated by step 1 and the `P'`/`S'` bounds.

## What is already proved and should be reused

- `sig_sq` — `σ² = 1 − x²`
- `W_mul_W` — Cayley–Hamilton for the signal operator
- `qspSequence_cons_cons`, `qspSequence_singleton` — the corrected recursion
- `qspPoly_singleton_re`, `qspPoly_pair_re` — the `d = 0, 1` entry computations
