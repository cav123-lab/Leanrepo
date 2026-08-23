# Fourth audit — does the last surviving claim survive?

*Run before investing, not after. That is the only thing this audit does
differently from the previous five, and it is the whole point.*

## Verdict

**No. The `4/π²` claim is dead.** It was proved in Coq in 2022 and published in
PNAS in 2023, by the same proof route, in the same generality.

The two Mathlib lemmas are also mostly gone: one is already there, one survives.

---

## 1. The decisive finding

[**SQIR / inQWIRE**, `examples/shor/QPEGeneral.v`](https://github.com/inQWIRE/SQIR/blob/main/examples/shor/QPEGeneral.v):

```coq
Lemma QPE_semantics_full : forall k n (c : base_ucom n) z (ψ : Vector (2 ^ n)) (δ : R),
  ...
  (-1 / 2 ^ (k + 1) <= δ < 1 / 2 ^ (k + 1))%R ->
  let θ := ((INR (funbool_to_nat k z) / 2 ^ k) + δ)%R in
  (uc_eval c) × ψ = Cexp (2 * PI * θ) .* ψ ->
  probability_of_outcome
      ((f_to_vec k z) ⊗ ψ)
      (@Mmult _ _ (1 * 1) (uc_eval (QPE k n c)) (k ⨂ ∣0⟩ ⊗ ψ))
  >= 4 / (PI ^ 2).
```

Its own header comment states the claim in words:

> "The proof of quantum phase estimation in QPE.v assumes the phase is a k-bit
> dyadic fraction. In the general case, phase estimation does not recover the
> phase exactly, but rather a k-bit approximation. The statement of correctness
> in this file says that QPE recovers the best k-bit approximation of the phase
> **with probability at least 4/PI^2**."

This is not a near-miss. It is the same theorem.

### It is also the same proof

| ours (`HHL/Approx.lean`) | theirs (`QPEGeneral.v`) |
|---|---|
| `dirichletSum`, geometric closed form | `Csum_geometric_series` |
| chord identity `‖e^{iθ}−1‖² = 4sin²(θ/2)` | `Cmod_Cexp_alt` |
| `Real.sin_sq_le_sq` (`|sin x| ≤ |x|`) | `sin_sublinear` |
| `Real.mul_le_sin` (Jordan's inequality) | `sin_PIx_ge_2x` |
| bound the ratio, `4/π²` falls out | same |

Both reduce to the same two trigonometric inequalities and bound the same ratio.
Theirs additionally carries the `δ`-window hypothesis in exactly our form
(`−1/2^{k+1} ≤ δ < 1/2^{k+1}` vs our `|s/r − j/2^t| ≤ 1/(2·2^t)`).

### And the surrounding chain is theirs too

The PNAS paper certifies, in Coq:

- QPE general case at `4/π²` (above);
- continued-fraction recovery of the order via Legendre's theorem;
- order finding at `≥ 4e⁻²/π²⌊log₂N⌋⁴`;
- the reduction to a non-trivial factor at half that;
- failure probability `(1 − 2e⁻²/π²⌊log₂N⌋⁴)ᵗ` under `t` repetitions;
- gate counts;
- extraction to runnable OpenQASM, simulated on DDSIM.

`ShorClassical.lean`, `ShorChain.lean`, `nontrivial_factor` and
`order_recovered` are all inside that. So is the `Approx` bound.

## 2. The Mathlib PR shrinks to one lemma

**Chord identity — already in Mathlib.** Loogle, `Mathlib.Analysis.Complex.Trigonometric`:

```
Complex.norm_exp_I_mul_ofReal_sub_one (x : ℝ) :
  ‖Complex.exp (Complex.I * ↑x) - 1‖ = ‖2 * Real.sin (x / 2)‖
```

`normSq_exp_sub_one` is a squared restatement of this, not a gap. (Also present:
`Complex.norm_exp_sub_one_le`, `Real.norm_exp_I_mul_ofReal_sub_one_le`.)

**Matrix exp on an eigenvector — genuinely absent.** Loogle finds only two
declarations pairing "exp" with "eigen", both about *exponents* of generalized
eigenvalues, neither about the analytic exponential. So

```lean
theorem applyGate_exp_eigvec : M *ᵥ u = μ • u → (NormedSpace.exp M) *ᵥ u = Complex.exp μ • u
```

appears to be a real Mathlib gap. **One lemma.** Worth a PR; not worth a
sentence in an abstract.

## 3. What is left, stated without optimism

| claim | status |
|---|---|
| approximate QPE `4/π²` | **scooped** — SQIR 2022, PNAS 2023 |
| Shor chain, Legendre, factoring | **scooped** — same paper |
| chord identity for Mathlib | **already in Mathlib** |
| matrix-exp eigenvector lemma | **open** — one lemma |
| HHL in Lean | **first in Lean**; done in Coq twice (CoqQ, QHL/PLDI'19); forward circuit assumed |
| `Approx` discharging their certificate field | **still useful to them** — a PR, not a result |

There is no verification paper here. There was not one before this audit either;
the difference is that we now know it before writing it.

## 4. The one thing that has not been scooped

Everything above is *the artifact*. The **process** record is not:

1. Six failure modes with worked examples, including two that pass every
   mechanical check — vacuity and pairwise inconsistency.
2. A live worked example of vacuity that we shipped and then caught: v1 of
   `inverseQPE_inverts` was `∃ U, IsUnitary U ∧ applyGate U Ψ₆ = Ψ₉`. Between
   two vectors of equal norm such a `U` always exists, so the axiom asserted
   little more than `‖Ψ₆‖ = ‖Ψ₉‖` and could not distinguish inverse QPE from an
   arbitrary rotation. It compiled, passed `#print axioms`, and said nothing.
3. Failure mode #6, redundant dependency paths, found by an axiom-count audit.
4. **Six novelty misjudgments, five of them optimistic, all from assessing
   before checking.** With the diagnosis: *search for what a competitor would
   call their work, not for what you call yours.* Searching "approximate phase
   estimation Lean" missed a paper titled "Shor in Lean"; searching "quantum
   phase estimation Lean" missed a Coq paper whose contribution is one lemma in
   an appendix file.
5. The `leanverify` harness reporting success on **every** input under Windows,
   because a regex could not match a drive-letter colon. Zero diagnostics parsed
   and the tool said "verified." Undetected until a deliberate negative test.

That is an experience report, and the novelty bar for one is far lower than for
a verification result. It also has the property that being scooped on the
artifact *strengthens* rather than weakens it: item 4 is the paper's subject.

## 4b. Addendum — found while scoping the forward-circuit work

*Written from a first grep pass, then corrected by a full read of `Core/`,
`Components/`, `Primitives/` and `Algorithms/`. The correction is recorded
rather than silently folded in, because getting this wrong in the optimistic
direction is the failure this project keeps repeating — and this time it did
happen, in §(iii).*

Library size: **230 files, ~187,000 lines.**

### (i) `phaseState` is never produced by anything — CONFIRMED

No theorem anywhere has the form `_.applyVec _ = phaseState t φ`. `phaseState`
occurs only as a definition, in lemmas about that definition, and on the *input*
side of `invQFT`. Checked directly in `Algorithms/QPE.lean`,
`Primitives/PhaseKickback.lean` (which contains exactly two theorems: the
single-qubit and the generalized kickback), `Primitives/QFT.lean`, and
`Core/Components/` (base gates, kets, control, oracle — no algorithm assembly).

| step | status |
|---|---|
| per-qubit kickback `controlled_pow_kickback` | **proved** — real gate algebra |
| the ladder assembles to `phaseState t φ ⊗ \|u⟩` | **absent** |
| `invQFT` on `phaseState` gives `ket j` | **proved** |

The middle step — the one that makes it phase *estimation* rather than two
disconnected facts — is not in the library.

### (ii) `Circuit.abstract` is the identity — CONFIRMED, and it splits by layer

```lean
def abstract (R : Register) (name : String) (resources : ResourceProfile)
    (depth queryDepth : Nat) : Circuit R :=
  atom name (1 : HilbertOperator R) (one_mem _) resources depth queryDepth
```

`qpeExactCircuit t` is `1` wearing a resource label and a string. The split
across the library is sharp and worth stating precisely:

| | constructor | files |
|---|---|---|
| **`Primitives/`** — arithmetic, MAU, elliptic curve, QSP/QSVT, Bell, swap test | `ofGate` / `seq` / `atom` (**real semantics**) | 25 |
| **`Algorithms/`** — QPE, QFT, Grover, Simon, DJ, BV, OrderFinding, Factoring, DLP, AmpEst | `Circuit.abstract` (**identity + label**) | 11 |

So the **low-level primitives are genuinely circuit-verified** — the modular
exponentiation and P-256 point-addition circuits are real, and impressive. The
**named algorithms are not**: each attaches its resource claim to an
identity-matrix placeholder and its correctness claim to states and matrices
that the placeholder never touches.

### (iii) `ResourceCorrectWitness` — MY FIRST PASS OVERSTATED THIS

The type genuinely does not connect its fields:

```lean
structure ResourceCorrectWitness {R : Register} (correctness resourceClaim : Prop) where
  circuit : Circuit R
  correctness : correctness
  resources : resourceClaim
```

`correctness` and `resourceClaim` are parameters; nothing forces either to
mention `circuit`.

**But I claimed the instantiations were uniformly disconnected, and they are
not.** `Factoring/EkeraHastadStyle.lean:325` supplies
`correctness := fun x => route.leftQuantumCircuit_apply_ket u x`, and that
theorem *is* `Circuit.apply (route.leftQuantumCircuit u) … = …`. Same in
`EllipticCurve/P256/PrimeFieldBridge.lean`. The arithmetic layer uses the
structure honestly.

The accurate statement is therefore narrower: **the structure permits both, the
arithmetic layer connects circuit to correctness, and the algorithm layer does
not.** For QPE, QFT, DJ and BV the correctness proposition never mentions the
witness's circuit.

### (iv) New, and the sharpest of the four: `HasExactCounts` is `rfl`

```lean
def HasExactCounts (profile : CircuitGateProfile)
    (hadamardGates controlledPhaseGates swapGates : ℕ) : Prop :=
  profile.hadamardGates = hadamardGates ∧
    profile.controlledPhaseGates = controlledPhaseGates ∧
    profile.swapGates = swapGates
```

The profile is a `def` whose fields are those very numbers, so
`QFTCircuitProfile_exact` asserts that a record contains the values written into
it, and is closed by `simp`. It is a true statement about a record, not a
theorem about a circuit.

Concretely: `QFTCircuitProfile n` claims `(n, n(n−1)/2, n/2)` gates for a QFT
decomposition into Hadamards, controlled phases and SWAPs that **is never
constructed** — `QFT n` is `Gate.ofUnitary (QFTMatrix n)`, a matrix. This is
exactly our `qft_exact_synthesis`. The difference is bookkeeping: ours is
declared `axiom` and listed in `AXIOM_ROADMAP.md`; theirs is a `def` plus a
`simp` proof, and appears in the theorem count.

### Fair statement

Their proved content is substantial: the kickback algebra, the QFT identities,
the geometric amplitude, the continued-fraction number theory, and a genuinely
circuit-level arithmetic layer. The gap is specific — at the algorithm layer,
correctness and cost are proved about different objects, and the structure that
appears to unify them does not.

**And we have the same gap**: `hC` in `HHLPort.Pipeline`, the forward stage in
the source's `HHL_correct`, and `qft_exact_synthesis`. This is not a defect
unique to them; it looks systemic, which is what makes it worth writing about
rather than complaining about.

### Two consequences

1. *We cannot discharge `hC` by consuming their machinery,* because the
   machinery is missing. We would have to prove the ladder step ourselves —
   and the source already has the pieces (`ctrlPow_eigen`, `ctrlPow_unitary`,
   `hadamardPow_col_zero`, `kickbackCircuit_branch`). The README guessed
   `Kickback.lean` was "likely redundant upstream." It is not.
2. *Filling it is a larger contribution than `Approx` was going to be* — a hole
   in the middle of their flagship result rather than a lemma at the edge.

## 5. Recommendation

Revised after §4b, in priority order:

1. **Prove the ladder → `phaseState` step** against their definitions. This is
   now the highest-value target: a hole in the middle of their flagship QPE,
   which we already have the pieces for. It also discharges our own `hC`.
2. **Send the PRs.** Lean-QuantumAlg carries `successLowerBound_le_goodMass` as
   a hypothesis; we can discharge it. That it is not novel does not make it not
   useful — cite SQIR in the PR description as the source of the result.
3. **One-lemma Mathlib PR** for the matrix-exp eigenvector fact. Drop the chord
   identity.
4. **If anything is written up, write the experience report,** not the
   verification paper. Do not restate the `4/π²` bound as a contribution. §4b is
   now its strongest section: the catalogue found a live structural gap in a
   published 2026 library, and in our own work, by the same check.
5. **Run this audit first, next time.** Five projects' worth of work was spent
   before checking; this one cost an afternoon and closed the question.

**One caution, applying §4's own lesson to §4b.** Before claiming the ladder
step as a contribution, check it the way we failed to check five times: search
for what someone else would call it, and read `Components/`, `Primitives/QFT`
and the `OrderFinding/` subdirectory directly rather than trusting a grep.
The finding above is from reading their source, not their index — but "absent
from the library" is exactly the kind of claim this project has gotten wrong
before.

---

## Sources

- [Peng, Hietala, Tao, Li, Rand, Hicks & Wu, *A formally certified end-to-end
  implementation of Shor's factorization algorithm*, PNAS 120(21), 2023](https://www.pnas.org/doi/10.1073/pnas.2218775120)
  ([arXiv:2204.07112](https://arxiv.org/abs/2204.07112))
- [`inQWIRE/SQIR`, `examples/shor/QPEGeneral.v`](https://github.com/inQWIRE/SQIR/blob/main/examples/shor/QPEGeneral.v)
- [Mathlib, `Complex.norm_exp_I_mul_ofReal_sub_one`](https://loogle.lean-lang.org/?q=%E2%80%96Complex.exp+_+-+1%E2%80%96)
- [Zhang, Zhao, Yao & Wang, *Building Shor's Algorithm in Lean*, arXiv:2607.14082](https://arxiv.org/abs/2607.14082)
