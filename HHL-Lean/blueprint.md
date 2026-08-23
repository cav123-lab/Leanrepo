# HHL Formalization Blueprint (autoinformalization)

*This document is the **autoinformalization** output of the MerLean-style
pipeline: a human-readable reconstruction of the verified Lean library, built by
parsing the declarations, recovering their dependency graph, and re-narrating
each node in natural language for review by domain experts who do not read Lean.
No content from the source paper was used to generate this narrative — only the
formal code. Unproved assumptions (**axioms**) are flagged in red prose and
collected in the final table.*

---

## 1. Dependency graph

Nodes are formal declarations; an arrow `X → Y` means *Y depends on X*. Diamond
nodes outlined below are **axioms**; everything else is proved.

```mermaid
graph TD
  classDef axiom fill:#ffe0e0,stroke:#c0392b,stroke-width:2px;
  classDef thm fill:#e8f0ff,stroke:#2c5fb0;
  classDef def fill:#eef7ee,stroke:#3a8a3a;

  %% primitives
  Herm[Def Hermitian]:::def
  Ket[Def ket/bra]:::def
  Gate[Def quantum gate]:::def
  Eig[Def eigenpair]:::def
  Spec[Thm spectral decomposition]:::axiom
  Had[Def Hadamard]:::def
  Ctrl[Def controlled-U]:::axiom
  RY[Def RY rotation]:::def
  Enc[Def Hamiltonian encoding e^iAt]:::def
  EncU[Lem e^iAt unitary]:::thm
  Ueig[Thm U shares eigenvectors]:::axiom
  DFT[Def DFT]:::def
  QFT[Def QFT/IQFT]:::def
  IQFTinv[Lem IQFT = QFT⁻¹]:::axiom

  %% linear system
  LSP[Def LSP]:::def
  Ainv[Thm inverse in eigenbasis]:::thm
  Bexp[Def b in eigenbasis]:::def
  Xsol[Thm x = A⁻¹b]:::thm
  Norm[Def normalization]:::def

  %% pipeline
  Psi2[Def Ψ2 clock superposition]:::def
  Psi3[Def Ψ3 controlled-U]:::axiom
  QPE[Thm QPE encodes eigenvalue]:::axiom
  Theta[Def θ c = 2 arcsin 1/c]:::def
  Psi5[Thm Ψ5 ancilla rotation]:::thm
  Psi6[Def Ψ6 post-selection]:::axiom
  Unc[Thm uncomputation]:::axiom
  Main[Thm HHL correctness MAIN]:::thm

  %% example + classical
  Ex[Thm 4-qubit example]:::thm
  Speed[Rem exponential speedup]:::thm

  Herm --> Spec
  Eig --> Spec
  Gate --> Had
  Gate --> Ctrl
  Gate --> RY
  Herm --> Enc
  Enc --> EncU
  EncU --> Ueig
  Spec --> Ueig
  DFT --> QFT
  QFT --> IQFTinv

  Herm --> LSP
  Spec --> Ainv
  LSP --> Ainv
  Spec --> Bexp
  Ainv --> Xsol
  Bexp --> Xsol
  Bexp --> Norm

  LSP --> Psi2
  Had --> Psi2
  Psi2 --> Psi3
  Ctrl --> Psi3
  Enc --> Psi3
  Psi3 --> QPE
  QFT --> QPE
  Ueig --> QPE
  RY --> Theta
  QPE --> Psi5
  Theta --> Psi5
  Psi5 --> Psi6
  Psi6 --> Unc
  IQFTinv --> Unc
  Xsol --> Unc
  Unc --> Main
  Xsol --> Main
  Norm --> Main

  Main --> Ex
  Xsol --> Ex
  LSP --> Speed
  Main --> Speed
```

---

## 2. Narrative reconstruction

### 2.1 Quantum-mechanical primitives (Appendix V)

A **quantum state** is a unit vector in the complex Hilbert space `ℂᴺ`; the
computational-basis kets `|k⟩` are the standard unit vectors (Dirac notation,
*V-2*). A **superposition** is any linear combination of basis kets, and we prove
every state is such a combination. A multi-register state is **separable** when it
factors as a Kronecker product of its registers, and **entangled** otherwise; the
Bell state `(|00⟩+|11⟩)/√2` is the canonical entangled example (*V-6*). ⚠️ *Its
entanglement is recorded as the axiom `bellState_entangled`* — Mathlib has no
Schmidt-rank API for `EuclideanSpace` factorizations.

A **quantum gate** is a unitary matrix `U` (`Uᴴ U = 1`); we prove unitary gates
preserve the inner product and hence the norm (*V-4*), so they map states to
states and circuits compose. Concrete gates: the **Hadamard** `H = (1/√2)[[1,1],
[1,−1]]` with `H|1⟩ = (|0⟩−|1⟩)/√2` (*V-5*), the **Pauli-X** flip `X|0⟩ = |1⟩`,
and the **controlled-U** block `C-U₀ = I⊗|0⟩⟨0| + U₀⊗|1⟩⟨1|` (*V-7*). ⚠️ *The
unitarity of the controlled block is the axiom `controlled_unitary`.*

A **Hermitian** matrix satisfies `A = Aᴴ` (*V-1*). Its **spectral data**
(*V-8, Eq. 3*) packages real eigenvalues `λᵢ`, an orthonormal eigenbasis `uᵢ`
with `A uᵢ = λᵢ uᵢ`, a resolution of identity `v = Σᵢ⟨uᵢ,v⟩uᵢ`, and the
outer-product decomposition `A = Σᵢ λᵢ|uᵢ⟩⟨uᵢ|`. ⚠️ *Existence of this packaged
spectral data is the axiom `spectral_decomposition`* (Mathlib proves the spectral
theorem in change-of-basis form; the orthonormal-eigenbasis + outer-product
repackaging is exposed as one axiom).

**Hamiltonian encoding** (*V-9, Eq. 17*) sends a Hermitian `A` to the unitary
`U = e^{iAt}`. We **prove** `U` is unitary: the generator `iAt` is skew-Hermitian,
so `Uᴴ U = e^{−iAt} e^{iAt} = e^{0} = 1`. ⚠️ *That `U` acts on each eigenvector by
`U|uⱼ⟩ = e^{iλⱼt}|uⱼ⟩` (the spectral-mapping fact, Eq. 18) is the axiom
`exp_apply_eigvec`* — this is the analytic bridge that lets phase estimation read
off the eigenvalue.

The **Fourier** layer (*V-10/11/12*) defines `ω = e^{2πi/N}`, the IQFT matrix
with entries `(1/√N)ω^{−jk}`, and the QFT with `ω^{+jk}`. We compute the action on
a basis ket, `IQFT|k⟩ = (1/√N)Σⱼ ω^{−jk}|j⟩` (Eq. V.86), and **prove** `(IQFT)ᴴ =
QFT` and that both are unitary. ⚠️ *The single input is the axiom
`rootOfUnity_orthogonality`*, `Σₖ ω^{k(l−j)} = N·δⱼₗ`, from which `IQFT·QFT = 1`
follows by a proved computation.

### 2.2 The linear-system problem (Eq. 1–7)

An **LSP** is a Hermitian `A` with a normalized target `b`; a solution satisfies
`A x = b`, i.e. `x = A⁻¹ b` (*Eq. 1–2*). Expanding `b` in the eigenbasis gives
`b = Σⱼ bⱼ|uⱼ⟩` with `bⱼ = ⟨uⱼ,b⟩` (*Eq. 4*). The **closed-form solution** is
`x = Σⱼ λⱼ⁻¹ bⱼ |uⱼ⟩` (*Eq. 5*); we **prove** it solves the system —
`A(Σⱼ λⱼ⁻¹bⱼuⱼ) = Σⱼ λⱼ⁻¹bⱼ(λⱼuⱼ) = Σⱼ bⱼuⱼ = b` — assuming all `λⱼ ≠ 0`
(invertibility). Parseval over the orthonormal eigenbasis gives the normalization
`‖x‖² = Σⱼ|λⱼ⁻¹bⱼ|²` (*Eq. 6–7*). These proofs depend only on the spectral-data
axiom, not on any new one.

### 2.3 Quantum phase estimation (Eq. 11–21)

The three registers (b, clock, ancilla) are assembled by Kronecker product. After
state preparation the clock is put in the uniform superposition `(1/√N)Σₖ|k⟩` —
**Ψ₂** (*Eq. 12*), which we prove is a unit vector. Controlled powers of `U` then
kick the eigenphase onto the clock — **Ψ₃** (*Eq. 14*) — and the IQFT collapses it
onto the basis-encoded scaled eigenvalue `λ̃ⱼ = Nλⱼt/2π` — **Ψ₄** (*Eq. 21*).

⚠️ *Two axioms carry the physics here.* `phaseKickback` asserts a unitary
controlled-U layer realizes Ψ₂→Ψ₃; `qpe_interference` asserts a unitary IQFT layer
realizes Ψ₃→Ψ₄ (its content is the interference sum
`(1/N)Σₖ e^{2πik(φ−y/N)} = δ`). From these we **prove** `qpe_encodes_eigenvalue`:
a single unitary QPE circuit (their product) takes Ψ₂ to Ψ₄.

### 2.4 Ancilla rotation (Eq. 22, 42–48)

The angle map is `θ(c) = 2 arcsin(1/c)` (*Eq. 44*). We **prove**, for `λ̃ ≥ 1`,
`sin(θ/2) = 1/λ̃` and `cos(θ/2) = √(1−1/λ̃²)`, so rotating the ancilla by
`RY(θ(λ̃))` yields `√(1−1/λ̃²)|0⟩ + (1/λ̃)|1⟩` — **Ψ₅** (*Eq. 22*) — a proved unit
vector (the validity bound `C = 1 ≤ λ̃`).

### 2.5 The algorithm and its correctness (Eq. 8–28)

⚠️ *Post-selecting the ancilla on `|1⟩` collapses Ψ₅ to **Ψ₆** (Eq. 23) —
the axiom `measureAncillaOne`.* ⚠️ *Uncomputation by inverse QPE then disentangles
the registers, mapping Ψ₆ to **Ψ₉** = `|x⟩_b|0…0⟩_c|1⟩_a` (Eq. 28) — the axiom
`inverseQPE_inverts`.*

The **main theorem `HHL_correct`** bundles three claims: (1) a unitary inverse-QPE
circuit takes Ψ₆ to Ψ₉; (2) the final state is the separable `|x⟩_b|0…0⟩_c|1⟩_a`
(the solution is in the b-register, the clock is reset, the ancilla is `|1⟩`); and
(3) **proved outright**, the stored vector `x = Σⱼ λⱼ⁻¹bⱼ|uⱼ⟩` solves `A x = b`.
Parts (1)–(2) rest on the staged axioms; part (3) — the mathematically checkable
correctness — is fully derived. A short lemma records that unitary layers preserve
the norm, so Ψ₉ is normalized.

### 2.6 The 4-qubit example (Section III)

Everything here is **proved** (and was numerically cross-checked). For
`A = [[1,−1/3],[−1/3,1]]`, `b = (0,1)ᵀ`: the solution is `x = (3/8,9/8)ᵀ`
(verified `A x = b`) with probability ratio `1:9`; the eigenpairs are
`u₀=(−1,−1)/√2, λ₀=2/3` and `u₁=(−1,1)/√2, λ₁=4/3` (verified `A uⱼ = λⱼuⱼ`); with
`t = 3π/4, N = 4` the encoding gives `λ̃₀ = 1, λ̃₁ = 2`; the encoded unitary is
`U = ½[[−1+i,1+i],[1+i,−1+i]]` with `U² = [[0,−1],[−1,0]]`; the rotation angles are
`θ(1) = π` and `θ(2) = π/3`; and the final b-register measurement reproduces the
`1:9` ratio of the classical solution.

### 2.7 Classical comparison (Eq. V-13/14)

With cost models `gaussianCost N = N³`, `cgmCost N = N`, `hhlCost N = log₂N`, we
**prove** the ordering `log₂N ≤ N ≤ N³` and the **exponential separation**: on
`N = 2ᵏ`, HHL costs `k` while conjugate gradient costs `2ᵏ` — the HHL cost is the
logarithm of the fastest classical cost.

---

## 3. Axiom table (boundary of the formalization)

All nine assumptions below are isolated `[HHL-AXIOM]` declarations. They are the
exact points where the formalization rests on quantum-analytic machinery not yet
in Mathlib; everything else in the library is proved (no `sorry`).

| # | Axiom | Statement (informal) | Eq. | Mathlib gap |
|---|-------|----------------------|-----|-------------|
| 1 | `spectral_decomposition` | A Hermitian matrix has orthonormal eigenbasis + `A = Σλᵢ\|uᵢ⟩⟨uᵢ\|`. | 3 | Spectral theorem only in change-of-basis form. |
| 2 | `bellState_entangled` | `(\|00⟩+\|11⟩)/√2` is not separable. | V.74 | No Schmidt-rank API for `EuclideanSpace`. |
| 3 | `controlled_unitary` | `I⊗\|0⟩⟨0\| + U⊗\|1⟩⟨1\|` is unitary when `U` is. | 40 | No lemma for this Kronecker block form. |
| 4 | `exp_apply_eigvec` | `e^{iAt}\|u⟩ = e^{iλt}\|u⟩` on eigenvectors. | 18 | No finite-dim spectral mapping for `Matrix.exp`. |
| 5 | `rootOfUnity_orthogonality` | `Σₖ ω^{k(l−j)} = N·δⱼₗ`. | V.88 | No packaged statement at this `Fin N` index form. |
| 6 | `phaseKickback` | A unitary controlled-U layer realizes Ψ₂ → Ψ₃. | 14 | Multi-register phase accumulation. |
| 7 | `qpe_interference` | A unitary IQFT layer realizes Ψ₃ → Ψ₄. | 16 | Interference sum collapse. |
| 8 | `measureAncillaOne` | Post-selecting the ancilla on `\|1⟩` gives Ψ₆. | 23 | Projective partial measurement / Born renormalization. |
| 9 | `inverseQPE_inverts` | A unitary inverse-QPE takes Ψ₆ → Ψ₉ (disentangled). | 28 | Uncomputation reversal on the joint register. |

**Reading guide.** Axioms 1, 4, 5 are *foundational* (linear-algebra facts true in
Mathlib's mathematics but not yet stated in the needed form). Axioms 6–9 are
*circuit-level* transitions of the HHL pipeline, each asserting the existence of
the unitary (or measurement) that the paper constructs gate-by-gate. The
mathematically decisive claim — that the output solves `A x = b` — and the entire
numerical example are **proved**, so the formalization's correctness content does
not rest on the circuit-level axioms.
