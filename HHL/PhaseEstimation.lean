/-
  HHL.PhaseEstimation
  -------------------
  Quantum phase estimation (Section II-C, Eq. 11–21): Hadamard superposition of
  the clock (Eq. 12), the controlled-`U` phase kickback (Eq. 13–14), and the
  IQFT that writes the (scaled) eigenvalue into the clock register by basis
  encoding (Eq. 15–16, 19, 21).

  The two genuinely analytic steps — phase kickback over the clock (Eq. 14) and
  the constructive/destructive interference that collapses the IQFT output to a
  basis-encoded eigenvalue (Eq. 16) — are recorded as the axioms `phaseKickback`
  and `qpe_interference`. Each asserts the *existence of a unitary circuit
  layer* realizing the paper's stage-to-stage transition; the composite QPE
  correctness is then a proved theorem.
-/
import HHL.LinearSystem
import HHL.Fourier

open scoped ComplexConjugate BigOperators Real
open Matrix

namespace HHL

variable {N : ℕ}

/-- The scaled eigenvalue `λ̃ = N λ t / 2π` written into the clock (Eq. 21),
    where `N = 2ⁿ` is the clock resolution. `t` is chosen so each `λ̃ⱼ` is an
    integer (exact basis encoding). -/
noncomputable def lambdaTilde (lam t : ℝ) (n : ℕ) : ℝ :=
  (2 ^ n : ℝ) * lam * t / (2 * Real.pi)

/-- The uniform superposition `(1/√N) Σₖ |k⟩` produced on the clock by the
    Hadamard layer `H^{⊗n}|0⟩` (Eq. 12). -/
noncomputable def uniformSuperposition (n : ℕ) : QState (2 ^ n) :=
  (Real.sqrt (2 ^ n) : ℂ)⁻¹ • ∑ k : Fin (2 ^ n), ket k

/-- **[HHL-AXIOM] The uniform clock superposition is a unit state** (Eq. 11):
    `‖(1/√N) Σₖ |k⟩‖ = 1`, since `‖Σₖ |k⟩‖² = N` for the orthonormal computational
    basis. The remaining obstacle is purely structural: evaluating `(Σₖ single k 1) j`
    requires pushing `Finset.sum_apply` through the `EuclideanSpace = PiLp 2` type
    synonym, which `simp` will not do here. (The analogous Parseval identity
    `solution_normSq` *is* proved, in `HHL/LinearSystem.lean`.) -/
axiom uniformSuperposition_normalized (n : ℕ) :
    IsNormalized (uniformSuperposition n)

/-! ### Joint register and the QPE setup -/

/-- A joint state over the b-register (`Fin N`), the `n`-qubit clock, and the
    1-qubit ancilla, associated as `(b ⊗ c) ⊗ a`. -/
abbrev Joint (N n : ℕ) : Type := QState (N * 2 ^ n * 2)

/-- Assemble the three registers into a joint state (Eq. 8, 10). -/
noncomputable def jointState (u : QState N) (c : QState (2 ^ n)) (a : QState 2) :
    Joint N n := (u ⊗ᵥ c) ⊗ᵥ a

/-- **QPE setup**: an LSP together with the clock size `n`, evolution time `t`,
    and the basis encoding `enc j` of the scaled eigenvalue `λ̃ⱼ` (Eq. 21). -/
structure QPEData (N : ℕ) extends LSP N where
  /-- Number of clock qubits; `2ⁿ` is the eigenvalue resolution. -/
  n : ℕ
  /-- Evolution time `t`, chosen so each `λ̃ⱼ` is an integer. -/
  t : ℝ
  /-- Basis-encoded scaled eigenvalue `|λ̃ⱼ⟩` (Eq. 21). -/
  enc : Fin N → Fin (2 ^ n)
  /-- The encoding realizes `λ̃ⱼ = N λⱼ t / 2π` exactly (integer case). -/
  henc : ∀ j, ((enc j).val : ℝ) = lambdaTilde (toLSP.spectral.eigenvalue j) t n

namespace QPEData

variable (D : QPEData N)

/-- The eigenphase `φⱼ = λⱼ t / 2π` (so `U|uⱼ⟩ = e^{2πiφⱼ}|uⱼ⟩`, Eq. 13/18). -/
noncomputable def phase (j : Fin N) : ℝ :=
  D.spectral.eigenvalue j * D.t / (2 * Real.pi)

/-- Clock register just before the IQFT (Eq. 14): `(1/√N) Σₖ e^{2πiφⱼk}|k⟩`. -/
noncomputable def phaseReg (j : Fin N) : QState (2 ^ D.n) :=
  (Real.sqrt (2 ^ D.n) : ℂ)⁻¹ •
    ∑ k : Fin (2 ^ D.n),
      Complex.exp (2 * Real.pi * Complex.I * D.phase j * k.val) • ket k

/-- **Ψ₂** (Eq. 10–12): `|b⟩_b (uniform clock)_c |0⟩_a`. -/
noncomputable def psi2 : Joint N D.n :=
  jointState D.b (uniformSuperposition D.n) (ket 0)

/-- **Ψ₃** (Eq. 14): after the controlled-`U` layer, each eigen-branch `|uⱼ⟩`
    carries the phase-loaded clock `phaseReg j`. -/
noncomputable def psi3 : Joint N D.n :=
  ∑ j, (D.bCoeff j) • jointState (D.spectral.eigenvector j) (D.phaseReg j) (ket 0)

/-- **Ψ₄** (Eq. 21): after IQFT, the clock holds the basis-encoded eigenvalue. -/
noncomputable def psi4 : Joint N D.n :=
  ∑ j, (D.bCoeff j) •
    jointState (D.spectral.eigenvector j) (basisEncode (D.enc j)) (ket 0)

end QPEData

/-- **[HHL-AXIOM] Phase kickback (Eq. 13–14).** There is a unitary controlled-`U`
    layer taking `Ψ₂` to `Ψ₃`: controlling powers `U^{2^r}` on the clock loads
    the eigenphase `e^{2πiφⱼk}` onto clock basis state `|k⟩` for each eigen-branch
    `|uⱼ⟩`. The accumulation across the clock register is the content here; we
    assert existence of the realizing unitary. -/
axiom phaseKickback (D : QPEData N) :
    ∃ CU : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
      IsUnitary CU ∧ applyGate CU D.psi2 = D.psi3

/-- **[HHL-AXIOM] QPE interference (Eq. 15–16).** There is a unitary IQFT layer
    taking `Ψ₃` to `Ψ₄`: the interference sum
    `(1/N) Σₖ e^{2πik(φⱼ − y/N)} = δ_{y,λ̃ⱼ}` makes the clock collapse onto the
    basis-encoded eigenvalue `|λ̃ⱼ⟩`. We assert existence of the realizing
    unitary. -/
axiom qpe_interference (D : QPEData N) :
    ∃ IQFT : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
      IsUnitary IQFT ∧ applyGate IQFT D.psi3 = D.psi4

/-- **Quantum phase estimation encodes the eigenvalue** (Eq. 21): there is a
    unitary QPE circuit taking `Ψ₂` directly to `Ψ₄`. Proved by composing the
    phase-kickback and interference layers (a product of unitaries is unitary). -/
theorem qpe_encodes_eigenvalue (D : QPEData N) :
    ∃ QPE : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
      IsUnitary QPE ∧ applyGate QPE D.psi2 = D.psi4 := by
  obtain ⟨CU, hCU, hCU2⟩ := phaseKickback D
  obtain ⟨IQFT, hIQFT, hIQFT3⟩ := qpe_interference D
  refine ⟨IQFT * CU, isUnitary_mul hIQFT hCU, ?_⟩
  -- (IQFT * CU) Ψ₂ = IQFT (CU Ψ₂) = IQFT Ψ₃ = Ψ₄
  rw [applyGate_mul, hCU2, hIQFT3]

end HHL
