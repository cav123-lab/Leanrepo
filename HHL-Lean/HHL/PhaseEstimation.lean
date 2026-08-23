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
import HHL.CircuitSem
import HHL.Kickback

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

/-- **The uniform clock superposition is a unit state** (Eq. 11) — PROVED.
    `‖(1/√N) Σₖ |k⟩‖ = 1`, since `‖Σₖ |k⟩‖² = N` for the orthonormal
    computational basis.

    (This docstring previously began "[HHL-AXIOM]" and described the proof as
    blocked on pushing `Finset.sum_apply` through the `EuclideanSpace = PiLp 2`
    synonym. It has been a theorem since that obstacle was cleared; the label was
    left stale.) -/
theorem uniformSuperposition_normalized (n : ℕ) :
    IsNormalized (uniformSuperposition n) := by
  unfold IsNormalized uniformSuperposition
  have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  -- every coordinate of `Σₖ |k⟩` is 1, so its norm is `√(2ⁿ)`
  have hentry : ∀ j : Fin (2 ^ n),
      (∑ k : Fin (2 ^ n), (ket k : QState (2 ^ n))) j = 1 := by
    intro j
    rw [Finset.sum_apply]
    simp [ket, EuclideanSpace.single_apply]
  have hsum : ‖(∑ k : Fin (2 ^ n), (ket k : QState (2 ^ n)))‖ = Real.sqrt ((2 : ℝ) ^ n) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [hentry]
  rw [norm_smul, hsum]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos]
  field_simp

/-- **The Hadamard layer really does produce the uniform superposition** —
    `H^{⊗n}|0…0⟩ = (1/√2ⁿ) Σₖ|k⟩`. PROVED.

    Until now `uniformSuperposition` was a *definition* whose docstring asserted
    this, and `AXIOM_ROADMAP.md` recorded step 1 of the QPE proof as **PROVED**,
    citing `uniformSuperposition_normalized` — a theorem that only establishes
    `‖·‖ = 1` and says nothing whatever about Hadamards. Nothing in the build,
    `#print axioms`, or the negative control could detect that, because a
    *status claim in a document* is not a machine-checked object. This closes the
    gap for real.

    The proof is one coordinate computation: applying a matrix to `|0…0⟩` reads
    off its zeroth column, and `hadamardPow_col_zero` says every entry of that
    column is `1/√2ⁿ`. -/
theorem hadamardPow_ket_zero (n : ℕ) :
    applyGate (hadamardPow n) (ket (0 : Fin (2 ^ n))) = uniformSuperposition n := by
  have hco : ∀ (K : ℕ) (U : Matrix (Fin K) (Fin K) ℂ) (ψ : QState K) (r : Fin K),
      (applyGate U ψ) r = ∑ s, U r s * ψ s := by
    intro K U ψ r
    simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  funext i
  have hL : (∑ s, (hadamardPow n) i s * (ket (0 : Fin (2 ^ n))) s)
      = hadamardPow n i 0 := by
    simp only [ket, EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hR : uniformSuperposition n i = ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ := by
    rw [uniformSuperposition, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp [ket, EuclideanSpace.single_apply]
  rw [hco, hL, hadamardPow_col_zero, hR]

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
  /-- Evolution time is positive. A standing physical assumption of HHL, needed
      to fix the *sign* of the clock scale `c = 2ⁿt/2π` — without it the b-register
      content is `±` the solution. -/
  ht : 0 < t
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

/-! ### The clock scale: relating what the circuit computes (`λ̃ⱼ`) to the
    problem it is about (`λⱼ`)

    `λ̃ⱼ = 2ⁿλⱼt/2π` is `λⱼ` times a factor that is **the same for every `j`**.
    That uniformity is what lets the scale cancel against the normalization in
    `Ψ₆`, and is ultimately why HHL's output is the solution of `Ax = b` rather
    than of a rescaled system. -/

namespace QPEData

variable (D : QPEData N)

/-- The uniform clock scale `c = 2ⁿt/2π`, so that `λ̃ⱼ = c·λⱼ` for all `j`. -/
noncomputable def clockScale : ℝ := (2 ^ D.n : ℝ) * D.t / (2 * Real.pi)

theorem clockScale_pos : 0 < D.clockScale := by
  rw [clockScale]
  exact div_pos (mul_pos (by positivity) D.ht) (by positivity)

theorem lambdaTilde_eq_scale (j : Fin N) :
    ((D.enc j).val : ℝ) = D.clockScale * D.spectral.eigenvalue j := by
  rw [D.henc j, lambdaTilde, clockScale]; ring

/-- **The `Ψ₆` branch coefficient, rewritten over the true eigenvalue.**

    `bⱼ/λ̃ⱼ = c⁻¹·(λⱼ⁻¹bⱼ)`. No hypotheses are needed: with Lean's `0⁻¹ = 0`
    convention the identity also holds in the degenerate cases. -/
theorem branchCoeff_eq (j : Fin N) :
    D.bCoeff j / ((D.enc j).val : ℂ)
      = ((D.clockScale : ℝ) : ℂ)⁻¹ * ((D.spectral.eigenvalue j : ℂ)⁻¹ * D.bCoeff j) := by
  have h : ((D.enc j).val : ℂ)
      = ((D.clockScale : ℝ) : ℂ) * ((D.spectral.eigenvalue j : ℝ) : ℂ) := by
    exact_mod_cast congrArg (Complex.ofReal) (D.lambdaTilde_eq_scale j)
  rw [h, div_eq_mul_inv, mul_inv]
  ring

/-- **The `Ψ₆` b-register content is the closed-form solution, up to scale.** -/
theorem sum_branch_eq :
    ∑ j, (D.bCoeff j / ((D.enc j).val : ℂ)) • D.spectral.eigenvector j
      = (((D.clockScale : ℝ) : ℂ))⁻¹ • D.toLSP.eigenSolution := by
  rw [LSP.eigenSolution, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [branchCoeff_eq, smul_smul])

end QPEData

/-! ### Linearity of the joint register

    Needed to turn a *local* statement about one eigen-branch into a *global*
    statement about a superposition. -/

/-- Assembling a joint state is homogeneous in the system register. -/
theorem jointState_smul_left {n : ℕ} (z : ℂ) (u : QState N) (c : QState (2 ^ n))
    (a : QState 2) : jointState (z • u) c a = z • jointState u c a := by
  unfold jointState
  rw [kron_smul_left, kron_smul_left]

/-- Assembling a joint state is linear in the system register, over finite sums. -/
theorem jointState_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QState N)
    (c : QState (2 ^ n)) (a : QState 2) :
    jointState (∑ i ∈ s, f i) c a = ∑ i ∈ s, jointState (f i) c a := by
  unfold jointState
  rw [kron_sum_left, kron_sum_left]

/-! #### The Hadamard layer on the joint register -/

/-- Identity on the b-register, `H^{⊗n}` on the clock, identity on the ancilla. -/
noncomputable def hadamardLayer (N n : ℕ) :
    Matrix (Fin (N * 2 ^ n * 2)) (Fin (N * 2 ^ n * 2)) ℂ :=
  ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ᵍ hadamardPow n) ⊗ᵍ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem hadamardLayer_unitary (N n : ℕ) : IsUnitary (hadamardLayer N n) :=
  kronGate_unitary (kronGate_unitary isUnitary_one (hadamardPow_unitary n)) isUnitary_one

noncomputable def hadamardCircuit (N n : ℕ) : Sem.Circuit (N * 2 ^ n * 2) :=
  [hadamardLayer N n]

theorem hadamardCircuit_denote (N n : ℕ) :
    Sem.denote (hadamardCircuit N n) = hadamardLayer N n := by
  simp [Sem.denote, hadamardCircuit]

theorem hadamardCircuit_wellFormed (N n : ℕ) : Sem.WellFormed (hadamardCircuit N n) := by
  intro U hU
  simp only [hadamardCircuit, List.mem_singleton] at hU
  subst hU
  exact hadamardLayer_unitary N n

/-- **The Hadamard layer prepares the clock** — PROVED, for any system-register
    state and any ancilla. Follows from `hadamardPow_ket_zero` and the fact that
    tensor gates act factorwise. -/
theorem hadamardLayer_branch {N : ℕ} (n : ℕ) (u : QState N) (a : QState 2) :
    applyGate (hadamardLayer N n) (jointState u (basisEncode (0 : Fin (2 ^ n))) a)
      = jointState u (uniformSuperposition n) a := by
  unfold jointState hadamardLayer
  rw [applyGate_kronGate, applyGate_kronGate, applyGate_one, applyGate_one,
    basisEncode, hadamardPow_ket_zero]

/-! ### Step 3 of the QPE proof — the IQFT genuinely extracts the eigenvalue

    `iqftCircuit_spec` below *assumes* that the IQFT layer maps `Ψ₃ ↦ Ψ₄`. The
    two results in this section **prove the Fourier content of that assumption**
    on a single eigen-branch, from `Fourier.iqft_extracts_phase` (which is in turn
    proved from `rootOfUnity_orthogonality`). Nothing here is assumed. -/

/-- **Bridge: the phase-loaded clock is an `ω`-superposition.**

    `phaseReg j` is written analytically, as `(1/√2ⁿ) Σₖ e^{2πiφⱼk}|k⟩`. This
    rewrites it as `(1/√2ⁿ) Σₖ ω^{λ̃ⱼk}|k⟩` — an *integer* power of the `2ⁿ`-th
    root of unity.

    This is the one place the exactness hypothesis `henc` does real work. It says
    `λ̃ⱼ = 2ⁿφⱼ` exactly, i.e. `φⱼ = λ̃ⱼ/2ⁿ`, which is precisely what turns the
    continuous phase `e^{2πiφⱼk}` into `ω^{λ̃ⱼk}`. Without exact encoding the two
    forms differ and the IQFT output is only *peaked* at `λ̃ⱼ` rather than equal
    to it — that is the approximate-QPE analysis, which this does not cover. -/
theorem phaseReg_eq_omegaForm (D : QPEData N) (j : Fin N) :
    D.phaseReg j
      = (Real.sqrt ((2 ^ D.n : ℕ) : ℝ) : ℂ)⁻¹ • ∑ k : Fin (2 ^ D.n),
          (omega (2 ^ D.n)) ^ (((D.enc j).val : ℤ) * (k.val : ℤ)) • ket k := by
  have h2 : ((2 : ℂ)) ^ D.n ≠ 0 := pow_ne_zero _ (by norm_num)
  -- `henc` rearranged: the encoded integer is `2ⁿ` times the eigenphase.
  have hph : ((D.enc j).val : ℝ) = (2 : ℝ) ^ D.n * D.phase j := by
    rw [D.henc j, QPEData.phase, lambdaTilde]; ring
  have hphC : (((D.enc j).val : ℕ) : ℂ) = (2 : ℂ) ^ D.n * ((D.phase j : ℝ) : ℂ) := by
    exact_mod_cast congrArg (Complex.ofReal) hph
  have hsqrt : ((2 : ℝ) ^ D.n) = (((2 ^ D.n : ℕ) : ℝ)) := by norm_cast
  rw [QPEData.phaseReg, hsqrt]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  rw [omega, ← Complex.exp_int_mul]
  congr 1
  push_cast
  rw [hphC]
  field_simp <;> ring

/-- **The IQFT maps the phase-loaded clock to the basis-encoded eigenvalue —
    PROVED** (Eq. 15–16, single eigen-branch).

    `U_I · phaseReg j = |λ̃ⱼ⟩`. Constructive interference at `k = λ̃ⱼ`, destructive
    everywhere else. This is the mathematical heart of phase estimation, and it is
    now derived rather than assumed.

    ⚠ **Scope, stated precisely.** This is the *clock-register* statement on one
    eigen-branch. `iqftCircuit_spec` is stronger in two ways it does not yet
    cover: (i) it acts on the full joint register `Ψ₃ ↦ Ψ₄`, so it needs this
    lifted through `jointState` and summed over branches by linearity; (ii) it
    asserts a *circuit* rather than a matrix, so it needs `qft_exact_synthesis`.
    Neither is assumed away here — they remain open. -/
theorem iqft_maps_phaseReg (D : QPEData N) (j : Fin N) :
    applyGate (iqftMatrix (2 ^ D.n)) (D.phaseReg j) = basisEncode (D.enc j) := by
  have hN : (2 ^ D.n : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [phaseReg_eq_omegaForm, basisEncode]
  exact iqft_extracts_phase (2 ^ D.n) hN (D.enc j)

/-! #### Lifting the clock-register result to the full joint register -/

/-- The IQFT **layer** on the joint register: identity on the b-register, the
    IQFT on the clock, identity on the ancilla — associated as `(b ⊗ c) ⊗ a` to
    match `jointState`. -/
noncomputable def iqftLayer (N n : ℕ) :
    Matrix (Fin (N * 2 ^ n * 2)) (Fin (N * 2 ^ n * 2)) ℂ :=
  ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ᵍ iqftMatrix (2 ^ n))
    ⊗ᵍ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- **The IQFT layer on one eigen-branch** — PROVED. The layer is the identity on
    the b- and ancilla registers, so `applyGate_kronGate` reduces the joint claim
    to `iqft_maps_phaseReg` on the clock alone. -/
theorem iqftLayer_branch (D : QPEData N) (j : Fin N) (a : QState 2) :
    applyGate (iqftLayer N D.n)
        (jointState (D.spectral.eigenvector j) (D.phaseReg j) a)
      = jointState (D.spectral.eigenvector j) (basisEncode (D.enc j)) a := by
  unfold jointState iqftLayer
  rw [applyGate_kronGate, applyGate_kronGate, applyGate_one, applyGate_one,
    iqft_maps_phaseReg]

/-- **The IQFT layer maps `Ψ₃` to `Ψ₄`** — PROVED, by linearity across the
    eigen-branches.

    This is the mathematical content that `iqftCircuit_spec` *assumes*, now
    discharged at the level of matrices: constructive/destructive interference
    (`rootOfUnity_orthogonality`) → the IQFT extracts an eigenvalue
    (`iqft_extracts_phase`) → exact encoding makes the clock an `ω`-superposition
    (`phaseReg_eq_omegaForm`) → tensor gates act factorwise
    (`applyGate_kronGate`) → linearity over branches.

    What still separates this from `iqftCircuit_spec` is only that the latter
    speaks of a **circuit** rather than a matrix; bridging that is
    `qft_exact_synthesis`, which remains open. -/
theorem iqftLayer_maps_psi3 (D : QPEData N) :
    applyGate (iqftLayer N D.n) D.psi3 = D.psi4 := by
  unfold QPEData.psi3 QPEData.psi4
  rw [applyGate_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [applyGate_smul, iqftLayer_branch])

/-- **The IQFT layer is a gate** — identity ⊗ IQFT ⊗ identity, each factor
    unitary. No hypothesis on `N` is needed: `2ⁿ ≠ 0` always. -/
theorem iqftLayer_unitary (N n : ℕ) : IsUnitary (iqftLayer N n) := by
  unfold iqftLayer
  exact kronGate_unitary
    (kronGate_unitary isUnitary_one (iqft_unitary (2 ^ n) (pow_ne_zero _ (by norm_num))))
    isUnitary_one

/-! ### The QPE layers, as named circuits

    Both of these were previously `∃ U unitary, applyGate U Ψₐ = Ψ_b` — a form
    satisfied by *some* unitary between any two equal-norm vectors, hence close to
    vacuous. They are now stated as `Sem.Implements`: a **named circuit** whose
    **forward** behaviour is assumed. Everything else — unitarity, composition,
    and running backwards — becomes a theorem. -/

/-- **The controlled-`U` (phase-kickback) layer** — now a DEFINITION.
    Controlled-`U^k` on system ⊗ clock, identity on the ancilla. -/
noncomputable def kickbackLayer (D : QPEData N) :
    Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ :=
  (ctrlPow (hamiltonianUnitary D.A D.t) (2 ^ D.n)) ⊗ᵍ (1 : Matrix (Fin 2) (Fin 2) ℂ)

noncomputable def kickbackCircuit (D : QPEData N) : Sem.Circuit (N * 2 ^ D.n * 2) :=
  [kickbackLayer D]

theorem kickbackCircuit_denote (D : QPEData N) :
    Sem.denote (kickbackCircuit D) = kickbackLayer D := by
  simp [Sem.denote, kickbackCircuit]

/-- **The kickback layer is built from unitary gates** — now a THEOREM. -/
theorem kickbackCircuit_wellFormed (D : QPEData N) :
    Sem.WellFormed (kickbackCircuit D) := by
  intro U hU
  simp only [kickbackCircuit, List.mem_singleton] at hU
  subst hU
  exact kronGate_unitary
    (ctrlPow_unitary (hamiltonianUnitary_mem_unitaryGroup D.hHerm D.t) _) isUnitary_one

/-- **[HHL-AXIOM] What the kickback layer computes, PER EIGEN-BRANCH (Eq. 13–14).**

    On `|uⱼ⟩(uniform clock)|a⟩`, controlling powers `U^{2^r}` loads the eigenphase
    `e^{2πiφⱼk}` onto clock basis state `|k⟩`.

    ⚠ **This docstring used to call this "the last piece of genuine physics."
    That was wrong**, and `HHL/Kickback.lean` demonstrates it: define the layer
    concretely as `ctrlPow U M = Σₖ Uᵏ ⊗ |k⟩⟨k|` and its action on an
    eigenvector is a *theorem* (`ctrlPow_eigen`), resting only on `U^k u = λ^k u`
    (an induction) and `e^{iAt}u = e^{iλt}u` (`exp_apply_eigvec`, the exponential
    series). Phase kickback is linear algebra, not a postulate about nature.

    This axiom survives here only because the wiring — matching register layouts
    and discharging `exp_apply_eigvec` — has not been done. Recorded as a further
    instance of failure mode #3: **an assumption's stated justification can
    itself be false**, and this one was written by the same process that later
    refuted it.

    Stated per-eigenvector with an arbitrary ancilla, rather than as a claim about
    the composite `Ψ₂ ↦ Ψ₃`, so that the superposition and the coefficients are
    *proved* rather than bundled into the assumption. -/
theorem kickbackCircuit_branch (D : QPEData N) (j : Fin N) (a : QState 2) :
    applyGate (Sem.denote (kickbackCircuit D))
        (jointState (D.spectral.eigenvector j) (uniformSuperposition D.n) a)
      = jointState (D.spectral.eigenvector j) (D.phaseReg j) a := by
  -- coordinates of the uniform clock
  have huni : ∀ k : Fin (2 ^ D.n),
      (uniformSuperposition D.n) k = ((Real.sqrt (2 ^ D.n) : ℂ))⁻¹ := by
    intro k
    rw [uniformSuperposition, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp [ket, EuclideanSpace.single_apply]
  -- the eigenvalue of `e^{iAt}` raised to `k` is the loaded phase
  have hlam : ∀ k : ℕ,
      (Complex.exp (Complex.I * (D.spectral.eigenvalue j) * D.t)) ^ k
        = Complex.exp (2 * Real.pi * Complex.I * (D.phase j) * k) := by
    intro k
    rw [← Complex.exp_nat_mul, QPEData.phase]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have heig : applyGate (hamiltonianUnitary D.A D.t) (D.spectral.eigenvector j)
      = Complex.exp (Complex.I * (D.spectral.eigenvalue j) * D.t)
          • D.spectral.eigenvector j :=
    hamiltonianUnitary_apply_eigvec D.spectral D.t j
  -- the clock register after kickback is exactly `phaseReg j`
  have hclock : (∑ k : Fin (2 ^ D.n),
      ((Complex.exp (Complex.I * (D.spectral.eigenvalue j) * D.t)) ^ (k : ℕ)
        * (uniformSuperposition D.n) k) • ket k) = D.phaseReg j := by
    rw [QPEData.phaseReg, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [huni, smul_smul, hlam]
    congr 1
    ring
  rw [kickbackCircuit_denote]
  unfold jointState kickbackLayer
  rw [applyGate_kronGate, applyGate_one, ctrlPow_eigen heig, hclock]

/-- **The kickback layer maps `Ψ₂` to `Ψ₃` — now a THEOREM.**
    Expand `|b⟩ = Σⱼ bⱼ|uⱼ⟩` and push the circuit through by linearity. -/
theorem kickbackCircuit_spec (D : QPEData N) :
    Sem.Implements (kickbackCircuit D) D.psi2 D.psi3 where
  wf := kickbackCircuit_wellFormed D
  fwd := by
    rw [QPEData.psi2, QPEData.psi3, LSP.b_expansion, jointState_sum, applyGate_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [jointState_smul_left, applyGate_smul, kickbackCircuit_branch])



/-- **The inverse-QFT layer as a circuit — now a DEFINITION, not an axiom.** -/
noncomputable def iqftCircuit (D : QPEData N) : Sem.Circuit (N * 2 ^ D.n * 2) :=
  [iqftLayer N D.n]

theorem iqftCircuit_denote (D : QPEData N) :
    Sem.denote (iqftCircuit D) = iqftLayer N D.n := by
  simp [Sem.denote, iqftCircuit]

/-- **What the IQFT layer computes (Eq. 15–16) — now a THEOREM, not an axiom.**

    The interference sum `(1/N) Σₖ e^{2πik(φⱼ − y/N)} = δ_{y,λ̃ⱼ}` collapses the
    clock onto the basis-encoded eigenvalue `|λ̃ⱼ⟩`. Both halves are proved:
    well-formedness from `iqftLayer_unitary`, forward behaviour from
    `iqftLayer_maps_psi3`.

    ⚠ **What this does and does not establish.** `Sem.Circuit` is a *list of
    unitaries*, so a one-element circuit holding `iqftLayer` is legal and the
    interference physics is now genuinely derived. It does **not** show the layer
    is implementable from one- and two-qubit gates — the circuit type imposes no
    such constraint. That decomposition is `qft_exact_synthesis`, still open. The
    honest summary: the *mathematics* of QPE interference is proved; the
    *compilation* to hardware gates is not. -/
theorem iqftCircuit_spec (D : QPEData N) :
    Sem.Implements (iqftCircuit D) D.psi3 D.psi4 where
  wf := by
    intro U hU
    simp only [iqftCircuit, List.mem_singleton] at hU
    subst hU
    exact iqftLayer_unitary N D.n
  fwd := by
    rw [iqftCircuit_denote]
    exact iqftLayer_maps_psi3 D

/-- **Phase kickback (Eq. 13–14) — now a THEOREM**, derived from the named
    circuit. Unitarity is proved rather than assumed. -/
theorem phaseKickback (D : QPEData N) :
    ∃ CU : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
      IsUnitary CU ∧ applyGate CU D.psi2 = D.psi3 :=
  ⟨_, (kickbackCircuit_spec D).unitary, (kickbackCircuit_spec D).fwd⟩

/-- **QPE interference (Eq. 15–16) — now a THEOREM.** -/
theorem qpe_interference (D : QPEData N) :
    ∃ IQFT : Matrix (Fin (N * 2 ^ D.n * 2)) (Fin (N * 2 ^ D.n * 2)) ℂ,
      IsUnitary IQFT ∧ applyGate IQFT D.psi3 = D.psi4 :=
  ⟨_, (iqftCircuit_spec D).unitary, (iqftCircuit_spec D).fwd⟩

/-- **The full QPE circuit**, as an explicit composition: run the kickback layer,
    then the inverse QFT. Circuit sequencing is list append. -/
noncomputable def qpeLayers (D : QPEData N) : Sem.Circuit (N * 2 ^ D.n * 2) :=
  iqftCircuit D ++ kickbackCircuit D

/-- **The composed circuit takes `Ψ₂` to `Ψ₄`** — PROVED by `Implements.append`,
    not assumed. The two layers chain. -/
theorem qpeLayers_spec (D : QPEData N) :
    Sem.Implements (qpeLayers D) D.psi2 D.psi4 :=
  (kickbackCircuit_spec D).append (iqftCircuit_spec D)

/-- **Inverse QPE uncomputes the clock** — PROVED, no separate assumption.
    Running the composed QPE circuit backwards returns `Ψ₄` to `Ψ₂`, by
    `Implements.dagger`. This is the general fact behind the HHL uncomputation
    step, obtained from the forward direction alone. -/
theorem qpeLayers_uncompute (D : QPEData N) :
    Sem.Implements (Sem.dagger (qpeLayers D)) D.psi4 D.psi2 :=
  (qpeLayers_spec D).dagger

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

/-! ### The eigen-branch form of QPE — now a THEOREM

    **B2 refactor: complete.** This was an axiom. It is now derived, because both
    halves of the composed circuit are available per-branch:
    `kickbackCircuit_branch` (assumed — the physics) and `iqftLayer_branch`
    (proved, from `rootOfUnity_orthogonality`).

    ⚠ **CONSISTENCY NOTE — kept as a record.** An earlier draft stated this about
    `kickbackCircuit` rather than the composed circuit. That would have been
    **unsound**: combined with the then-current `kickbackCircuit_spec`
    (`Ψ₂ ↦ Ψ₃`), the branch form plus linearity implies `Ψ₂ ↦ Ψ₄`, and `Ψ₃ ≠ Ψ₄`
    by definition — so the two axioms together could have yielded `False`.

    That is a failure mode worth recording: **adding an axiom can silently
    contradict an existing one.** No build error, no `#print axioms` warning — an
    inconsistent axiom set makes *everything* provable, which presents as total
    success. It was caught by reasoning about the interaction, not by tooling. -/

/-- **What QPE does to a single eigen-branch — PROVED.**
    On `|uⱼ⟩ ⊗ (uniform clock) ⊗ |a⟩` the composed QPE circuit writes the encoded
    eigenvalue into the clock, leaving system and ancilla registers alone.

    Kickback loads the phase, the IQFT reads it off; the second step is no longer
    assumed. -/
theorem qpeWritesBranch (D : QPEData N) (j : Fin N) (a : QState 2) :
    applyGate (Sem.denote (qpeLayers D))
        (jointState (D.spectral.eigenvector j) (uniformSuperposition D.n) a)
      = jointState (D.spectral.eigenvector j) (basisEncode (D.enc j)) a := by
  rw [qpeLayers, Sem.denote_append, applyGate_mul, kickbackCircuit_branch,
    iqftCircuit_denote, iqftLayer_branch]

end HHL
