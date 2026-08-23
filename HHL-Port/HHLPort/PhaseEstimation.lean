/-
  HHLPort.PhaseEstimation
  -----------------------
  **A bridge, not a port.**

  `QuantumAlg.Algorithms.QPE` already supplies everything the source project's
  `PhaseEstimation.lean` proved about the phase register:

    ours                    theirs
    ----                    ------
    `phaseReg` / `phaseState`   `phaseState`
    `pow_apply_eigen`           `Gate.applyVec_pow_eigenstate`
    `iqft_extracts_phase`       `QuantumPhaseEstimation.main_exact_dyadic`
    `iqft_amplitude`            `invQFT_phaseState_apply_geometricSum`
    kickback                    `controlled_pow_kickback`

  So none of that is ported. What their library does **not** have is a way to
  *obtain* a `QPEEigenstateInput`: its `eigenstate_eq` field assumes
  `U|u⟩ = e^{2πiφ}|u⟩` and nothing constructs such a `U` from a physical
  Hamiltonian.

  That is exactly what `HHLPort.Encoding` supplies. This module is the join: it
  turns a Hermitian `A` and an eigenindex into a QPE input, so their phase
  estimation can be applied to `e^{iAt}` — the step HHL needs and their library
  is missing.
-/

module

public import HHLPort.LinearSystem
public import HHLPort.Encoding
public import QuantumAlg.Algorithms.QPE

@[expose] public section

namespace HHLPort

open QuantumAlg

variable {n : ℕ}

namespace LSP

noncomputable section

variable (P : LSP n)

/-- Eigenvectors of a Hermitian operator are unit vectors — they come from an
    orthonormal basis. -/
theorem norm_eigenvector (j : (Qubits n).Index) : ‖P.eigenvector j‖ = 1 :=
  P.hHerm.eigenvectorBasis.orthonormal.norm_eq_one j

/-- The `j`-th eigenvector, packaged as a `PureState`. -/
def eigenPureState (j : (Qubits n).Index) : PureState (Qubits n) :=
  PureState.ofVec (P.eigenvector j) (P.norm_eigenvector j)

/-- The eigenphase `φⱼ = λⱼt / 2π`, in the convention `QPEEigenstateInput` uses
    (`U|u⟩ = e^{2πiφ}|u⟩`). -/
def eigenPhase (t : ℝ) (j : (Qubits n).Index) : ℝ :=
  P.eigenvalue j * t / (2 * Real.pi)

/-- **The bridge: a linear-system problem yields a QPE input.**

    `U = e^{iAt}` is unitary (`hamiltonianUnitary_mem_unitaryGroup`), each
    eigenvector of `A` is an eigenstate of `U` (`exp_apply_eigvec`), and the
    eigenvalue is `e^{iλⱼt} = e^{2πiφⱼ}` with `φⱼ = λⱼt/2π`.

    With this, `QuantumPhaseEstimation.main` applies directly to HHL. -/
def qpeInput (t : ℝ) (j : (Qubits n).Index) : QPEEigenstateInput n where
  unitary :=
    Gate.ofUnitary (hamiltonianUnitary P.A t)
      (hamiltonianUnitary_mem_unitaryGroup P.hHerm t)
  eigenstate := P.eigenPureState j
  phase := P.eigenPhase t j
  eigenstate_eq := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have heig := exp_apply_eigvec (P.apply_eigenvector j) t
    -- `e^{iλt}` and `e^{2πiφ}` agree once `φ = λt/2π` is substituted
    have hphase : Complex.exp (Complex.I * (P.eigenvalue j) * t)
        = Complex.exp (2 * Real.pi * (P.eigenPhase t j) * Complex.I) := by
      congr 1
      rw [eigenPhase]
      push_cast
      field_simp
    show HilbertOperator.applyVec (hamiltonianUnitary P.A t) (P.eigenvector j)
      = _ • (P.eigenvector j)
    rw [heig, hphase]

end

end LSP

end HHLPort
