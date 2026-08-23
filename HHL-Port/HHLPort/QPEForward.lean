/-
  HHLPort.QPEForward
  ------------------
  **Shrinking the `hC` hypothesis: the QPE forward stage, proved.**

  `HHLPort.Pipeline.hhl_correct` assumes a circuit `C` carrying `Ψ₉` to `Ψ₆`
  (`hC`). That assumption covers three things: phase estimation, the ancilla
  rotation, and post-selection. This file discharges the first of them.

  Two results compose:

  * `Ladder.ladder_produces_phaseState` — Hadamards then controlled powers send
    `|0…0⟩ ⊗ |u⟩` to `phaseState t φ ⊗ |u⟩`;
  * `QuantumPhaseEstimation.main_exact_dyadic` (theirs) — `invQFT` sends
    `phaseState t φ` to `|j⟩` when `φ = j / 2ᵗ`.

  Chaining them gives the whole exact-dyadic QPE stage as a theorem. What
  remains inside `hC` after this is the rotation and post-selection layers.

  **Scope.** Exact dyadic phase only, matching `HHLData.henc`. The approximate
  case is `HHLPort.Approx` / `ApproxBridge` and is not wired in here.
-/

module

public import HHLPort.Ladder

@[expose] public section

namespace HHLPort

open QuantumAlg

variable {n : ℕ}

/-- **The QPE forward stage, proved.**

    Hadamards on the clock, then the controlled-power ladder, then the inverse
    QFT, carry `|0…0⟩ ⊗ |u⟩` to `|j⟩ ⊗ |u⟩` — the eigenphase read out exactly,
    the eigenstate undisturbed. -/
theorem qpe_forward_exact (U : Gate (Qubits n)) (t : ℕ)
    (u : PureState (Qubits n)) (j : Fin (2 ^ t)) (phi : ℝ)
    (hphi : phi = (j.val : ℝ) / (2 : ℝ) ^ t)
    (hu : U.applyVec (u : StateVector (Qubits n)) =
      Complex.exp (2 * Real.pi * phi * Complex.I) • (u : StateVector (Qubits n))) :
    ((invQFT t).tensor (1 : Gate (Qubits n))).applyVec
        ((ctrlPowOp U t).applyVec
          ((clockHadamard n t).applyVec
            (StateVector.tensor
              ((PureState.ket (0 : Fin (2 ^ t)) : PureState (Qubits t))
                : StateVector (Qubits t))
              (u : StateVector (Qubits n)))))
      = StateVector.tensor
          ((PureState.ket (R := Qubits t) j : PureState (Qubits t))
            : StateVector (Qubits t))
          (u : StateVector (Qubits n)) := by
  rw [ladder_produces_phaseState U t u phi hu, Gate.tensor_applyVec_tensor,
    QuantumPhaseEstimation.main_exact_dyadic t j phi hphi, Gate.one_applyVec]

end HHLPort
