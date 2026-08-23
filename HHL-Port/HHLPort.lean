/-
  HHLPort
  -------
  The Harrow–Hassidim–Lloyd algorithm, rebased on `QuantumAlg.Core` for
  contribution to Lean-QuantumAlg.

  Source: `HHL-Lean/` in this repository, where `HHL_correct` is proved with
  **zero domain axioms** (`#print axioms HHL.HHL_correct` returns only
  `propext`, `Classical.choice`, `Quot.sound`).

  Module order (smallest and most Mathlib-like first):

    Smoke            -- setup + API check                     ✅ green
    LinearSystem     -- LSP, eigenbasis solution, Parseval     ✅ green, no `sorry`
    Encoding         -- e^{iAt}, spectral mapping, unitarity   [next]
    PhaseEstimation  -- QPEData, Ψ₂…Ψ₄  (try to consume their QPE)
    Rotation         -- ancilla rotation, Ψ₅
    Algorithm        -- Ψ₀…Ψ₉ and HHL_correct

  ---------------------------------------------------------------------------
  MODULES RECOVERED INTO THE BUILD GRAPH
  ---------------------------------------------------------------------------

  These existed in the source tree but were reachable from no import, so
  `lake build` never compiled them:

    Smoke       -- the v4.31 module-syntax and `QuantumAlg.Core` reachability
                   check, which is supposed to run BEFORE anything else
    QPEForward  -- `qpe_forward_exact`, discharging the phase-estimation part of
                   the `hC` hypothesis by composing
                   `Ladder.ladder_produces_phaseState` with the library's exact
                   QPE result
    RotGate     -- the ancilla rotation as a genuine unitary gate; without it the
                   rotation layer of `hC` has no circuit to refer to
-/
import HHLPort.LinearSystem
import HHLPort.Encoding
import HHLPort.PhaseEstimation
import HHLPort.Approx
import HHLPort.Algorithm
import HHLPort.Rotation
import HHLPort.ApproxBridge
import HHLPort.Pipeline
import HHLPort.Ladder
import HHLPort.BitPerm
import HHLPort.Addressing
import HHLPort.Example
import HHLPort.Smoke
import HHLPort.QPEForward
import HHLPort.RotGate
