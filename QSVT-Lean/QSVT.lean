/-
  QSVT : A MerLean-style Lean 4 formalization of the Quantum Singular Value
  Transformation — the "grand unification" of quantum algorithms.

  Primary sources:
    A. Gilyén, Y. Su, G. H. Low, N. Wiebe,
    "Quantum singular value transformation and beyond: exponential improvements
     for quantum matrix arithmetics", STOC 2019 (arXiv:1806.01838).
    J. M. Martyn, Z. M. Rossi, A. K. Tan, I. L. Chuang,
    "A Grand Unification of Quantum Algorithms", PRX Quantum 2, 040203 (2021)
     (arXiv:2105.02859).

  Built as a deliberate mirror of the sibling `HHL-Lean` project: same module
  ladder, same axiom policy, same verification story. HHL is a *special case* of
  QSVT (matrix inversion = applying the polynomial 1/x to the singular values),
  so the two projects share a spine on purpose.

  Module dependency order:

    Basic        -- Hilbert spaces, qubits, registers, unitarity   (shared spine)
    Chebyshev    -- Chebyshev polynomials, the basis QSP achieves
    BlockEncoding-- (α, a, ε)-block-encodings: how A enters a unitary
    QSP          -- Quantum Signal Processing: the single-qubit engine
    Qubitization -- the walk operator; SU(2) invariant subspaces
    QSVT         -- the transformation itself: p(A) from p and a block-encoding
    Applications -- matrix inversion (⇒ HHL), Hamiltonian sim, amplitude amp,
                    search — all as one theorem with different polynomials
    GateCompile  -- compile QSVT blocks → gates; phase-sequence cost
    ResourceEstimate -- query/T-count formulas (automatic cost estimation)
    SurfaceCode  -- fault-tolerant overhead arithmetic
    Stabilizer   -- proved stabilizer-code layer (QEC from first principles)

  ---------------------------------------------------------------------------
  MODULES RECOVERED INTO THE BUILD GRAPH
  ---------------------------------------------------------------------------

  The following were present in the source tree but reachable from no import,
  so `lake build` never compiled them. A proof outside the build graph is
  checked by nothing — the same defect this project documents in its resource
  layer, where a gate count was a true theorem about an unconnected object.

    GateSemantics    -- `denote_qspGates`: the counted gate list IS the QSP
                        sequence. Without it the cost model is decoration.
    Unsound          -- the record of the `qsp_characterization` refutation, and
                        the regression that the repaired axiom is satisfiable at
                        `d = 0`. A regression test that is not compiled protects
                        nothing.
    RealImagPart     -- real/imaginary parts of complex-coefficient polynomials
    DegreeAux        -- degree bookkeeping
    SumSq            -- Brahmagupta–Fibonacci and completed-square algebra
    NonnegSumSq      -- `isSumSq_of_nonneg` / `isSumSq_iff_nonneg`: the result
                        offered upstream to Mathlib
    SelfInversive    -- the self-inversive functional equation  (Fejér–Riesz)
    ConjRoots        -- the root pairing α ↦ 1/conj α           (Fejér–Riesz)
    MinArg           -- argument selection                       (Fejér–Riesz)
    IntervalQuotient -- interval-case descent                    (Lukács)
    EndpointPair     -- endpoint pairing divisibility            (Lukács)
    Jordan           -- the algebraic core of Jordan's lemma, toward
                        `qubitization_lifting`

  Axiom policy (identical to HHL-Lean): anything Mathlib cannot yet support is
  introduced as an `axiom` tagged `[QSVT-AXIOM]` with a justification. There are
  no silent `sorry`s. Run `Verify.lean` and read the `#print axioms` output to
  see the complete trust boundary as reported by the Lean kernel itself.

  Note: `NegativeControl.lean` is deliberately NOT imported here. It contains an
  intentional `sorry` demonstrating that Lean reports gaps rather than hiding
  them, and must stay outside the library.
-/
import QSVT.Basic
import QSVT.Chebyshev
import QSVT.BlockEncoding
import QSVT.QSP
import QSVT.Qubitization
import QSVT.QSVT
import QSVT.Applications
import QSVT.Example
import QSVT.GateCompile
import QSVT.ResourceEstimate
import QSVT.Stabilizer
import QSVT.GateSemantics
import QSVT.Unsound
import QSVT.UnsoundQubitization
import QSVT.RealImagPart
import QSVT.DegreeAux
import QSVT.SumSq
import QSVT.NonnegSumSq
import QSVT.SelfInversive
import QSVT.ConjRoots
import QSVT.MinArg
import QSVT.IntervalQuotient
import QSVT.EndpointPair
import QSVT.Jordan
import QSVT.SingularValues
import QSVT.Bridge
import QSVT.Block2D
import QSVT.Theorem
import QSVT.QSPPeel
import QSVT.CircleRoot
import QSVT.PairFactor
import QSVT.FejerRiesz
import QSVT.EvenLift
import QSVT.ChebyshevAux
import QSVT.EvenPart
import QSVT.ChebFit
import QSVT.Completion
import QSVT.InversePoly
