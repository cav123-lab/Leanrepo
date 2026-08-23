/-
  HHL : A MerLean-style Lean 4 formalization of the Harrow–Hassidim–Lloyd
  quantum linear-systems algorithm.

  Source paper:
    A. Zaman, H. J. Morrell, H. Y. Wong,
    "A Step-by-Step HHL Algorithm Walkthrough to Enhance Understanding of
     Critical Quantum Computing Concepts", IEEE Access, vol. 3, 2022.
    (arXiv:2108.09004v4)

  This root module re-exports the whole library. Module dependency order:

    Basic        -- Hilbert spaces, qubits, registers, Dirac notation (V-2,3,6)
    Hermitian    -- Hermitian matrices, eigenpairs, spectral data    (V-1,8)
    Gates        -- unitary gates: Hadamard, X, controlled-U         (V-4,5,7)
    Encoding     -- basis/amplitude/Hamiltonian encoding, e^{iAt}    (V-9)
    Fourier      -- DFT, QFT, IQFT                                   (V-10,11,12)
    LinearSystem -- the LSP, x = A⁻¹b, eigenbasis solution           (Eq 1–7)
    PhaseEstimation -- QPE: clock superposition → eigenvalue encode  (Eq 11–21)
    Rotation     -- ancilla controlled rotation RY(θ)                (Eq 22, 42–48)
    Algorithm    -- Ψ₀…Ψ₉ pipeline and the main correctness theorem  (Eq 8–28)
    Example      -- the 4-qubit numerical worked example             (Section III)
    Classical    -- Gaussian elimination, CGM, complexity comparison (V-13,14)
    GateCompile  -- compile QFT block → gates; T-count / cost estimation (Phase B)

  Axioms introduced where Mathlib lacks the relevant machinery are collected
  and justified in `blueprint.md` and tagged `[HHL-AXIOM]` in source.
-/
import HHL.Basic
import HHL.Measurement
import HHL.CircuitSem
import HHL.Hermitian
import HHL.Gates
import HHL.Encoding
import HHL.Fourier
import HHL.Approx
import HHL.PermGate
import HHL.Kickback
import HHL.ShorClassical
import HHL.ShorChain
import HHL.LinearSystem
import HHL.PhaseEstimation
import HHL.Rotation
import HHL.Algorithm
import HHL.Example
import HHL.Classical
import HHL.GateCompile
import HHL.QFTRecursion
import HHL.QFTButterfly
import HHL.ResourceEstimate
import HHL.QFTAssembly
import HHL.HamiltonianSim
import HHL.SurfaceCode
import HHL.Stabilizer
