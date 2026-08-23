/-
  HHLPort.Algorithm
  -----------------
  **The heart of HHL correctness**: the state left in the b-register really is
  the normalized solution of `Ax = b`.

  Source: `HHL-Lean/HHL/Algorithm.lean`.

  The circuit computes with the *encoded* eigenvalues `λ̃ⱼ`, but the problem is
  posed in terms of `λⱼ`. They differ by the clock scale `c = 2^m t / 2π` —
  **the same constant for every `j`** — so it factors out of the eigenbasis sum
  and cancels against the normalization, leaving exactly `x/‖x‖`.

  If that scale varied with `j`, HHL would solve a different system. This module
  is where that is checked rather than assumed.

  Everything here lives on the **system register alone**: no tensors, no clock,
  no ancilla. The `Ψ₀…Ψ₉` plumbing over the joint register is a separate step
  (see the README).
-/

module

public import HHLPort.PhaseEstimation

@[expose] public section

namespace HHLPort

open QuantumAlg

variable {n : ℕ}

/-- **HHL problem data**: a linear system, a clock register, an evolution time,
    and an exact basis encoding of the scaled eigenvalues. -/
structure HHLData (n : ℕ) extends LSP n where
  /-- Number of clock qubits; `2 ^ clockQubits` is the eigenvalue resolution. -/
  clockQubits : ℕ
  /-- Evolution time. Positive — this fixes the *sign* of the clock scale. -/
  t : ℝ
  ht : 0 < t
  /-- The basis-encoded scaled eigenvalue `λ̃ⱼ`.

      Written `(Qubits clockQubits).Index`, not the defeq `Fin (2 ^ clockQubits)`
      — only the former lets `PureState.ket (enc j)` infer its `Register`. -/
  enc : (Qubits n).Index → (Qubits clockQubits).Index
  /-- Exact encoding: `λ̃ⱼ = 2^m λⱼ t / 2π`. -/
  henc : ∀ j, ((enc j).val : ℝ)
    = (2 : ℝ) ^ clockQubits * toLSP.eigenvalue j * t / (2 * Real.pi)

namespace HHLData

noncomputable section

variable (D : HHLData n)

/-- The uniform clock scale `c = 2^m t / 2π`, so `λ̃ⱼ = c·λⱼ` for every `j`. -/
def clockScale : ℝ := (2 : ℝ) ^ D.clockQubits * D.t / (2 * Real.pi)

theorem clockScale_pos : 0 < D.clockScale := by
  rw [clockScale]
  exact div_pos (mul_pos (by positivity) D.ht) (by positivity)

theorem lambdaTilde_eq_scale (j : (Qubits n).Index) :
    ((D.enc j).val : ℝ) = D.clockScale * D.toLSP.eigenvalue j := by
  rw [D.henc j, clockScale]; ring

/-- **The `Ψ₆` branch coefficient over the true eigenvalue**:
    `bⱼ/λ̃ⱼ = c⁻¹·(λⱼ⁻¹bⱼ)`. No hypotheses needed — with `0⁻¹ = 0` the identity
    survives the degenerate cases. -/
theorem branchCoeff_eq (j : (Qubits n).Index) :
    D.toLSP.bCoeff j / (((D.enc j).val : ℂ))
      = ((D.clockScale : ℝ) : ℂ)⁻¹
        * ((D.toLSP.eigenvalue j : ℂ)⁻¹ * D.toLSP.bCoeff j) := by
  have h : (((D.enc j).val : ℂ))
      = ((D.clockScale : ℝ) : ℂ) * ((D.toLSP.eigenvalue j : ℝ) : ℂ) := by
    exact_mod_cast congrArg (Complex.ofReal) (D.lambdaTilde_eq_scale j)
  rw [h, div_eq_mul_inv, mul_inv]
  ring

/-- **The `Ψ₆` b-register content is the closed-form solution, up to scale.** -/
theorem sum_branch_eq :
    (∑ j, (D.toLSP.bCoeff j / (((D.enc j).val : ℂ))) • D.toLSP.eigenvector j)
      = ((D.clockScale : ℝ) : ℂ)⁻¹ • D.toLSP.eigenSolution := by
  rw [LSP.eigenSolution, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [D.branchCoeff_eq j, smul_smul])

/-- Normalization constant of `Ψ₆` (Eq. 23): `𝒩 = √(Σⱼ‖bⱼ/λ̃ⱼ‖²)`. -/
def psi6Norm : ℝ :=
  Real.sqrt (∑ j, ‖D.toLSP.bCoeff j / (((D.enc j).val : ℂ))‖ ^ 2)

/-- `𝒩 = c⁻¹‖x‖`: the `Ψ₆` normalization is the solution norm, rescaled. -/
theorem psi6Norm_eq : D.psi6Norm = (D.clockScale)⁻¹ * ‖D.toLSP.eigenSolution‖ := by
  have hc : (0 : ℝ) < D.clockScale := D.clockScale_pos
  have hnc : ‖(((D.clockScale : ℝ) : ℂ))⁻¹‖ = (D.clockScale)⁻¹ := by
    rw [norm_inv]; congr 1; simp [abs_of_pos hc]
  have hterm : ∀ j, ‖D.toLSP.bCoeff j / (((D.enc j).val : ℂ))‖ ^ 2
      = ((D.clockScale)⁻¹) ^ 2
        * ‖(D.toLSP.eigenvalue j : ℂ)⁻¹ * D.toLSP.bCoeff j‖ ^ 2 := by
    intro j
    rw [D.branchCoeff_eq j, norm_mul, mul_pow, hnc]
  rw [psi6Norm, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum,
    ← LSP.solution_normSq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (le_of_lt (inv_pos.mpr hc)) (norm_nonneg _))]

/-- The normalized closed-form solution `x/‖x‖` — what HHL is supposed to leave
    in the b-register. -/
def normalizedSolution : StateVector (Qubits n) :=
  ((‖D.toLSP.eigenSolution‖ : ℝ) : ℂ)⁻¹ • D.toLSP.eigenSolution

/-- **HHL's output really is the solution.**

    `x/‖x‖ = 𝒩⁻¹ Σⱼ (bⱼ/λ̃ⱼ)|uⱼ⟩` — the clock scale cancels exactly.

    This is the step where "HHL outputs `A⁻¹b`" is *checked*. The circuit only
    ever sees `λ̃ⱼ`; that it nonetheless produces the solution of the original
    system is a consequence of `λ̃ⱼ = c·λⱼ` with `c` independent of `j`. -/
theorem normalizedSolution_eq (hlam : ∀ j, D.toLSP.eigenvalue j ≠ 0) :
    D.normalizedSolution
      = ∑ j, (((D.psi6Norm : ℝ) : ℂ)⁻¹
          * (D.toLSP.bCoeff j / (((D.enc j).val : ℂ)))) • D.toLSP.eigenvector j := by
  have hc : (0 : ℝ) < D.clockScale := D.clockScale_pos
  have hcC : ((D.clockScale : ℝ) : ℂ) ≠ 0 := by simpa using hc.ne'
  have hxC : ((‖D.toLSP.eigenSolution‖ : ℝ) : ℂ) ≠ 0 := by
    simpa using norm_ne_zero_iff.mpr (D.toLSP.eigenSolution_ne_zero hlam)
  have hsum : (∑ j, (((D.psi6Norm : ℝ) : ℂ)⁻¹
        * (D.toLSP.bCoeff j / (((D.enc j).val : ℂ)))) • D.toLSP.eigenvector j)
      = ((D.psi6Norm : ℝ) : ℂ)⁻¹ •
          ∑ j, (D.toLSP.bCoeff j / (((D.enc j).val : ℂ))) • D.toLSP.eigenvector j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [smul_smul])
  rw [hsum, D.sum_branch_eq, smul_smul, normalizedSolution]
  congr 1
  rw [psi6Norm_eq]
  push_cast
  field_simp

end

end HHLData

end HHLPort
