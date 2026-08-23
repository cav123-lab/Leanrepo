/-
  HHL.PermGate
  ------------
  **Permutation gates**: the unitary `P_σ|k⟩ = |σ k⟩` for `σ` a permutation of
  the computational basis. These are the classical-reversible operations.

  Written for Shor's algorithm, where the oracle is modular multiplication
  `|y⟩ ↦ |ay mod N⟩`. The point of this module is that the *eigenvector
  structure* Shor depends on is a fact about **orbits of a permutation**, not
  about arithmetic — so it is proved here once, generically, and modular
  exponentiation becomes an instance.

  `P_σ` is a genuine gate, not an assumption: unitarity is proved from
  `P_σ P_τ = P_{στ}` and `(P_σ)ᴴ = P_{σ⁻¹}`.
-/
import HHL.Fourier

open scoped BigOperators
open Matrix

namespace HHL

variable {N : ℕ}

/-- Coordinates of a gate action (local helper). -/
private theorem coord (U : Matrix (Fin N) (Fin N) ℂ) (ψ : QState N) (r : Fin N) :
    (applyGate U ψ) r = ∑ s, U r s * ψ s := by
  simp [applyGate, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

/-- The **permutation gate** `P_σ`: entry `(i,j)` is `1` exactly when `i = σ j`. -/
noncomputable def permMatrix (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem permMatrix_apply (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permMatrix σ i j = if i = σ j then 1 else 0 := rfl

/-- **A permutation gate permutes the computational basis**: `P_σ|k⟩ = |σ k⟩`. -/
theorem permMatrix_ket (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    applyGate (permMatrix σ) (ket k) = ket (σ k) := by
  funext i
  rw [coord]
  have hterm : ∀ s : Fin N, permMatrix σ i s * (ket k) s
      = if s = k then (if i = σ k then (1 : ℂ) else 0) else 0 := by
    intro s
    by_cases h : s = k
    · subst h; simp [permMatrix_apply, ket, EuclideanSpace.single_apply]
    · simp [ket, EuclideanSpace.single_apply, h]
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_ite_eq']
  simp [ket, EuclideanSpace.single_apply]

@[simp] theorem permMatrix_one : permMatrix (1 : Equiv.Perm (Fin N)) = 1 := by
  ext i j
  rw [permMatrix_apply, Matrix.one_apply]
  rfl

/-- **Permutation gates compose**: `P_σ P_τ = P_{στ}`. -/
theorem permMatrix_mul (σ τ : Equiv.Perm (Fin N)) :
    permMatrix σ * permMatrix τ = permMatrix (σ * τ) := by
  ext i j
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin N, permMatrix σ i k * permMatrix τ k j
      = if k = τ j then (if i = σ (τ j) then (1 : ℂ) else 0) else 0 := by
    intro k
    rw [permMatrix_apply, permMatrix_apply]
    by_cases h : k = τ j
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq']
  simp [permMatrix_apply, Equiv.Perm.mul_apply]

/-- **The adjoint of a permutation gate is the inverse permutation.** -/
theorem permMatrix_conjTranspose (σ : Equiv.Perm (Fin N)) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  ext i j
  rw [Matrix.conjTranspose_apply, permMatrix_apply, permMatrix_apply]
  -- `h` and `h'` rewrite into each other, so discharge the `if`s explicitly
  -- rather than handing both to `simp`.
  by_cases h : i = σ⁻¹ j
  · have h' : j = σ i := by rw [h]; simp
    rw [if_pos h', if_pos h, star_one]
  · have h' : ¬ (j = σ i) := by
      intro hc; exact h (by rw [hc]; simp)
    rw [if_neg h', if_neg h, star_zero]

/-- **A permutation gate is unitary** — proved, not assumed.
    `(P_σ)ᴴ P_σ = P_{σ⁻¹} P_σ = P_{σ⁻¹σ} = P_1 = 1`. -/
theorem permMatrix_unitary (σ : Equiv.Perm (Fin N)) : IsUnitary (permMatrix σ) := by
  rw [isUnitary_iff, permMatrix_conjTranspose]
  constructor
  · rw [permMatrix_mul, inv_mul_cancel, permMatrix_one]
  · rw [permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-! ### Orbits

    Shor's eigenvectors are built from a **periodic orbit** of the permutation:
    a point `x₀` and a period `r` with `σ^r x₀ = x₀`. For modular
    multiplication, `r` is the multiplicative order of `a` — the number Shor is
    looking for. Nothing below mentions arithmetic. -/

variable {σ : Equiv.Perm (Fin N)} {x₀ : Fin N} {r : ℕ}

/-- Iterating a full period any number of times fixes the orbit point. -/
theorem pow_mul_orbit (hper : (σ ^ r) x₀ = x₀) (q : ℕ) : (σ ^ (r * q)) x₀ = x₀ := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]

/-- **Along the orbit, the exponent only matters modulo `r`.** -/
theorem pow_orbit_mod (hper : (σ ^ r) x₀ = x₀) (m : ℕ) :
    (σ ^ (m % r)) x₀ = (σ ^ m) x₀ := by
  conv_rhs => rw [← Nat.mod_add_div m r]
  rw [pow_add, Equiv.Perm.mul_apply, pow_mul_orbit hper]

/-- The successor on `Fin r`, in terms of natural-number arithmetic. -/
theorem fin_add_one_val [NeZero r] (k : Fin r) :
    ((k + 1 : Fin r)).val = (k.val + 1) % r := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- **The orbit state at frequency `s`**:
    `|uₛ⟩ = (1/√r) Σ_{k<r} ω_r^{−sk} |σ^k x₀⟩`.

    For modular multiplication these are exactly Shor's eigenstates, and `Σₛ|uₛ⟩`
    recovers `|x₀⟩` — which is why Shor never has to prepare an eigenvector. -/
noncomputable def orbitState (σ : Equiv.Perm (Fin N)) (x₀ : Fin N) (r s : ℕ) :
    QState N :=
  (Real.sqrt r : ℂ)⁻¹ • ∑ k : Fin r, (omega r) ^ (-(s * k.val : ℤ)) • ket ((σ ^ k.val) x₀)

/-- **ORBIT STATES ARE EIGENVECTORS.**
    `P_σ |uₛ⟩ = ω_r^s |uₛ⟩`, for every frequency `s`.

    This is Shor's eigenanalysis, and it is a fact about permutations: the gate
    shifts the orbit by one step, `k ↦ k+1`, and the Fourier weights
    `ω_r^{−sk}` convert that shift into the scalar `ω_r^s`.

    The proof is a cyclic reindexing. Everything hinges on the wrap-around at
    `k = r−1`, where `σ^r x₀ = x₀` closes the orbit (`pow_orbit_mod`) and
    `ω_r^r = 1` closes the phase (`omega_zpow_add_mul`). Those two facts are what
    make the period `r` observable in the eigenvalue — which is what Shor
    measures. -/
theorem permMatrix_orbitState (hr : 0 < r) (hper : (σ ^ r) x₀ = x₀) (s : ℕ) :
    applyGate (permMatrix σ) (orbitState σ x₀ r s)
      = (omega r) ^ (s : ℤ) • orbitState σ x₀ r s := by
  haveI : NeZero r := ⟨hr.ne'⟩
  have hrne : r ≠ 0 := hr.ne'
  -- one step of the orbit, with the phase bookkeeping
  have key : ∀ k : Fin r,
      applyGate (permMatrix σ) ((omega r) ^ (-(s * k.val : ℤ)) • ket ((σ ^ k.val) x₀))
        = (omega r) ^ (s : ℤ) •
            ((omega r) ^ (-(s * ((k + 1 : Fin r)).val : ℤ))
              • ket ((σ ^ ((k + 1 : Fin r)).val) x₀)) := by
    intro k
    have hket : (σ ^ ((k + 1 : Fin r)).val) x₀ = σ ((σ ^ k.val) x₀) := by
      rw [fin_add_one_val, pow_orbit_mod hper, pow_succ', Equiv.Perm.mul_apply]
    have hmod : (((k.val + 1) % r : ℕ) : ℤ)
        = ((k.val + 1 : ℕ) : ℤ) - (r : ℤ) * (((k.val + 1) / r : ℕ) : ℤ) := by
      have h := Nat.mod_add_div (k.val + 1) r
      omega
    rw [applyGate_smul, permMatrix_ket, smul_smul, hket]
    congr 1
    rw [fin_add_one_val, hmod,
      show -((s : ℤ) * (((k.val + 1 : ℕ) : ℤ) - (r : ℤ) * (((k.val + 1) / r : ℕ) : ℤ)))
          = -((s : ℤ) * ((k.val + 1 : ℕ) : ℤ))
            + ((s : ℤ) * (((k.val + 1) / r : ℕ) : ℤ)) * (r : ℤ) by ring,
      omega_zpow_add_mul r hrne, ← zpow_add₀ (omega_ne_zero r)]
    congr 1
    push_cast
    ring
  -- the shift `k ↦ k+1` is a bijection of `Fin r`
  have hshift : (∑ k : Fin r, (omega r) ^ (-(s * ((k + 1 : Fin r)).val : ℤ))
        • ket ((σ ^ ((k + 1 : Fin r)).val) x₀))
      = ∑ m : Fin r, (omega r) ^ (-(s * m.val : ℤ)) • ket ((σ ^ m.val) x₀) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin r)) _ _ (fun _ => rfl)
  unfold orbitState
  rw [applyGate_smul, applyGate_sum, smul_comm,
    Finset.sum_congr rfl (fun k _ => key k), ← Finset.smul_sum, hshift]

/-- **The eigenstates sum to a basis state**: `(1/√r) Σₛ |uₛ⟩ = |x₀⟩`.

    **This is why Shor never has to prepare an eigenvector.** The `|uₛ⟩` depend on
    `r`, the unknown order — so they cannot be built directly. But their uniform
    superposition is just `|x₀⟩` (for modular multiplication, `|1⟩`), which is
    free. Running phase estimation on `|1⟩` therefore samples the eigenvalues
    `ω_r^s` without anyone ever constructing an eigenstate.

    Proof: swap the sums, and the inner sum `Σₛ ω_r^{−sk}` is exactly
    `rootOfUnity_orthogonality` — `r` when `k = 0` and `0` otherwise, so only the
    `k = 0` term survives and `σ^0 x₀ = x₀`. -/
theorem sum_orbitState (hr : 0 < r) :
    (Real.sqrt r : ℂ)⁻¹ • ∑ s : Fin r, orbitState σ x₀ r s.val = ket x₀ := by
  haveI : NeZero r := ⟨hr.ne'⟩
  have hrne : r ≠ 0 := hr.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrne
  have hz : (((0 : Fin r)).val : ℤ) = 0 := by simp
  -- the frequency sum is root-of-unity orthogonality
  have horth : ∀ k : Fin r,
      (∑ s : Fin r, (omega r) ^ (-((s.val : ℤ) * (k.val : ℤ))))
        = if k = 0 then (r : ℂ) else 0 := by
    intro k
    rw [← rootOfUnity_orthogonality r k 0]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    congr 1
    rw [hz]; ring
  have hinner : ∀ k : Fin r,
      (∑ s : Fin r, (omega r) ^ (-((s.val : ℤ) * (k.val : ℤ))) • ket ((σ ^ k.val) x₀))
        = (if k = 0 then (r : ℂ) else 0) • ket ((σ ^ k.val) x₀) := by
    intro k
    rw [← Finset.sum_smul, horth k]
  have hsq : ((Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹) = ((r : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r),
      Complex.ofReal_natCast]
  unfold orbitState
  rw [← Finset.smul_sum, Finset.sum_comm,
    Finset.sum_congr rfl (fun k _ => hinner k)]
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq]
  rw [smul_smul, smul_smul, hsq, inv_mul_cancel₀ hrc, one_smul]

end HHL
