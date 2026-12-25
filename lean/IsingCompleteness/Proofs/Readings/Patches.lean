-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Extend
public import IsingCompleteness.Proofs.Readings.Limits
public import IsingCompleteness.Proofs.Readings.Prob

/-!
# The patches along the boundary of the box, and the limit of large cubes for patterns
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-! ### Geometry at the scale `R` -/

section
variable {a R M : ℕ}

/-- The site at a grid point. -/
noncomputable def patchCenter (R M : ℕ) (g : Site) : Site :=
  (⌊(R : ℝ) * g.1 / M⌋, ⌊(R : ℝ) * g.2.1 / M⌋, ⌊(R : ℝ) * g.2.2 / M⌋)

end

/-! ### The limit of large cubes -/

theorem patS_local (A : Finset Site) (η : Spins) (σ τ : Spins) (h : AgreeOn A σ τ) : patS A η σ = patS A η τ := by
  unfold patS
  by_cases h1 : AgreeOn A η σ
  · have h2 : AgreeOn A η τ := fun x hx => (h1 x hx).trans (h x hx)
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ AgreeOn A η τ := fun h2 => h1 fun x hx => (h2 x hx).trans (h x hx).symm
    rw [ite_eq_right h1, ite_eq_right h2]

theorem integral_patS (μ : Measure Spins) (A : Finset Site) (η : Spins) : ∫ σ, patS A η σ ∂μ = cylProb μ A η := by
  classical
  have : patS A η = Set.indicator {σ | AgreeOn A η σ} fun _ => (1 : ℝ) := by
    funext σ
    simp [patS, Set.indicator_apply]
  rw [this, integral_indicator (measurableSet_agree A _), setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem patS_ext {A Λ : Finset Site} (hA : A ⊆ Λ) (η : Spins) (σ : Row Λ) :
    patS A η (ext Λ σ) = pat (inside Λ A) (fun x => η x.1) σ := by
  have hiff : AgreeOn A η (ext Λ σ) ↔ AgreeOn (inside Λ A) (fun x => η x.1) σ := by
    constructor
    · intro h x hx
      have := h x.1 (mem_inside.1 hx)
      rwa [ext_coe] at this
    · intro h x hx
      rw [ext_of_mem σ (hA hx)]
      exact h ⟨x, hA hx⟩ (mem_inside.2 hx)
  unfold patS pat
  by_cases h : AgreeOn A η (ext Λ σ)
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h')]

end ReadingsAux
end IsingCompleteness
