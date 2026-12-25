-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PT.Local
public import IsingCompleteness.Proofs.Filter

@[expose] public section

namespace IsingCompleteness.PairTorus
open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Filter

/-! ### Fourth moments in the bulk -/

section bulk

lemma integrable_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Spins) [IsFiniteMeasure μ] (A : Finset Site)
    (f : Spins → E) (hf : ∀ σ τ, AgreeOn A σ τ → f σ = f τ) : Integrable f μ := by
  classical
  have h1 : f = fun σ => ∑ κ : A → Bool, ({σ | AgreeOn A (ext A (fun _ => true) κ) σ} : Set Spins).indicator (fun _ => f (ext A (fun _ => true) κ)) σ := by
    funext σ
    rw [Finset.sum_eq_single (fun x => σ x.1)]
    · rw [Set.indicator_of_mem]
      · exact hf _ _ fun x hx => (ext_of_mem (η := fun _ => true) (κ := fun x => σ x.1) hx).symm
      · intro x hx; exact ext_of_mem hx
    · intro κ _ hκ
      rw [Set.indicator_of_notMem]
      intro h
      refine hκ (funext fun x => ?_)
      have := h x.1 x.2
      rw [ext_of_mem x.2] at this; exact this
    · simp
  rw [h1]
  exact integrable_finset_sum _ fun κ _ => (integrable_const _).indicator (measurableSet_agree A _)

lemma polyGrowth_prod_pow (d m : ℕ) : PolyGrowth fun x : Fin d → ℝ => ((∏ i, x i ^ m : ℝ) : ℂ) := by
  refine ⟨by fun_prop, 1, d * m, fun x => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod, one_mul, pow_mul']
  calc _ ≤ ∏ _i : Fin d, (1 + ‖x‖) ^ m := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
        have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this; linarith
    _ = _ := by simp

lemma polyGrowth_one (d : ℕ) : PolyGrowth fun _ : Fin d → ℝ => (1 : ℂ) :=
  ⟨continuous_const, 1, 0, fun x => by simp⟩

end bulk

/-! ### The functionals of the pair map -/

section pair
variable {S : ScalingSequence} {T : ScalingLimit S} {b : ℝ} (D : PairData T b)

/-- The geometric constants: a radius for all functionals, a number `ρ₂` for the patches, and moments in the bulk. -/
structure Geo (ρ ρ₂ : ℕ) (Mb : ℝ) (k₀ : ℕ) : Prop where
  supp : ∀ a, Supp (D.O a) ρ D.c₀ (2 * D.c₀)
  hρ : ρ + 1 ≤ ρ₂
  hT : ⌈4 * D.c₀⌉₊ ≤ ρ₂
  Mb0 : 0 ≤ Mb
  mom : ∀ k, k₀ ≤ k → ∀ a, ∀ τ : ℝ, τ = 0 ∨ τ = 2 * D.c₀ → ∫ σ, ‖(D.O a).onLattice S k (0, 0, τ) σ‖ ^ 4 ∂(S.μ k) ≤ Mb

/-- What the estimates on the cylinder need from the scale `k`, the side `w` and the Perron vector. -/
structure Good (ρ₂ dG : ℕ) (C ν d₀ : ℝ) (k w : ℕ) (P : Perron (S.R k * w) (S.β k)) : Prop where
  hR : 0 < S.R k
  hd : 1 ≤ dG
  hd₀ : d₀ ≤ dG
  hw : 2 * ρ₂ + 3 * dG + 3 ≤ w
  pins : ∀ d : ℝ, d₀ ≤ d → 3 * d ≤ w → P.Pins (S.R k) d C ν
  bulk : S.PinsBulk k dG C ν
  small : C * ((2 * ρ₂ + 1) ^ 3 : ℕ) * Real.exp (-(ν * dG)) ≤ 1

end pair

end IsingCompleteness.PairTorus
