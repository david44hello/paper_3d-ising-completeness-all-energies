-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneSyn

/-!
# The evolution in time of families of parts
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsFlow
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB StepsOne
open Steps (NIx evol_occ evolF_apply evolF_norm commute_evol)

section evP
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The evolution in time of plain families. -/
noncomputable def evP (T : ScalingLimit S) (W : Type) (n : ℕ) (τ : ℝ) : Pl T W n →L[ℂ] Pl T W n := T.evolF (Idx.pts W n) τ

theorem evP_apply {W : Type} {n : ℕ} (τ : ℝ) (x : Pl T W n) (w : W) : evP T W n τ x w = T.evol τ (x w) := evolF_apply (I := Idx.pts W n) τ x w

theorem evP_norm {W : Type} {n : ℕ} (τ : ℝ) (x : Pl T W n) : ‖evP T W n τ x‖ = ‖x‖ := evolF_norm (I := Idx.pts W n) τ x

/-- The first and the last step commute with the evolution in time. -/
theorem ends_evol {P : CalcParam} (𝒟 : OpData P) {ι : Type} [Fintype ι] (τ : ℝ) (x : T.HH ι) : 𝒟.ends T ι (T.evol τ x) = T.evol τ (𝒟.ends T ι x) := by
  unfold OpData.ends ScalingLimit.ecut
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, evol_occ]
  split_ifs
  · rfl
  · exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A (T.occ x)) ((commute_evol ι τ).cfc_real (ofEnergy 𝒟.φ)).eq

theorem full_evol {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (τ : ℝ) (y : Pl T (NIx 𝒯 𝒩 n) n) : full 𝒩 n (evP T _ n τ y) = evP T _ n τ (full 𝒩 n y) := by
  classical
  refine lp.ext (funext fun x => ?_)
  rw [full_apply, evP_apply, evP_apply, full_apply]
  split_ifs
  · rfl
  · rw [map_zero]

end evP

end StepsFlow
end IsingCompleteness
