-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# States at two scales, and small vectors as states

A state at the scale `L` is a state at a larger scale `L'` with a smaller rate, and a vector that is exponentially small is a state on all regions.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Scales

section proj
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem KE_symm (B : Set (ι × Plane)) (f g : S.KK ω ι) : ⟪S.KE ω B f, g⟫_ℂ = ⟪f, S.KE ω B g⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (S.KE ω B) = S.KE ω B := by
    unfold ScalingSequence.KE
    refine (Ultra.adjoint_map _ (Emb.opBdd_EB B)).trans ?_
    congr 1
    funext k
    exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (EB_isSelfAdjoint S k B)
  conv_lhs => rw [← h]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem KE_absorb {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : S.KE ω B (S.KE ω A f) = S.KE ω A f := by
  have h1 : (S.KE ω B).comp (S.KE ω A) = S.KE ω A := by
    unfold ScalingSequence.KE
    rw [Ultra.map_comp _ _ (Emb.opBdd_EB B) (Emb.opBdd_EB A)]
    congr 1; funext k; exact (EB_comp_of_subset S k A B h).2
  exact congrArg (fun E => E f) h1

theorem norm_sub_KE (B : Set (ι × Plane)) (g : S.KK ω ι) : ‖g - S.KE ω B g‖ ≤ ‖g‖ := by
  have h2 : ⟪S.KE ω B g, g - S.KE ω B g⟫_ℂ = 0 := by rw [KE_symm, map_sub, KE_absorb subset_rfl, sub_self, inner_zero_right]
  have h3 := norm_add_sq (𝕜 := ℂ) (S.KE ω B g) (g - S.KE ω B g)
  rw [h2, add_sub_cancel] at h3
  simp only [map_zero, mul_zero, add_zero] at h3
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖S.KE ω B g‖]) (norm_nonneg g)

/-- The part outside of a larger region is smaller. -/
theorem norm_sub_KE_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : ‖f - S.KE ω B f‖ ≤ ‖f - S.KE ω A f‖ := by
  have e : f - S.KE ω B f = (f - S.KE ω A f) - S.KE ω B (f - S.KE ω A f) := by rw [map_sub, KE_absorb h]; abel
  rw [e]; exact norm_sub_KE _ _

end proj

section state
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {I : Idx}

/-- States with other scales, energies, sizes and regions. -/
theorem state_mono {c c' L L' Y₁ Y₂ q q' : ℝ} {B B' : Reg I} {v : T.Fam I} (h : IsState Em c L Y₁ q B v) (hc : c' * L' ^ (1 / 20 : ℝ) ≤ c * L ^ (1 / 20 : ℝ)) (hY : Y₁ ≤ Y₂) (hq : q ≤ q') (hB : ∀ w, B w ⊆ B' w) :
    IsState Em c' L' Y₂ q' B' v := by
  have hq0 : 0 ≤ q := (norm_nonneg v).trans h.norm
  have he : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L' ^ (1 / 20 : ℝ))) :=
    mul_le_mul hq (Real.exp_le_exp.2 (neg_le_neg hc)) (Real.exp_pos _).le (hq0.trans hq)
  have hle : ∀ w, ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 ≤ ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_KE_mono (hB w) _) 2
  have hs : Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 := Summable.of_nonneg_of_le (fun w => sq_nonneg _) hle h.summable
  obtain ⟨u, hu, hvu⟩ := h.energy
  refine ⟨h.occupied, ⟨u, fun w g hg h0 => hu w g hg fun E hE => h0 E (le_trans hE hY), hvu.trans he⟩, h.norm.trans hq, hs, ?_⟩
  exact (hs.tsum_le_tsum hle h.summable).trans (h.tail.trans (pow_le_pow_left₀ (by positivity) he 2))

/-- An exponentially small occupied vector is a state on all regions, for all energies. -/
theorem state_small {c L Y' q : ℝ} (hq : 0 ≤ q) (hcL : 0 ≤ c * L ^ (1 / 20 : ℝ)) (B : Reg I) {x : T.Fam I} (h : ∀ w, T.Occupied (x w)) (hx : ‖x‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) : IsState Em c L Y' q B x := by
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have hsum : HasSum (fun w => ‖x w‖ ^ 2) (‖x‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by norm_num) x
    simpa only [h2, Real.rpow_natCast] using this
  have hle : ∀ w, ‖Em.emb _ (x w) - S.KE ω (B w) (Em.emb _ (x w))‖ ^ 2 ≤ ‖x w‖ ^ 2 := fun w => by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_KE _ _).trans_eq ((Em.emb _).norm_map _)) 2
  have hs : Summable fun w => ‖Em.emb _ (x w) - S.KE ω (B w) (Em.emb _ (x w))‖ ^ 2 := Summable.of_nonneg_of_le (fun w => sq_nonneg _) hle hsum.summable
  refine ⟨h, ⟨0, fun w g _ _ => map_zero _, by rwa [sub_zero]⟩, hx.trans (mul_le_of_le_one_right hq (Real.exp_le_one_iff.2 (neg_nonpos.2 hcL))), hs, ?_⟩
  refine (hs.tsum_le_tsum hle hsum.summable).trans ?_
  rw [hsum.tsum_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

end state

end Scales

end IsingCompleteness
