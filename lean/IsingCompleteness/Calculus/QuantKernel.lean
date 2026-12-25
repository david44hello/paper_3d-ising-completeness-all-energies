-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import IsingCompleteness.Calculus.QuantLocal

/-!
# The kernel of a motion on an average

`R(sξ) ∫ υ(ζ) R(sζ) v dζ = ∫ κ_s(ξ, η) R(sη) v dη` with a kernel `κ_s` whose derivatives are bounded uniformly in `s`. The kernel does not depend on the representation.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory
open scoped Nat ContDiff

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E]

namespace LocGroup
variable (𝔾 : LocGroup E V)

/-- The Jacobian of `y ↦ x⁻¹ y`. -/
noncomputable def jac (p : E × E) : ℝ := ((fderiv ℝ 𝔾.ldiv p).comp (ContinuousLinearMap.inr ℝ E E)).det

/-- The numbers that are used for the kernel. -/
theorem exists_radius : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 * ρ ≤ 𝔾.r ∧ ContDiffOn ℝ ∞ 𝔾.ldiv (ball 0 (2 * ρ)) ∧ ContDiffOn ℝ ∞ 𝔾.jac (ball 0 (2 * ρ)) ∧
    (∀ p ∈ ball (0 : E × E) (2 * ρ), 0 < 𝔾.jac p) ∧ (∀ x ∈ ball (0 : E) (2 * ρ), 𝔾.inv x ∈ ball (0 : E) 𝔾.r) ∧
      ∀ x ∈ ball (0 : E) (2 * ρ), ∀ y ∈ ball (0 : E) (2 * ρ), ‖𝔾.mul (x, y) - x - y‖ ≤ 1 / 4 * ‖y‖ := by
  obtain ⟨ρ₁, h0, h1, h2, h3, h4⟩ := 𝔾.exists_ldiv
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ 𝔾.ldiv) (ball 0 ρ₁) := h2.fderiv_of_isOpen isOpen_ball (by simp)
  have hj : ContDiffOn ℝ ∞ 𝔾.jac (ball 0 ρ₁) := contDiff_det.comp_contDiffOn (hd.clm_comp contDiffOn_const)
  have hj0 : 𝔾.jac 0 = 1 := by
    have hc : HasFDerivAt (fun x : E => 𝔾.ldiv (0, x)) ((fderiv ℝ 𝔾.ldiv 0).comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
      HasFDerivAt.comp (g := 𝔾.ldiv) (f := fun x : E => ((0 : E), x)) (0 : E)
        (by exact ((h2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self h0))).differentiableAt (by simp)).hasFDerivAt) (ContinuousLinearMap.inr ℝ E E).hasFDerivAt
    have : (fderiv ℝ 𝔾.ldiv 0).comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
      refine hc.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds 𝔾.zero_mem] with x hx using 𝔾.ldiv_zero_left hx
    rw [jac, this]
    simp [ContinuousLinearMap.det]
  have hpos : ∀ᶠ p in nhds (0 : E × E), 0 < 𝔾.jac p := by
    have := (hj.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self h0))).continuousAt
    refine this.eventually_const_lt ?_
    rw [hj0]; exact one_pos
  obtain ⟨ρ₂, h5, h6⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  have hρ : 0 < min 2 (min ρ₁ ρ₂) := by simp [h0, h5]
  refine ⟨min 2 (min ρ₁ ρ₂) / 2, by positivity, by linarith [min_le_left 2 (min ρ₁ ρ₂)], ?_, ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans h1
  · rw [mul_div_cancel₀ _ two_ne_zero]
    have a1 : min 2 (min ρ₁ ρ₂) ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have a2 : min 2 (min ρ₁ ρ₂) ≤ ρ₂ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨h2.mono (ball_subset_ball a1), hj.mono (ball_subset_ball a1), fun p hp => h6 p (ball_subset_ball a2 hp), fun x hx => h3 x (ball_subset_ball a1 hx),
      fun x hx y hy => h4 x (ball_subset_ball a1 hx) y (ball_subset_ball a1 hy)⟩

/-- The radius of the ball in which the kernel is defined. -/
noncomputable def ρ : ℝ := 𝔾.exists_radius.choose

theorem ρ_spec : 0 < 𝔾.ρ ∧ 𝔾.ρ ≤ 1 ∧ 2 * 𝔾.ρ ≤ 𝔾.r ∧ ContDiffOn ℝ ∞ 𝔾.ldiv (ball 0 (2 * 𝔾.ρ)) ∧ ContDiffOn ℝ ∞ 𝔾.jac (ball 0 (2 * 𝔾.ρ)) ∧
    (∀ p ∈ ball (0 : E × E) (2 * 𝔾.ρ), 0 < 𝔾.jac p) ∧ (∀ x ∈ ball (0 : E) (2 * 𝔾.ρ), 𝔾.inv x ∈ ball (0 : E) 𝔾.r) ∧
      ∀ x ∈ ball (0 : E) (2 * 𝔾.ρ), ∀ y ∈ ball (0 : E) (2 * 𝔾.ρ), ‖𝔾.mul (x, y) - x - y‖ ≤ 1 / 4 * ‖y‖ := 𝔾.exists_radius.choose_spec

/-- The kernel of a motion on the average with the density `υ`. -/
noncomputable def ker (υ : E → ℝ) (s : ℝ) (p : E × E) : ℝ := υ (s⁻¹ • 𝔾.ldiv (s • p)) * 𝔾.jac (s • p)

end LocGroup

omit [FiniteDimensional ℝ E] in
/-- A function that vanishes at the origin grows at most linearly. -/
theorem CB.norm_le_mul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {C ρ : ℝ} {f : E → F} (h : CB (n + 1) C f (ball 0 ρ)) (h0 : f 0 = 0) {x : E} (hx : x ∈ ball (0 : E) ρ) :
    ‖f x‖ ≤ C * ‖x‖ := by
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt (mem_ball_zero_iff.1 hx)
  have := (convex_ball (0 : E) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := C)
    (fun y hy => (h.1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)) (fun y hy => by
      rw [← norm_iteratedFDeriv_one]; exact h.2 1 (by omega) y hy) (mem_ball_self hρ) hx
  simpa [h0] using this

namespace LocGroup
variable (𝔾 : LocGroup E V)

/-- The derivatives of the kernel are bounded uniformly in the scale. -/
theorem ker_CB {υ : E → ℝ} (hυ : ContDiff ℝ ∞ υ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 < s → 4 * s ≤ 𝔾.ρ → CB n C (𝔾.ker υ s) (ball 0 4) := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := 𝔾.ρ_spec
  have hsub : closedBall (0 : E × E) 𝔾.ρ ⊆ ball 0 (2 * 𝔾.ρ) := closedBall_subset_ball (by linarith)
  obtain ⟨C₁, hC₁, h5⟩ := exists_CB isOpen_ball h3 (isCompact_closedBall _ _) hsub (n + 1)
  obtain ⟨C₂, hC₂, h6⟩ := exists_CB isOpen_ball h4 (isCompact_closedBall _ _) hsub n
  obtain ⟨C₃, hC₃, h7⟩ := exists_CB isOpen_univ hυ.contDiffOn (isCompact_closedBall (0 : E) (4 * C₁ + 1)) (subset_univ _) n
  refine ⟨2 ^ n * ((n ! * C₃ * (max 1 (4 * C₁)) ^ n) * C₂), by positivity, fun s hs hs4 => ?_⟩
  have hs1 : s ≤ 1 := by linarith
  have hball : ∀ x ∈ ball (0 : E × E) 4, s • x ∈ ball (0 : E × E) 𝔾.ρ := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith
  have h5' : CB (n + 1) C₁ 𝔾.ldiv (ball 0 𝔾.ρ) := h5.mono ball_subset_closedBall le_rfl
  have hz : 𝔾.ldiv 0 = 0 := 𝔾.ldiv_zero_left 𝔾.zero_mem
  have hA : CB n (4 * C₁) (fun x => s⁻¹ • 𝔾.ldiv (s • x)) (ball 0 4) := by
    have h5n : CB n C₁ 𝔾.ldiv (ball 0 𝔾.ρ) := ⟨h5'.1.of_le (by exact_mod_cast Nat.le_succ n), fun i hi => h5'.2 i (by omega)⟩
    refine h5n.rescale hs hs hs1 (by linarith) (fun x hx => ?_) (fun x hx => ?_) ?_
    · refine (h5'.norm_le_mul hz (hball x hx)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      have := (mem_ball_zero_iff.1 hx).le
      calc C₁ * (s * ‖x‖) ≤ C₁ * (s * 4) := by gcongr
        _ = s * (4 * C₁) := by ring
    · have := h5'.2 1 (by omega) _ (hball x hx)
      gcongr
      linarith
    · calc s ^ 2 * C₁ ≤ s * (1 * C₁) := by rw [pow_two, mul_assoc]; gcongr
        _ ≤ s * (4 * C₁) := by gcongr; norm_num
  have hB : CB n C₂ (fun x => 𝔾.jac (s • x)) (ball 0 4) := by
    have := (h6.mono ball_subset_closedBall le_rfl : CB n C₂ 𝔾.jac (ball 0 𝔾.ρ)).comp_linear isOpen_ball (s • ContinuousLinearMap.id ℝ (E × E)) (by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact (mul_le_mul hs1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    exact this.mono hball le_rfl
  have hU : CB n C₃ υ (ball 0 (4 * C₁ + 1)) := h7.mono ball_subset_closedBall le_rfl
  refine (hU.comp hA isOpen_ball isOpen_ball fun x hx => ?_).smul hB isOpen_ball
  rw [mem_ball_zero_iff]
  exact (hA.norm_le hx).trans_lt (lt_add_one _)

end LocGroup

section
variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {𝔾 : LocGroup E V} {h : ℝ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The average of the motions of size `s` with the density `υ`. -/
noncomputable def LocRep.avg (Γ : LocRep 𝔾 h X) (υ : E → ℝ) (s : ℝ) (v : X) : X := ∫ ζ, υ ζ • Γ.R (s • ζ) v

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem LocRep.continuous_avg (Γ : LocRep 𝔾 h X) {υ : E → ℝ} (hυ : Continuous υ) (s : ℝ) (v : X) : Continuous fun ζ => υ ζ • Γ.R (s • ζ) v :=
  hυ.smul ((Γ.cont_R v).comp (continuous_const_smul s))

theorem LocRep.integrable_avg (Γ : LocRep 𝔾 h X) {υ : E → ℝ} (hυ : Continuous υ) (hs : ∀ ζ, 1 ≤ ‖ζ‖ → υ ζ = 0) (s : ℝ) (v : X) :
    Integrable fun ζ => υ ζ • Γ.R (s • ζ) v := by
  refine (Γ.continuous_avg hυ s v).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun ζ hζ => ?_)
  rw [hs ζ (by rw [mem_closedBall_zero_iff, not_le] at hζ; exact hζ.le), zero_smul]

/-- **A motion applied to an average.** -/
theorem LocRep.R_avg [CompleteSpace X] (Γ : LocRep 𝔾 h X) {υ : E → ℝ} (hυ : ContDiff ℝ ∞ υ) (hsupp : ∀ ζ, 1 ≤ ‖ζ‖ → υ ζ = 0) {s : ℝ} (hs : 0 < s) (hs4 : 4 * s ≤ 𝔾.ρ)
    (v : X) {ξ : E} (hξ : ξ ∈ ball (0 : E) 1) : Γ.R (s • ξ) (Γ.avg υ s v) = ∫ η in ball (0 : E) 4, 𝔾.ker υ s (ξ, η) • Γ.R (s • η) v := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := 𝔾.ρ_spec
  have hsm : ∀ {x : E} {a : ℝ}, ‖x‖ < a → a ≤ 4 → s • x ∈ ball (0 : E) 𝔾.ρ := fun {x a} hx ha => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith
  have hρ2 : ball (0 : E) 𝔾.ρ ⊆ ball 0 (2 * 𝔾.ρ) := ball_subset_ball (by linarith)
  have hρr : ball (0 : E) 𝔾.ρ ⊆ ball 0 𝔾.r := hρ2.trans (ball_subset_ball h2)
  have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.1 hξ
  have hsξ : s • ξ ∈ ball (0 : E) 𝔾.ρ := hsm hξ1 (by norm_num)
  set A : E → E := fun η => s⁻¹ • 𝔾.ldiv (s • ξ, s • η) with hA
  set A' : E → E →L[ℝ] E := fun η => (fderiv ℝ 𝔾.ldiv (s • ξ, s • η)).comp (ContinuousLinearMap.inr ℝ E E) with hA'
  have hsA : ∀ η, s • A η = 𝔾.ldiv (s • ξ, s • η) := fun η => by rw [hA, smul_inv_smul₀ hs.ne']
  have hmul : ∀ η ∈ ball (0 : E) 4, 𝔾.mul (s • ξ, s • A η) = s • η := fun η hη => by
    rw [hsA]; exact 𝔾.mul_inv _ (hρr hsξ) _ (hρr (hsm (mem_ball_zero_iff.1 hη) le_rfl))
  have hAd : ∀ η ∈ ball (0 : E) 4, HasFDerivAt A (A' η) η := fun η hη => by
    have hp : ((s • ξ, s • η) : E × E) ∈ ball (0 : E × E) (2 * 𝔾.ρ) := LocGroup.pair_mem (hρ2 hsξ) (hρ2 (hsm (mem_ball_zero_iff.1 hη) le_rfl))
    have e1 : HasFDerivAt 𝔾.ldiv (fderiv ℝ 𝔾.ldiv (s • ξ, s • η)) (s • ξ, s • η) := ((h3.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have e2 : HasFDerivAt (fun x : E => ((s • ξ, s • x) : E × E)) ((ContinuousLinearMap.inr ℝ E E).comp (s • ContinuousLinearMap.id ℝ E)) η := by
      have := ((ContinuousLinearMap.inr ℝ E E).comp (s • ContinuousLinearMap.id ℝ E)).hasFDerivAt (x := η) |>.const_add ((s • ξ, 0) : E × E)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp
    have e3 : HasFDerivAt A (s⁻¹ • (fderiv ℝ 𝔾.ldiv (s • ξ, s • η)).comp ((ContinuousLinearMap.inr ℝ E E).comp (s • ContinuousLinearMap.id ℝ E))) η := (e1.comp η e2).const_smul s⁻¹
    have e4 : s⁻¹ • (fderiv ℝ 𝔾.ldiv (s • ξ, s • η)).comp ((ContinuousLinearMap.inr ℝ E E).comp (s • ContinuousLinearMap.id ℝ E)) = A' η := by
      ext x
      simp [hA', smul_smul, hs.ne', -Prod.smul_mk]
    rwa [e4] at e3
  have hAc : ContinuousOn A (ball 0 4) := fun η hη => (hAd η hη).continuousAt.continuousWithinAt
  set S : Set E := ball 0 4 ∩ A ⁻¹' ball 0 2 with hS
  have hSo : IsOpen S := hAc.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hinj : InjOn A S := fun x hx y hy hxy => by
    have : s • x = s • y := by rw [← hmul x hx.1, ← hmul y hy.1, hxy]
    exact smul_right_injective E hs.ne' this
  have him : A '' S = ball 0 2 := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hx.2) fun ζ hζ => ?_
    have hζ2 : ‖ζ‖ < 2 := mem_ball_zero_iff.1 hζ
    have hsζ : s • ζ ∈ ball (0 : E) 𝔾.ρ := hsm hζ2 (by norm_num)
    have hP : s⁻¹ • 𝔾.mul (s • ξ, s • ζ) ∈ ball (0 : E) 4 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs]
      have e1 := h7 _ (hρ2 hsξ) _ (hρ2 hsζ)
      have e2 : 𝔾.mul (s • ξ, s • ζ) = (𝔾.mul (s • ξ, s • ζ) - s • ξ - s • ζ) + (s • ξ + s • ζ) := by abel
      rw [e2]
      refine (norm_add_le _ _).trans_lt ?_
      have e3 := norm_add_le (s • ξ) (s • ζ)
      rw [norm_smul, Real.norm_of_nonneg hs.le] at e1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le] at e3
      nlinarith
    have hAP : A (s⁻¹ • 𝔾.mul (s • ξ, s • ζ)) = ζ := by
      simp only [hA, smul_inv_smul₀ hs.ne', LocGroup.ldiv]
      rw [𝔾.inv_mul _ (hρr hsξ) _ (hρr hsζ), inv_smul_smul₀ hs.ne']
    exact ⟨_, ⟨hP, by rw [mem_preimage, hAP]; exact hζ⟩, hAP⟩
  set g : E → X := fun ζ => υ ζ • Γ.R (s • ξ) (Γ.R (s • ζ) v) with hg
  have h8 : Γ.R (s • ξ) (Γ.avg υ s v) = ∫ ζ, g ζ := by
    rw [LocRep.avg, ← ContinuousLinearMap.integral_comp_comm _ (Γ.integrable_avg hυ.continuous hsupp s v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    exact ((Γ.R (s • ξ)).restrictScalars ℝ).map_smul _ _
  have h9 : ∫ ζ, g ζ = ∫ ζ in ball (0 : E) 2, g ζ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_).symm
    rw [mem_ball_zero_iff, not_lt] at hζ
    simp only [hg]
    rw [hsupp ζ (by linarith), zero_smul]
  rw [h8, h9, ← him, integral_image_eq_integral_abs_det_fderiv_smul volume hSo.measurableSet (fun x hx => (hAd x hx.1).hasFDerivWithinAt) hinj]
  have h10 : ∫ η in S, |(A' η).det| • g (A η) = ∫ η in S, 𝔾.ker υ s (ξ, η) • Γ.R (s • η) v := by
    refine setIntegral_congr_fun hSo.measurableSet fun η hη => ?_
    have hp : ((s • ξ, s • η) : E × E) ∈ ball (0 : E × E) (2 * 𝔾.ρ) := LocGroup.pair_mem (hρ2 hsξ) (hρ2 (hsm (mem_ball_zero_iff.1 hη.1) le_rfl))
    have e1 : |(A' η).det| = 𝔾.jac (s • ξ, s • η) := abs_of_pos (h5 _ hp)
    have e2 : s • A η ∈ ball (0 : E) 𝔾.r := hρr (hsm (mem_ball_zero_iff.1 hη.2) (by norm_num))
    have e3 : Γ.R (s • ξ) (Γ.R (s • A η) v) = Γ.R (s • η) v := by
      have := Γ.R_mul _ (hρr hsξ) _ e2
      rw [hmul η hη.1] at this
      rw [this]; rfl
    simp only [hg]
    rw [e1, e3, smul_smul, LocGroup.ker, mul_comm]
    rfl
  rw [h10]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball inter_subset_left fun η hη => ?_).symm
  have : 1 ≤ ‖A η‖ := by
    by_contra hc
    refine hη.2 ⟨hη.1, ?_⟩
    rw [mem_preimage, mem_ball_zero_iff]
    linarith [not_le.1 hc]
  have e : 𝔾.ker υ s (ξ, η) = 0 := by
    change υ (A η) * _ = 0
    rw [hsupp _ this, zero_mul]
  rw [e, zero_smul]

end

end

end IsingCompleteness.Quant
