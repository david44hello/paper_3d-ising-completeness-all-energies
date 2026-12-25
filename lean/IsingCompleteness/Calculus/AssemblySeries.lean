-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyQuant

/-!
# Series of smooth functions with bounded sums of the derivatives

If the finite sums `∑ ‖D^k g_y(x)‖` are bounded uniformly in `x`, for every `k`, the sum of the series is smooth and may be differentiated term by term. No summable bound that is uniform in `x` is needed: the sums of the norms are Lipschitz functions, so they converge locally uniformly by Dini's theorem.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators Topology
open Filter

section series
variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The sums of the differences are Lipschitz. -/
theorem sum_lip {V : Set E} (hV : Convex ℝ V) (h : W → E → G) (h' : W → E → E →L[ℝ] G) (hd : ∀ y, ∀ x ∈ V, HasFDerivAt (h y) (h' y x) x) {M : ℝ} (hM : ∀ x ∈ V, ∀ s : Finset W, ∑ y ∈ s, ‖h' y x‖ ≤ M)
    (s : Finset W) {x x' : E} (hx : x ∈ V) (hx' : x' ∈ V) : ∑ y ∈ s, ‖h y x - h y x'‖ ≤ M * ‖x - x'‖ := by
  classical
  let e : (s → G) ≃L[ℝ] PiLp 1 (fun _ : s => G) := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : s => G)).symm
  have hM0 : 0 ≤ M := by simpa using hM x hx ∅
  have hF : ∀ z ∈ V, HasFDerivWithinAt (fun z => e (fun y : s => h y z)) ((e : (s → G) →L[ℝ] PiLp 1 fun _ : s => G).comp (ContinuousLinearMap.pi fun y : s => h' y z)) V z := fun z hz =>
    ((e : (s → G) →L[ℝ] PiLp 1 fun _ : s => G).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun y : s => hd y z hz)).hasFDerivWithinAt
  have hb : ∀ z ∈ V, ‖(e : (s → G) →L[ℝ] PiLp 1 fun _ : s => G).comp (ContinuousLinearMap.pi fun y : s => h' y z)‖ ≤ M := fun z hz => ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => by
    rw [PiLp.norm_eq_of_L1]
    change ∑ y : s, ‖h' y z v‖ ≤ M * ‖v‖
    calc ∑ y : s, ‖h' y z v‖ ≤ ∑ y : s, ‖h' y z‖ * ‖v‖ := Finset.sum_le_sum fun y _ => ContinuousLinearMap.le_opNorm _ _
      _ = (∑ y ∈ s, ‖h' y z‖) * ‖v‖ := by rw [← Finset.sum_mul, Finset.sum_coe_sort s fun y => ‖h' y z‖]
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hM z hz s) (norm_nonneg _)
  have h1 := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hb hx' hx
  rw [PiLp.norm_eq_of_L1] at h1
  rw [← Finset.sum_coe_sort s fun y => ‖h y x - h y x'‖]
  exact h1

variable [CompleteSpace G]

theorem tsum_tail {f : W → G} (hs : Summable fun y => ‖f y‖) (s : Finset W) : ‖∑' y, f y - ∑ y ∈ s, f y‖ ≤ ∑' y, ‖f y‖ - ∑ y ∈ s, ‖f y‖ := by
  classical
  have h1 : Tendsto (fun t : Finset W => ‖∑ y ∈ t, f y - ∑ y ∈ s, f y‖) atTop (𝓝 ‖∑' y, f y - ∑ y ∈ s, f y‖) := (hs.of_norm.hasSum.sub_const _).norm
  have h2 : Tendsto (fun t : Finset W => ∑ y ∈ t, ‖f y‖ - ∑ y ∈ s, ‖f y‖) atTop (𝓝 (∑' y, ‖f y‖ - ∑ y ∈ s, ‖f y‖)) := hs.hasSum.sub_const _
  refine le_of_tendsto_of_tendsto h1 h2 ((eventually_ge_atTop s).mono fun t ht => ?_)
  change ‖∑ y ∈ t, f y - ∑ y ∈ s, f y‖ ≤ ∑ y ∈ t, ‖f y‖ - ∑ y ∈ s, ‖f y‖
  rw [← Finset.sum_sdiff ht, add_sub_cancel_right, ← Finset.sum_sdiff (f := fun y => ‖f y‖) ht, add_sub_cancel_right]
  exact norm_sum_le _ _

/-- Bounded sums of the norms of the functions and of their derivatives give locally uniform convergence. -/
theorem sum_conv {U : Set E} (hU : IsOpen U) (h : W → E → G) (h' : W → E → E →L[ℝ] G) (hd : ∀ y, ∀ x ∈ U, HasFDerivAt (h y) (h' y x) x) {M M' : ℝ} (hM : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖h y x‖ ≤ M)
    (hM' : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖h' y x‖ ≤ M') : TendstoLocallyUniformlyOn (fun (s : Finset W) x => ∑ y ∈ s, h y x) (fun x => ∑' y, h y x) atTop U := by
  have hs : ∀ x ∈ U, Summable fun y => ‖h y x‖ := fun x hx => summable_of_sum_le (fun _ => norm_nonneg _) (hM x hx)
  have hcont : ContinuousOn (fun x => ∑' y, ‖h y x‖) U := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine (continuousAt_of_locally_lipschitz hr M' fun z hz => ?_).continuousWithinAt
    have hz' : z ∈ Metric.ball x r := hz
    have a1 : Tendsto (fun s : Finset W => ∑ y ∈ s, ‖h y z‖) atTop (𝓝 (∑' y, ‖h y z‖)) := (hs z (hball hz')).hasSum
    have a2 : Tendsto (fun s : Finset W => ∑ y ∈ s, ‖h y x‖) atTop (𝓝 (∑' y, ‖h y x‖)) := (hs x hx).hasSum
    have h1 : Tendsto (fun s : Finset W => |∑ y ∈ s, ‖h y z‖ - ∑ y ∈ s, ‖h y x‖|) atTop (𝓝 |∑' y, ‖h y z‖ - ∑' y, ‖h y x‖|) := (a1.sub a2).abs
    rw [Real.dist_eq, dist_eq_norm]
    refine le_of_tendsto' h1 fun s => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => abs_norm_sub_norm_le _ _).trans ?_)
    exact sum_lip (convex_ball x r) h h' (fun y z hz => hd y z (hball hz)) (fun z hz => hM' z (hball hz)) s hz' (Metric.mem_ball_self hr)
  have hdini : TendstoLocallyUniformlyOn (fun (s : Finset W) x => ∑ y ∈ s, ‖h y x‖) (fun x => ∑' y, ‖h y x‖) atTop U :=
    Monotone.tendstoLocallyUniformlyOn_of_forall_tendsto (fun s => continuousOn_finsetSum _ fun y _ x hx => ((hd y x hx).continuousAt.continuousWithinAt).norm)
      (fun x _ s t hst => Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => norm_nonneg _) hcont fun x hx => (hs x hx).hasSum
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hdini ⊢
  intro ε hε x hx
  obtain ⟨t, ht, h1⟩ := hdini ε hε x hx
  refine ⟨t ∩ U, inter_mem ht self_mem_nhdsWithin, h1.mono fun s h2 z hz => ?_⟩
  have h3 := h2 z hz.1
  rw [Real.dist_eq] at h3
  rw [dist_eq_norm]
  exact ((tsum_tail (hs z hz.2) s).trans (le_abs_self _)).trans_lt h3

/-- One step: the derivative of the sum of a series, with the derivatives given through an isometry. -/
theorem tsum_deriv {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [CompleteSpace G₂] {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] {U : Set E} (hU : IsOpen U) (iso : G₂ ≃ₗᵢ[ℝ] (E →L[ℝ] G₁)) (f : W → E → G₁)
    (d : W → E → G₂) (d' : W → E → E →L[ℝ] G₂) (hf : ∀ y, ∀ x ∈ U, HasFDerivAt (f y) (iso (d y x)) x) (hd : ∀ y, ∀ x ∈ U, HasFDerivAt (d y) (d' y x) x) {M M' : ℝ} (hM : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖d y x‖ ≤ M)
    (hM' : ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖d' y x‖ ≤ M') (F : E → G₁) (hF : ∀ x ∈ U, HasSum (fun y => f y x) (F x)) {x : E} (hx : x ∈ U) : HasFDerivAt F (iso (∑' y, d y x)) x := by
  have h1 := sum_conv hU d d' hd hM hM'
  have h2 : TendstoLocallyUniformlyOn (fun (s : Finset W) x => iso (∑ y ∈ s, d y x)) (fun x => iso (∑' y, d y x)) atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h1 ⊢
    intro ε hε x hx
    obtain ⟨t, ht, h3⟩ := h1 ε hε x hx
    exact ⟨t, ht, h3.mono fun s h4 z hz => by rw [iso.dist_map]; exact h4 z hz⟩
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun (s : Finset W) x => ∑ y ∈ s, f y x) hU h2 (fun s z hz => ?_) (fun z hz => hF z hz) hx
  rw [map_sum]
  exact HasFDerivAt.fun_sum fun y _ => hf y z hz

/-- **Series of smooth functions** with bounded sums of the derivatives. -/
theorem smooth_tsum {U : Set E} (hU : IsOpen U) (g : W → E → G) (hg : ∀ y, ContDiffOn ℝ (⊤ : ℕ∞) (g y) U) (M : ℕ → ℝ) (hM : ∀ k, ∀ x ∈ U, ∀ s : Finset W, ∑ y ∈ s, ‖iteratedFDeriv ℝ k (g y) x‖ ≤ M k) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑' y, g y x) U ∧ ∀ k, ∀ x ∈ U, iteratedFDeriv ℝ k (fun x => ∑' y, g y x) x = ∑' y, iteratedFDeriv ℝ k (g y) x := by
  have hd : ∀ (k : ℕ) y, ∀ z ∈ U, HasFDerivAt (iteratedFDeriv ℝ k (g y)) (fderiv ℝ (iteratedFDeriv ℝ k (g y)) z) z := fun k y z hz =>
    (((hg y).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k))).hasFDerivAt
  have hs : ∀ k, ∀ x ∈ U, Summable fun y => iteratedFDeriv ℝ k (g y) x := fun k x hx => (summable_of_sum_le (fun _ => norm_nonneg _) (hM k x hx)).of_norm
  have step : ∀ k : ℕ, (∀ x ∈ U, iteratedFDeriv ℝ k (fun x => ∑' y, g y x) x = ∑' y, iteratedFDeriv ℝ k (g y) x) →
      ∀ x ∈ U, HasFDerivAt (iteratedFDeriv ℝ k (fun x => ∑' y, g y x)) (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) G (∑' y, iteratedFDeriv ℝ (k + 1) (g y) x)) x := by
    intro k hk x hx
    refine tsum_deriv hU (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) G) (fun y => iteratedFDeriv ℝ k (g y)) (fun y => iteratedFDeriv ℝ (k + 1) (g y)) (fun y z => fderiv ℝ (iteratedFDeriv ℝ (k + 1) (g y)) z)
      (fun y z hz => ?_) (hd (k + 1)) (hM (k + 1)) (M' := M (k + 2)) (fun z hz s => ?_) _ (fun z hz => ?_) hx
    · have h1 := hd k y z hz
      rw [fderiv_iteratedFDeriv] at h1
      exact h1
    · simp only [norm_fderiv_iteratedFDeriv]; exact hM (k + 2) z hz s
    · rw [hk z hz]; exact (hs k z hz).hasSum
  have main : ∀ k : ℕ, ∀ x ∈ U, iteratedFDeriv ℝ k (fun x => ∑' y, g y x) x = ∑' y, iteratedFDeriv ℝ k (g y) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx
      have h1 := (step k ih x hx).fderiv
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨contDiffOn_of_differentiableOn fun m _ x hx => ?_, main⟩
  exact ((step m (main m) x hx).differentiableAt.differentiableWithinAt).congr (fun z hz => iteratedFDerivWithin_of_isOpen m hU hz) (iteratedFDerivWithin_of_isOpen m hU hx)

end series

end IsingCompleteness.Asm
