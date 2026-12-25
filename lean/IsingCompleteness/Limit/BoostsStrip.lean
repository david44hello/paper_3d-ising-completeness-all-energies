-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingCompleteness.Hilbert.Strip

/-!
# Imaginary times of a unitary group: strong limits and differentiable curves
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (V : UGroup X)

/-- The graph of `e^{αK}` is closed. -/
lemma expAt_closed_strong (α : ℝ) (u v : ℕ → X) (u₀ v₀ : X) (h : ∀ n, V.ExpAt α (u n) (v n)) (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    V.ExpAt α u₀ v₀ := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_norm_le
  obtain ⟨w, hw, _, h1⟩ := V.expAt_closed α C u v u₀ h hu fun n => hC _ ⟨n, rfl⟩
  have h2 : w = v₀ := by
    refine ext_inner_left ℂ fun x => ?_
    obtain ⟨φ, hφ, h3⟩ := h1 x
    exact tendsto_nhds_unique h3 (tendsto_const_nhds.inner (hv.comp hφ.tendsto_atTop))
  rwa [h2] at hw

variable {V}

lemma expAt_congr {V' : UGroup X} (h : ∀ t, V.op t = V'.op t) {α : ℝ} {u v : X} (hV : V.ExpAt α u v) : V'.ExpAt α u v := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := hV
  exact ⟨F, h1, h2, h3, fun t => by rw [h4 t, h t], h5⟩

/-- The function on the strip gives all smaller angles. -/
lemma expAt_restrict {α : ℝ} (hα : 0 < α) {u : X} {F : ℂ → X} (h1 : ContinuousOn F {z | z.re ∈ Set.uIcc 0 α})
    (h2 : DifferentiableOn ℂ F {z | z.re ∈ Set.Ioo (min 0 α) (max 0 α)}) (h3 : ∃ C, ∀ z, z.re ∈ Set.uIcc 0 α → ‖F z‖ ≤ C)
    (h4 : ∀ t : ℝ, F (t * Complex.I) = V.op t u) {x : ℝ} (hx : 0 ≤ x) (hxα : x ≤ α) : V.ExpAt x u (F x) := by
  have e1 : Set.uIcc 0 x ⊆ Set.uIcc 0 α := by rw [Set.uIcc_of_le hx, Set.uIcc_of_le hα.le]; exact Set.Icc_subset_Icc_right hxα
  have e2 : Set.Ioo (min 0 x) (max 0 x) ⊆ Set.Ioo (min 0 α) (max 0 α) := by
    rw [min_eq_left hx, max_eq_right hx, min_eq_left hα.le, max_eq_right hα.le]; exact Set.Ioo_subset_Ioo_right hxα
  obtain ⟨C, hC⟩ := h3
  exact ⟨F, h1.mono fun z hz => e1 hz, h2.mono fun z hz => e2 hz, ⟨C, fun z hz => hC z (e1 hz)⟩, h4, rfl⟩

/-- A curve `ψ` with `V`-derivative `i ψ'` is an orbit of `e^{xK}`: the function `V (Im z) ψ (Re z)` is analytic. -/
lemma curve_differentiable {ψ ψ' : ℝ → X} {x₀ y₀ : ℝ} (hψ : HasDerivAt ψ (ψ' x₀) x₀) (hV : HasDerivAt (fun t => V.op t (ψ x₀)) (Complex.I • ψ' x₀) 0) :
    DifferentiableAt ℂ (fun z : ℂ => V.op z.im (ψ z.re)) (x₀ + y₀ * Complex.I) := by
  set z₀ : ℂ := x₀ + y₀ * Complex.I with hz₀
  have hre : z₀.re = x₀ := by simp [hz₀]
  have him : z₀.im = y₀ := by simp [hz₀]
  have hV' : HasDerivAt (fun t => V.op t (ψ x₀)) (V.op y₀ (Complex.I • ψ' x₀)) y₀ := by
    have h1 := ((V.op y₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hV
    have h2 : HasDerivAt (fun s : ℝ => s - y₀) 1 y₀ := (hasDerivAt_id y₀).sub_const y₀
    have h3 := HasDerivAt.scomp_of_eq y₀ h1 h2 (by simp)
    rw [one_smul] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change V.op s _ = V.op y₀ (V.op (s - y₀) _)
    rw [← ContinuousLinearMap.comp_apply, ← V.add, add_sub_cancel]
  have hreT : Tendsto Complex.re (𝓝 z₀) (𝓝 x₀) := by rw [← hre]; exact Complex.continuous_re.tendsto z₀
  have himT : Tendsto Complex.im (𝓝 z₀) (𝓝 y₀) := by rw [← him]; exact Complex.continuous_im.tendsto z₀
  have hreO : (fun z : ℂ => z.re - x₀) =O[𝓝 z₀] fun z => z - z₀ := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    rw [one_mul, ← hre, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have himO : (fun z : ℂ => z.im - y₀) =O[𝓝 z₀] fun z => z - z₀ := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    rw [one_mul, ← him, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have t1 : (fun z : ℂ => V.op z.im (ψ z.re - ψ x₀ - (z.re - x₀) • ψ' x₀)) =o[𝓝 z₀] fun z => z - z₀ := by
    have h1 := ((hasDerivAt_iff_isLittleO.1 hψ).comp_tendsto hreT).trans_isBigO hreO
    refine Asymptotics.IsLittleO.of_norm_left ((Asymptotics.IsLittleO.norm_left h1).congr_left fun z => ?_)
    rw [V.norm]; rfl
  have t2 : (fun z : ℂ => (z.re - x₀) • (V.op z.im (ψ' x₀) - V.op y₀ (ψ' x₀))) =o[𝓝 z₀] fun z => z - z₀ := by
    have h1 : Tendsto (fun z : ℂ => V.op z.im (ψ' x₀) - V.op y₀ (ψ' x₀)) (𝓝 z₀) (𝓝 0) := by
      have h2 := ((V.cont (ψ' x₀)).tendsto y₀).comp himT
      simpa using h2.sub_const (V.op y₀ (ψ' x₀))
    have h2 := hreO.norm_right.mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_zero_iff_norm_tendsto_zero.1 h1))
    refine Asymptotics.IsLittleO.of_norm_norm (h2.norm_left.congr (fun z => ?_) fun z => mul_one _)
    rw [norm_smul, norm_mul, norm_norm]
  have t3 : (fun z : ℂ => V.op z.im (ψ x₀) - V.op y₀ (ψ x₀) - (z.im - y₀) • V.op y₀ (Complex.I • ψ' x₀)) =o[𝓝 z₀] fun z => z - z₀ :=
    ((hasDerivAt_iff_isLittleO.1 hV').comp_tendsto himT).trans_isBigO himO
  refine HasDerivAt.differentiableAt (f' := V.op y₀ (ψ' x₀)) (hasDerivAt_iff_isLittleO.2 ?_)
  refine ((t1.add t2).add t3).congr_left fun z => ?_
  have h1 : z - z₀ = ((z.re - x₀ : ℝ) : ℂ) + ((z.im - y₀ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz₀]
  have h2 : ∀ (r : ℝ) (x : X), r • x = (r : ℂ) • x := fun r x => (Complex.coe_smul r x).symm
  rw [h1, hre, him, add_smul, mul_smul, map_sub, map_sub, h2, h2, h2, map_smul, map_smul, smul_sub]
  abel

/-- The curve gives an analytic function on the strip. -/
theorem expAt_of_curve {ψ ψ' : ℝ → X} {δ : ℝ} (hδ : 0 < δ) (hψ : ∀ x ∈ Set.Icc 0 δ, HasDerivAt ψ (ψ' x) x)
    (hV : ∀ x ∈ Set.Icc 0 δ, HasDerivAt (fun t => V.op t (ψ x)) (Complex.I • ψ' x) 0) :
    ContinuousOn (fun z : ℂ => V.op z.im (ψ z.re)) {z | z.re ∈ Set.uIcc 0 δ} ∧
    DifferentiableOn ℂ (fun z : ℂ => V.op z.im (ψ z.re)) {z | z.re ∈ Set.Ioo (min 0 δ) (max 0 δ)} := by
  constructor
  · intro z₀ hz₀
    rw [Set.mem_ofPred_eq, Set.uIcc_of_le hδ.le] at hz₀
    have h1 : z₀ = ((z₀.re : ℝ) : ℂ) + ((z₀.im : ℝ) : ℂ) * Complex.I := (Complex.re_add_im z₀).symm
    have h2 := curve_differentiable (V := V) (y₀ := z₀.im) (hψ _ hz₀) (hV _ hz₀)
    rw [← h1] at h2
    exact h2.continuousAt.continuousWithinAt
  · intro z₀ hz₀
    rw [Set.mem_ofPred_eq, min_eq_left hδ.le, max_eq_right hδ.le] at hz₀
    have h1 : z₀ = ((z₀.re : ℝ) : ℂ) + ((z₀.im : ℝ) : ℂ) * Complex.I := (Complex.re_add_im z₀).symm
    have h2 := curve_differentiable (V := V) (y₀ := z₀.im) (hψ _ ⟨hz₀.1.le, hz₀.2.le⟩) (hV _ ⟨hz₀.1.le, hz₀.2.le⟩)
    rw [← h1] at h2
    exact h2.differentiableWithinAt

/-- Two groups with the same orbit under imaginary times agree on the vector. -/
theorem op_eq_of_curve {V' : UGroup X} {ψ ψ' : ℝ → X} {δ : ℝ} (hδ : 0 < δ) (hψ : ∀ x ∈ Set.Icc 0 δ, HasDerivAt ψ (ψ' x) x)
    (hV : ∀ x ∈ Set.Icc 0 δ, HasDerivAt (fun t => V.op t (ψ x)) (Complex.I • ψ' x) 0) (hV' : ∀ x ∈ Set.Icc 0 δ, V'.ExpAt x (ψ 0) (ψ x)) (t : ℝ) :
    V.op t (ψ 0) = V'.op t (ψ 0) := by
  obtain ⟨h1, h2⟩ := expAt_of_curve (V := V) hδ hψ hV
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := hV' δ ⟨hδ.le, le_rfl⟩
  set H : ℂ → X := fun z => V.op z.im (ψ z.re) with hH
  have hreal : ∀ x : ℝ, x ∈ Set.Icc 0 δ → H x = F x := fun x hx => by
    have e1 := expAt_restrict (V := V') hδ f1 f2 f3 f4 hx.1 hx.2
    have e2 := V'.expAt_unique x _ _ _ e1 (hV' x hx)
    rw [e2, hH]
    simp only [Complex.ofReal_im, Complex.ofReal_re]
    rw [V.zero]; rfl
  have hset : {z : ℂ | z.re ∈ Set.Ioo (min 0 δ) (max 0 δ)} = {z : ℂ | z.re ∈ Set.Ioo 0 δ} := by rw [min_eq_left hδ.le, max_eq_right hδ.le]
  rw [hset] at h2 f2
  have ho : IsOpen {z : ℂ | z.re ∈ Set.Ioo 0 δ} := isOpen_Ioo.preimage Complex.continuous_re
  have hpc : IsPreconnected {z : ℂ | z.re ∈ Set.Ioo 0 δ} := by
    have : Convex ℝ {z : ℂ | z.re ∈ Set.Ioo 0 δ} := (convex_Ioo 0 δ).is_linear_preimage Complex.reCLM.isLinear
    exact this.isPreconnected
  have hmem : ((δ / 2 : ℝ) : ℂ) ∈ {z : ℂ | z.re ∈ Set.Ioo 0 δ} := by
    change ((δ / 2 : ℝ) : ℂ).re ∈ Set.Ioo 0 δ
    rw [Complex.ofReal_re]; constructor <;> linarith
  have hfr : ∃ᶠ z in 𝓝[≠] ((δ / 2 : ℝ) : ℂ), H z = F z := by
    have h3 : Tendsto (fun n : ℕ => ((δ / 2 - δ / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] ((δ / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · refine (Complex.continuous_ofReal.tendsto _).comp ?_
        simpa using (tendsto_const_nhds (x := δ / 2)).sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2))
      · intro h4
        have h5 := Complex.ofReal_injective h4
        have : 0 < δ / 2 * (1 / ((n : ℝ) + 1)) := by positivity
        linarith
    refine h3.frequently (Frequently.of_forall fun n => hreal _ ?_)
    have e1 : 0 < δ / 2 * (1 / ((n : ℝ) + 1)) := by positivity
    have e2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    constructor <;> nlinarith
  have heq := (h2.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (f2.analyticOnNhd ho) hpc hmem hfr
  -- continuity to the boundary
  have hin : ∀ n : ℕ, ((δ / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + t * Complex.I ∈ {z : ℂ | z.re ∈ Set.Ioo 0 δ} := fun n => by
    have e1 : 0 < δ / 2 * (1 / ((n : ℝ) + 1)) := by positivity
    have e2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    change (((δ / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + t * Complex.I).re ∈ Set.Ioo 0 δ
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    constructor <;> nlinarith
  have hlim : Tendsto (fun n : ℕ => ((δ / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + t * Complex.I) atTop (𝓝[{z | z.re ∈ Set.uIcc 0 δ}] (t * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have e1 : Tendsto (fun n : ℕ => ((δ / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := by
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
      simpa using e1.add_const (t * Complex.I : ℂ)
    · rw [Set.mem_ofPred_eq, Set.uIcc_of_le hδ.le]
      exact Set.Ioo_subset_Icc_self (hin n)
  have h0 : (t * Complex.I : ℂ) ∈ {z : ℂ | z.re ∈ Set.uIcc 0 δ} := by
    rw [Set.mem_ofPred_eq, Set.uIcc_of_le hδ.le]; simp [hδ.le]
  have l1 := (h1 _ h0).tendsto.comp hlim
  have l2 := (f1 _ h0).tendsto.comp hlim
  have l3 := tendsto_nhds_unique (l1.congr fun n => heq (hin n)) l2
  rw [f4 t] at l3
  rw [← l3, hH]
  simp

end

end IsingCompleteness.LimB
