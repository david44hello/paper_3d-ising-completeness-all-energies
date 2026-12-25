-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Block

/-!
# The density of a quantized function is integrable

For a smooth function with compact support `hatF F` is the Fourier transform of a Schwartz function in other coordinates.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace FourierTransform
open MeasureTheory Filter

section haar
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- A linear change of the variables multiplies the measure by a number. -/
theorem haar_change (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure W) [ν.IsAddHaarMeasure] (e : V ≃L[ℝ] W) : ∃ c : NNReal, ν = c • μ.map e := by
  haveI : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul ν (μ.map e)⟩

theorem integrable_of_change (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure W) [ν.IsAddHaarMeasure] (e : V ≃L[ℝ] W) {g : W → ℂ} (h : Integrable (fun v => g (e v)) μ) :
    Integrable g ν := by
  obtain ⟨c, hc⟩ := haar_change μ ν e
  rw [hc]
  refine Integrable.smul_measure_nnreal ?_
  exact (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv g).2 h

theorem integral_change (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure W) [ν.IsAddHaarMeasure] (e : V ≃L[ℝ] W) : ∃ c : ℝ, ∀ g : W → ℂ, ∫ w, g w ∂ν = c • ∫ v, g (e v) ∂μ := by
  obtain ⟨c, hc⟩ := haar_change μ ν e
  refine ⟨c, fun g => ?_⟩
  rw [hc, integral_smul_nnreal_measure]
  congr 1
  exact integral_map_equiv e.toHomeomorph.toMeasurableEquiv g

end haar

section coords
variable (ν : Type) [Fintype ν]

instance haarPair : (volume : Measure (Graf.V2 × Graf.V2)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume

instance haarPt : (volume : Measure Pt).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume

instance haarPts : (volume : Measure (ν → Pt)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure Pt)

instance haarPlane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume

instance haarVec : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume

instance haarMo : (volume : Measure (Vec3 × (ℝ × ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume

instance measAddMo : MeasurableAdd (Vec3 × (ℝ × ℝ)) :=
  ⟨fun c => (continuous_const.add continuous_id).measurable, fun c => (continuous_id.add continuous_const).measurable⟩

instance haarMos : (volume : Measure (ν → Vec3 × (ℝ × ℝ))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure (Vec3 × (ℝ × ℝ)))

/-- The coordinates. -/
abbrev Co : Type := EuclideanSpace ℝ (ν × Fin 5)

/-- Coordinates for the values of the generators. -/
noncomputable def ptCo : Co ν ≃L[ℝ] (ν → Pt) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u i => (u (i, 0), !₂[u (i, 1), u (i, 2)], !₂[u (i, 3), u (i, 4)])
      map_add' := fun u v => by
        funext i
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext j; fin_cases j <;> simp)
      map_smul' := fun c u => by
        funext i
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext j; fin_cases j <;> simp)
      invFun := fun l => WithLp.toLp 2 fun x : ν × Fin 5 => ![(l x.1).1, (l x.1).2.1 0, (l x.1).2.1 1, (l x.1).2.2 0, (l x.1).2.2 1] x.2
      left_inv := fun u => by
        ext ⟨i, j⟩; fin_cases j <;> simp
      right_inv := fun l => by
        funext i
        refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> (ext j; fin_cases j <;> simp) }

/-- Coordinates for the parameters of the motions. -/
noncomputable def moCo : Co ν ≃L[ℝ] (ν → Vec3 × (ℝ × ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u i => ((-u (i, 1), -u (i, 2), u (i, 0)), (u (i, 3), u (i, 4)))
      map_add' := fun u v => by
        funext i; ext <;> simp <;> ring
      map_smul' := fun c u => by
        funext i; ext <;> simp
      invFun := fun a => WithLp.toLp 2 fun x : ν × Fin 5 => ![(a x.1).1.2.2, -(a x.1).1.1, -(a x.1).1.2.1, (a x.1).2.1, (a x.1).2.2] x.2
      left_inv := fun u => by
        ext ⟨i, j⟩; fin_cases j <;> simp
      right_inv := fun a => by
        funext i; ext <;> simp }

variable {ν}

theorem ptCo_apply (u : Co ν) (i : ν) : ptCo ν u i = (u (i, 0), !₂[u (i, 1), u (i, 2)], !₂[u (i, 3), u (i, 4)]) := rfl

theorem moCo_apply (u : Co ν) (i : ν) : moCo ν u i = ((-u (i, 1), -u (i, 2), u (i, 0)), (u (i, 3), u (i, 4))) := rfl

theorem phase_co (u w : Co ν) : phase (ptCo ν u) (moCo ν w) = ⟪u, w⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold phase
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ptCo_apply, moCo_apply, Fin.sum_univ_five]
  simp
  ring

/-- In the coordinates the density is a Fourier transform. -/
theorem hatF_co (F : (ν → Pt) → ℂ) : ∃ c : ℂ, ∀ w : Co ν, hatF F (moCo ν w) = c * 𝓕 (fun u => F (ptCo ν u)) ((2 * Real.pi)⁻¹ • w) := by
  obtain ⟨c, hc⟩ := integral_change (volume : Measure (Co ν)) (volume : Measure (ν → Pt)) (ptCo ν)
  refine ⟨((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹ * c, fun w => ?_⟩
  unfold hatF
  rw [hc, Real.fourier_eq', mul_assoc]
  congr 1
  rw [Complex.real_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [phase_co, inner_smul_right, smul_eq_mul]
  rw [mul_comm]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem hatF_integrable {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : Integrable (hatF F) := by
  refine integrable_of_change (volume : Measure (Co ν)) volume (moCo ν) ?_
  obtain ⟨c, hc⟩ := hatF_co F
  simp only [hc]
  refine Integrable.const_mul ?_ c
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun u => F (ptCo ν u) := hF.comp (ptCo ν).contDiff
  have h2 : HasCompactSupport fun u => F (ptCo ν u) := hs.comp_homeomorph (ptCo ν).toHomeomorph
  set f : SchwartzMap (Co ν) ℂ := h2.toSchwartzMap h1 with hf
  have h3 : Integrable (𝓕 (fun u => F (ptCo ν u))) := (𝓕 f).integrable
  exact h3.comp_smul (inv_ne_zero (by positivity))

end coords

section quant
variable {S : ScalingSequence} (T : ScalingLimit S) {ν : Type} [Fintype ν]

theorem expoN_norm (z : ν → Plane) (L : ℝ) (a : ν → Vec3 × (ℝ × ℝ)) (x : T.HH ν) : ‖T.expoN z L a x‖ = ‖x‖ :=
  HT.norm_map_of_isometry _ (fun i ψ => T.expo_norm (z i) L (a i) ψ) x

theorem expoN_continuous (z : ν → Plane) (L : ℝ) (x : T.HH ν) : Continuous fun a => T.expoN z L a x := by
  refine HT.continuous_map_apply (fun i (a : ν → Vec3 × (ℝ × ℝ)) => T.expo (z i) L (a i)) 1 (fun i a => ?_) (fun i ψ => ?_) x
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [T.expo_norm, one_mul]
  · exact (T.expo_continuous (z i) L ψ).comp (continuous_apply i)

theorem expoN_integrable {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (z : ν → Plane) (L : ℝ) (x : T.HH ν) :
    Integrable fun a => hatF F a • T.expoN z L a x := by
  refine ((hatF_integrable hF hs).norm.mul_const ‖x‖).mono' ?_ (Eventually.of_forall fun a => ?_)
  · exact (hatF_integrable hF hs).aestronglyMeasurable.smul (expoN_continuous T z L x).aestronglyMeasurable
  · rw [norm_smul, expoN_norm]

/-- The quantized function is given by the integral. -/
theorem quant_apply {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (z : ν → Plane) (L : ℝ) (x : T.HH ν) :
    T.quant z L F x = ∫ a, hatF F a • T.expoN z L a x := by
  have hex : ∃ A : T.HH ν →L[ℂ] T.HH ν, ∀ x, A x = ∫ a, hatF F a • T.expoN z L a x := by
    refine ⟨LinearMap.mkContinuous
      { toFun := fun x => ∫ a, hatF F a • T.expoN z L a x
        map_add' := fun x y => ?_
        map_smul' := fun c x => ?_ } (∫ a, ‖hatF F a‖) fun x => ?_, fun x => rfl⟩
    · simp only [map_add, smul_add]
      exact integral_add (expoN_integrable T hF hs z L x) (expoN_integrable T hF hs z L y)
    · simp only [map_smul, RingHom.id_apply]
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      exact smul_comm _ _ _
    · change ‖∫ a, hatF F a • T.expoN z L a x‖ ≤ _
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun a => ?_)))
      simp only [norm_smul, expoN_norm]
  have e : T.quant z L F = hex.choose := by unfold ScalingLimit.quant; exact dif_pos hex
  rw [e, hex.choose_spec]

theorem quant_zero (z : ν → Plane) (L : ℝ) : T.quant z L (fun _ => 0) = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h0 : HasCompactSupport fun _ : ν → Pt => (0 : ℂ) := HasCompactSupport.zero
  rw [quant_apply T (F := fun _ => (0 : ℂ)) contDiff_const h0]
  have h : ∀ a, hatF (fun _ : ν → Pt => (0 : ℂ)) a = 0 := fun a => by simp [hatF]
  simp only [h, zero_smul, integral_zero]; rfl

/-- An operator that commutes with the motions commutes with quantized functions. -/
theorem quant_comm {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (z : ν → Plane) (L : ℝ) (A : T.HH ν →L[ℂ] T.HH ν)
    (hA : ∀ a x, A (T.expoN z L a x) = T.expoN z L a (A x)) (x : T.HH ν) : A (T.quant z L F x) = T.quant z L F (A x) := by
  rw [quant_apply T hF hs, quant_apply T hF hs, ← ContinuousLinearMap.integral_comp_comm A (expoN_integrable T hF hs z L x)]
  simp only [map_smul, hA]

end quant

end Steps
end IsingCompleteness
