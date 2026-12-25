-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Bochner's theorem for the orbit of a vector

If `⟪U s, U (s + t)⟫ = f t` for a continuous curve `U` in a Hilbert space, then `f` is the Fourier transform of a finite measure. The measure is the weak limit of `|𝓕 (g U)|²`, where `g` is a
wide Gaussian function; this is a positive density by the theorem of Plancherel.
-/

namespace IsingCompleteness.StripBochner
open scoped InnerProductSpace FourierTransform SchwartzMap Topology ENNReal ContDiff Real
open MeasureTheory Filter

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- The Fourier integral of a function in `L¹ ∩ L²` is its Fourier transform in `L²`. -/
theorem fourier_ae (F : ℝ → X) (h1 : Integrable F) (h2 : MemLp F 2) :
    𝓕 F =ᵐ[volume] ((𝓕 (h2.toLp F) : Lp (α := ℝ) X 2) : ℝ → X) := by
  have hc : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable one_le_two) fun g hg hgs => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set φ : 𝓢(ℝ, ℂ) := hg₁.toSchwartzMap hg₂ with hφ
  have hφg : ∀ x, φ x = (g x : ℂ) := fun x => by simp [hφ]
  have e1 := congrArg (fun T : 𝓢'(ℝ, X) => T φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp F))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e1
  have e2 : ∫ x, (𝓕 φ) x • F x = ∫ x, φ x • 𝓕 F x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ ℝ) (f := (φ : ℝ → ℂ)) (g := F) Real.continuous_fourierChar
      (by exact continuous_inner) φ.integrable h1
    rw [SchwartzMap.fourier_coe]
    refine this.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    have h3 : (innerₗ ℝ).flip = innerₗ ℝ := by
      ext; simp
    simp only [h3]
    rfl
  have e3 : ∫ x, (𝓕 φ) x • (h2.toLp F : ℝ → X) x = ∫ x, (𝓕 φ) x • F x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [e3, e2] at e1
  simpa only [hφg, Complex.coe_smul] using e1

/-- Plancherel for a function and its translate. -/
theorem plancherel_shift (F : ℝ → X) (h1 : Integrable F) (h2 : MemLp F 2) (t : ℝ) :
    ∫ s, ⟪F s, F (s + t)⟫_ℂ = ∫ ξ, Complex.exp (Complex.I * (2 * π * t * ξ : ℝ)) * ((‖𝓕 F ξ‖ ^ 2 : ℝ) : ℂ) := by
  set G : ℝ → X := fun s => F (s + t) with hG
  have g1 : Integrable G := h1.comp_add_right t
  have g2 : MemLp G 2 := h2.comp_measurePreserving (measurePreserving_add_right volume t)
  have e0 := Lp.inner_fourier_eq (h2.toLp F) (g2.toLp G)
  rw [L2.inner_def, L2.inner_def] at e0
  have e1 : ∫ s, ⟪(h2.toLp F : ℝ → X) s, (g2.toLp G : ℝ → X) s⟫_ℂ = ∫ s, ⟪F s, F (s + t)⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp, g2.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [← e1, ← e0]
  refine integral_congr_ae ?_
  filter_upwards [fourier_ae F h1 h2, fourier_ae G g1 g2] with ξ hx hy
  rw [← hx, ← hy]
  have e2 : 𝓕 G ξ = Complex.exp (Complex.I * (2 * π * t * ξ : ℝ)) • 𝓕 F ξ := by
    have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) F t) ξ
    refine Eq.trans this ?_
    rw [Circle.smul_def, Real.fourierChar_apply]
    congr 2
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [e2, inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

theorem integrable_fourier_sq (F : ℝ → X) (h1 : Integrable F) (h2 : MemLp F 2) : Integrable fun ξ => ‖𝓕 F ξ‖ ^ 2 := by
  have h3 : MemLp (𝓕 F) 2 := (memLp_congr_ae (fourier_ae F h1 h2)).2 (Lp.memLp _)
  exact (memLp_two_iff_integrable_sq_norm h3.aestronglyMeasurable).1 h3

theorem gauss_int {b : ℝ} (hb : 0 < b) : 0 < ∫ s : ℝ, Real.exp (-b * s ^ 2) := by
  rw [integral_gaussian]; positivity

/-- A positive density whose Fourier transform is `f` times a Gaussian function. -/
theorem density (U : ℝ → X) (hU : Continuous U) (f : ℝ → ℂ) (hf : ∀ s t, ⟪U s, U (s + t)⟫_ℂ = f t) {a : ℝ} (ha : 0 < a) :
    ∃ ρ : ℝ → ℝ, Integrable ρ ∧ (∀ ξ, 0 ≤ ρ ξ) ∧
      ∀ t : ℝ, ∫ ξ, Complex.exp (Complex.I * (2 * π * t * ξ : ℝ)) * (ρ ξ : ℂ) = f t * (Real.exp (-a * t ^ 2 / 2) : ℝ) := by
  have hn : ∀ s, ‖U s‖ = ‖U 0‖ := fun s => by
    have h1 := (hf s 0).trans (hf 0 0).symm
    rw [add_zero, add_zero, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖U s‖ ^ 2 = ‖U 0‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  set F : ℝ → X := fun s => ((Real.exp (-a * s ^ 2) : ℝ) : ℂ) • U s with hF
  have hFc : Continuous F := by
    refine Continuous.smul ?_ hU
    exact Complex.continuous_ofReal.comp (by fun_prop)
  have hFn : ∀ s, ‖F s‖ = Real.exp (-a * s ^ 2) * ‖U 0‖ := fun s => by
    rw [hF]; simp only
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hn]
  have h1 : Integrable F := by
    refine ((integrable_exp_neg_mul_sq ha).mul_const ‖U 0‖).mono' hFc.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [hFn]
  have h2 : MemLp F 2 := by
    refine (memLp_two_iff_integrable_sq_norm hFc.aestronglyMeasurable).2 ?_
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).mul_const (‖U 0‖ ^ 2)).congr (Eventually.of_forall fun s => ?_)
    simp only [hFn, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  set J : ℝ := ∫ s : ℝ, Real.exp (-(2 * a) * s ^ 2) with hJ
  have hJ0 : 0 < J := gauss_int (by positivity)
  refine ⟨fun ξ => J⁻¹ * ‖𝓕 F ξ‖ ^ 2, (integrable_fourier_sq F h1 h2).const_mul _, fun ξ => by positivity, fun t => ?_⟩
  have e1 := plancherel_shift F h1 h2 t
  have e2 : ∫ s, ⟪F s, F (s + t)⟫_ℂ = f t * (Real.exp (-a * t ^ 2 / 2) : ℝ) * (J : ℂ) := by
    have e3 : ∀ s, ⟪F s, F (s + t)⟫_ℂ = f t * (Real.exp (-a * t ^ 2 / 2) : ℝ) * ((Real.exp (-(2 * a) * (s + t / 2) ^ 2) : ℝ) : ℂ) := fun s => by
      rw [hF]; simp only
      rw [inner_smul_left, inner_smul_right, hf, Complex.conj_ofReal]
      have e4 : Real.exp (-a * s ^ 2) * Real.exp (-a * (s + t) ^ 2) = Real.exp (-a * t ^ 2 / 2) * Real.exp (-(2 * a) * (s + t / 2) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e5 : ((Real.exp (-a * s ^ 2) : ℝ) : ℂ) * ((Real.exp (-a * (s + t) ^ 2) : ℝ) : ℂ) = ((Real.exp (-a * t ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-(2 * a) * (s + t / 2) ^ 2) : ℝ) : ℂ) := by
        exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) e4
      linear_combination (f t) * e5
    simp_rw [e3]
    rw [integral_const_mul, integral_complex_ofReal, integral_add_right_eq_self (fun s : ℝ => Real.exp (-(2 * a) * s ^ 2)) (t / 2)]
  have hJc : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ0.ne'
  calc ∫ ξ, Complex.exp (Complex.I * (2 * π * t * ξ : ℝ)) * ((J⁻¹ * ‖𝓕 F ξ‖ ^ 2 : ℝ) : ℂ)
      = ∫ ξ, (J : ℂ)⁻¹ * (Complex.exp (Complex.I * (2 * π * t * ξ : ℝ)) * ((‖𝓕 F ξ‖ ^ 2 : ℝ) : ℂ)) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only [Complex.ofReal_mul, Complex.ofReal_inv]; ring
    _ = (J : ℂ)⁻¹ * (f t * (Real.exp (-a * t ^ 2 / 2) : ℝ) * (J : ℂ)) := by rw [integral_const_mul, ← e1, e2]
    _ = _ := by field_simp

theorem bochner_two_pi (U : ℝ → X) (hU : Continuous U) (f : ℝ → ℂ) (hf : ∀ s t, ⟪U s, U (s + t)⟫_ℂ = f t) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ t : ℝ, f t = ∫ ξ, Complex.exp (Complex.I * (2 * π * t * ξ : ℝ)) ∂ν := by
  have hf0 : f 0 = ((‖U 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hf 0 0, add_zero, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hfU : ∀ t, f t = ⟪U 0, U t⟫_ℂ := fun t => by rw [← hf 0 t, zero_add]
  have hfc : Continuous f := by
    rw [funext hfU]; exact continuous_const.inner hU
  by_cases h0 : ‖U 0‖ = 0
  · refine ⟨0, inferInstance, fun t => ?_⟩
    rw [hfU, norm_eq_zero.1 h0, inner_zero_left, integral_zero_measure]
  set N : ℝ := ‖U 0‖ ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0.ne'
  have ha : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose ρ r1 r2 r3 using fun n : ℕ => density U hU f hf (ha n)
  set ν : ℕ → Measure ℝ := fun n => volume.withDensity fun ξ => ENNReal.ofReal (N⁻¹ * ρ n ξ) with hν
  have hint : ∀ n (g : ℝ → ℂ), ∫ ξ, g ξ ∂(ν n) = (N : ℂ)⁻¹ * ∫ ξ, g ξ * (ρ n ξ : ℂ) := fun n g => by
    rw [hν]; simp only
    rw [integral_withDensity_eq_integral_toReal_smul₀ ((r1 n).const_mul _).aestronglyMeasurable.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hN0.le) (r2 n ξ)), Complex.real_smul]
    push_cast; ring
  have hmass : ∀ n, ∫ ξ, ρ n ξ = N := fun n => by
    have h1 := r3 n 0
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  have hprob : ∀ n, IsProbabilityMeasure (ν n) := fun n => ⟨by
    rw [hν]; simp only
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((r1 n).const_mul _) (Eventually.of_forall fun ξ => mul_nonneg (inv_nonneg.2 hN0.le) (r2 n ξ)), integral_const_mul, hmass, inv_mul_cancel₀ hN0.ne',
      ENNReal.ofReal_one]⟩
  have hchar : ∀ (n : ℕ) (t : ℝ), charFun (ν n) t = (N : ℂ)⁻¹ * (f (t / (2 * π)) * (Real.exp (-(1 / ((n : ℝ) + 1)) * (t / (2 * π)) ^ 2 / 2) : ℝ)) := fun n t => by
    rw [charFun_apply_real, hint, ← r3 n]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    congr 2
    have : 2 * π * (t / (2 * π)) * ξ = t * ξ := by field_simp
    rw [this]; push_cast; ring
  have hlim : ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t) atTop (𝓝 ((N : ℂ)⁻¹ * f (t / (2 * π)))) := fun t => by
    simp_rw [hchar]
    refine Tendsto.const_mul _ ?_
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(1 / ((n : ℝ) + 1)) * (t / (2 * π)) ^ 2 / 2)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * (t / (2 * π)) ^ 2 / 2) atTop (𝓝 0) := by
        simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg).mul_const ((t / (2 * π)) ^ 2)).div_const 2
      have h3 := (Real.continuous_exp.tendsto 0).comp h2
      rw [Real.exp_zero] at h3; exact h3
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp h1).const_mul (f (t / (2 * π)))
  have hcont : ContinuousAt (fun t : ℝ => (N : ℂ)⁻¹ * f (t / (2 * π))) 0 := by
    refine Continuous.continuousAt (continuous_const.mul (hfc.comp ?_)); fun_prop
  have htight := isTightMeasureSet_of_tendsto_charFun hcont hlim
  set P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨ν n, hprob n⟩ with hP
  have hK : IsCompact (closure (Set.range P)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert htight using 1
    ext m
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨P n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨Q, -, hQ⟩ := hK.ultrafilter_le_nhds ((Ultrafilter.of atTop).map P) (by
    refine le_trans ?_ (monotone_principal (subset_closure (s := Set.range P)))
    simp)
  have hQ' : Tendsto P (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 Q) := hQ
  have hQc : ∀ t : ℝ, charFun (Q : Measure ℝ) t = (N : ℂ)⁻¹ * f (t / (2 * π)) := fun t => by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hQ'
    have h1 := hQ' (BoundedContinuousFunction.innerProbChar t)
    simp_rw [← charFun_eq_integral_innerProbChar] at h1
    exact tendsto_nhds_unique h1 ((hlim t).mono_left (Ultrafilter.of_le _))
  refine ⟨ENNReal.ofReal N • (Q : Measure ℝ), Measure.smul_finite _ ENNReal.ofReal_ne_top, fun t => ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hN0.le, Complex.real_smul]
  have h1 := hQc (2 * π * t)
  have h2 : 2 * π * t / (2 * π) = t := by field_simp
  rw [h2, charFun_apply_real] at h1
  have h3 : ∫ ξ, Complex.exp (Complex.I * (2 * π * t * ξ : ℝ)) ∂(Q : Measure ℝ) = (N : ℂ)⁻¹ * f t := by
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    congr 1
    push_cast; ring
  rw [h3]; field_simp

/-- [Bochner] for the orbit of a vector. -/
public theorem bochner_orbit (U : ℝ → X) (hU : Continuous U) (f : ℝ → ℂ) (hf : ∀ s t, ⟪U s, U (s + t)⟫_ℂ = f t) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ t : ℝ, f t = ∫ k, Complex.exp (Complex.I * (t * k : ℝ)) ∂ν := by
  obtain ⟨ν, h1, h2⟩ := bochner_two_pi U hU f hf
  refine ⟨ν.map (fun ξ => 2 * π * ξ), Measure.isFiniteMeasure_map _ _, fun t => ?_⟩
  rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)), h2 t]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  congr 3; ring

end IsingCompleteness.StripBochner
