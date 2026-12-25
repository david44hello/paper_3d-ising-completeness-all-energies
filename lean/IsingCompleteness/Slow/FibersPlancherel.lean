-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Plancherel's theorem on the plane for functions with values in a Hilbert space
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped InnerProductSpace FourierTransform SchwartzMap
open MeasureTheory Filter

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Fourier transform on the square integrable functions is given by the integral, for integrable functions. -/
lemma fourier_toLp {f : E → F} (hf : MemLp f 2 (volume : Measure E)) (hi : Integrable f) : ∀ᵐ ξ, (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ = 𝓕 f ξ := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) hi
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgs => ?_
  have hg' : ContDiff ℝ (⊤ : ℕ∞) fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have hgs' : HasCompactSupport fun x => (g x : ℂ) := hgs.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  let φ : 𝓢(E, ℂ) := hgs'.toSchwartzMap hg'
  have hφ : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have h1 := congrArg (fun D : 𝓢'(E, F) => D φ) (Lp.fourier_toTemperedDistribution_eq (hf.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
  have h2 : ∫ x, (𝓕 φ) x • (hf.toLp f : E → F) x = ∫ x, (𝓕 φ) x • f x := integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])
  have h3 : ∫ x, (𝓕 (φ : E → ℂ)) x • f x = ∫ x, φ x • 𝓕 f x := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E) (μ := volume) (ν := volume) Real.continuous_fourierChar (by exact continuous_inner) φ.integrable hi)
  rw [h2, SchwartzMap.fourier_coe, h3] at h1
  simpa only [hφ, Complex.coe_smul] using h1.symm

/-- **Plancherel.** -/
lemma plancherel {f : E → F} (hf : MemLp f 2 (volume : Measure E)) (hi : Integrable f) : ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hn : ∀ g : Lp F 2 (volume : Measure E), ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    intro g
    have h := L2.inner_def (𝕜 := ℂ) g g
    have h2 : ∀ e : F, ⟪e, e⟫_ℂ = ((‖e‖ ^ 2 : ℝ) : ℂ) := fun e => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    simp only [h2] at h
    have h3 : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [integral_complex_ofReal, h3] at h
    exact_mod_cast h
  have h1 := Lp.norm_fourier_eq (hf.toLp f)
  have h2 : ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E))‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by rw [h1]
  rw [hn, hn] at h2
  calc ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ ξ, ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := integral_congr_ae (by filter_upwards [fourier_toLp hf hi] with ξ hξ; rw [hξ])
    _ = ∫ x, ‖(hf.toLp f : E → F) x‖ ^ 2 := h2
    _ = _ := integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with ξ hξ; rw [hξ])

/-- Plancherel's theorem in the plane, for the phases `e^{i p·x}`. -/
lemma plancherel_plane {w : ℝ × ℝ → F} (hw : MemLp w 2 (volume : Measure (ℝ × ℝ))) (hi : Integrable w) :
    ∫ x : ℝ × ℝ, ‖∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) • w p‖ ^ 2 = (2 * Real.pi) ^ 2 * ∫ p, ‖w p‖ ^ 2 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  let e : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
  have he : MeasurePreserving e volume volume := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ
  have hef : ∀ v, e v = (v.fst, v.snd) := fun v => rfl
  set W : ℝ × ℝ → F := fun x => ∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) • w p with hW
  have h1 := plancherel (hw.comp_measurePreserving he) ((he.integrable_comp_emb e.measurableEmbedding).2 hi)
  have h2 : ∀ ξ, 𝓕 (w ∘ e) ξ = W (-(2 * Real.pi) • e ξ) := by
    intro ξ
    rw [Real.fourier_eq', hW]
    simp only
    rw [← he.integral_comp e.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Function.comp_apply]
    congr 2
    rw [WithLp.prod_inner_apply]
    simp only [hef, Prod.smul_mk, smul_eq_mul]
    simp
    ring
  simp only [h2, Function.comp_apply] at h1
  rw [he.integral_comp e.measurableEmbedding (fun x => ‖W (-(2 * Real.pi) • x)‖ ^ 2), he.integral_comp e.measurableEmbedding (fun x => ‖w x‖ ^ 2),
    Measure.integral_comp_smul volume (fun x => ‖W x‖ ^ 2)] at h1
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hd, smul_eq_mul, abs_of_nonneg (by positivity), neg_sq] at h1
  rw [← h1]
  field_simp
  rfl

end

end IsingCompleteness.Fib
