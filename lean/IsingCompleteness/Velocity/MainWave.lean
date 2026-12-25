-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.HaagRuelle.Density
public import IsingCompleteness.Defs.Graf

/-!
# The evolution of a particle as a superposition of translations

On the momenta of a vector with the mass `μ` and bounded energies the operator `e^{-itH}` is the superposition `∫ G_t(b) U(b) db` of translations in space, where `‖b‖ⁿ |G_t(b)| ≤ C_n tⁿ` for all `n`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace ContDiff FourierTransform
open MeasureTheory Filter HR

/-! ### The function of the momentum -/

/-- The energy `(μ² + (2π)² |ξ|²)^{1/2}`; the momentum is `2π ξ`. -/
noncomputable def om (μ : ℝ) (ξ : Graf.V2) : ℝ := Real.sqrt (μ ^ 2 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)

lemma om_smooth {μ : ℝ} (hμ : 0 < μ) : ContDiff ℝ ∞ (om μ) := by
  refine ContDiff.sqrt (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))) fun ξ => ?_
  have : 0 < μ ^ 2 := by positivity
  positivity

lemma ph_smooth : ContDiff ℝ ∞ ph := by
  unfold ph
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma iteratedDeriv_ph (i : ℕ) : iteratedDeriv i ph = fun r => Complex.I ^ i * ph r := by
  induction i with
  | zero => funext r; simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    have h1 : HasDerivAt ph (Complex.I * ph r) r := by
      have h2 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) (Complex.I * 1) r := (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul Complex.I
      have h3 := h2.cexp
      rw [mul_one, mul_comm] at h3
      exact h3
    rw [(h1.const_mul (Complex.I ^ i)).deriv, pow_succ]
    ring

lemma norm_iteratedFDeriv_ph (i : ℕ) (r : ℝ) : ‖iteratedFDeriv ℝ i ph r‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_ph]
  simp [norm_ph]

/-- `χ(ξ) e^{-i t ω(ξ)}`. -/
noncomputable def wv (χ : Graf.V2 → ℝ) (μ t : ℝ) (ξ : Graf.V2) : ℂ := (χ ξ : ℂ) * ph (-(t * om μ ξ))

section wave
variable {χ : Graf.V2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {μ : ℝ} (hμ : 0 < μ)
include hχ hc hμ

lemma wv_smooth (t : ℝ) : ContDiff ℝ ∞ (wv χ μ t) :=
  (Complex.ofRealCLM.contDiff.comp hχ).mul (ph_smooth.comp (contDiff_const.mul (om_smooth hμ)).neg)

omit hχ hμ in
lemma wv_tsupport (t : ℝ) : tsupport (wv χ μ t) ⊆ tsupport χ := by
  refine closure_mono fun ξ hξ h => hξ ?_
  simp only [wv]
  rw [h]
  simp

omit hχ hμ in
lemma wv_compact (t : ℝ) : HasCompactSupport (wv χ μ t) := hc.of_isClosed_subset (isClosed_tsupport _) (wv_tsupport hc t)

/-- Every derivative costs one power of the time. -/
lemma wv_deriv (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ ξ, ‖iteratedFDeriv ℝ n (wv χ μ t) ξ‖ ≤ C * t ^ n := by
  have hle : ∀ i : ℕ, ((i : ℕ) : ℕ∞ω) ≤ ∞ := fun i => by exact_mod_cast le_top
  have hχ' : ContDiff ℝ ∞ fun ξ => (χ ξ : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
  have hc' : HasCompactSupport fun ξ => (χ ξ : ℂ) := hc.comp_left (g := fun s : ℝ => (s : ℂ)) Complex.ofReal_zero
  choose x hx using fun i : ℕ => (hχ'.continuous_iteratedFDeriv (hle i)).bounded_above_of_compact_support (hc'.iteratedFDeriv i)
  choose b hb using fun i : ℕ => hc.isCompact.exists_bound_of_continuousOn ((om_smooth hμ).continuous_iteratedFDeriv (hle i)).continuousOn
  set B : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), |b i| with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), |b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hbB : ∀ i ≤ n, ∀ ξ ∈ tsupport χ, ‖iteratedFDeriv ℝ i (om μ) ξ‖ ≤ B := fun i hi ξ hξ => by
    have h1 := Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 := (hb i ξ hξ).trans (le_abs_self _)
    linarith
  have hx0 : ∀ i, 0 ≤ x i := fun i => (norm_nonneg _).trans (hx i 0)
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * x i * ((n - i).factorial * 1 * B ^ (n - i)), Finset.sum_nonneg fun i _ => by have := hx0 i; positivity, fun t ht ξ => ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  by_cases hξ : ξ ∈ tsupport χ
  · have h1 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun ξ => ph (-(t * om μ ξ))) ξ‖ ≤ i.factorial * 1 * (t * B) ^ i := fun i hi => by
      refine norm_iteratedFDeriv_comp_le (g := ph) (f := fun ξ => -(t * om μ ξ)) (N := ∞) ph_smooth (contDiff_const.mul (om_smooth hμ)).neg (hle i) ξ (fun j _ => (norm_iteratedFDeriv_ph j _).le) fun j hj hji => ?_
      have h2 : (fun ξ => -(t * om μ ξ)) = (-t) • om μ := by funext ξ; simp
      rw [h2, iteratedFDeriv_const_smul_apply ((om_smooth hμ).of_le (hle j)).contDiffAt, norm_smul, norm_neg, Real.norm_of_nonneg ht0]
      have h3 : 1 ≤ t * B := one_le_mul_of_one_le_of_one_le ht hB1
      calc t * ‖iteratedFDeriv ℝ j (om μ) ξ‖ ≤ t * B := mul_le_mul_of_nonneg_left (hbB j (hji.trans hi) ξ hξ) ht0
        _ ≤ (t * B) ^ j := le_self_pow₀ h3 (by omega)
    refine (norm_iteratedFDeriv_mul_le (N := ∞) hχ' (ph_smooth.comp (contDiff_const.mul (om_smooth hμ)).neg) ξ (hle n)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h4 : (t * B) ^ (n - i) ≤ B ^ (n - i) * t ^ n := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.sub_le _ _)) (by positivity)
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun ξ => (χ ξ : ℂ)) ξ‖ * ‖iteratedFDeriv ℝ (n - i) (fun ξ => ph (-(t * om μ ξ))) ξ‖
        ≤ (n.choose i : ℝ) * x i * ((n - i).factorial * 1 * (t * B) ^ (n - i)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hx i ξ) (by positivity)) (h1 _ (Nat.sub_le _ _)) (norm_nonneg _) ?_
          have := hx0 i; positivity
      _ ≤ (n.choose i : ℝ) * x i * ((n - i).factorial * 1 * (B ^ (n - i) * t ^ n)) := by
          have := hx0 i
          gcongr
      _ = _ := by ring
  · have h1 : iteratedFDeriv ℝ n (wv χ μ t) ξ = 0 := by
      by_contra h
      exact hξ (wv_tsupport hc t (support_iteratedFDeriv_subset n h))
    rw [h1, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => by have := hx0 i; positivity) (by positivity)

/-- The inverse Fourier transform. -/
noncomputable def wG (χ : Graf.V2 → ℝ) (μ t : ℝ) : Graf.V2 → ℂ := 𝓕⁻ (wv χ μ t)

lemma wG_schwartz (t : ℝ) : ∃ g f : SchwartzMap Graf.V2 ℂ, (∀ ξ, f ξ = wv χ μ t ξ) ∧ (∀ b, g b = wG χ μ t b) ∧ ∀ ξ, 𝓕 (g : Graf.V2 → ℂ) ξ = f ξ := by
  let f : SchwartzMap Graf.V2 ℂ := (wv_compact hc t).toSchwartzMap (wv_smooth hχ hc hμ t)
  refine ⟨𝓕⁻ f, f, fun ξ => rfl, fun b => ?_, fun ξ => ?_⟩
  · rw [SchwartzMap.fourierInv_coe]; rfl
  · have h1 : 𝓕 (𝓕⁻ f) = f := FourierTransform.fourier_fourierInv_eq f
    have h2 := congrArg (fun g : SchwartzMap Graf.V2 ℂ => g ξ) h1
    exact h2

lemma wG_decay (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖wG χ μ t b‖ ≤ C * t ^ n := by
  choose C hC0 hC using fun j => wv_deriv hχ hc hμ j
  refine ⟨2 ^ n * ∑ j ∈ Finset.range (n + 1), C j * (volume : Measure Graf.V2).real (tsupport χ), ?_, fun t ht b => ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (hC0 j) measureReal_nonneg)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let f : SchwartzMap Graf.V2 ℂ := (wv_compact hc t).toSchwartzMap (wv_smooth hχ hc hμ t)
  have hf : (f : Graf.V2 → ℂ) = wv χ μ t := rfl
  have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (f := wv χ μ t) (wv_smooth hχ hc hμ t)
    (fun k m _ _ => by rw [← hf]; exact f.integrable_pow_mul_iteratedFDeriv volume k m) (k := 0) (n := n) (by simp) (by simp) (-b)
  rw [norm_neg, norm_iteratedFDeriv_zero, pow_zero, one_mul] at h1
  have h2 : wG χ μ t b = 𝓕 (wv χ μ t) (-b) := Real.fourierInv_eq_fourier_neg _ _
  rw [h2]
  refine h1.trans ?_
  have h3 : (2 * ((0 : ℕ) : ℝ) + 2) ^ n = 2 ^ n := by norm_num
  rw [h3, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [zero_add, Finset.range_one, Finset.sum_product, Finset.sum_singleton, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h4 : ∀ v : Graf.V2, ‖v‖ ^ 0 * ‖iteratedFDeriv ℝ j (wv χ μ t) v‖ ≤ (tsupport χ).indicator (fun _ => C j * t ^ j) v := fun v => by
    rw [pow_zero, one_mul]
    by_cases hv : v ∈ tsupport χ
    · rw [Set.indicator_of_mem hv]; exact hC j t ht v
    · rw [Set.indicator_of_notMem hv]
      have h5 : iteratedFDeriv ℝ j (wv χ μ t) v = 0 := by
        by_contra h
        exact hv (wv_tsupport hc t (support_iteratedFDeriv_subset j h))
      rw [h5, norm_zero]
  have hfin : (volume : Measure Graf.V2) (tsupport χ) ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  have hmeas : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  calc ∫ v, ‖v‖ ^ 0 * ‖iteratedFDeriv ℝ j (wv χ μ t) v‖ ≤ ∫ v, (tsupport χ).indicator (fun _ => C j * t ^ j) v := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun v => by positivity) ((integrable_indicator_iff hmeas).2 (integrableOn_const hfin)) (Eventually.of_forall h4)
    _ = C j * (volume : Measure Graf.V2).real (tsupport χ) * t ^ j := by
        rw [integral_indicator_const _ hmeas, smul_eq_mul]; ring
    _ ≤ C j * (volume : Measure Graf.V2).real (tsupport χ) * t ^ n := by
        have := hC0 j
        gcongr

end wave

/-! ### Superpositions of translations -/

/-- A vector of the plane as a translation in space. -/
noncomputable def sp (b : Graf.V2) : Vec3 := (b 0, b 1, 0)

lemma continuous_sp : Continuous sp := by unfold sp; fun_prop

/-- The Fourier transform on energy and momentum. -/
noncomputable def hat (G : Graf.V2 → ℂ) (k : Vec3) : ℂ := ∫ b, G b * ph (mink k (sp b))

section sup
variable {S : ScalingSequence} (T : ScalingLimit S) {G : Graf.V2 → ℂ} (hG : Integrable G)
include hG

lemma integrable_sup (w : T.H) : Integrable fun b => G b • T.U (sp b) w := by
  refine (hG.norm.mul_const ‖w‖).mono' (hG.1.smul ((T.U_cont w).comp continuous_sp).aestronglyMeasurable) (Eventually.of_forall fun b => ?_)
  rw [norm_smul, T.U_norm]

omit hG in
lemma continuous_mink_sp : Continuous fun p : Graf.V2 × Vec3 => ph (mink p.2 (sp p.1)) :=
  continuous_ph.comp (continuous_mink.comp (continuous_snd.prodMk (continuous_sp.comp continuous_fst)))

lemma continuous_hat : Continuous (hat G) := by
  refine continuous_of_dominated (bound := fun b => ‖G b‖) (fun k => ?_) (fun k => Eventually.of_forall fun b => ?_) hG.norm (Eventually.of_forall fun b => ?_)
  · exact hG.1.mul (continuous_mink_sp.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · rw [norm_mul, norm_ph, mul_one]
  · exact continuous_const.mul (continuous_mink_sp.comp (continuous_const.prodMk continuous_id))

lemma norm_hat_le (k : Vec3) : ‖hat G k‖ ≤ ∫ b, ‖G b‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun b => ?_)))
  simp only [norm_mul, norm_ph, mul_one]

lemma inner_sup (a : Vec3) (w : T.H) : ⟪T.U a w, ∫ b, G b • T.U (sp b) w⟫_ℂ = ∫ k, hat G k * ph (-mink k a) ∂(T.spec w) := by
  have hint : Integrable (Function.uncurry fun (b : Graf.V2) (k : Vec3) => G b * ph (mink k (sp b)) * ph (-mink k a)) (volume.prod (T.spec w)) := by
    have h1 : Integrable (fun p : Graf.V2 × Vec3 => G p.1 * (1 : ℂ)) (volume.prod (T.spec w)) := hG.mul_prod (integrable_const (1 : ℂ))
    refine h1.mono ?_ (Eventually.of_forall fun p => ?_)
    · refine (hG.1.comp_fst.mul continuous_mink_sp.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable ?_)
      exact continuous_ph.comp (continuous_mink.comp (continuous_snd.prodMk continuous_const)).neg
    · simp only [Function.uncurry, norm_mul, norm_ph, mul_one, norm_one, le_refl]
  rw [← integral_inner (integrable_sup T hG w)]
  have h2 : ∀ b, ⟪T.U a w, G b • T.U (sp b) w⟫_ℂ = ∫ k, G b * ph (mink k (sp b)) * ph (-mink k a) ∂(T.spec w) := fun b => by
    rw [inner_smul_right, U_adjoint, ← T.U_add, spec_ph, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    rw [mul_assoc, ← ph_add]
    congr 2
    simp only [mink, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    ring
  simp only [h2]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall fun k => integral_mul_const _ _)

/-- The norm of a superposition. -/
lemma norm_sup_sq (w : T.H) : ((‖∫ b, G b • T.U (sp b) w‖ ^ 2 : ℝ) : ℂ) = ∫ k, star (hat G k) * hat G k ∂(T.spec w) := by
  obtain ⟨v, hv⟩ : ∃ v, v = ∫ b, G b • T.U (sp b) w := ⟨_, rfl⟩
  have hint : Integrable (Function.uncurry fun (b : Graf.V2) (k : Vec3) => star (hat G k) * (G b * ph (mink k (sp b)))) (volume.prod (T.spec w)) := by
    have h1 : Integrable (fun p : Graf.V2 × Vec3 => ((∫ b, ‖G b‖ : ℝ) : ℂ) * (G p.1 * (1 : ℂ))) (volume.prod (T.spec w)) := (hG.mul_prod (integrable_const (1 : ℂ))).const_mul _
    refine h1.mono ?_ (Eventually.of_forall fun p => ?_)
    · exact (continuous_star.comp ((continuous_hat hG).comp continuous_snd)).aestronglyMeasurable.mul (hG.1.comp_fst.mul continuous_mink_sp.aestronglyMeasurable)
    · simp only [Function.uncurry, norm_mul, norm_ph, mul_one, norm_one, norm_star, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ((norm_hat_le hG _).trans (le_abs_self _)) (norm_nonneg _)
  have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hv, h1]
  nth_rewrite 2 [hv]
  rw [← integral_inner (integrable_sup T hG w)]
  have h2 : ∀ b, ⟪v, G b • T.U (sp b) w⟫_ℂ = ∫ k, star (hat G k) * (G b * ph (mink k (sp b))) ∂(T.spec w) := fun b => by
    rw [inner_smul_right, ← inner_conj_symm, hv, inner_sup T hG, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [map_mul]
    have h3 : (starRingEnd ℂ) (ph (-mink k (sp b))) = ph (mink k (sp b)) := by
      have := star_ph (-mink k (sp b)); rwa [neg_neg] at this
    rw [h3]
    change G b * (star (hat G k) * ph (mink k (sp b))) = _
    ring
  simp only [h2]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall fun k => integral_const_mul _ _)

/-- A superposition whose transform is bounded by one is a contraction. -/
lemma norm_sup_le (h : ∀ k, ‖hat G k‖ ≤ 1) (w : T.H) : ‖∫ b, G b • T.U (sp b) w‖ ≤ ‖w‖ := by
  have h1 := congrArg norm (norm_sup_sq T hG w)
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h1, ← spec_univ T w]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun k => ?_)).trans (by rw [one_mul])
  rw [norm_mul, norm_star]
  exact mul_le_one₀ (h k) (norm_nonneg _) (h k)

/-- A superposition whose transform is `e^{-itE}` on the spectrum of `w` is the evolution. -/
lemma sup_eq (t : ℝ) (w : T.H) (h : ∀ᵐ k ∂(T.spec w), hat G k = ph (-(t * k.2.2))) : ∫ b, G b • T.U (sp b) w = T.U (0, 0, -t) w := by
  obtain ⟨v, hv⟩ : ∃ v, v = ∫ b, G b • T.U (sp b) w := ⟨_, rfl⟩
  have h1 : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    have h2 := norm_sup_sq T hG w
    rw [integral_congr_ae (h.mono fun k hk => show star (hat G k) * hat G k = 1 by rw [hk, star_ph, ← ph_add, neg_add_cancel, ph_zero])] at h2
    rw [integral_const, spec_univ, Complex.real_smul, mul_one, ← hv] at h2
    exact_mod_cast h2
  have h3 : ⟪T.U (0, 0, -t) w, v⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv, inner_sup T hG]
    have h4 : ∀ᵐ k ∂(T.spec w), hat G k * ph (-mink k (0, 0, -t)) = 1 := h.mono fun k hk => by
      rw [hk, ← ph_add]
      have h5 : -(t * k.2.2) + -mink k (0, 0, -t) = 0 := by simp only [mink]; ring
      rw [h5, ph_zero]
    rw [integral_congr_ae h4, integral_const, spec_univ, Complex.real_smul, mul_one]
  rw [← hv]
  have h6 : ‖T.U (0, 0, -t) w - v‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, h3, h1, T.U_norm]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6))).symm

end sup

/-- **The wave packet of a particle.** -/
theorem exists_wave {μ : ℝ} (hμ : 0 < μ) (Y : ℝ) : ∃ G : ℝ → Graf.V2 → ℂ, (∀ t, Integrable (G t)) ∧ (∀ t, Continuous (G t)) ∧ (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖G t b‖ ≤ C * t ^ n) ∧
    (∀ t k, ‖hat (G t) k‖ ≤ 1) ∧ ∀ (t : ℝ) (k : Vec3), k.1 ^ 2 + k.2.1 ^ 2 ≤ Y ^ 2 → hat (G t) k = ph (-(t * omega μ (k.1, k.2.1))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let χ : ContDiffBump (0 : Graf.V2) := ⟨(|Y| + 1) / (2 * Real.pi), (|Y| + 2) / (2 * Real.pi), by positivity, by gcongr; linarith⟩
  have hs : ContDiff ℝ ∞ χ := χ.contDiff
  have hcs : HasCompactSupport χ := χ.hasCompactSupport
  let ξ : Vec3 → Graf.V2 := fun k => !₂[k.1 / (2 * Real.pi), k.2.1 / (2 * Real.pi)]
  have hξn : ∀ k, ‖ξ k‖ ^ 2 = (k.1 ^ 2 + k.2.1 ^ 2) / (2 * Real.pi) ^ 2 := fun k => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ξ, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  have hhat : ∀ t k, hat (wG χ μ t) k = wv χ μ t (ξ k) := fun t k => by
    obtain ⟨g, f, hf, hg, hgf⟩ := wG_schwartz hs hcs hμ t
    rw [← hf, ← hgf, Real.fourier_eq']
    unfold hat
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only
    rw [← hg, smul_eq_mul, mul_comm]
    congr 1
    unfold ph
    congr 1
    have h1 : ⟪b, ξ k⟫_ℝ = (b 0 * k.1 + b 1 * k.2.1) / (2 * Real.pi) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [ξ, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    have h2 : -2 * Real.pi * ⟪b, ξ k⟫_ℝ = mink k (sp b) := by
      rw [h1]
      simp only [mink, sp]
      field_simp
      ring
    rw [h2]; ring
  refine ⟨wG χ μ, fun t => ?_, fun t => ?_, fun n => wG_decay hs hcs hμ n, fun t k => ?_, fun t k hk => ?_⟩
  · obtain ⟨g, f, hf, hg, hgf⟩ := wG_schwartz hs hcs hμ t
    exact (funext hg : (g : Graf.V2 → ℂ) = wG χ μ t) ▸ g.integrable
  · obtain ⟨g, f, hf, hg, hgf⟩ := wG_schwartz hs hcs hμ t
    exact (funext hg : (g : Graf.V2 → ℂ) = wG χ μ t) ▸ g.continuous
  · rw [hhat, wv, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
    exact χ.le_one
  · rw [hhat, wv]
    have h1 : ‖ξ k‖ ≤ (|Y| + 1) / (2 * Real.pi) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [hξn, div_pow]
      gcongr
      refine hk.trans ?_
      rw [← sq_abs Y]
      gcongr
      linarith
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1), Complex.ofReal_one, one_mul]
    congr 3
    unfold om omega
    rw [hξn]
    congr 1
    field_simp
    ring

end IsingCompleteness.VelMain
