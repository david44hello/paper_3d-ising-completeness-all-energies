-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockExact

/-!
# The inversion formula and Bessel's inequality in the variables of the calculus

Both spaces, the configurations and the parameters, are isometric to a Euclidean space in such a way that the phase becomes the scalar product.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace FourierTransform
open MeasureTheory Filter

namespace Blk
variable {ν : Type} [Fintype ν]

/-- The Euclidean space of the coordinates. -/
abbrev V5 (ν : Type) := EuclideanSpace ℝ (ν × Fin 5)

/-- The coordinates of a configuration. -/
noncomputable def eP (ν : Type) [Fintype ν] : V5 ν ≃ₗ[ℝ] (ν → Pt) where
  toFun x i := (x (i, 0), !₂[x (i, 1), x (i, 2)], !₂[x (i, 3), x (i, 4)])
  map_add' x y := by
    funext i
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext j <;> fin_cases j <;> simp
  map_smul' c x := by
    funext i
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext j <;> fin_cases j <;> simp
  invFun l := WithLp.toLp 2 fun p => ![(l p.1).1, (l p.1).2.1 0, (l p.1).2.1 1, (l p.1).2.2 0, (l p.1).2.2 1] p.2
  left_inv x := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  right_inv l := by
    funext i
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext j <;> fin_cases j <;> simp

/-- The coordinates of a parameter, dual to those of a configuration. -/
noncomputable def eA (ν : Type) [Fintype ν] : V5 ν ≃ₗ[ℝ] (ν → Par) where
  toFun y i := ((-y (i, 1), -y (i, 2), y (i, 0)), (y (i, 3), y (i, 4)))
  map_add' x y := by
    funext i
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> simp <;> ring
  map_smul' c x := by
    funext i
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> simp
  invFun a := WithLp.toLp 2 fun p => ![(a p.1).1.2.2, -(a p.1).1.1, -(a p.1).1.2.1, (a p.1).2.1, (a p.1).2.2] p.2
  left_inv x := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  right_inv l := by
    funext i
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> simp

theorem phase_coord (x y : V5 ν) : phase (eP ν x) (eA ν y) = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold phase
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_five]
  simp [eP, eA]
  ring

/-- A linear map that sends a set of volume one to a set of volume one preserves the volume. -/
theorem mp_of_cube {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasureSpace E'] [BorelSpace E'] [(volume : Measure E').IsAddHaarMeasure] (e : E ≃ₗ[ℝ] E') (s : Set E')
    (hs : MeasurableSet s) (h1 : volume s = 1) (h2 : volume (e ⁻¹' s) = 1) : MeasurePreserving e volume volume := by
  have hc : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  refine ⟨hc.measurable, ?_⟩
  have h3 : (Measure.map e volume).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have h4 := Measure.isAddLeftInvariant_eq_smul (Measure.map e volume) (volume : Measure E')
  have h5 : Measure.map e volume s = 1 := by rw [Measure.map_apply hc.measurable hs, h2]
  rw [h4, Measure.smul_apply, h1] at h5
  have h6 : (Measure.addHaarScalarFactor (Measure.map e volume) (volume : Measure E')) = 1 := by
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h5
    exact_mod_cast h5
  rw [h4, h6, one_smul]

theorem vol_cube (κ : Type) [Fintype κ] : volume {x : EuclideanSpace ℝ κ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  have h := (PiLp.volume_preserving_ofLp κ).measure_preimage (s := Set.univ.pi fun _ : κ => Set.Icc (0 : ℝ) 1) (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet
  rw [volume_pi_pi] at h
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one] at h
  rw [← h]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_setOf_eq]

theorem measurable_cube (κ : Type) [Fintype κ] : MeasurableSet {x : EuclideanSpace ℝ κ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
  have h : {x : EuclideanSpace ℝ κ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} = ⋂ j, (fun x : EuclideanSpace ℝ κ => x j) ⁻¹' Set.Icc (0 : ℝ) 1 := by ext x; simp
  rw [h]
  exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (by fun_prop)

theorem eP_mp : MeasurePreserving (eP ν) volume volume := by
  let c : Set Graf.V2 := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
  refine mp_of_cube (eP ν) (Set.univ.pi fun _ : ν => Set.Icc (0 : ℝ) 1 ×ˢ (c ×ˢ c)) (MeasurableSet.univ_pi fun _ => measurableSet_Icc.prod ((measurable_cube _).prod (measurable_cube _))) ?_ ?_
  · have h : volume (Set.Icc (0 : ℝ) 1 ×ˢ (c ×ˢ c)) = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, vol_cube, Real.volume_Icc]; simp
    rw [volume_pi_pi, Finset.prod_congr rfl fun i _ => h, Finset.prod_const_one]
  · rw [← vol_cube (ν × Fin 5)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Set.mem_setOf_eq, c, Fin.forall_fin_two, Prod.forall]
    constructor
    · intro h i j
      obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h i
      fin_cases j
      exacts [h0, h1, h2, h3, h4]
    · intro h i
      exact ⟨h i 0, ⟨h i 1, h i 2⟩, h i 3, h i 4⟩

theorem eA_mp : MeasurePreserving (eA ν) volume volume := by
  refine mp_of_cube (eA ν) (Set.univ.pi fun _ : ν => (Set.Icc (-1 : ℝ) 0 ×ˢ (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1)) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (MeasurableSet.univ_pi fun _ => (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).prod (measurableSet_Icc.prod measurableSet_Icc)) ?_ ?_
  · have h : volume ((Set.Icc (-1 : ℝ) 0 ×ˢ (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1)) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) = 1 := by
      simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      norm_num
    rw [volume_pi_pi, Finset.prod_congr rfl fun i _ => h, Finset.prod_const_one]
  · rw [← vol_cube (ν × Fin 5)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Set.mem_setOf_eq, Prod.forall]
    constructor
    · intro h i j
      obtain ⟨⟨h1, h2, h0⟩, h3, h4⟩ := h i
      have e1 : -1 ≤ -x (i, 1) ∧ -x (i, 1) ≤ 0 := h1
      have e2 : -1 ≤ -x (i, 2) ∧ -x (i, 2) ≤ 0 := h2
      have e3 : x (i, 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [e1.2], by linarith [e1.1]⟩
      have e4 : x (i, 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [e2.2], by linarith [e2.1]⟩
      fin_cases j
      exacts [h0, e3, e4, h3, h4]
    · intro h i
      have e1 := h i 1
      have e2 := h i 2
      exact ⟨⟨⟨by change -1 ≤ -x (i, 1); linarith [e1.2], by change -x (i, 1) ≤ 0; linarith [e1.1]⟩, ⟨by change -1 ≤ -x (i, 2); linarith [e2.2], by change -x (i, 2) ≤ 0; linarith [e2.1]⟩, h i 0⟩, h i 3, h i 4⟩

theorem eP_emb : MeasurableEmbedding (eP ν) := (eP ν).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
theorem eA_emb : MeasurableEmbedding (eA ν) := (eA ν).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

theorem integral_eP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : (ν → Pt) → X) : ∫ x, g (eP ν x) = ∫ l, g l := eP_mp.integral_comp eP_emb g
theorem integral_eA {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : (ν → Par) → X) : ∫ x, g (eA ν x) = ∫ a, g a := eA_mp.integral_comp eA_emb g

theorem finrank_V5 : Module.finrank ℝ (V5 ν) = 5 * Fintype.card ν := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- The density in the coordinates. -/
theorem hatF_coord (F : (ν → Pt) → ℂ) (y : V5 ν) : hatF F (eA ν y) = (cF ν : ℂ) * 𝓕 (fun x => F (eP ν x)) ((2 * Real.pi)⁻¹ • y) := by
  unfold hatF cF
  rw [← integral_eP, Real.fourier_eq']
  push_cast
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [smul_eq_mul, mul_comm, phase_coord, inner_smul_right]
  congr 2
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **The inversion formula.** -/
theorem inversion {F : (ν → Pt) → ℂ} (hF : Continuous F) (hi : Integrable F) (hh : Integrable (hatF F)) (l : ν → Pt) : F l = ∫ a, hatF F a * Complex.exp (Complex.I * (phase l a : ℂ)) := by
  obtain ⟨x, rfl⟩ := (eP ν).surjective l
  set f : V5 ν → ℂ := fun x => F (eP ν x) with hf
  have hfc : Continuous f := hF.comp (eP ν).toLinearMap.continuous_of_finiteDimensional
  have hfi : Integrable f := (eP_mp.integrable_comp_emb eP_emb).2 hi
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hc : (cF ν : ℂ) ≠ 0 := by exact_mod_cast cF_pos.ne'
  have h1 : Integrable fun y : V5 ν => 𝓕 f ((2 * Real.pi)⁻¹ • y) := by
    have h2 : Integrable fun y => hatF F (eA ν y) := (eA_mp.integrable_comp_emb eA_emb).2 hh
    have h3 := h2.const_mul ((cF ν : ℂ)⁻¹)
    refine h3.congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [hatF_coord, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have h2 : Integrable (𝓕 f) := (integrable_comp_smul_iff volume (𝓕 f) hpi).1 h1
  have h3 := congrFun (hfc.fourierInv_fourier_eq hfi h2) x
  rw [Real.fourierInv_eq'] at h3
  change f x = _
  rw [← h3, ← integral_eA]
  have h4 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (V5 ν))) (fun v : V5 ν => Complex.exp (((2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f v) (R := 2 * Real.pi) (by positivity)
  rw [finrank_V5] at h4
  have h5 : ∫ v : V5 ν, Complex.exp (((2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f v =
      cF ν • ∫ y : V5 ν, Complex.exp (((2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f ((2 * Real.pi)⁻¹ • y) := by
    rw [h4, smul_smul]
    unfold cF
    rw [inv_mul_cancel₀ (by positivity), one_smul]
  rw [h5, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hatF_coord, phase_coord, inner_smul_left, real_inner_comm, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, smul_eq_mul, Complex.real_smul, mul_comm Complex.I]
  ring

/-! ### Bessel's inequality -/

section bessel
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- The Gaussian on the configurations. -/
noncomputable def gau (t : ℝ) (l : ν → Pt) : ℝ := Real.exp (-t * ‖(eP ν).symm l‖ ^ 2)

/-- The transform of the Gaussian: positive with integral one. -/
noncomputable def gauHat (t : ℝ) (a : ν → Par) : ℝ := cF ν * (∫ l : ν → Pt, gau t l * Real.cos (phase l a))

theorem gau_coord (t : ℝ) (x : V5 ν) : gau t (eP ν x) = Real.exp (-t * ‖x‖ ^ 2) := by
  unfold gau; rw [LinearEquiv.symm_apply_apply]

theorem gau_continuous (t : ℝ) : Continuous (gau (ν := ν) t) := by
  unfold gau
  have : Continuous (eP ν).symm := (eP ν).symm.toLinearMap.continuous_of_finiteDimensional
  fun_prop

theorem gau_integrable {t : ℝ} (ht : 0 < t) : Integrable (gau (ν := ν) t) := by
  refine (eP_mp.integrable_comp_emb eP_emb).1 ?_
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V5 ν) (b := (t : ℂ)) (by simpa using ht) 0 0).re
  refine h.congr (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply, gau_coord]
  simp only [zero_mul, add_zero]
  rw [show -(t : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2 = ((-t * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rfl

/-- The transform of the Gaussian as a complex integral. -/
theorem gauHat_eq {t : ℝ} (ht : 0 < t) (a : ν → Par) : hatF (fun l => (gau t l : ℂ)) a = (gauHat t a : ℂ) ∧ 0 ≤ gauHat t a := by
  obtain ⟨y, rfl⟩ := (eA ν).surjective a
  have h1 : hatF (fun l => (gau t l : ℂ)) (eA ν y) = ((cF ν * ((Real.pi / t) ^ ((5 * Fintype.card ν : ℕ) / 2 : ℝ) * Real.exp (-Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ • y‖ ^ 2 / t)) : ℝ) : ℂ) := by
    rw [hatF_coord]
    have h2 : (fun x : V5 ν => ((gau t (eP ν x) : ℝ) : ℂ)) = fun x => Complex.exp (-(t : ℂ) * ‖x‖ ^ 2) := by
      funext x
      rw [gau_coord]
      push_cast
      rfl
    rw [h2, fourier_gaussian_innerProductSpace (by simpa using ht), finrank_V5]
    push_cast
    congr 2
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h3 : (gauHat t (eA ν y) : ℝ) = (hatF (fun l => (gau t l : ℂ)) (eA ν y)).re := by
    unfold gauHat hatF
    have h4 : ((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹ = ((cF ν : ℝ) : ℂ) := by unfold cF; push_cast; rfl
    rw [h4, Complex.re_ofReal_mul]
    congr 1
    have h5 : Integrable fun l : ν → Pt => (gau t l : ℂ) * Complex.exp (-(Complex.I * (phase l (eA ν y) : ℂ))) := by
      refine (gau_integrable ht).mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun l => ?_)
      · have := continuous_phase.comp (Continuous.prodMk (continuous_id (X := ν → Pt)) (continuous_const (y := eA ν y)))
        exact (Complex.continuous_ofReal.comp (gau_continuous t)).mul (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp this)).neg))
      · rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ gau t l from Real.exp_nonneg _)]
    change _ = RCLike.re (K := ℂ) _
    rw [← integral_re h5]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only
    rw [← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I]
    change _ = ((gau t l : ℂ) * _).re
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have h6 := congrArg Complex.re h1
  rw [← h3, Complex.ofReal_re] at h6
  refine ⟨by rw [h1, h6], ?_⟩
  rw [h6]
  have := (cF_pos (ν := ν)).le
  positivity

theorem gauHat_integrable {t : ℝ} (ht : 0 < t) : Integrable (gauHat (ν := ν) t) ∧ ∫ a : ν → Par, gauHat t a = 1 := by
  have hcont : Continuous fun l : ν → Pt => (gau t l : ℂ) := Complex.continuous_ofReal.comp (gau_continuous t)
  have hi : Integrable fun l : ν → Pt => (gau t l : ℂ) := (gau_integrable ht).ofReal
  have h1 : Integrable (hatF fun l : ν → Pt => (gau t l : ℂ)) := by
    refine (eA_mp.integrable_comp_emb eA_emb).1 ?_
    have h2 : ∀ y : V5 ν, hatF (fun l => (gau t l : ℂ)) (eA ν y) = (cF ν * (Real.pi / (t : ℂ)) ^ (Module.finrank ℝ (V5 ν) / 2 : ℂ)) * Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * ‖y‖ ^ 2 + 0 * ⟪(0 : V5 ν), y⟫_ℝ) := fun y => by
      rw [hatF_coord]
      have h2 : (fun x : V5 ν => ((gau t (eP ν x) : ℝ) : ℂ)) = fun x => Complex.exp (-(t : ℂ) * ‖x‖ ^ 2) := by
        funext x
        rw [gau_coord]
        push_cast
        rfl
      rw [h2, fourier_gaussian_innerProductSpace (by simpa using ht), mul_assoc, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      congr 3
      have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h4 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      ring
    refine Integrable.congr ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V5 ν) (b := ((1 / (4 * t) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).const_mul
      (cF ν * (Real.pi / (t : ℂ)) ^ (Module.finrank ℝ (V5 ν) / 2 : ℂ))) (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply]
    rw [h2]
  have h2 : (hatF fun l : ν → Pt => (gau t l : ℂ)) = fun a => ((gauHat t a : ℝ) : ℂ) := funext fun a => (gauHat_eq ht a).1
  have h3 := inversion hcont hi h1 0
  have h4 : ∀ a : ν → Par, phase 0 a = 0 := fun a => by simpa using phase_smul_left 0 (0 : ν → Pt) a
  simp only [h4, h2, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h3
  rw [h2] at h1
  refine ⟨by simpa using h1.re, ?_⟩
  rw [integral_complex_ofReal] at h3
  have h5 : gau t (0 : ν → Pt) = 1 := by simp [gau]
  rw [h5] at h3
  exact_mod_cast h3.symm

/-- The transform of a function with values in a Hilbert space. -/
noncomputable def trF (f : (ν → Par) → X) (l : ν → Pt) : X := ∫ a, Complex.exp (-(Complex.I * (phase l a : ℂ))) • f a

theorem norm_exp_phase (x : ℝ) : ‖Complex.exp (-(Complex.I * (x : ℂ)))‖ = 1 := by
  rw [← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem trF_integrable {f : (ν → Par) → X} (hf : Integrable f) (l : ν → Pt) : Integrable fun a => Complex.exp (-(Complex.I * (phase l a : ℂ))) • f a := by
  refine hf.norm.mono' (AEStronglyMeasurable.smul (Continuous.aestronglyMeasurable ?_) hf.aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
  · have := continuous_phase.comp (Continuous.prodMk (continuous_const (y := l)) (continuous_id (X := ν → Par)))
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp this)).neg)
  · rw [norm_smul, norm_exp_phase, one_mul]

theorem trF_continuous {f : (ν → Par) → X} (hf : Integrable f) : Continuous (trF f) := by
  refine continuous_of_dominated (bound := fun a => ‖f a‖) (fun l => (trF_integrable hf l).aestronglyMeasurable) (fun l => Eventually.of_forall fun a => ?_) hf.norm (Eventually.of_forall fun a => ?_)
  · rw [norm_smul, norm_exp_phase, one_mul]
  · have := continuous_phase.comp (Continuous.prodMk (continuous_id (X := ν → Pt)) (continuous_const (y := a)))
    exact (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp this)).neg)).smul continuous_const

theorem trF_norm_le {f : (ν → Par) → X} (l : ν → Pt) : ‖trF f l‖ ≤ ∫ a, ‖f a‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun a => ?_)))
  simp only [norm_smul, norm_exp_phase, one_mul]

theorem trF_inner {f g : (ν → Par) → X} (hf : Integrable f) (hg : Integrable g) (l : ν → Pt) :
    ⟪trF g l, trF f l⟫_ℂ = ∫ a, ∫ a', Complex.exp (-(Complex.I * (phase l (a - a') : ℂ))) * ⟪g a', f a⟫_ℂ := by
  have hu := trF_integrable hf l
  have hv := trF_integrable hg l
  have h2 : ⟪trF g l, trF f l⟫_ℂ = ∫ a, ⟪trF g l, Complex.exp (-(Complex.I * (phase l a : ℂ))) • f a⟫_ℂ := (integral_inner hu (trF g l)).symm
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only
  rw [← inner_conj_symm]
  have h3 : ⟪Complex.exp (-(Complex.I * (phase l a : ℂ))) • f a, trF g l⟫_ℂ = ∫ a', ⟪Complex.exp (-(Complex.I * (phase l a : ℂ))) • f a, Complex.exp (-(Complex.I * (phase l a' : ℂ))) • g a'⟫_ℂ :=
    (integral_inner hv _).symm
  rw [h3, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun a' => ?_)
  simp only
  rw [inner_conj_symm, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add, phase_sub_right]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- A function of the configurations between two transforms is the double integral of its density. -/
theorem form_fubini {F : (ν → Pt) → ℂ} (hF : Integrable F) {f g : (ν → Par) → X} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : (ν → Par) × (ν → Par) => hatF F (p.1 - p.2) * ⟪g p.2, f p.1⟫_ℂ) (volume.prod volume) ∧
      (cF ν : ℂ) * ∫ l : ν → Pt, F l * ⟪trF g l, trF f l⟫_ℂ = ∫ p, hatF F (p.1 - p.2) * ⟪g p.2, f p.1⟫_ℂ ∂((volume : Measure (ν → Par)).prod volume) := by
  set K : (ν → Pt) → (ν → Par) × (ν → Par) → ℂ := fun l p => F l * (Complex.exp (-(Complex.I * (phase l (p.1 - p.2) : ℂ))) * ⟪g p.2, f p.1⟫_ℂ) with hK
  have hff : AEStronglyMeasurable (fun p : (ν → Par) × (ν → Par) => ⟪g p.2, f p.1⟫_ℂ) (volume.prod volume) :=
    AEStronglyMeasurable.inner hg.aestronglyMeasurable.comp_snd hf.aestronglyMeasurable.comp_fst
  -- all integrals converge
  have hKi : Integrable (Function.uncurry K) (volume.prod (volume.prod volume)) := by
    have hb := hF.norm.mul_prod (hf.norm.mul_prod hg.norm)
    refine hb.mono' ?_ (Eventually.of_forall fun q => ?_)
    · have c1 : Continuous fun q : (ν → Pt) × ((ν → Par) × (ν → Par)) => Complex.exp (-(Complex.I * (phase q.1 (q.2.1 - q.2.2) : ℂ))) := by
        have h1 := continuous_phase.comp (Continuous.prodMk (continuous_fst (X := ν → Pt) (Y := (ν → Par) × (ν → Par))) ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
        exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp h1)).neg)
      exact hF.aestronglyMeasurable.comp_fst.mul (c1.aestronglyMeasurable.mul hff.comp_snd)
    · simp only [hK, Function.uncurry]
      rw [norm_mul, norm_mul, norm_exp_phase, one_mul]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (le_of_eq (mul_comm _ _))) (norm_nonneg _)
  have h2 : ∀ p : (ν → Par) × (ν → Par), (cF ν : ℂ) * ∫ l, K l p = hatF F (p.1 - p.2) * ⟪g p.2, f p.1⟫_ℂ := fun p => by
    simp only [hK, ← mul_assoc]
    rw [integral_mul_const, ← mul_assoc]
    congr 1
    unfold hatF cF
    push_cast
    rfl
  refine ⟨(hKi.integral_prod_right.const_mul (cF ν : ℂ)).congr (Eventually.of_forall h2), ?_⟩
  -- the integral over the configurations
  have h1 : ∫ l : ν → Pt, F l * ⟪trF g l, trF f l⟫_ℂ = ∫ l, ∫ p, K l p ∂(volume.prod volume) := by
    refine integral_congr_ae ?_
    filter_upwards [hKi.prod_right_ae] with l hl
    have e := integral_prod (fun p => K l p) hl
    rw [e, trF_inner hf hg l]
    simp only [hK]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only
    rw [← integral_const_mul]
  rw [h1, integral_integral_swap hKi, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall h2)

theorem bessel_gau {f : (ν → Par) → X} (hf : Integrable f) (hf2 : Integrable fun a => ‖f a‖ ^ 2) {t : ℝ} (ht : 0 < t) :
    cF ν * ∫ l : ν → Pt, gau t l * ‖trF f l‖ ^ 2 ≤ ∫ a, ‖f a‖ ^ 2 := by
  obtain ⟨hg, hg1⟩ := gauHat_integrable (ν := ν) ht
  have h3 : (cF ν : ℂ) * ∫ l : ν → Pt, ((gau t l * ‖trF f l‖ ^ 2 : ℝ) : ℂ) = ∫ p, (gauHat t (p.1 - p.2) : ℂ) * ⟪f p.2, f p.1⟫_ℂ ∂((volume : Measure (ν → Par)).prod volume) := by
    have h1 := (form_fubini (F := fun l : ν → Pt => (gau t l : ℂ)) (gau_integrable ht).ofReal hf hf).2
    have h2 : ∀ l : ν → Pt, ((gau t l * ‖trF f l‖ ^ 2 : ℝ) : ℂ) = (gau t l : ℂ) * ⟪trF f l, trF f l⟫_ℂ := fun l => by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    simp only [h2]
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only; rw [(gauHat_eq ht (p.1 - p.2)).1])
  -- the bound
  have hsub : MeasurePreserving (fun p : (ν → Par) × (ν → Par) => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) := measurePreserving_sub_prod volume volume
  have i1 : Integrable (fun p : (ν → Par) × (ν → Par) => gauHat t (p.1 - p.2) * ‖f p.2‖ ^ 2) (volume.prod volume) ∧
      ∫ p, gauHat t (p.1 - p.2) * ‖f p.2‖ ^ 2 ∂((volume : Measure (ν → Par)).prod volume) = ∫ a, ‖f a‖ ^ 2 := by
    have h4 : Integrable (fun q : (ν → Par) × (ν → Par) => gauHat t q.1 * ‖f q.2‖ ^ 2) (volume.prod volume) := hg.mul_prod hf2
    refine ⟨(hsub.integrable_comp h4.aestronglyMeasurable).2 h4, ?_⟩
    have h5 := integral_map (φ := fun p : (ν → Par) × (ν → Par) => (p.1 - p.2, p.2)) hsub.measurable.aemeasurable (f := fun q => gauHat t q.1 * ‖f q.2‖ ^ 2) (by
      rw [hsub.map_eq]; exact h4.aestronglyMeasurable)
    rw [hsub.map_eq] at h5
    rw [← h5]
    exact (integral_prod_mul (gauHat t) fun a => ‖f a‖ ^ 2).trans (by rw [hg1, one_mul])
  have hev : ∀ a : ν → Par, gauHat t (-a) = gauHat t a := fun a => by
    unfold gauHat; simp only [phase_neg_right, Real.cos_neg]
  have i2 : Integrable (fun p : (ν → Par) × (ν → Par) => gauHat t (p.1 - p.2) * ‖f p.1‖ ^ 2) (volume.prod volume) ∧
      ∫ p, gauHat t (p.1 - p.2) * ‖f p.1‖ ^ 2 ∂((volume : Measure (ν → Par)).prod volume) = ∫ a, ‖f a‖ ^ 2 := by
    have h4 : ∀ p : (ν → Par) × (ν → Par), gauHat t (p.1 - p.2) * ‖f p.1‖ ^ 2 = gauHat t (p.swap.1 - p.swap.2) * ‖f p.swap.2‖ ^ 2 := fun p => by
      rw [← hev (p.1 - p.2), neg_sub]; rfl
    simp only [h4]
    refine ⟨i1.1.swap, ?_⟩
    rw [← i1.2]
    exact integral_prod_swap (μ := (volume : Measure (ν → Par))) (ν := (volume : Measure (ν → Par))) fun q : (ν → Par) × (ν → Par) => gauHat t (q.1 - q.2) * ‖f q.2‖ ^ 2
  have h4 : ‖∫ p, (gauHat t (p.1 - p.2) : ℂ) * ⟪f p.2, f p.1⟫_ℂ ∂((volume : Measure (ν → Par)).prod volume)‖ ≤ ∫ a, ‖f a‖ ^ 2 := by
    refine (norm_integral_le_of_norm_le ((i1.1.add i2.1).div_const 2) (Eventually.of_forall fun p => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauHat_eq ht _).2]
      have h5 := (norm_inner_le_norm (𝕜 := ℂ) (f p.2) (f p.1))
      have h6 := (gauHat_eq ht (p.1 - p.2)).2
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖f p.2‖ - ‖f p.1‖), mul_le_mul_of_nonneg_left h5 h6, mul_nonneg h6 (sq_nonneg (‖f p.2‖ - ‖f p.1‖))]
    · rw [integral_div]
      simp only [Pi.add_apply]
      rw [integral_add i1.1 i2.1, i1.2, i2.2]; ring
  rw [← h3, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.norm_real] at h4
  exact (le_abs_self _).trans h4

/-- **Bessel's inequality.** -/
theorem bessel {f : (ν → Par) → X} (hf : Integrable f) (hf2 : Integrable fun a => ‖f a‖ ^ 2) (R : ℝ) :
    cF ν * ∫ l in Metric.closedBall (0 : ν → Pt) R, ‖trF f l‖ ^ 2 ≤ ∫ a, ‖f a‖ ^ 2 := by
  have hc : Continuous fun l : ν → Pt => ‖(eP ν).symm l‖ := ((eP ν).symm.toLinearMap.continuous_of_finiteDimensional).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ν → Pt) R).exists_bound_of_continuousOn hc.continuousOn
  have hcf := (cF_pos (ν := ν)).le
  have hct := trF_continuous hf
  have hI : IntegrableOn (fun l => ‖trF f l‖ ^ 2) (Metric.closedBall (0 : ν → Pt) R) := (hct.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have key : ∀ t : ℝ, 0 < t → Real.exp (-t * M ^ 2) * (cF ν * ∫ l in Metric.closedBall (0 : ν → Pt) R, ‖trF f l‖ ^ 2) ≤ ∫ a, ‖f a‖ ^ 2 := fun t ht => by
    refine le_trans ?_ (bessel_gau hf hf2 ht)
    have hi : Integrable fun l : ν → Pt => gau t l * ‖trF f l‖ ^ 2 := by
      refine ((gau_integrable ht).mul_const ((∫ a, ‖f a‖) ^ 2)).mono' ((gau_continuous t).mul (hct.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun l => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ gau t l from Real.exp_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (trF_norm_le l) 2) (Real.exp_nonneg _)
    calc _ = cF ν * ∫ l in Metric.closedBall (0 : ν → Pt) R, Real.exp (-t * M ^ 2) * ‖trF f l‖ ^ 2 := by rw [integral_const_mul]; ring
      _ ≤ cF ν * ∫ l in Metric.closedBall (0 : ν → Pt) R, gau t l * ‖trF f l‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hI.const_mul _) hi.integrableOn Metric.isClosed_closedBall.measurableSet fun l hl => ?_) hcf
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        have h1 := hM l hl
        rw [norm_norm] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (Eventually.of_forall fun l => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))) hcf
  have hlim : Tendsto (fun t : ℝ => Real.exp (-t * M ^ 2) * (cF ν * ∫ l in Metric.closedBall (0 : ν → Pt) R, ‖trF f l‖ ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-0 * M ^ 2) * (cF ν * ∫ l in Metric.closedBall (0 : ν → Pt) R, ‖trF f l‖ ^ 2))) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul] at hlim
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => key t ht)

end bessel

end Blk

end IsingCompleteness
