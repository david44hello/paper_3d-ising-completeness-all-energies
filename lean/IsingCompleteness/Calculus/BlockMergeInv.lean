-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockExact

/-!
# The inversion formula in the variables of the calculus

Both spaces, the configurations and the parameters, are isometric to a Euclidean space in such a way that the phase becomes the scalar product.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace FourierTransform
open MeasureTheory Filter Blk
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

end IsingCompleteness.Merge
