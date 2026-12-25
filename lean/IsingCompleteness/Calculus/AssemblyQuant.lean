-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# Quantization is linear

The density `hatF F` of a smooth function with compact support is a Schwartz function, so `quant` is given by the integral and is linear on such functions. The functions `blk` that the operators quantize are of this kind.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace SchwartzMap FourierTransform
open MeasureTheory Filter

/-! ### The density -/

instance haarV2 : (volume : Measure (Graf.V2 × Graf.V2)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure Graf.V2) (volume : Measure Graf.V2)

instance haarPt : (volume : Measure Pt).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (Graf.V2 × Graf.V2))

instance haarVec3 : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))

instance haarPar : (volume : Measure (Vec3 × (ℝ × ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure Vec3) (volume : Measure (ℝ × ℝ))

instance borelPar : BorelSpace (Vec3 × (ℝ × ℝ)) := Prod.borelSpace

instance addPar : MeasurableAdd (Vec3 × (ℝ × ℝ)) := ⟨fun c => (continuous_const.add continuous_id).measurable, fun c => (continuous_id.add continuous_const).measurable⟩

section hat
variable {ν : Type} [Fintype ν]

instance haarPts : (volume : Measure (ν → Pt)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure Pt)

instance haarPars : (volume : Measure (ν → Vec3 × (ℝ × ℝ))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure (Vec3 × (ℝ × ℝ)))

/-- The coordinates of the points. -/
noncomputable def coP (ν : Type) [Fintype ν] : (ν → Pt) ≃L[ℝ] EuclideanSpace ℝ (ν × Fin 5) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun l => WithLp.toLp 2 fun p => ![(l p.1).1, (l p.1).2.1 0, (l p.1).2.1 1, (l p.1).2.2 0, (l p.1).2.2 1] p.2
      map_add' := fun l l' => by
        ext p; obtain ⟨i, j⟩ := p
        fin_cases j <;> simp
      map_smul' := fun c l => by
        ext p; obtain ⟨i, j⟩ := p
        fin_cases j <;> simp
      invFun := fun v i => (v (i, 0), WithLp.toLp 2 ![v (i, 1), v (i, 2)], WithLp.toLp 2 ![v (i, 3), v (i, 4)])
      left_inv := fun l => by
        funext i
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> · ext j; fin_cases j <;> simp
      right_inv := fun v => by
        ext p; obtain ⟨i, j⟩ := p
        fin_cases j <;> simp }

/-- The coordinates of the motions, with the signs of the phase. -/
noncomputable def coM (ν : Type) [Fintype ν] : (ν → Vec3 × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (ν × Fin 5) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => WithLp.toLp 2 fun p => ![(a p.1).1.2.2, -(a p.1).1.1, -(a p.1).1.2.1, (a p.1).2.1, (a p.1).2.2] p.2
      map_add' := fun a a' => by
        ext p; obtain ⟨i, j⟩ := p
        fin_cases j <;> simp <;> ring
      map_smul' := fun c a => by
        ext p; obtain ⟨i, j⟩ := p
        fin_cases j <;> simp
      invFun := fun v i => ((-v (i, 1), -v (i, 2), v (i, 0)), (v (i, 3), v (i, 4)))
      left_inv := fun a => by funext i; simp
      right_inv := fun v => by
        ext p; obtain ⟨i, j⟩ := p
        fin_cases j <;> simp }

theorem phase_eq (l : ν → Pt) (a : ν → Vec3 × (ℝ × ℝ)) : phase l a = ⟪coP ν l, coM ν a⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold phase
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_five]
  simp [coP, coM]
  ring

/-- **The density of a smooth function with compact support is a Schwartz function.** -/
theorem exists_hat {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : ∃ G : 𝓢(ν → Vec3 × (ℝ × ℝ), ℂ), ∀ a, hatF F a = G a := by
  classical
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (F ∘ (coP ν).symm) := hF.comp (coP ν).symm.contDiff
  have hg2 : HasCompactSupport (F ∘ (coP ν).symm) := hs.comp_homeomorph (coP ν).symm.toHomeomorph
  set g : 𝓢(EuclideanSpace ℝ (ν × Fin 5), ℂ) := hg2.toSchwartzMap hg1 with hg
  have hgap : ∀ v, g v = F ((coP ν).symm v) := fun v => rfl
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  let M : (ν → Vec3 × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (ν × Fin 5) := (coM ν).trans (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hpi))
  have hM : ∀ a, M a = (2 * Real.pi)⁻¹ • coM ν a := fun a => rfl
  -- the measure in the coordinates
  set μ : Measure (EuclideanSpace ℝ (ν × Fin 5)) := (volume : Measure (ν → Pt)).map (coP ν) with hμ
  have hHaar : μ.IsAddHaarMeasure := (coP ν).isAddHaarMeasure_map volume
  set c := Measure.addHaarScalarFactor μ (volume : Measure (EuclideanSpace ℝ (ν × Fin 5))) with hc
  have hμc : μ = c • (volume : Measure (EuclideanSpace ℝ (ν × Fin 5))) := Measure.isAddLeftInvariant_eq_smul μ volume
  refine ⟨((((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹ * ((c : ℝ) : ℂ)) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ M (𝓕 g)), fun a => ?_⟩
  rw [SchwartzMap.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]
  unfold hatF
  rw [mul_assoc]
  congr 1
  have e1 : ∀ l : ν → Pt, F l * Complex.exp (-(Complex.I * (phase l a : ℂ))) = (fun v : EuclideanSpace ℝ (ν × Fin 5) => g v * Complex.exp (-(Complex.I * ((⟪v, coM ν a⟫_ℝ : ℝ) : ℂ)))) (coP ν l) := fun l => by
    simp only [hgap, ContinuousLinearEquiv.symm_apply_apply, phase_eq]
  simp only [e1]
  have e2 := ((coP ν).toHomeomorph.measurableEmbedding.integral_map (μ := (volume : Measure (ν → Pt))) (fun v : EuclideanSpace ℝ (ν × Fin 5) => g v * Complex.exp (-(Complex.I * ((⟪v, coM ν a⟫_ℝ : ℝ) : ℂ)))))
  refine e2.symm.trans ?_
  change ∫ v, _ ∂μ = _
  rw [hμc, integral_smul_nnreal_measure, SchwartzMap.fourier_coe, Real.fourier_eq']
  rw [NNReal.smul_def, Complex.real_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [hM, inner_smul_right, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem hat_integrable {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : Integrable (hatF F) := by
  obtain ⟨G, hG⟩ := exists_hat hF hs
  have : hatF F = G := funext hG
  rw [this]
  exact G.integrable

theorem hat_add {F G : (ν → Pt) → ℂ} (hF : Continuous F) (hFs : HasCompactSupport F) (hG : Continuous G) (hGs : HasCompactSupport G) (a : ν → Vec3 × (ℝ × ℝ)) :
    hatF (fun l => F l + G l) a = hatF F a + hatF G a := by
  unfold hatF
  have hc : Continuous fun l : ν → Pt => Complex.exp (-(Complex.I * (phase l a : ℂ))) := by unfold phase; fun_prop
  rw [← mul_add, ← integral_add]
  · congr 1; exact integral_congr_ae (Eventually.of_forall fun l => add_mul _ _ _)
  · exact (hF.mul hc).integrable_of_hasCompactSupport hFs.mul_right
  · exact (hG.mul hc).integrable_of_hasCompactSupport hGs.mul_right

theorem hat_smul (c : ℂ) (F : (ν → Pt) → ℂ) (a : ν → Vec3 × (ℝ × ℝ)) : hatF (fun l => c * F l) a = c * hatF F a := by
  unfold hatF
  have : ∀ l, c * F l * Complex.exp (-(Complex.I * (phase l a : ℂ))) = c * (F l * Complex.exp (-(Complex.I * (phase l a : ℂ)))) := fun l => mul_assoc _ _ _
  simp only [this, integral_const_mul]
  ring

theorem hat_zero (a : ν → Vec3 × (ℝ × ℝ)) : hatF (fun _ : ν → Pt => (0 : ℂ)) a = 0 := by unfold hatF; simp

end hat

/-! ### The operators -/

section quant
variable {S : ScalingSequence} {T : ScalingLimit S} {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ)

theorem expoN_norm (a : ν → Vec3 × (ℝ × ℝ)) (x : T.HH ν) : ‖T.expoN z L a x‖ = ‖x‖ :=
  HT.norm_map_of_isometry _ (fun i y => T.expo_norm (z i) L (a i) y) x

theorem expoN_continuous (x : T.HH ν) : Continuous fun a => T.expoN z L a x :=
  HT.continuous_map_apply (fun i (a : ν → Vec3 × (ℝ × ℝ)) => T.expo (z i) L (a i)) 1
    (fun i a => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [T.expo_norm, one_mul]) (fun i y => (T.expo_continuous (z i) L y).comp (continuous_apply i)) x

theorem expoN_integrable {h : (ν → Vec3 × (ℝ × ℝ)) → ℂ} (hh : Integrable h) (x : T.HH ν) : Integrable fun a => h a • T.expoN z L a x :=
  hh.smul_bdd ‖x‖ (expoN_continuous z L x).aestronglyMeasurable (Eventually.of_forall fun a => (expoN_norm z L a x).le)

theorem quant_ap {F : (ν → Pt) → ℂ} (hF : Integrable (hatF F)) (x : T.HH ν) : T.quant z L F x = ∫ a, hatF F a • T.expoN z L a x := by
  classical
  have h : ∃ A : T.HH ν →L[ℂ] T.HH ν, ∀ x, A x = ∫ a, hatF F a • T.expoN z L a x := by
    let A₀ : T.HH ν →ₗ[ℂ] T.HH ν :=
      { toFun := fun x => ∫ a, hatF F a • T.expoN z L a x
        map_add' := fun x y => by
          rw [← integral_add (expoN_integrable z L hF x) (expoN_integrable z L hF y)]
          exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_add, smul_add])
        map_smul' := fun c x => by
          rw [RingHom.id_apply, ← integral_smul]
          exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul]; rw [smul_comm]) }
    refine ⟨A₀.mkContinuous (∫ a, ‖hatF F a‖) fun x => ?_, fun x => rfl⟩
    change ‖∫ a, hatF F a • T.expoN z L a x‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, expoN_norm])
  unfold ScalingLimit.quant
  rw [dite_eq_left h]
  exact h.choose_spec x

theorem quant_add {F G : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFs : HasCompactSupport F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGs : HasCompactSupport G) :
    T.quant z L (fun l => F l + G l) = T.quant z L F + T.quant z L G := by
  have h1 := hat_integrable hF hFs
  have h2 := hat_integrable hG hGs
  have e : hatF (fun l => F l + G l) = fun a => hatF F a + hatF G a := funext (hat_add hF.continuous hFs hG.continuous hGs)
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.add_apply, quant_ap z L (by rw [e]; exact h1.add h2), quant_ap z L h1, quant_ap z L h2, ← integral_add (expoN_integrable z L h1 x) (expoN_integrable z L h2 x), e]
  exact integral_congr_ae (Eventually.of_forall fun a => add_smul _ _ _)

theorem quant_smul (c : ℂ) {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFs : HasCompactSupport F) : T.quant z L (fun l => c * F l) = c • T.quant z L F := by
  have h1 := hat_integrable hF hFs
  have e : hatF (fun l => c * F l) = fun a => c * hatF F a := funext (hat_smul c F)
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.smul_apply, quant_ap z L (by rw [e]; exact h1.const_mul c), quant_ap z L h1, ← integral_smul, e]
  exact integral_congr_ae (Eventually.of_forall fun a => mul_smul _ _ _)

theorem quant_zero : T.quant z L (fun _ : ν → Pt => (0 : ℂ)) = 0 := by
  have e : hatF (fun _ : ν → Pt => (0 : ℂ)) = fun _ => 0 := funext hat_zero
  refine ContinuousLinearMap.ext fun x => ?_
  rw [quant_ap z L (by rw [e]; exact integrable_zero _ _ _), e]
  simp

end quant

/-! ### The functions that are quantized -/

section blk
variable {P : CalcParam}

theorem Room.mono' {m Y r r' : ℝ} (hm : 0 ≤ m) (hY : 0 ≤ Y) (hr : r ≤ r') (hr' : r' ≤ 1) {n : ℕ} {l : Fin n → Pt} (h : Room m Y r l) : Room m Y r' l := by
  refine ⟨fun c => ⟨lt_of_le_of_lt (by nlinarith) (h.1 c).1, lt_of_lt_of_le (h.1 c).2 ?_⟩, lt_of_lt_of_le h.2 (by nlinarith)⟩
  have : 0 ≤ (l c).1 := le_trans (by nlinarith) (h.1 c).1.le
  nlinarith

theorem room_open (m Y r : ℝ) (n : ℕ) : IsOpen {l : Fin n → Pt | Room m Y r l} := by
  have e : {l : Fin n → Pt | Room m Y r l} = (⋂ c, ({l : Fin n → Pt | (1 - r) * m < (l c).1} ∩ {l : Fin n → Pt | ‖(l c).2.1‖ < (1 + r) * (l c).1})) ∩ {l : Fin n → Pt | ∑ c, (l c).1 < (1 + r) * Y} := by
    ext l; simp [Room]
  rw [e]
  refine (isOpen_iInter_of_finite fun c => (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem P_Y_pos (P : CalcParam) : 0 < P.Y := P.m_pos.trans_le P.Y_large

/-- What it means that the function `blk` does not vanish at a point. -/
theorem blk_ne {𝒟 : OpData P} {L : ℝ} {n : ℕ} {z : Fin n → Plane} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : 𝒟.blk L z F l ≠ 0) :
    Room P.m P.Y (1 / 7) l ∧ (∀ i, 𝒟.ρ (l i) ≠ 0) ∧ F (fun i => ptAt (z i) L (l i)) ≠ 0 := by
  unfold OpData.blk at h
  have h1 := left_ne_zero_of_mul h
  have h2 : 𝒟.χ n l * ∏ i, 𝒟.ρ (l i) ≠ 0 := by exact_mod_cast h1
  refine ⟨by_contra fun hc => left_ne_zero_of_mul h2 (𝒟.χ_zero n l hc), fun i => ?_, right_ne_zero_of_mul h⟩
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h2) i (Finset.mem_univ i)

theorem ptAt_room {m Y r : ℝ} {n : ℕ} {l : Fin n → Pt} (h : Room m Y r l) (z : Fin n → Plane) (L : ℝ) : Room m Y r fun i => ptAt (z i) L (l i) := h

theorem blk_compact (𝒟 : OpData P) (L : ℝ) {n : ℕ} (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) : HasCompactSupport (𝒟.blk L z F) := by
  have hY := P_Y_pos P
  have hκ := 𝒟.κ_pos
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → Pt) (8 * P.Y + 𝒟.κ)) fun l hl => ?_
  have h := (blk_ne (Function.mem_support.1 hl)).2.1
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := 𝒟.ρ_zero _ (h i)
  have h5 : 0 ≤ (l i).1 := le_trans (by linarith [P.m_pos]) h1
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_of_nonneg h5]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem ptAt_contDiffAt {n : ℕ} (z : Fin n → Plane) (L : ℝ) {l : Fin n → Pt} (h : ∀ i, (l i).1 ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => fun i => ptAt (z i) L (l i)) l := by
  refine contDiffAt_pi.2 fun i => ?_
  unfold ptAt
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => l i) l := contDiffAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => Pt) i l
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => (l i).1) l := h1.fst
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => L / (l i).1) l := contDiffAt_const.div h2 (h i)
  have h4 : ContDiffAt ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => (L / (l i).1) • (l i).2.2) l := h3.smul h1.snd.snd
  exact h2.prodMk ((h1.snd.fst).prodMk (contDiffAt_const.add h4))

theorem blk_smooth (𝒟 : OpData P) (L : ℝ) {n : ℕ} (z : Fin n → Plane) {F : (Fin n → Pt) → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l}) : ContDiff ℝ (⊤ : ℕ∞) (𝒟.blk L z F) := by
  have hm := P.m_pos
  have hY := P_Y_pos P
  refine contDiff_iff_contDiffAt.2 fun l => ?_
  by_cases hl : Room P.m P.Y (1 / 6) l
  · have h0 : ∀ i, (l i).1 ≠ 0 := fun i => by have := (hl.1 i).1; have : 0 < (l i).1 := lt_trans (by nlinarith) this; exact this.ne'
    have h1 := ptAt_contDiffAt z L h0
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) F (fun i => ptAt (z i) L (l i)) := (hF _ (ptAt_room hl z L)).contDiffAt ((room_open _ _ _ n).mem_nhds (ptAt_room hl z L))
    have h3 : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => 𝒟.χ n l * ∏ i, 𝒟.ρ (l i) := (𝒟.χ_smooth n).mul (contDiff_prod fun i _ => 𝒟.ρ_smooth.comp (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n => Pt) i))
    unfold OpData.blk
    exact ((Complex.ofRealCLM.contDiff.comp h3).contDiffAt).mul (h2.comp l h1)
  · -- near such a point the cutoff vanishes
    have hopen : IsOpen {l : Fin n → Pt | ¬((∀ c, (1 - 1 / 7) * P.m ≤ (l c).1 ∧ ‖(l c).2.1‖ ≤ (1 + 1 / 7) * (l c).1) ∧ ∑ c, (l c).1 ≤ (1 + 1 / 7) * P.Y)} := by
      rw [← Set.compl_ofPred, isOpen_compl_iff]
      have e : {l : Fin n → Pt | (∀ c, (1 - 1 / 7) * P.m ≤ (l c).1 ∧ ‖(l c).2.1‖ ≤ (1 + 1 / 7) * (l c).1) ∧ ∑ c, (l c).1 ≤ (1 + 1 / 7) * P.Y} =
          (⋂ c, ({l : Fin n → Pt | (1 - 1 / 7) * P.m ≤ (l c).1} ∩ {l : Fin n → Pt | ‖(l c).2.1‖ ≤ (1 + 1 / 7) * (l c).1})) ∩ {l : Fin n → Pt | ∑ c, (l c).1 ≤ (1 + 1 / 7) * P.Y} := by
        ext l; simp
      rw [e]
      exact (isClosed_iInter fun c => (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))
    have hmem : l ∈ {l : Fin n → Pt | ¬((∀ c, (1 - 1 / 7) * P.m ≤ (l c).1 ∧ ‖(l c).2.1‖ ≤ (1 + 1 / 7) * (l c).1) ∧ ∑ c, (l c).1 ≤ (1 + 1 / 7) * P.Y)} := fun hc => hl <| by
      refine ⟨fun c => ⟨by have := (hc.1 c).1; nlinarith, ?_⟩, by have := hc.2; nlinarith⟩
      have h1 : 0 < (l c).1 := lt_of_lt_of_le (by nlinarith) (hc.1 c).1
      have := (hc.1 c).2; nlinarith
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with l' hl'
    by_contra hne
    have h1 := (blk_ne hne).1
    exact hl' ⟨fun c => ⟨(h1.1 c).1.le, (h1.1 c).2.le⟩, h1.2.le⟩

theorem blk_add (𝒟 : OpData P) (L : ℝ) {n : ℕ} (z : Fin n → Plane) (F G : (Fin n → Pt) → ℂ) : 𝒟.blk L z (fun l => F l + G l) = fun l => 𝒟.blk L z F l + 𝒟.blk L z G l := by
  funext l; unfold OpData.blk; ring

theorem blk_smul (𝒟 : OpData P) (L : ℝ) {n : ℕ} (z : Fin n → Plane) (c : ℂ) (F : (Fin n → Pt) → ℂ) : 𝒟.blk L z (fun l => c * F l) = fun l => c * 𝒟.blk L z F l := by
  funext l; unfold OpData.blk; ring

end blk

end IsingCompleteness.Asm
