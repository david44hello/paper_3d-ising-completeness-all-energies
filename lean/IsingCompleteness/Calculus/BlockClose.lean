-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockBox

/-!
# The average over a box is close to the operator
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section shift
variable {ν : Type} [Fintype ν]

theorem shift_mp : MeasurePreserving (fun p : (ν → Par) × (ν → Par) => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) := measurePreserving_sub_prod volume volume

/-- The integral of a function of the difference and of the second variable. -/
theorem shift_int {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : (ν → Par) × (ν → Par) → X} (hG : Integrable G (volume.prod volume)) :
    Integrable (fun p : (ν → Par) × (ν → Par) => G (p.1 - p.2, p.2)) (volume.prod volume) ∧ ∫ p, G (p.1 - p.2, p.2) ∂((volume : Measure (ν → Par)).prod volume) = ∫ q, G q ∂(volume.prod volume) := by
  have hs := shift_mp (ν := ν)
  refine ⟨(hs.integrable_comp hG.aestronglyMeasurable).2 hG, ?_⟩
  have h5 := integral_map (φ := fun p : (ν → Par) × (ν → Par) => (p.1 - p.2, p.2)) hs.measurable.aemeasurable (f := G) (by rw [hs.map_eq]; exact hG.aestronglyMeasurable)
  rw [hs.map_eq] at h5
  exact h5.symm

theorem shift_chi {f : (ν → Par) → ℝ} (hf : Integrable f) (r : ℝ) :
    Integrable (fun p : (ν → Par) × (ν → Par) => f (p.1 - p.2) * chi r p.2) (volume.prod volume) ∧ ∫ p, f (p.1 - p.2) * chi r p.2 ∂((volume : Measure (ν → Par)).prod volume) = (∫ a, f a) * vbox ν r := by
  obtain ⟨h1, h2⟩ := shift_int (G := fun q : (ν → Par) × (ν → Par) => f q.1 * chi r q.2) (hf.mul_prod (chi_integrable r))
  refine ⟨h1, h2.trans ?_⟩
  rw [← chi_integral]
  exact integral_prod_mul f (chi r)

/-- One power of the parameter costs one power of the profile. -/
theorem norm_mul_prof (M : ℕ) {lam : ℝ} (hl : 0 < lam) (a : ν → Par) : ‖a‖ * prof (M + 1) lam a ≤ lam * prof M lam a := by
  have h1 : ‖a‖ = lam * ‖lam⁻¹ • a‖ := by rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  have h2 : prof M lam a = (1 + ‖lam⁻¹ • a‖) * prof (M + 1) lam a := by
    unfold prof
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, pow_succ]
    field_simp
  rw [h2, h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (prof_nonneg _ _ _)) hl.le

end shift

section main
variable {H W W' : Type} {n : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {R lam A : ℝ} {K : ℕ → ℝ}
  {F : W → W' → (Fin n → Pt) → ℂ} {U : W → Mots (Fin n) H} {U' : W' → Mots (Fin n) H}

/-- The constant in the comparison. -/
noncomputable def boxC (R : ℝ) (K : ℕ → ℝ) (n : ℕ) : ℝ := hatC R K n (5 * n + 2) * (profC (Fin n) (5 * n + 2) + 5 * n * profC (Fin n) (5 * n + 1))

theorem boxC_nonneg (R : ℝ) (K : ℕ → ℝ) (n : ℕ) : 0 ≤ boxC R K n :=
  mul_nonneg (hatC_nonneg _ _ _ _) (add_nonneg (profC_nonneg _) (mul_nonneg (by positivity) (profC_nonneg _)))

theorem IsMat.box_close (h : IsMat R K lam A z z' F) (hU : ∀ w w', z w = z' w' → U w = U' w') {r : ℝ} (hr : 0 < r) (v : Sq W H) (y : Sq W' H) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ a a', ‖a‖ ≤ r → ‖a'‖ ≤ r → ‖motS U (-a') (motS U a v) - motS U (a - a') v‖ ≤ ε) :
    ‖⟪y, opS U F v⟫_ℂ - boxForm r U U' F y v‖ ≤ ‖y‖ * (boxC R K n * A * lam ^ (5 * n) * (ε + lam / r * ‖v‖)) := by
  have hV := vbox_pos (ν := Fin n) hr
  have hl := h.lam_pos
  set C₁ := hatC R K n (5 * n + 2) * A with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (hatC_nonneg _ _ _ _) h.amp
  set ρ : (Fin n → Par) → ℝ := fun a => C₁ * prof (5 * n + 2) lam a with hρ
  have hρ0 : ∀ a, 0 ≤ ρ a := fun a => mul_nonneg hC₁0 (prof_nonneg _ _ _)
  have hρi : Integrable ρ := (prof_integrable (by rw [Fintype.card_fin]; omega) hl).const_mul _
  have hρI : ∫ a, ρ a = C₁ * (lam ^ (5 * n) * profC (Fin n) (5 * n + 2)) := by
    rw [hρ, integral_const_mul, prof_integral _ hl, Fintype.card_fin]
  have hSle : ∀ b (x : Sq W H), ‖hatS H F b x‖ ≤ ρ b * ‖x‖ := fun b x => h.hatS_apply_le _ b x
  -- the density along the motions
  set g : (Fin n → Par) → Sq W' H := fun b => hatS H F b (motS U b v) with hg
  have hgc : Continuous g := (h.hatS_continuous (H := H)).clm_apply (motS_continuous U v)
  have hgle : ∀ b, ‖g b‖ ≤ ρ b * ‖v‖ := fun b => (hSle b _).trans (by rw [motS_norm])
  have hyg : ∀ b, ‖⟪y, g b⟫_ℂ‖ ≤ ρ b * (‖y‖ * ‖v‖) := fun b =>
    (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hgle b) (norm_nonneg y)).trans (le_of_eq (by ring)))
  have hygc : Continuous fun b => ⟪y, g b⟫_ℂ := continuous_const.inner hgc
  have hI0 : ⟪y, opS U F v⟫_ℂ = ∫ b, ⟪y, g b⟫_ℂ := (integral_inner (h.opS_integrable U v) y).symm
  have hygi : Integrable fun b => ⟪y, g b⟫_ℂ := (hρi.mul_const _).mono' hygc.aestronglyMeasurable (Eventually.of_forall hyg)
  -- the average with commuting motions
  set T₂ : ℂ := ((vbox (Fin n) r)⁻¹ : ℂ) * ∫ p : (Fin n → Par) × (Fin n → Par), ((chi r p.1 * chi r p.2 : ℝ) : ℂ) * ⟪y, g (p.1 - p.2)⟫_ℂ ∂(volume.prod volume) with hT₂
  have hchi : Measurable fun p : (Fin n → Par) × (Fin n → Par) => ((chi r p.1 * chi r p.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (((chi_measurable r).comp measurable_fst).mul ((chi_measurable r).comp measurable_snd))
  have hchi1 : ∀ a b : Fin n → Par, ‖((chi r a * chi r b : ℝ) : ℂ)‖ ≤ chi r b := fun a b => by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _))]
    exact mul_le_of_le_one_left (chi_nonneg _ _) (chi_le _ _)
  have hT₂' : T₂ = ∫ b, ((omg r b : ℝ) : ℂ) * ⟪y, g b⟫_ℂ := by
    set G : (Fin n → Par) × (Fin n → Par) → ℂ := fun q => ((chi r (q.1 + q.2) * chi r q.2 : ℝ) : ℂ) * ⟪y, g q.1⟫_ℂ with hG
    have hGi : Integrable G (volume.prod volume) := by
      refine ((hρi.mul_const (‖y‖ * ‖v‖)).mul_prod (chi_integrable r)).mono' ?_ (Eventually.of_forall fun q => ?_)
      · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_) (hygc.comp continuous_fst).aestronglyMeasurable
        exact Complex.measurable_ofReal.comp (((chi_measurable r).comp (measurable_fst.add measurable_snd)).mul ((chi_measurable r).comp measurable_snd))
      · rw [hG]
        simp only
        rw [norm_mul, mul_comm]
        exact mul_le_mul (hyg _) (hchi1 _ _) (norm_nonneg _) (mul_nonneg (hρ0 _) (by positivity))
    have h1 := (shift_int hGi).2
    have h2 : ∀ p : (Fin n → Par) × (Fin n → Par), G (p.1 - p.2, p.2) = ((chi r p.1 * chi r p.2 : ℝ) : ℂ) * ⟪y, g (p.1 - p.2)⟫_ℂ := fun p => by
      simp only [hG, sub_add_cancel]
    simp only [h2] at h1
    rw [hT₂, h1, integral_prod _ hGi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [hG]
    rw [integral_mul_const, integral_complex_ofReal, ← mul_assoc]
    unfold omg
    push_cast; rfl
  have hV0 : ((vbox (Fin n) r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  -- first error: the box is finite
  have e1 : ‖⟪y, opS U F v⟫_ℂ - T₂‖ ≤ ‖y‖ * (hatC R K n (5 * n + 2) * (5 * n * profC (Fin n) (5 * n + 1)) * A * lam ^ (5 * n) * (lam / r * ‖v‖)) := by
    have hp1 := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by rw [Fintype.card_fin]; omega) hl
    have hoi : Integrable fun b => ((omg r b : ℝ) : ℂ) * ⟪y, g b⟫_ℂ := by
      refine (hygi.norm).mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable (omg_measurable r)).mul hygc.aestronglyMeasurable) (Eventually.of_forall fun b => ?_)
      have h3 : 0 ≤ omg r b := mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun a => mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(omg_bound hr b).1])
    rw [hI0, hT₂', ← integral_sub hygi hoi]
    refine (norm_integral_le_of_norm_le (hp1.const_mul (C₁ * (‖y‖ * ‖v‖) * (5 * n / r) * lam)) (Eventually.of_forall fun b => ?_)).trans (le_of_eq ?_)
    · have h4 : ⟪y, g b⟫_ℂ - ((omg r b : ℝ) : ℂ) * ⟪y, g b⟫_ℂ = ((1 - omg r b : ℝ) : ℂ) * ⟪y, g b⟫_ℂ := by push_cast; ring
      rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (omg_bound hr b).1]
      have h5 := (omg_bound hr b).2
      rw [Fintype.card_fin] at h5
      have h6 := norm_mul_prof (5 * n + 1) hl b
      calc _ ≤ (5 * n * ‖b‖ / r) * (ρ b * (‖y‖ * ‖v‖)) := mul_le_mul h5 (hyg b) (norm_nonneg _) (by positivity)
        _ = C₁ * (‖y‖ * ‖v‖) * (5 * n / r) * (‖b‖ * prof (5 * n + 1 + 1) lam b) := by rw [hρ]; ring
        _ ≤ C₁ * (‖y‖ * ‖v‖) * (5 * n / r) * (lam * prof (5 * n + 1) lam b) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    · rw [integral_const_mul, prof_integral _ hl, Fintype.card_fin, hC₁]; ring
  -- second error: the motions do not commute exactly
  have e2 : ‖boxForm r U U' F y v - T₂‖ ≤ ‖y‖ * (hatC R K n (5 * n + 2) * profC (Fin n) (5 * n + 2) * A * lam ^ (5 * n) * ε) := by
    obtain ⟨s1, s2⟩ := shift_chi hρi r
    have hm : ∀ p : (Fin n → Par) × (Fin n → Par), ⟪motS U' p.2 y, hatS H F (p.1 - p.2) (motS U p.1 v)⟫_ℂ = ⟪y, hatS H F (p.1 - p.2) (motS U (-p.2) (motS U p.1 v))⟫_ℂ := fun p => by
      rw [motS_adj, ← h.hatS_motS hU _ (-p.2)]
    have i1 : Integrable (fun p : (Fin n → Par) × (Fin n → Par) => ((chi r p.1 * chi r p.2 : ℝ) : ℂ) * ⟪motS U' p.2 y, hatS H F (p.1 - p.2) (motS U p.1 v)⟫_ℂ) (volume.prod volume) := by
      refine (s1.mul_const (‖y‖ * ‖v‖)).mono' (hchi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)) (Eventually.of_forall fun p => ?_)
      · exact (motS_continuous₂ U' continuous_snd continuous_const).inner (((h.hatS_continuous (H := H)).comp (continuous_fst.sub continuous_snd)).clm_apply (motS_continuous₂ U continuous_fst continuous_const))
      · rw [norm_mul]
        have h3 : ‖⟪motS U' p.2 y, hatS H F (p.1 - p.2) (motS U p.1 v)⟫_ℂ‖ ≤ ρ (p.1 - p.2) * (‖y‖ * ‖v‖) := by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [motS_norm]
          refine (mul_le_mul_of_nonneg_left (hSle _ _) (norm_nonneg y)).trans (le_of_eq ?_)
          rw [motS_norm]; ring
        calc _ ≤ chi r p.2 * (ρ (p.1 - p.2) * (‖y‖ * ‖v‖)) := mul_le_mul (hchi1 _ _) h3 (norm_nonneg _) (chi_nonneg _ _)
          _ = _ := by ring
    have i2 : Integrable (fun p : (Fin n → Par) × (Fin n → Par) => ((chi r p.1 * chi r p.2 : ℝ) : ℂ) * ⟪y, g (p.1 - p.2)⟫_ℂ) (volume.prod volume) := by
      refine (s1.mul_const (‖y‖ * ‖v‖)).mono' (hchi.aestronglyMeasurable.mul (hygc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      calc _ ≤ chi r p.2 * (ρ (p.1 - p.2) * (‖y‖ * ‖v‖)) := mul_le_mul (hchi1 _ _) (hyg _) (norm_nonneg _) (chi_nonneg _ _)
        _ = _ := by ring
    unfold boxForm
    rw [hT₂, ← mul_sub, ← integral_sub i1 i2, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hV.le, inv_mul_le_iff₀ hV]
    refine (norm_integral_le_of_norm_le (s1.mul_const (‖y‖ * ε)) (Eventually.of_forall fun p => ?_)).trans (le_of_eq ?_)
    · rw [← mul_sub, norm_mul, hm, hg]
      simp only
      rw [← inner_sub_right, ← map_sub]
      by_cases hp : ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r
      · have h3 : ‖⟪y, hatS H F (p.1 - p.2) (motS U (-p.2) (motS U p.1 v) - motS U (p.1 - p.2) v)⟫_ℂ‖ ≤ ρ (p.1 - p.2) * (‖y‖ * ε) := by
          refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((hSle _ _).trans (mul_le_mul_of_nonneg_left (hd _ _ hp.1 hp.2) (hρ0 _))) (norm_nonneg y)).trans (le_of_eq (by ring)))
        calc _ ≤ chi r p.2 * (ρ (p.1 - p.2) * (‖y‖ * ε)) := mul_le_mul (hchi1 _ _) h3 (norm_nonneg _) (chi_nonneg _ _)
          _ = _ := by ring
      · have h4 : chi r p.1 * chi r p.2 = 0 := by
          rw [not_and_or] at hp
          rcases hp with hp | hp
          · rw [chi_not_mem hp, zero_mul]
          · rw [chi_not_mem hp, mul_zero]
        rw [h4, Complex.ofReal_zero, norm_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (hρ0 _) (chi_nonneg _ _)) (mul_nonneg (norm_nonneg _) hε)
    · rw [integral_mul_const, s2, hρI, hC₁]; ring
  calc _ = ‖(⟪y, opS U F v⟫_ℂ - T₂) - (boxForm r U U' F y v - T₂)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add e1 e2
    _ ≤ _ := by
      unfold boxC
      have h1 := hatC_nonneg R K n (5 * n + 2)
      have h2 := profC_nonneg (ν := Fin n) (5 * n + 2)
      have h3 := profC_nonneg (ν := Fin n) (5 * n + 1)
      have h4 := h.amp
      have h5 : 0 ≤ ‖y‖ * (hatC R K n (5 * n + 2) * (5 * n * profC (Fin n) (5 * n + 1)) * A * lam ^ (5 * n) * ε) := by positivity
      have h6 : 0 ≤ ‖y‖ * (hatC R K n (5 * n + 2) * profC (Fin n) (5 * n + 2) * A * lam ^ (5 * n) * (lam / r * ‖v‖)) := by positivity
      linarith

end main

end Blk

end IsingCompleteness
