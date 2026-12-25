-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersRead

/-!
# Clusters: rules for readings
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

section
variable {S : ScalingSequence} {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The conditional expectation of a bounded function has a bounded representative. -/
theorem bdd_rep (W : Set (ι × Site)) (f : S.L2 ι k) {M : ℝ} (hM : ∀ᵐ x ∂(S.lawN ι k), ‖f x‖ ≤ M) :
    ∃ g : (ι → Spins) → ℂ, StronglyMeasurable[copyAlg W] g ∧ (∃ C, ∀ σ, ‖g σ‖ ≤ C) ∧ SE S k W f =ᵐ[S.lawN ι k] g := by
  have h0 : AEStronglyMeasurable[copyAlg W] (SE S k W f) (S.lawN ι k) := EE_aesm _ _ f
  set r := h0.mk _ with hr
  have rsm : StronglyMeasurable[copyAlg W] r := h0.stronglyMeasurable_mk
  have hs : MeasurableSet[copyAlg W] {x | ‖r x‖ ≤ M} := rsm.norm.measurable measurableSet_Iic
  refine ⟨Set.indicator {x | ‖r x‖ ≤ M} r, rsm.indicator hs, ⟨max M 0, fun σ => ?_⟩, ?_⟩
  · by_cases h : σ ∈ {x | ‖r x‖ ≤ M}
    · rw [Set.indicator_of_mem h]; exact le_max_of_le_left h
    · rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _
  · have h1 := EE_ae (copyAlg_le W) (S.lawN ι k) f
    have h2 := ae_bdd_norm_condExp_of_ae_bdd_norm (m := copyAlg W) hM
    filter_upwards [h0.ae_eq_mk, h1, h2] with x h3 h4 h5
    have h6 : x ∈ {x | ‖r x‖ ≤ M} := by
      show ‖r x‖ ≤ M
      rw [hr, ← h3]
      exact (congrArg norm h4).trans_le h5
    rw [Set.indicator_of_mem h6]; exact h3

/-- Two bounded operators that agree on bounded functions are equal. -/
theorem eq_of_bdd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A B : S.L2 ι k →L[ℂ] X}
    (h : ∀ (f : S.L2 ι k) (M : ℝ), (∀ᵐ x ∂(S.lawN ι k), ‖f x‖ ≤ M) → A f = B f) : A = B := by
  have hd := Lp.simpleFunc.denseRange (E := ℂ) (p := 2) (μ := S.lawN ι k) ENNReal.ofNat_ne_top
  have := hd.equalizer A.continuous B.continuous (funext fun f => by
    obtain ⟨M, hM⟩ := (Lp.simpleFunc.toSimpleFunc f).exists_forall_norm_le
    refine h _ M ?_
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f] with x hx
    rw [← hx]; exact hM x)
  exact ContinuousLinearMap.ext fun f => congrFun this f

theorem isReading_unique {β : ι → κ} {B : Set (ι × Plane)} {J₁ J₂ : S.L2 ι k →L[ℂ] S.L2 κ k} (h₁ : S.IsReading k β B J₁)
    (h₂ : S.IsReading k β B J₂) : J₁ = J₂ := by
  refine eq_of_bdd fun f M hM => ?_
  obtain ⟨g, g1, g2, g3⟩ := bdd_rep (onRow (S.R k) B) f hM
  rw [← h₁.1, ← h₂.1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact Lp.ext ((h₁.2 g g1.measurable g2 _ g3).trans (h₂.2 g g1.measurable g2 _ g3).symm)

theorem readN_eq {β : ι → κ} {B : Set (ι × Plane)} {J : S.L2 ι k →L[ℂ] S.L2 κ k} (h : S.IsReading k β B J) : S.readN k β B = J := by
  have hex : ∃ J, S.IsReading k β B J := ⟨J, h⟩
  have : S.readN k β B = hex.choose := by unfold ScalingSequence.readN; rw [dite_eq_left hex]
  rw [this]
  exact isReading_unique hex.choose_spec h

theorem SRead.isReading {β : ι → κ} {B : Set (ι × Plane)} {δ : ℝ} {J : S.L2 ι k →L[ℂ] S.L2 κ k} (h : SRead S k β (onRow (S.R k) B) δ J) :
    S.IsReading k β B J :=
  ⟨ContinuousLinearMap.ext fun f => h.fix f, fun g hg _ f hf => h.ae f g (Measurable.stronglyMeasurable hg) hf⟩

/-- Two readings agree where both are defined. -/
theorem SRead.agree {β : ι → κ} {W W' : Set (ι × Site)} {δ δ' : ℝ} {J J' : S.L2 ι k →L[ℂ] S.L2 κ k} (h : SRead S k β W δ J)
    (h' : SRead S k β W' δ' J') (hW : W' ⊆ W) {f : S.L2 ι k} (hf : SE S k W' f = f) : J f = J' f := by
  have h0 := (SE_eq_self_iff S k W' f).1 hf
  exact Lp.ext ((h.ae f _ (h0.stronglyMeasurable_mk.mono (copyAlg_mono hW)) h0.ae_eq_mk).trans
    (h'.ae f _ h0.stronglyMeasurable_mk h0.ae_eq_mk).symm)

omit [Fintype ι] [Fintype κ] in
theorem copyAlg_img_le (β : ι → κ) (N : Set (ι × Site)) : copyAlg (imgSites β N) ≤ (copyAlg N).comap (pull β) := by
  refine iSup₂_le fun z hz => ?_
  obtain ⟨i, hi, hN⟩ := hz
  have e : (fun σ : κ → Spins => σ z.1 z.2) = (fun τ : ι → Spins => τ i z.2) ∘ pull β := by
    funext σ; simp only [Function.comp_apply, pull, hi]
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (le_iSup₂_of_le (f := fun (z : ι × Site) (_ : z ∈ N) => MeasurableSpace.comap (fun σ : ι → Spins => σ z.1 z.2) ⊤) (i, z.2) hN le_rfl)

/-- The image of a reading. -/
theorem SRead.img {β : ι → κ} {W N : Set (ι × Site)} {δ : ℝ} {J : S.L2 ι k →L[ℂ] S.L2 κ k} (h : SRead S k β W δ J) (hN : N ⊆ W) {f : S.L2 ι k}
    (hf : SE S k N f = f) : SE S k (imgSites β N) (J f) = J f := by
  have h0 := (SE_eq_self_iff S k N f).1 hf
  rw [SE_eq_self_iff]
  have h1 := h.ae f _ (h0.stronglyMeasurable_mk.mono (copyAlg_mono hN)) h0.ae_eq_mk
  exact (h0.stronglyMeasurable_mk.comp_measurable (measurable_pull_sites β N)).aestronglyMeasurable.congr h1.symm

/-- Every function of the spins on the image is read from a function of the spins on `N`. -/
theorem SRead.surj {β : ι → κ} {W N : Set (ι × Site)} {δ : ℝ} {J : S.L2 ι k →L[ℂ] S.L2 κ k} (h : SRead S k β W δ J) (hN : N ⊆ W)
    (hc : CloseOn (copyAlg W) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ) {u : S.L2 κ k} (hu : SE S k (imgSites β N) u = u) :
    ∃ G : S.L2 ι k, SE S k N G = G ∧ J G = u ∧ ‖G‖ ≤ Real.exp (δ / 2) * ‖u‖ := by
  have h0 := (SE_eq_self_iff S k _ u).1 hu
  have h1 : StronglyMeasurable[(copyAlg N).comap (pull β)] (h0.mk u) := h0.stronglyMeasurable_mk.mono (copyAlg_img_le β N)
  obtain ⟨g, g1, g2⟩ := @StronglyMeasurable.exists_eq_measurable_comp (κ → Spins) (ι → Spins) ℂ (copyAlg N) (pull β) (h0.mk u) _ _ _ h1
  have hW := copyAlg_le W
  have g1' : StronglyMeasurable[copyAlg W] g := g1.mono (copyAlg_mono hN)
  have mp : AEMeasurable (pull β) (S.lawN κ k) := (measurable_pull β).aemeasurable
  have e1 : u =ᵐ[S.lawN κ k] g ∘ pull β := by rw [← g2]; exact h0.ae_eq_mk
  have e2 : eLpNorm g 2 ((S.lawN κ k).map (pull β)) = eLpNorm u 2 (S.lawN κ k) := by
    rw [eLpNorm_map_measure (g1'.mono hW).aestronglyMeasurable mp]; exact (eLpNorm_congr_ae e1).symm
  have gP : MemLp g 2 ((S.lawN κ k).map (pull β)) := by rw [memLp_iff, e2]; exact Lp.memLp u
  have gQ : MemLp g 2 (S.lawN ι k) := hc.symm.memLp hW g1' gP
  refine ⟨gQ.toLp g, ?_, ?_, ?_⟩
  · exact (SE_eq_self_iff S k N _).2 (g1.aestronglyMeasurable.congr gQ.coeFn_toLp.symm)
  · exact Lp.ext ((h.ae _ g g1' gQ.coeFn_toLp).trans e1.symm)
  · have h2 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top gP).ne (hc.symm.eLpNorm_le hW g1')
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, e2, ← Lp.norm_def] at h2
    rw [Lp.norm_toLp]; exact h2

/-- A reading commutes with the conditional expectations, up to a small error. -/
theorem SRead.ce {β : ι → κ} {W N : Set (ι × Site)} {δ : ℝ} {J : S.L2 ι k →L[ℂ] S.L2 κ k} (h : SRead S k β W δ J) (hN : N ⊆ W)
    (hc : CloseOn (copyAlg W) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {f : S.L2 ι k} (hf : SE S k W f = f) :
    ‖SE S k (imgSites β N) (J f) - J (SE S k N f)‖ ≤ 16 * δ * ‖f‖ := by
  set u := SE S k (imgSites β N) (J f) - J (SE S k N f) with hu
  have hu1 : SE S k (imgSites β N) u = u := by
    rw [hu, map_sub, SE_idem, h.img hN (SE_idem S k N f)]
  obtain ⟨G, G1, G2, G3⟩ := h.surj hN hc hu1
  have e1 : ⟪u, u⟫_ℂ = ⟪J G, J (f - SE S k N f)⟫_ℂ := by
    conv_lhs => arg 2; rw [hu]
    rw [inner_sub_right, ← SE_inner, hu1, map_sub, inner_sub_right, G2]
  have e2 : ⟪SE S k W G, SE S k W (f - SE S k N f)⟫_ℂ = 0 := by
    rw [map_sub, hf, SE_mono S k hN, SE_fix_mono S k hN G1, inner_sub_right, ← SE_inner, G1, sub_self]
  have h3 := h.inner G (f - SE S k N f)
  rw [e2, sub_zero, ← e1, inner_self_eq_norm_sq_to_K, norm_pow] at h3
  simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at h3
  have h4 := SE_sub_norm_le S k N f
  have h5 := exp_sub_one_le hδ hδ1
  have h6 : Real.exp (δ / 2) ≤ 2 := by
    have := exp_sub_one_le (δ := δ / 2) (by linarith) (by linarith)
    linarith
  have h7 : 0 ≤ Real.exp δ - 1 := by linarith [Real.one_le_exp hδ]
  have h8 : ‖G‖ * ‖f - SE S k N f‖ ≤ (2 * ‖u‖) * ‖f‖ :=
    mul_le_mul (G3.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))) h4 (norm_nonneg _) (by positivity)
  have h9 : ‖u‖ ^ 2 ≤ (16 * δ * ‖f‖) * ‖u‖ := by
    calc ‖u‖ ^ 2 ≤ 4 * (Real.exp δ - 1) * (‖G‖ * ‖f - SE S k N f‖) := h3
      _ ≤ 4 * (2 * δ) * ((2 * ‖u‖) * ‖f‖) := mul_le_mul (by linarith) h8 (by positivity) (by linarith)
      _ = _ := by ring
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [sq] at h9; exact le_of_mul_le_mul_right h9 h0

end

/-- Readings can be composed. -/
theorem read_comp' (S : ScalingSequence) (k : ℕ) {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (β : ι → κ) (β' : κ → κ') (B : Set (ι × Plane)) (B' : Set (κ × Plane))
    (hB : B ⊆ liftReg β B') (h : S.IsReading k β B (S.readN k β B)) (h' : S.IsReading k β' B' (S.readN k β' B')) :
    S.IsReading k (β' ∘ β) B (S.readN k (β' ∘ β) B) ∧ (S.readN k β' B').comp (S.readN k β B) = S.readN k (β' ∘ β) B := by
  have key : S.IsReading k (β' ∘ β) B ((S.readN k β' B').comp (S.readN k β B)) := by
    refine ⟨by rw [ContinuousLinearMap.comp_assoc, h.1], fun g hg hC f hf => ?_⟩
    have h1 := h.2 g hg hC f hf
    obtain ⟨C, hC⟩ := hC
    have hsub : imgSites β (onRow (S.R k) B) ⊆ onRow (S.R k) B' := by
      rintro z ⟨i, hi, hz⟩
      refine ⟨hz.1, ?_⟩
      have := hB hz.2
      simp only [liftReg, Set.mem_ofPred_eq] at this
      rwa [hi] at this
    have hm : Measurable[copyAlg (onRow (S.R k) B')] fun σ : κ → Spins => g (pull β σ) :=
      (hg.comp (measurable_pull_sites β _)).mono (copyAlg_mono hsub) le_rfl
    exact h'.2 _ hm ⟨C, fun σ => hC _⟩ _ h1
  have e := readN_eq key
  rw [e]
  exact ⟨key, rfl⟩

end Clus

end IsingCompleteness
