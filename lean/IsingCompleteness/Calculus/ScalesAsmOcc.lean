-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesAsmKK

/-!
# The vacuum of one factor in the ultraproduct

The projection to the vacuum in the factor `i` is the conditional expectation given the spins of the other copies. It commutes with all conditional expectations, so the projection to occupied vectors keeps states localized.
-/

@[expose] public section

namespace IsingCompleteness.ScA
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section lattice
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **The copies are independent**: on functions of the spins of the other copies, `E_V` only sees the sites of the other copies. -/
theorem SE_indep (hIn : LatticeInputs T) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (ι : Type) [Fintype ι] (i : ι) (V : Set (ι × Site)) (g : S.L2 ι k),
    Clus.SE S k {z | z.1 ≠ i} g = g → Clus.SE S k V g = Clus.SE S k (V ∩ {z | z.1 ≠ i}) g := by
  classical
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := Clus.ce_sites T hIn (T.m / 2) (Clus.m_half T).1 (Clus.m_half T).2
  refine ⟨k₀, fun k hk ι _ i V g hg => ?_⟩
  rw [Clus.SE_eq_self_iff] at hg
  have hg' : g ∈ lpMeas ℂ ℂ (copyAlg {z : ι × Site | z.1 ≠ i}) 2 (S.lawN ι k) := mem_lpMeas_iff_aestronglyMeasurable.2 hg
  refine RowsAux.pats_induction (S.lawN ι k) (A := {z | z.1 ≠ i}) (p := fun g => Clus.SE S k V g = Clus.SE S k (V ∩ {z | z.1 ≠ i}) g)
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) (by simp) (fun f g hf hg => by rw [map_add, map_add, hf, hg])
    (fun c f hf => by rw [map_smul, map_smul, hf]) (fun F hF η => ?_) hg'
  set N := V ∩ {z : ι × Site | z.1 ≠ i} with hN
  set V' := V ∩ {z : ι × Site | z.1 = i} with hV'
  have hV : V' ∪ N = V := by
    ext z
    simp only [hV', hN, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hpatch : Clus.Patched (S.R k) F.card (F : Set (ι × Site)) :=
    ⟨fun j => (F.equivFin.symm j).1, fun x hx => ⟨F.equivFin ⟨x, hx⟩, by simp, by simp [siteDist]⟩⟩
  have hz : (Clus.SE S k (V' ∪ N)).comp (Clus.SE S k ((F : Set (ι × Site)) ∪ N)) - Clus.SE S k N = 0 := by
    have hb : ∀ d ≥ d₀, ‖(Clus.SE S k (V' ∪ N)).comp (Clus.SE S k ((F : Set (ι × Site)) ∪ N)) - Clus.SE S k N‖ ≤ C * F.card * Real.exp (-(T.m / 2 * d)) := fun d hd =>
      ((h k hk).2 ι F.card d F V' N hd hpatch fun x hx y hy hxy => absurd (hxy.trans hy.2) (hF hx)).1
    have hlim : Tendsto (fun d : ℝ => C * F.card * Real.exp (-(T.m / 2 * d))) atTop (nhds (C * F.card * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_id.const_mul_atTop (Clus.m_half T).1
    rw [mul_zero] at hlim
    exact norm_le_zero_iff.1 (ge_of_tendsto hlim ((eventually_ge_atTop d₀).mono hb))
  have hfix : Clus.SE S k ((F : Set (ι × Site)) ∪ N) (RowsAux.pv (S.lawN ι k) F η) = RowsAux.pv (S.lawN ι k) F η :=
    (Clus.SE_eq_self_iff S k _ _).2 (mem_lpMeas_iff_aestronglyMeasurable.1 (RowsAux.pv_mem (S.lawN ι k) Set.subset_union_left η))
  have h1 := congrArg (fun E => E (RowsAux.pv (S.lawN ι k) F η)) (sub_eq_zero.1 hz)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [hfix, hV] at h1
  exact h1

/-- The conditional mean of a product given the other copies. -/
theorem SE_off_prod {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {G : ι → Spins → ℂ} (hG : ∀ i, Measurable (G i)) (hGb : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) (i : ι) :
    Clus.SE S k {z | z.1 ≠ i} (Emb.vec S k (Emb.prodF G)) = (∫ σ, G i σ ∂(S.μ k)) • Emb.vec S k (Emb.prodF (Function.update G i fun _ => 1)) := by
  set G' := Function.update G i fun _ => (1 : ℂ) with hG'
  have hm' : ∀ l, Measurable (G' l) := fun l => by
    by_cases hl : l = i
    · subst hl; rw [hG', Function.update_self]; exact measurable_const
    · rw [hG', Function.update_of_ne hl]; exact hG l
  have hb' : ∀ l, ∃ M : ℝ, ∀ σ, ‖G' l σ‖ ≤ M := fun l => by
    by_cases hl : l = i
    · subst hl; rw [hG', Function.update_self]; exact ⟨1, fun σ => by simp⟩
    · rw [hG', Function.update_of_ne hl]; exact hGb l
  have hX := Emb.memLp_of_bdd (S := S) (k := k) (Emb.prodF_measurable hG) (Emb.prodF_bdd hGb)
  have hY := Emb.memLp_of_bdd (S := S) (k := k) (Emb.prodF_measurable hm') (Emb.prodF_bdd hb')
  have hYm : Measurable[copyAlg {z : ι × Site | z.1 ≠ i}] (Emb.prodF G') := by
    refine @Finset.measurable_prod _ _ _ _ _ _ (_) _ _ fun l _ => ?_
    by_cases hl : l = i
    · subst hl; rw [hG', Function.update_self]; exact @measurable_const _ _ _ (_) _
    · refine Measurable.comp (hm' l) ?_
      exact @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun x => RowsAux.measurable_spin {z : ι × Site | z.1 ≠ i} (z := (l, x)) hl
  have hYmem : Emb.vec S k (Emb.prodF G') ∈ lpMeas ℂ ℂ (copyAlg {z : ι × Site | z.1 ≠ i}) 2 (S.lawN ι k) :=
    mem_lpMeas_iff_aestronglyMeasurable.2 ⟨_, hYm.stronglyMeasurable, Emb.coe_vec hY⟩
  refine RowsAux.cE_unique (copyAlg_le _) (Submodule.smul_mem _ _ hYmem) fun w hw => ?_
  refine RowsAux.pats_induction (S.lawN ι k) (A := {z | z.1 ≠ i})
    (p := fun w => ⟪Emb.vec S k (Emb.prodF G) - (∫ σ, G i σ ∂(S.μ k)) • Emb.vec S k (Emb.prodF G'), w⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (inner_zero_right _) (fun u v hu hv => by rw [inner_add_right, hu, hv, add_zero])
    (fun c u hu => by rw [inner_smul_right, hu, mul_zero]) (fun F hF η => ?_) hw
  -- a pattern is a product
  let I : ι → Spins → ℂ := fun l => Set.indicator {τ | ∀ z ∈ F, z.1 = l → τ z.2 = η z.1 z.2} fun _ => 1
  have hIm : ∀ l, Measurable (I l) := fun l => by
    refine measurable_const.indicator ?_
    have : {τ : Spins | ∀ z ∈ F, z.1 = l → τ z.2 = η z.1 z.2} = ⋂ z ∈ F, ⋂ _ : z.1 = l, (fun τ : Spins => τ z.2) ⁻¹' {η z.1 z.2} := by ext τ; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun z _ => MeasurableSet.iInter fun _ => (measurable_pi_apply z.2) (measurableSet_singleton _)
  have hIb : ∀ l, ∃ M : ℝ, ∀ σ, ‖I l σ‖ ≤ M := fun l => ⟨1, fun σ => by
    by_cases h : σ ∈ {τ : Spins | ∀ z ∈ F, z.1 = l → τ z.2 = η z.1 z.2}
    · simp only [I, Set.indicator_of_mem h, norm_one, le_refl]
    · simp only [I, Set.indicator_of_notMem h, norm_zero, zero_le_one]⟩
  have hZ := Emb.memLp_of_bdd (S := S) (k := k) (Emb.prodF_measurable hIm) (Emb.prodF_bdd hIb)
  have hpv : RowsAux.pv (S.lawN ι k) F η = Emb.vec S k (Emb.prodF I) := by
    refine Lp.ext ((RowsAux.pv_ae (S.lawN ι k) F η).trans (EventuallyEq.trans (Eventually.of_forall fun σ => ?_) (Emb.coe_vec hZ).symm))
    by_cases h : σ ∈ RowsAux.pat F η
    · rw [Set.indicator_of_mem h]
      refine (Finset.prod_eq_one fun l _ => ?_).symm
      exact Set.indicator_of_mem (show σ l ∈ {τ : Spins | ∀ z ∈ F, z.1 = l → τ z.2 = η z.1 z.2} from fun z hz hl => by subst hl; exact h z hz) _
    · rw [Set.indicator_of_notMem h]
      simp only [RowsAux.pat, Set.mem_ofPred_eq, not_forall] at h
      obtain ⟨z, hz, hne⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ z.1) ?_).symm
      exact Set.indicator_of_notMem (show σ z.1 ∉ {τ : Spins | ∀ z' ∈ F, z'.1 = z.1 → τ z'.2 = η z'.1 z'.2} from fun hc => hne (hc z hz rfl)) _
  have hIi : I i = fun _ => 1 := by
    funext τ
    exact Set.indicator_of_mem (show τ ∈ {τ : Spins | ∀ z ∈ F, z.1 = i → τ z.2 = η z.1 z.2} from fun z hz hl => absurd hl (hF hz)) _
  rw [hpv, inner_sub_left, inner_smul_left, Emb.inner_vec hX hZ, Emb.inner_vec hY hZ]
  simp only [Emb.prodF_star_mul]
  rw [Emb.integral_prodF, Emb.integral_prodF, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun l => ∫ σ, star (G' l σ) * I l σ ∂(S.μ k)) (Finset.mem_univ i)]
  have e1 : ∫ σ, star (G i σ) * I i σ ∂(S.μ k) = (starRingEnd ℂ) (∫ σ, G i σ ∂(S.μ k)) := by
    simp only [hIi, mul_one]; exact integral_conj
  have e2 : ∫ σ, star (G' i σ) * I i σ ∂(S.μ k) = 1 := by
    simp only [hIi, hG', Function.update_self, star_one, mul_one, integral_const, probReal_univ, one_smul]
  have e3 : ∏ l ∈ Finset.univ.erase i, ∫ σ, star (G' l σ) * I l σ ∂(S.μ k) = ∏ l ∈ Finset.univ.erase i, ∫ σ, star (G l σ) * I l σ ∂(S.μ k) :=
    Finset.prod_congr rfl fun l hl => by rw [hG', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [e1, e2, e3, one_mul, sub_self]

end lattice

section ultra
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-- The conditional expectation given the other copies commutes with all conditional expectations. -/
theorem KE_off (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (A : Set (ι × Plane)) (i : ι) (f : S.KK ω ι) :
    S.KE ω A (S.KE ω {x | x.1 ≠ i} f) = S.KE ω {x | x.1 ≠ i} (S.KE ω A f) := by
  obtain ⟨k₀, h⟩ := SE_indep T hIn
  have key : ∀ f : S.KK ω ι, S.KE ω A (S.KE ω {x | x.1 ≠ i} f) = S.KE ω (A ∩ {x | x.1 ≠ i}) f := fun f => by
    have : (S.KE ω A).comp (S.KE ω {x : ι × Plane | x.1 ≠ i}) = S.KE ω (A ∩ {x | x.1 ≠ i}) := by
      unfold ScalingSequence.KE
      rw [Ultra.map_comp _ _ (Emb.opBdd_EB A) (Emb.opBdd_EB _)]
      refine Ultra.map_congr _ _ ((Emb.opBdd_EB A).comp (Emb.opBdd_EB _)) (Emb.opBdd_EB _) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
      have : (S.EB k A).comp (S.EB k {x : ι × Plane | x.1 ≠ i}) = S.EB k (A ∩ {x | x.1 ≠ i}) := by
        refine ContinuousLinearMap.ext fun g => ?_
        have h1 : Clus.SE S k {z : ι × Site | z.1 ≠ i} (S.EB k {x : ι × Plane | x.1 ≠ i} g) = S.EB k {x : ι × Plane | x.1 ≠ i} g :=
          Clus.SE_mono S k (fun z hz => hz.2) g
        have h2 := h k hk ι i (onRow (S.R k) A) _ h1
        have h3 : onRow (S.R k) A ∩ {z : ι × Site | z.1 ≠ i} = onRow (S.R k) (A ∩ {x | x.1 ≠ i}) := by
          ext z; simp only [onRow, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        rw [h3] at h2
        exact h2.trans (Clus.EB_mono' S k Set.inter_subset_right g)
      rw [this, sub_self, norm_zero]
    exact congrArg (fun E => E f) this
  refine ext_inner_right ℂ fun g => ?_
  rw [key f, KE_inner, ← key g, ← KE_inner, ← KE_inner]

/-- The projection to the vacuum of the factor `i`. -/
noncomputable def vacAt (T : ScalingLimit S) {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) : T.HH ι →L[ℂ] T.HH ι :=
  HT.map (Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) i ((innerSL ℂ T.vac).smulRight T.vac))

variable (Em : T.Embedding ω)

theorem emb_rows {ι : Type} [Fintype ι] (B : ι → LocalFunctional) : Em.emb ι (HT.tp fun i => T.vecOf (B i)) = Ultra.mk ω (Emb.rows B) :=
  Em.emb_product ι (Emb.cop B) _ B rfl fun k σ => by rw [Emb.cop_onLattice]; rfl

/-- **The vacuum of the factor `i` is the conditional expectation given the other copies.** -/
theorem emb_vacAt (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (x : T.HH ι) :
    Em.emb ι (vacAt T i x) = S.KE ω {y | y.1 ≠ i} (Em.emb ι x) := by
  obtain ⟨k₀, hk₀⟩ := SE_indep T hIn
  have : (Em.emb ι).toContinuousLinearMap.comp (vacAt T i) = (S.KE ω {y : ι × Plane | y.1 ≠ i}).comp (Em.emb ι).toContinuousLinearMap := by
    refine Emb.ext_total T fun B => ?_
    change Em.emb ι (vacAt T i (HT.tp fun l => T.vecOf (B l))) = S.KE ω {y : ι × Plane | y.1 ≠ i} (Em.emb ι (HT.tp fun l => T.vecOf (B l)))
    set B' := Function.update B i Emb.oneL with hB'
    set c := ⟪T.vac, T.vecOf (B i)⟫_ℂ with hc
    have e1 : vacAt T i (HT.tp fun l => T.vecOf (B l)) = c • HT.tp fun l => T.vecOf (B' l) := by
      rw [vacAt, HT.map_tp]
      have h1 : (fun l => (Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) i ((innerSL ℂ T.vac).smulRight T.vac) l) (T.vecOf (B l))) =
          Function.update (fun l => T.vecOf (B l)) i (c • T.vac) := by
        funext l
        by_cases hl : l = i
        · subst hl; simp [hc]
        · simp [Function.update_of_ne hl]
      have h2 : (fun l => T.vecOf (B' l)) = Function.update (fun l => T.vecOf (B l)) i T.vac := by
        funext l
        by_cases hl : l = i
        · subst hl; simp [hB', Emb.vecOf_one]
        · simp [hB', Function.update_of_ne hl]
      rw [h1, h2]
      exact HT.tp_update_smul _ _ _ _
    rw [e1, map_smul, emb_rows, emb_rows]
    unfold ScalingSequence.KE
    rw [Ultra.map_mk _ (Emb.opBdd_EB _) _ (Emb.rows_bdd B), ← Ultra.mk_smul c _ (Emb.rows_bdd B')]
    refine (Ultra.mk_congr _ _ ((Emb.opBdd_EB _).apply (Emb.rows_bdd B)) ((Emb.rows_bdd B').smul c) ?_).symm
    set mm : ℕ → ℂ := fun k => ∫ σ, Emb.locF S (B i) k σ ∂(S.μ k) with hmm
    have hlim : Tendsto mm atTop (nhds c) := by
      have h1 := T.locVec_inner 0 (B i).d (fun l => l.elim0) (B i).f (fun _ => 1) (B i).F (fun l => l.elim0) (B i).test
        (Emb.polyGrowth_of_bdd continuous_const ⟨1, fun _ => by simp⟩) (Emb.polyGrowth_of_bdd (B i).continuous (B i).bounded)
      simp only [star_one, one_mul, T.locVec_one] at h1
      exact h1
    obtain ⟨M, hM⟩ := Emb.rows_bdd (S := S) B'
    have hev : ∀ᶠ k in (ω : Filter ℕ), S.EB k {y : ι × Plane | y.1 ≠ i} (Emb.rows B k) = mm k • Emb.rows B' k := by
      filter_upwards [hω (eventually_ge_atTop k₀), hω (T.R_tendsto.eventually_ge_atTop 1)] with k hk hR
      set G : ι → Spins → ℂ := fun l => Emb.locF S (B l) k with hG
      have hF : ∀ l, Emb.Future (G l) := fun l => Emb.locF_future (B l) hR
      have hG' : (fun l => Emb.locF S (B' l) k) = Function.update G i fun _ => 1 := by
        funext l
        by_cases hl : l = i
        · subst hl; simp only [hB', Function.update_self]; rfl
        · simp only [hB', Function.update_of_ne hl, hG]
      have hsub : onRow (S.R k) {y : ι × Plane | y.1 ≠ i} ⊆ {z : ι × Site | z.1 ≠ i} := fun z hz => hz.2
      have hprod := SE_off_prod (S := S) (k := k) (fun l => (hF l).measurable) (fun l => (hF l).bdd) i
      have hfix : Clus.SE S k {z : ι × Site | z.1 ≠ i} (Emb.vec S k (Emb.prodF (Function.update G i fun _ => 1))) = Emb.vec S k (Emb.prodF (Function.update G i fun _ => 1)) := by
        have h1 := SE_off_prod (S := S) (k := k) (G := Function.update G i fun _ => 1)
          (fun l => by
            by_cases hl : l = i
            · subst hl; rw [Function.update_self]; exact measurable_const
            · rw [Function.update_of_ne hl]; exact (hF l).measurable)
          (fun l => by
            by_cases hl : l = i
            · subst hl; rw [Function.update_self]; exact ⟨1, fun σ => by simp⟩
            · rw [Function.update_of_ne hl]; exact (hF l).bdd) i
        simpa using h1
      have hind := hk₀ k hk ι i (onRow (S.R k) Set.univ) _ hfix
      have hrow : onRow (S.R k) (Set.univ : Set (ι × Plane)) ∩ {z | z.1 ≠ i} = onRow (S.R k) {y : ι × Plane | y.1 ≠ i} := by
        ext z; simp [onRow]
      rw [hrow] at hind
      rw [Emb.rows, Emb.cop_rowVec, Clus.EB_mono' S k (Set.subset_univ _), Emb.rows, Emb.cop_rowVec, hG']
      change Clus.SE S k _ _ = mm k • Clus.SE S k _ _
      rw [hind, ← Clus.SE_mono' S k hsub (Emb.vec S k (Emb.prodF G)), hprod, map_smul]
    have h0 : Tendsto (fun k => ‖mm k - c‖ * M) (ω : Filter ℕ) (nhds 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.1 (hlim.mono_left hω)).mul_const M)
      rwa [zero_mul] at this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hev.mono fun k hk => ?_) h0
    rw [hk, ← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
  exact congrArg (fun E => E x) this

/-- `1 - E` does not increase the norm. -/
theorem sub_KE_norm_le {ι : Type} [Fintype ι] (A : Set (ι × Plane)) (f : S.KK ω ι) : ‖f - S.KE ω A f‖ ≤ ‖f‖ := by
  have h := sub_KE_mono (ω := ω) (Set.empty_subset A) f
  have h2 : ⟪S.KE ω A f, f - S.KE ω A f⟫_ℂ = 0 := by rw [KE_inner, map_sub, KE_idem, sub_self, inner_zero_right]
  have h3 := norm_add_sq (𝕜 := ℂ) (S.KE ω A f) (f - S.KE ω A f)
  rw [h2, add_sub_cancel] at h3
  simp only [map_zero, mul_zero, add_zero] at h3
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖S.KE ω A f‖]) (norm_nonneg f)

/-- **The projection to occupied vectors keeps states localized.** -/
theorem out_occ (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (A : Set (ι × Plane)) (x : T.HH ι) :
    ‖Em.emb ι (T.occ x) - S.KE ω A (Em.emb ι (T.occ x))‖ ≤ ‖Em.emb ι x - S.KE ω A (Em.emb ι x)‖ := by
  classical
  set P : T.H →L[ℂ] T.H := (innerSL ℂ T.vac).smulRight T.vac with hP
  set W : Finset ι → T.HH ι →L[ℂ] T.HH ι := fun s => HT.map fun l => if l ∈ s then ContinuousLinearMap.id ℂ T.H - P else ContinuousLinearMap.id ℂ T.H with hW
  have key : ∀ s : Finset ι, ‖Em.emb ι (W s x) - S.KE ω A (Em.emb ι (W s x))‖ ≤ ‖Em.emb ι x - S.KE ω A (Em.emb ι x)‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [hW, Finset.notMem_empty, if_false, HT.map_id]; exact le_rfl
    | insert i s hi ih =>
      have e1 : W (insert i s) x = W s x - vacAt T i (W s x) := by
        have h1 : HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (ContinuousLinearMap.id ℂ T.H - P)) + vacAt T i = ContinuousLinearMap.id ℂ (T.HH ι) := by
          rw [vacAt, ← HT.map_update_add, sub_add_cancel, Function.update_eq_self_iff.2 rfl]
          exact HT.map_id
        have h2 : W (insert i s) = (HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (ContinuousLinearMap.id ℂ T.H - P))).comp (W s) := by
          simp only [hW]
          rw [HT.map_comp]
          congr 1
          funext l
          by_cases hl : l = i
          · subst hl; simp [hi]
          · simp [Finset.mem_insert, hl]
        rw [h2, eq_sub_of_add_eq h1]; rfl
      rw [e1, map_sub, emb_vacAt Em hIn hω, map_sub, KE_off hIn hω]
      set f := Em.emb ι (W s x)
      have e2 : f - S.KE ω {y | y.1 ≠ i} f - (S.KE ω A f - S.KE ω {y | y.1 ≠ i} (S.KE ω A f)) =
          (f - S.KE ω A f) - S.KE ω {y | y.1 ≠ i} (f - S.KE ω A f) := by rw [map_sub]; abel
      rw [e2]
      exact (sub_KE_norm_le _ _).trans ih
  have h := key Finset.univ
  simp only [hW, Finset.mem_univ, if_true] at h
  exact h

end ultra

end IsingCompleteness.ScA
