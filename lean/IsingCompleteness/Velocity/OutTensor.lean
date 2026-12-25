-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ApproxDefs

/-!
# Conditional expectations of tensor products

The conditional expectation of a product of functions of single copies, given the spins of one region in every copy, is the product of the conditional expectations. So the part of a tensor product
in a product of regions has the product of the norms, and the part outside is small if this is so in every factor.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Emb

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {k : ℕ} {ι : Type} [Fintype ι]

/-- One region of the plane for every copy. -/
def prodReg {ι : Type} (D : ι → Set Plane) : Set (ι × Plane) := {z | z.2 ∈ D z.1}

/-- The sites of the row at time zero over the region `D`. -/
def rowOn (R : ℕ) (D : Set Plane) : Set Site := {x | x.2.2 = 0 ∧ ((x.1 : ℝ) / R, (x.2.1 : ℝ) / R) ∈ D}

omit [Fintype ι] in
lemma spins_le (A : Set Site) : spinsOn A ≤ (inferInstance : MeasurableSpace Spins) :=
  iSup₂_le fun x _ => Measurable.comap_le (measurable_pi_apply x)

omit [Fintype ι] in
/-- The sigma-algebra of a product of regions. -/
lemma copyAlg_prodReg (R : ℕ) (D : ι → Set Plane) : copyAlg (onRow R (prodReg D)) = @MeasurableSpace.pi ι (fun _ => Spins) fun i => spinsOn (rowOn R (D i)) := by
  unfold copyAlg MeasurableSpace.pi
  refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup_le fun i => ?_)
  · refine le_iSup_of_le z.1 ?_
    rw [show (fun σ : ι → Spins => σ z.1 z.2) = (fun τ : Spins => τ z.2) ∘ fun σ : ι → Spins => σ z.1 from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup₂_of_le z.2 ⟨hz.1, hz.2⟩ le_rfl)
  · unfold spinsOn
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun x => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hx => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (i, x) ⟨hx.1, hx.2⟩ le_rfl

/-- A bounded conditional mean. -/
lemma exists_mean (A : Set Site) {G : Spins → ℂ} (hG : Measurable G) (hb : ∃ M : ℝ, ∀ σ, ‖G σ‖ ≤ M) :
    ∃ g : Spins → ℂ, Measurable[spinsOn A] g ∧ (∃ M : ℝ, ∀ σ, ‖g σ‖ ≤ M) ∧ ∀ t, MeasurableSet[spinsOn A] t → ∫ σ in t, G σ ∂(S.μ k) = ∫ σ in t, g σ ∂(S.μ k) := by
  classical
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM fun _ => true)
  have hle := spins_le A
  have hGi : Integrable G (S.μ k) := (integrable_const M).mono' hG.aestronglyMeasurable (Eventually.of_forall fun σ => hM σ)
  set h : Spins → ℂ := (S.μ k)[G|spinsOn A] with hh
  have hhm : StronglyMeasurable[spinsOn A] h := stronglyMeasurable_condExp
  have hre : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) → ∀ᵐ σ ∂(S.μ k), |L (h σ)| ≤ M := fun L hL => by
    have h1 := ContinuousLinearMap.comp_condExp_comm (m := spinsOn A) hGi L
    have h2 : ∀ᵐ σ ∂(S.μ k), |((S.μ k)[L ∘ G|spinsOn A]) σ| ≤ (⟨M, hM0⟩ : NNReal) :=
      ae_bdd_condExp_of_ae_bdd (R := ⟨M, hM0⟩) (Eventually.of_forall fun σ => (hL _).trans (hM σ))
    filter_upwards [h1, h2] with σ a1 a2
    have a3 : L (h σ) = ((S.μ k)[L ∘ G|spinsOn A]) σ := a1
    rw [a3]; exact a2
  have hbd : ∀ᵐ σ ∂(S.μ k), ‖h σ‖ ≤ 2 * M := by
    filter_upwards [hre Complex.reCLM Complex.abs_re_le_norm, hre Complex.imCLM Complex.abs_im_le_norm] with σ a1 a2
    have a3 := Complex.norm_le_abs_re_add_abs_im (h σ)
    have a4 : |(h σ).re| ≤ M := a1
    have a5 : |(h σ).im| ≤ M := a2
    linarith
  let s : Set Spins := {σ | ‖h σ‖ ≤ 2 * M}
  have hs : MeasurableSet[spinsOn A] s := hhm.norm.measurable measurableSet_Iic
  refine ⟨s.indicator h, hhm.measurable.indicator hs, ⟨2 * M, fun σ => ?_⟩, fun t ht => ?_⟩
  · by_cases hσ : σ ∈ s
    · rw [Set.indicator_of_mem hσ]; exact hσ
    · rw [Set.indicator_of_notMem hσ, norm_zero]; positivity
  · rw [← setIntegral_condExp hle hGi ht]
    refine setIntegral_congr_ae (hle _ ht) ?_
    filter_upwards [hbd] with σ a1 _
    exact (Set.indicator_of_mem (show σ ∈ s from a1) h).symm

/-- **The conditional mean of a product** is the product of the conditional means. -/
lemma EB_prodF_reg (D : ι → Set Plane) {G g : ι → Spins → ℂ} (hG : ∀ i, Measurable (G i)) (hGb : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) (hg : ∀ i, Measurable[spinsOn (rowOn (S.R k) (D i))] (g i))
    (hgb : ∀ i, ∃ M : ℝ, ∀ σ, ‖g i σ‖ ≤ M) (h : ∀ i t, MeasurableSet[spinsOn (rowOn (S.R k) (D i))] t → ∫ σ in t, G i σ ∂(S.μ k) = ∫ σ in t, g i σ ∂(S.μ k)) :
    S.EB k (prodReg D) (vec S k (prodF G)) = vec S k (prodF g) := by
  classical
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).mono (spins_le _) le_rfl
  have hX := memLp_of_bdd (S := S) (k := k) (prodF_measurable hG) (prodF_bdd hGb)
  have hY := memLp_of_bdd (S := S) (k := k) (prodF_measurable hgm) (prodF_bdd hgb)
  have hXi : Integrable (prodF G) (S.lawN ι k) := hX.integrable one_le_two
  have hYi : Integrable (prodF g) (S.lawN ι k) := hY.integrable one_le_two
  have hle := copyAlg_le (onRow (S.R k) (prodReg D))
  have hm := copyAlg_prodReg (S.R k) D
  have hset : ∀ s, MeasurableSet[copyAlg (onRow (S.R k) (prodReg D))] s → ∫ σ in s, prodF g σ ∂(S.lawN ι k) = ∫ σ in s, prodF G σ ∂(S.lawN ι k) := by
    have hbox : ∀ t : ι → Set Spins, (∀ i, MeasurableSet[spinsOn (rowOn (S.R k) (D i))] (t i)) →
        ∫ σ in Set.univ.pi t, prodF g σ ∂(S.lawN ι k) = ∫ σ in Set.univ.pi t, prodF G σ ∂(S.lawN ι k) := by
      intro t ht
      have ht' : ∀ i, MeasurableSet (t i) := fun i => spins_le _ _ (ht i)
      have hb : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht'
      have e : ∀ F : ι → Spins → ℂ, Set.indicator (Set.univ.pi t) (prodF F) = prodF fun i => Set.indicator (t i) (F i) := by
        intro F
        funext σ
        by_cases hσ : σ ∈ Set.univ.pi t
        · rw [Set.indicator_of_mem hσ]
          exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hσ i trivial) _).symm
        · rw [Set.indicator_of_notMem hσ]
          simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hσ
          obtain ⟨i, hi⟩ := hσ
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      rw [← integral_indicator hb, ← integral_indicator hb, e, e, integral_prodF, integral_prodF]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [integral_indicator (ht' i), integral_indicator (ht' i)]
      exact (h i _ (ht i)).symm
    rw [hm]
    have hle' : (@MeasurableSpace.pi ι (fun _ => Spins) fun i => spinsOn (rowOn (S.R k) (D i))) ≤ (inferInstance : MeasurableSpace (ι → Spins)) := hm ▸ hle
    refine MeasurableSpace.induction_on_inter (m := @MeasurableSpace.pi ι (fun _ => Spins) fun i => spinsOn (rowOn (S.R k) (D i)))
      (C := fun s _ => ∫ σ in s, prodF g σ ∂(S.lawN ι k) = ∫ σ in s, prodF G σ ∂(S.lawN ι k))
      (@generateFrom_pi ι (fun _ => Spins) _ fun i => spinsOn (rowOn (S.R k) (D i))).symm (@isPiSystem_pi ι (fun _ => Spins) fun i => spinsOn (rowOn (S.R k) (D i))) ?_ ?_ ?_ ?_
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      exact hbox t fun i => ht i trivial
    · intro t ht iht
      have h1 := integral_add_compl (hle' _ ht) hYi
      have h2 := integral_add_compl (hle' _ ht) hXi
      have h3 := hbox (fun _ => Set.univ) fun _ => MeasurableSet.univ
      rw [Set.pi_univ, Measure.restrict_univ] at h3
      rw [iht] at h1
      have : (∫ σ in t, prodF G σ ∂(S.lawN ι k)) + ∫ σ in tᶜ, prodF g σ ∂(S.lawN ι k) = (∫ σ in t, prodF G σ ∂(S.lawN ι k)) + ∫ σ in tᶜ, prodF G σ ∂(S.lawN ι k) := by
        rw [h1, h2, h3]
      exact add_left_cancel this
    · intro f hd hf ihf
      rw [integral_iUnion (fun i => hle' _ (hf i)) hd hYi.integrableOn, integral_iUnion (fun i => hle' _ (hf i)) hd hXi.integrableOn]
      exact tsum_congr ihf
  have hYm : Measurable[copyAlg (onRow (S.R k) (prodReg D))] (prodF g) := by
    rw [hm]
    refine @Finset.measurable_prod _ _ _ _ _ _ (_) _ _ fun i _ => ?_
    exact (hg i).comp (@measurable_pi_apply ι (fun _ => Spins) (fun i => spinsOn (rowOn (S.R k) (D i))) i)
  have h1 := ae_eq_condExp_of_forall_setIntegral_eq hle hXi (fun s _ _ => hYi.integrableOn) (fun s hs _ => hset s hs) hYm.stronglyMeasurable.aestronglyMeasurable
  refine Lp.ext ?_
  have h2 : S.EB k (prodReg D) (vec S k (prodF G)) =ᵐ[S.lawN ι k] (S.lawN ι k)[prodF G | copyAlg (onRow (S.R k) (prodReg D))] := by
    rw [vec_of hX]
    exact MemLp.condExpL2_ae_eq_condExp (𝕜 := ℂ) hle hX
  exact h2.trans (h1.symm.trans (coe_vec hY).symm)

/-- The part of a product in a product of regions has the product of the norms. -/
lemma norm_EB_prodF (D : ι → Set Plane) {G : ι → Spins → ℂ} (hG : ∀ i, Measurable (G i)) (hGb : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) :
    ‖S.EB k (prodReg D) (vec S k (prodF G))‖ = ∏ i, ‖S.EB k (prodReg fun _ : Unit => D i) (vec S k (prodF fun _ : Unit => G i))‖ := by
  choose g hg hgb h using fun i => exists_mean (S := S) (k := k) (rowOn (S.R k) (D i)) (hG i) (hGb i)
  have hn : ∀ {κ : Type} [Fintype κ] (u : κ → Spins → ℂ), (∀ i, Measurable (u i)) → (∀ i, ∃ M : ℝ, ∀ σ, ‖u i σ‖ ≤ M) →
      ‖vec S k (prodF u)‖ ^ 2 = ∏ i, ∫ σ, ‖u i σ‖ ^ 2 ∂(S.μ k) := fun {κ} _ u hu hb => by
    rw [norm_vec_sq (memLp_of_bdd (prodF_measurable hu) (prodF_bdd hb))]
    have h1 : ∀ σ : κ → Spins, ‖prodF u σ‖ ^ 2 = ∏ i, ‖u i (σ i)‖ ^ 2 := fun σ => by rw [prodF, norm_prod, Finset.prod_pow]
    simp only [h1]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : κ => Spins) (fun i σ => ‖u i σ‖ ^ 2) (μ := fun _ => S.μ k)
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).mono (spins_le _) le_rfl
  rw [EB_prodF_reg D hG hGb hg hgb h]
  have h2 : ∀ i, S.EB k (prodReg fun _ : Unit => D i) (vec S k (prodF fun _ : Unit => G i)) = vec S k (prodF fun _ : Unit => g i) := fun i =>
    EB_prodF_reg (fun _ : Unit => D i) (fun _ => hG i) (fun _ => hGb i) (fun _ => hg i) (fun _ => hgb i) fun _ => h i
  simp only [h2]
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).1 ?_
  rw [hn g hgm hgb, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hn (fun _ : Unit => g i) (fun _ => hgm i) fun _ => hgb i, Fintype.prod_unique]

variable {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

lemma emb_tp_vecOf (A : ι → LocalFunctional) : Em.emb ι (HT.tp fun i => T.vecOf (A i)) = Ultra.mk ω ((cop A).rowVec S) :=
  Em.emb_product ι (cop A) _ A rfl fun k σ => congrFun (cop_onLattice A k) σ

lemma dense_vecOf (T : ScalingLimit S) : DenseRange T.vecOf := by
  intro v
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := exists_localFunctional (T := T) v (half_pos hε)
  exact ⟨_, ⟨A, rfl⟩, by rw [dist_eq_norm]; linarith⟩

/-- The conditional mean for a region, of the conditional mean given the whole row. -/
lemma EB_rowVec_cop (E : Set (ι × Plane)) (B : ι → LocalFunctional) (k : ℕ) : S.EB k E ((cop B).rowVec S k) = S.EB k E (vec S k (prodF fun i => locF S (B i) k)) := by
  have h1 := (EB_comp_of_subset S k E Set.univ (Set.subset_univ _)).1
  have h2 := congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L (vec S k (prodF fun i => locF S (B i) k))) h1
  rw [cop_rowVec]
  exact h2

lemma tendsto_EB_cop (E : Set (ι × Plane)) (B : ι → LocalFunctional) :
    Tendsto (fun k => ‖S.EB k E (vec S k (prodF fun i => locF S (B i) k))‖) (ω : Filter ℕ) (nhds ‖S.KE ω E (Em.emb ι (HT.tp fun i => T.vecOf (B i)))‖) := by
  have hb := rowVec_bdd (S := S) (cop B)
  have hoB : Ultra.OpBdd fun k => S.EB (ι := ι) k E := VelMain.opBdd_EB E
  have h1 : S.KE ω E (Em.emb ι (HT.tp fun i => T.vecOf (B i))) = Ultra.mk ω fun k => S.EB k E ((cop B).rowVec S k) := by
    rw [emb_tp_vecOf]
    exact Ultra.map_mk _ hoB _ hb
  have h2 := Ultra.norm_mk (ω := ω) _ (hoB.apply hb)
  rw [← h1] at h2
  exact h2.congr fun k => by rw [EB_rowVec_cop]

/-- **The part of a tensor product in a product of regions** has the product of the norms. -/
theorem norm_KE_tp (hω : (ω : Filter ℕ) ≤ atTop) (D : ι → Set Plane) (x : ι → T.H) :
    ‖S.KE ω (prodReg D) (Em.emb ι (HT.tp x))‖ = ∏ i, ‖S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖ := by
  have hd : DenseRange (Pi.map fun _ : ι => T.vecOf) := DenseRange.piMap fun _ => dense_vecOf T
  have h1 : Continuous fun x : ι → T.H => ‖S.KE ω (prodReg D) (Em.emb ι (HT.tp x))‖ :=
    ((S.KE ω (prodReg D)).continuous.comp ((Em.emb ι).continuous.comp HT.continuous_tp)).norm
  have h2 : Continuous fun x : ι → T.H => ∏ i, ‖S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖ :=
    continuous_finset_prod _ fun i _ => ((S.KE ω _).continuous.comp ((Em.emb Unit).continuous.comp ((up T).continuous.comp (continuous_apply i)))).norm
  refine congrFun (Continuous.ext_on hd h1 h2 ?_) x
  rintro _ ⟨A, rfl⟩
  have h3 := tendsto_EB_cop Em (prodReg D) A
  have h4 : Tendsto (fun k => ∏ i, ‖S.EB k (prodReg fun _ : Unit => D i) (vec S k (prodF fun _ : Unit => locF S (A i) k))‖) (ω : Filter ℕ)
      (nhds (∏ i, ‖S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (HT.tp fun _ : Unit => T.vecOf (A i)))‖)) :=
    tendsto_finset_prod _ fun i _ => tendsto_EB_cop Em (prodReg fun _ : Unit => D i) fun _ => A i
  have h5 : ∀ᶠ k in (ω : Filter ℕ), ‖S.EB k (prodReg D) (vec S k (prodF fun i => locF S (A i) k))‖ = ∏ i, ‖S.EB k (prodReg fun _ : Unit => D i) (vec S k (prodF fun _ : Unit => locF S (A i) k))‖ := by
    filter_upwards [hω (T.R_tendsto.eventually_ge_atTop 1)] with k hR
    exact norm_EB_prodF D (fun i => (locF_future (A i) hR).measurable) fun i => (locF_future (A i) hR).bdd
  have h6 := tendsto_nhds_unique (h3.congr' h5) h4
  change ‖S.KE ω (prodReg D) (Em.emb ι (HT.tp fun i => T.vecOf (A i)))‖ = ∏ i, ‖S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (T.vecOf (A i))))‖
  rw [h6]
  exact Finset.prod_congr rfl fun i _ => by rw [up_eq]

/-- Pythagoras for a conditional expectation. -/
lemma sub_KE_sq (B : Set (ι × Plane)) (v : S.KK ω ι) : ‖v - S.KE ω B v‖ ^ 2 = ‖v‖ ^ 2 - ‖S.KE ω B v‖ ^ 2 := by
  have h1 : ∀ u : S.KK ω ι, ⟪S.KE ω B u, u - S.KE ω B u⟫_ℂ = 0 := by
    refine Ultra.induction_mk (isClosed_eq (by fun_prop) continuous_const) fun x hx => ?_
    have hoB := VelMain.opBdd_EB (S := S) (ι := ι) B
    rw [ScalingSequence.KE, Ultra.map_mk _ hoB _ hx, ← Ultra.mk_sub _ _ hx (hoB.apply hx)]
    refine tendsto_nhds_unique (Ultra.inner_mk _ _ (hoB.apply hx) (hx.sub (hoB.apply hx))) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    have h2 := EB_isSelfAdjoint S k B
    have h3 : S.EB k B (S.EB k B (x k)) = S.EB k B (x k) := congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L (x k)) (EB_comp_of_subset S k B B subset_rfl).1
    symm
    refine (h2.isSymmetric (x k) (x k - S.EB k B (x k))).trans ?_
    change ⟪x k, S.EB k B (x k - S.EB k B (x k))⟫_ℂ = 0
    rw [map_sub, h3, sub_self, inner_zero_right]
  have h2 := @norm_add_sq ℂ _ _ _ _ (S.KE ω B v) (v - S.KE ω B v)
  rw [h1, add_sub_cancel] at h2
  simp only [map_zero, mul_zero, add_zero] at h2
  linarith

/-- An elementary inequality for products. -/
lemma prod_sub_prod_le {M : ℝ} (hM : 1 ≤ M) (a e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (hea : ∀ i, e i ≤ a i) (ha : ∀ i, a i ≤ M) :
    ∏ i, a i - ∏ i, e i ≤ M ^ Fintype.card ι * ∑ i, (a i - e i) := by
  classical
  have key : ∀ s : Finset ι, ∏ i ∈ s, a i - ∏ i ∈ s, e i ≤ M ^ s.card * ∑ i ∈ s, (a i - e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have h0 : 0 ≤ a i := (he i).trans (hea i)
      have h1 : 0 ≤ ∏ j ∈ s, e j := Finset.prod_nonneg fun j _ => he j
      have h2 : ∏ j ∈ s, e j ≤ M ^ s.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun j _ => he j) fun j _ => (hea j).trans (ha j)
      have h3 : 0 ≤ ∑ j ∈ s, (a j - e j) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hea j)
      have h4 : 0 ≤ M ^ s.card := by positivity
      have h5 : 0 ≤ a i - e i := sub_nonneg.2 (hea i)
      calc a i * ∏ j ∈ s, a j - e i * ∏ j ∈ s, e j = a i * (∏ j ∈ s, a j - ∏ j ∈ s, e j) + (a i - e i) * ∏ j ∈ s, e j := by ring
        _ ≤ M * (M ^ s.card * ∑ j ∈ s, (a j - e j)) + (a i - e i) * M ^ s.card := by
            refine add_le_add ((mul_le_mul_of_nonneg_left ih h0).trans (mul_le_mul_of_nonneg_right (ha i) (by positivity))) (mul_le_mul_of_nonneg_left h2 h5)
        _ ≤ M * (M ^ s.card * ∑ j ∈ s, (a j - e j)) + (a i - e i) * (M ^ s.card * M) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h4 hM) h5)
        _ = _ := by rw [pow_succ]; ring
  exact key Finset.univ

/-- **The part of a tensor product outside of a product of regions** is small if this is so in every factor. -/
theorem tail_tp (hω : (ω : Filter ℕ) ≤ atTop) (D : ι → Set Plane) (x : ι → T.H) {M δ : ℝ} (hM : 1 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ i, ‖Em.emb Unit (up T (x i)) - S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖ ≤ δ) :
    ‖Em.emb ι (HT.tp x) - S.KE ω (prodReg D) (Em.emb ι (HT.tp x))‖ ≤ (M ^ Fintype.card ι * (Fintype.card ι + 1)) * δ := by
  set n := Fintype.card ι
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [sub_KE_sq, norm_KE_tp Em hω, LinearIsometry.norm_map, HT.norm_tp, ← Finset.prod_pow, ← Finset.prod_pow]
  have h1 : ∀ i, ‖S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖ ^ 2 = ‖x i‖ ^ 2 - ‖Em.emb Unit (up T (x i)) - S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖ ^ 2 := fun i => by
    rw [sub_KE_sq, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]; ring
  have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
  refine (prod_sub_prod_le hM2 _ _ (fun i => sq_nonneg _) (fun i => by rw [h1]; linarith [sq_nonneg ‖Em.emb Unit (up T (x i)) - S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖])
    fun i => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans ?_
  have h2 : ∑ i, (‖x i‖ ^ 2 - ‖S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖ ^ 2) ≤ n * δ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (δ ^ 2) fun i _ => ?_).trans (by rw [Finset.card_univ, nsmul_eq_mul])
    rw [h1, sub_sub_cancel]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  calc (M ^ 2) ^ n * ∑ i, (‖x i‖ ^ 2 - ‖S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (x i)))‖ ^ 2) ≤ (M ^ 2) ^ n * (n * δ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (M ^ 2) ^ n * (((n : ℝ) + 1) ^ 2 * δ ^ 2) := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring

end IsingCompleteness.VelMain
