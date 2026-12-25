-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersSpec

/-!
# Several copies in the ultraproduct

The conditional expectations for sets of copies commute with all others. Functions of the energy are local, and they commute with the product maps up to small errors.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Sets of copies on the lattice -/

section lattice
variable (S : ScalingSequence) {ι : Type} [Fintype ι] (k : ℕ)

/-- The sites of the copies `J`. -/
def cps (J : Set ι) : Set (ι × Site) := {z | z.1 ∈ J}

/-- The points of the copies `J`. -/
def cpl (J : Set ι) : Set (ι × Plane) := {z | z.1 ∈ J}

omit [Fintype ι] in
lemma copyAlg_cps_le (J : Set ι) : copyAlg (cps J) ≤ ⨆ i ∈ J, MeasurableSpace.comap (fun σ : ι → Spins => σ i) inferInstance := by
  refine iSup₂_le fun z hz => ?_
  refine le_iSup₂_of_le z.1 hz ?_
  rw [show (fun σ : ι → Spins => σ z.1 z.2) = (fun τ : Spins => τ z.2) ∘ fun σ : ι → Spins => σ z.1 from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le (measurable_pi_apply z.2))

/-- Disjoint sets of copies are independent. -/
lemma indep_copies {J J' : Set ι} (h : Disjoint J J') : ProbabilityTheory.Indep (copyAlg (cps J)) (copyAlg (cps J')) (S.lawN ι k) := by
  have h1 : ProbabilityTheory.iIndepFun (fun (i : ι) (σ : ι → Spins) => σ i) (S.lawN ι k) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => S.μ k) (X := fun _ (σ : Spins) => σ) fun _ => aemeasurable_id
  have h2 := ProbabilityTheory.indep_iSup_of_disjoint (m := fun i : ι => MeasurableSpace.comap (fun σ : ι → Spins => σ i) inferInstance)
    (fun i => (measurable_pi_apply i).comap_le) h1.iIndep h
  exact ProbabilityTheory.indep_of_indep_of_le_left (ProbabilityTheory.indep_of_indep_of_le_right h2 (copyAlg_cps_le J')) (copyAlg_cps_le J)

/-- The integral of a function of the copies `J` over an event of the other copies. -/
lemma setIntegral_copies {J J' : Set ι} (h : Disjoint J J') {u : (ι → Spins) → ℂ} (hu : AEStronglyMeasurable[copyAlg (cps J)] u (S.lawN ι k)) (hi : Integrable u (S.lawN ι k))
    {s : Set (ι → Spins)} (hs : MeasurableSet[copyAlg (cps J')] s) :
    ∫ σ in s, u σ ∂(S.lawN ι k) = ((S.lawN ι k).real s : ℂ) * ∫ σ, u σ ∂(S.lawN ι k) := by
  obtain ⟨w, hw, huw⟩ := hu
  have hle := copyAlg_le (cps J)
  have hle' := copyAlg_le (cps J')
  have hwi : Integrable w (S.lawN ι k) := hi.congr huw
  have h1 := condExp_indep_eq hle hle' hw (indep_copies S k h)
  have h2 := setIntegral_condExp hle' hwi hs
  rw [setIntegral_congr_ae (g := w) (hle' _ hs) (huw.mono fun σ hσ _ => hσ), ← h2, setIntegral_congr_ae (g := fun _ => ∫ σ, w σ ∂(S.lawN ι k)) (hle' _ hs) (h1.mono fun σ hσ _ => hσ),
    setIntegral_const, integral_congr_ae huw, Complex.real_smul]

open RowsAux Clus in
/-- **The conditional expectations for a set of copies commute with all others.** -/
lemma SE_copies (W : Set (ι × Site)) (J : Set ι) (f : S.L2 ι k) : SE S k W (SE S k (cps J) f) = SE S k (W ∩ cps J) f := by
  classical
  set g := SE S k (cps J) f with hg
  have hgJ : SE S k (cps J) g = g := SE_idem S k _ f
  have hv : SE S k (W ∩ cps J) f = SE S k (W ∩ cps J) g := (SE_mono' S k Set.inter_subset_right f).symm
  rw [hv]
  set v := SE S k (W ∩ cps J) g with hvd
  have hvJ : SE S k (cps J) v = v := SE_mono S k Set.inter_subset_right g
  refine cE_unique (copyAlg_le W) (lpMeas_mono (RowsAux.copyAlg_mono Set.inter_subset_left) (cE_mem (copyAlg_le (W ∩ cps J)) g)) fun w hw => ?_
  refine pats_induction (S.lawN ι k) (p := fun w => ⟪g - v, w⟫_ℂ = 0) (isClosed_eq (by fun_prop) continuous_const) (inner_zero_right _)
    (fun a b ha hb => by rw [inner_add_right, ha, hb, add_zero]) (fun c a ha => by rw [inner_smul_right, ha, mul_zero]) (fun F hF η => ?_) hw
  have hu : SE S k (cps J) (g - v) = g - v := by rw [_root_.map_sub, hgJ, hvJ]
  have hum := (SE_eq_self_iff S k _ _).1 hu
  have hui : Integrable (g - v : S.L2 ι k) (S.lawN ι k) := (Lp.memLp (g - v)).integrable one_le_two
  set F₁ := F.filter fun z => z.1 ∈ J with hF₁
  set F₂ := F.filter fun z => z.1 ∉ J with hF₂
  have hpat : pat F η = pat F₁ η ∩ pat F₂ η := by
    ext σ
    constructor
    · exact fun h => ⟨fun z hz => h z (Finset.mem_filter.1 hz).1, fun z hz => h z (Finset.mem_filter.1 hz).1⟩
    · rintro ⟨h1, h2⟩ z hz
      by_cases hJ : z.1 ∈ J
      · exact h1 z (Finset.mem_filter.2 ⟨hz, hJ⟩)
      · exact h2 z (Finset.mem_filter.2 ⟨hz, hJ⟩)
  have m1 : MeasurableSet[copyAlg (cps J)] (pat F₁ η) := measurableSet_pat_copy _ F₁ (fun z hz => (Finset.mem_filter.1 hz).2) η
  have m2 : MeasurableSet[copyAlg (cps Jᶜ)] (pat F₂ η) := measurableSet_pat_copy _ F₂ (fun z hz => (Finset.mem_filter.1 hz).2) η
  have m1' : MeasurableSet (pat F₁ η) := measurableSet_pat F₁ η
  have m2' : MeasurableSet (pat F₂ η) := measurableSet_pat F₂ η
  -- the part in the copies `J`
  have h0 : ∫ σ in pat F₁ η, (g - v : S.L2 ι k) σ ∂(S.lawN ι k) = 0 := by
    rw [← inner_pv_left]
    have hp : SE S k (W ∩ cps J) (pv (S.lawN ι k) F₁ η) = pv (S.lawN ι k) F₁ η :=
      (cE_eq_iff (copyAlg_le (W ∩ cps J)) _).2 (pv_mem _ (A := W ∩ cps J) (fun z hz => ⟨hF (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1), (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2⟩) η)
    rw [← hp, SE_inner, _root_.map_sub, hvd, SE_idem, sub_self, inner_zero_right]
  have h3 : ⟪pv (S.lawN ι k) F η, g - v⟫_ℂ = 0 := by
    rw [inner_pv_left, hpat, Set.inter_comm, ← setIntegral_indicator m1', setIntegral_copies S k (J := J) (J' := Jᶜ) disjoint_compl_right ?_ (hui.indicator m1') m2,
      integral_indicator m1', h0, mul_zero]
    obtain ⟨w, hw, huw⟩ := hum
    refine ⟨(pat F₁ η).indicator w, hw.indicator m1, ?_⟩
    filter_upwards [huw] with σ hσ
    by_cases hs : σ ∈ pat F₁ η
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, hσ]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
  rw [← inner_conj_symm, h3, map_zero]

omit [Fintype ι] in
lemma onRow_cpl (R : ℕ) (J : Set ι) (B : Set (ι × Plane)) : onRow R B ∩ cps J = onRow R (B ∩ cpl J) := by
  ext z; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- The conditional expectations for a set of copies commute with all others. -/
lemma EB_copies (B : Set (ι × Plane)) (J : Set ι) (f : S.L2 ι k) :
    S.EB k B (S.EB k (cpl J) f) = S.EB k (B ∩ cpl J) f ∧ S.EB k (cpl J) (S.EB k B f) = S.EB k (B ∩ cpl J) f := by
  have h1 : ∀ B : Set (ι × Plane), ∀ f : S.L2 ι k, S.EB k B (S.EB k (cpl J) f) = S.EB k (B ∩ cpl J) f := by
    intro B f
    have e : (cpl J : Set (ι × Plane)) = Set.univ ∩ cpl J := (Set.univ_inter _).symm
    have e2 : S.EB k (cpl J) f = Clus.SE S k (cps J) (S.EB k Set.univ f) := by
      refine ext_inner_right ℂ fun w => ?_
      rw [Clus.SE_inner, Clus.EB_inner, Clus.EB_inner, Clus.EB_eq S k Set.univ, SE_copies, onRow_cpl, ← e]
      rfl
    rw [e2, Clus.EB_eq, SE_copies, onRow_cpl, ← Clus.EB_eq, Clus.EB_mono' S k (Set.subset_univ _)]
  refine ⟨h1 B f, ext_inner_right ℂ fun w => ?_⟩
  rw [Clus.EB_inner, Clus.EB_inner, h1, Clus.EB_inner]

end lattice

/-! ### Functions of the energy on the ultraproduct -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-- `e^{-H}` with the total energy. -/
noncomputable def KS (S : ScalingSequence) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι] : S.KK ω ι →L[ℂ] S.KK ω ι := S.Kheat ω fun _ : ι => 1

lemma KS_eq (ι : Type) [Fintype ι] : KS S ω ι = Ultra.map ω fun k => S.step1 ι k := by
  unfold KS ScalingSequence.Kheat ScalingSequence.step1
  congr 1; funext k; congr 1; funext _; simp

lemma opBdd_step (hIn : LatticeInputs T) (ι : Type) [Fintype ι] : Ultra.OpBdd fun k => S.step1 ι k := by
  obtain ⟨k₀, h⟩ := row_facts T hIn
  exact Fib.opBdd_of_ev (C := 1) (k₀ := k₀) fun k hk => (h k hk ι).heat_norm _

/-- Functions of the energy are the ultraproducts of the functions of the energies of the rows. -/
lemma funOf_KS (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι], IsSelfAdjoint (KS S ω ι) ∧ (Ultra.OpBdd fun k => funOf F (S.step1 ι k)) ∧ funOf F (KS S ω ι) = (Ultra.map ω fun k => funOf F (S.step1 ι k)) ∧
      ‖funOf F (KS S ω ι)‖ ≤ D := by
  classical
  obtain ⟨k₀, h⟩ := row_facts T hIn
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le (ofEnergy F) hF 1
  refine ⟨max D 0, le_max_right _ _, fun ι _ => ?_⟩
  let A : ∀ k, S.L2 ι k →L[ℂ] S.L2 ι k := fun k => if k₀ ≤ k then S.step1 ι k else 0
  have hAk : ∀ k ≥ k₀, A k = S.step1 ι k := fun k hk => ite_eq_left hk
  have hA1 : ∀ k, ‖A k‖ ≤ 1 := fun k => by
    by_cases hk : k₀ ≤ k
    · rw [hAk k hk]; exact (h k hk ι).heat_norm _
    · have : A k = 0 := ite_eq_right hk
      rw [this, norm_zero]; exact zero_le_one
  have hAs : ∀ k, IsSelfAdjoint (A k) := fun k => by
    by_cases hk : k₀ ≤ k
    · rw [hAk k hk]; exact ((h k hk ι).heat_pos _).isSelfAdjoint
    · have : A k = 0 := ite_eq_right hk
      rw [this, ContinuousLinearMap.isSelfAdjoint_iff', map_zero]
  have hAB : Ultra.OpBdd A := ⟨1, hA1⟩
  have e1 : KS S ω ι = Ultra.map ω A := by
    rw [KS_eq]; exact Fib.map_eq_of_ev hω (opBdd_step hIn ι) hAB fun k hk => (hAk k hk).symm
  have hF1 : Ultra.OpBdd fun k => funOf F (A k) := ⟨D, fun k => hD _ (A k) (hA1 k)⟩
  have hF2 : Ultra.OpBdd fun k => funOf F (S.step1 ι k) := Fib.opBdd_of_ev (C := D) (k₀ := k₀) fun k hk => by rw [← hAk k hk]; exact hD _ (A k) (hA1 k)
  have e2 : funOf F (KS S ω ι) = Ultra.map ω fun k => funOf F (A k) := by
    rw [e1]; unfold funOf; exact Ultra.map_cfc A hAB hAs 1 hA1 (ofEnergy F) hF
  refine ⟨?_, hF2, ?_, ?_⟩
  · rw [e1, ContinuousLinearMap.isSelfAdjoint_iff', Ultra.adjoint_map A hAB]
    congr 1; funext k; exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (hAs k)
  · rw [e2]
    exact Fib.map_eq_of_ev hω hF1 hF2 fun k hk => by change cfc _ (A k) = cfc _ _; rw [hAk k hk]
  · rw [e2]
    exact Ultra.norm_map_le _ hF1 _ (Eventually.of_forall fun k => (hD _ (A k) (hA1 k)).trans (le_max_left _ _))

/-- **Locality** of the functions of the energy, on the ultraproduct. -/
lemma K_fun_local (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) :
    ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)), d₀ ≤ s → Covered p A → ∀ w : S.KK ω ι,
      ‖funOf F (KS S ω ι) (S.KE ω A w) - S.KE ω (nbhd s A) (funOf F (KS S ω ι) (S.KE ω A w))‖ ≤ C * p * Real.exp (-(c * Real.sqrt s)) * ‖w‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := lem_ql_fun T hIn a b ha hab
  obtain ⟨D, -, hD⟩ := funOf_KS (ω := ω) hIn hω (Fib.gevrey_ofEnergy hF)
  refine ⟨C * Λ ^ 3, c / Real.sqrt Λ, d₀, by positivity, by positivity, fun ι _ p s A hs hA w => ?_⟩
  obtain ⟨-, hB, e1, -⟩ := hD ι
  have hid : Ultra.OpBdd fun k => (1 : S.L2 ι k →L[ℂ] S.L2 ι k) := Ultra.opBdd_id
  have h1 : (1 - S.KE ω (nbhd s A)).comp ((funOf F (KS S ω ι)).comp (S.KE ω A)) =
      Ultra.map ω fun k => (1 - S.EB k (nbhd s A)).comp ((funOf F (S.step1 ι k)).comp (S.EB k A)) := by
    rw [← Ultra.map_comp _ _ (hid.sub (LimB.opBdd_EB S _)) (hB.comp (LimB.opBdd_EB S _)), ← Ultra.map_comp _ _ hB (LimB.opBdd_EB S _), Ultra.map_sub _ _ hid (LimB.opBdd_EB S _), e1]
    have h2 : Ultra.map ω (fun k => (1 : S.L2 ι k →L[ℂ] S.L2 ι k)) = 1 := Ultra.map_id
    rw [h2]; rfl
  have h2 : ‖(1 - S.KE ω (nbhd s A)).comp ((funOf F (KS S ω ι)).comp (S.KE ω A))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) := by
    rw [h1]
    refine Ultra.norm_map_le _ ((hid.sub (LimB.opBdd_EB S _)).comp (hB.comp (LimB.opBdd_EB S _))) _ ?_
    filter_upwards [Fib.ev_of hω k₀] with k hk
    exact h k hk ι p s Λ F A hs hΛ hF hA
  have h3 := ((1 - S.KE ω (nbhd s A)).comp ((funOf F (KS S ω ι)).comp (S.KE ω A))).le_of_opNorm_le h2 w
  have h4 : c * Real.sqrt (s / Λ) = c / Real.sqrt Λ * Real.sqrt s := by rw [Real.sqrt_div' _ (by linarith)]; ring
  rw [h4] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

/-! ### Product maps on the ultraproduct -/

/-- A region on which the product map is defined, with the constants of `K_prod`. -/
structure GoodReg {ι κ : Type} (C c : ℝ) (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)) : Prop where
  cov : Covered p B
  sep : SeparatedBy β D B
  small : C * p * Real.exp (-(c * D)) ≤ 1 / 2

/-- **Product maps**: norms, conditional expectations and compositions. -/
theorem K_prod (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ d₀ ∧
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → GoodReg C c β p D B →
      (Ultra.OpBdd fun k => S.readN k β B) ∧ (Ultra.OpBdd fun k => S.readN k β (nbhd (D / 3) B)) ∧ (∀ᶠ k in (ω : Filter ℕ), S.IsReading k β B (S.readN k β B)) ∧
      ‖S.Kread ω β B‖ ≤ 2 ∧ (∀ f, S.Kread ω β B (S.KE ω B f) = S.Kread ω β B f) ∧
      ∀ (X : Set (κ × Plane)) (f : S.KK ω ι), ‖S.KE ω X (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.KE ω (liftReg β X) (S.KE ω B f))‖ ≤ C * p * Real.exp (-(c * D)) * ‖f‖ := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := Clus.prop_products' T hIn (T.m / 2) (half_pos hm) (half_lt_self hm)
  refine ⟨C, T.m / 6, d₀, hC, by positivity, hd₀, fun ι κ _ _ β p D B hD hB => ?_⟩
  have e0 : T.m / 2 * (D / 3) = T.m / 6 * D := by ring
  have h1 := fun k (hk : k ≥ k₀) => h k hk ι κ β p D B hD hB.cov hB.sep (by rw [e0]; exact hB.small)
  have b1 : Ultra.OpBdd fun k => S.readN k β B := Fib.opBdd_of_ev (C := 2) (k₀ := k₀) fun k hk => (h1 k hk).2.1
  have b2 : Ultra.OpBdd fun k => S.readN k β (nbhd (D / 3) B) := Fib.opBdd_of_ev (C := 2) (k₀ := k₀) fun k hk => (h1 k hk).2.2.2.2.2
  have r1 : ∀ᶠ k in (ω : Filter ℕ), S.IsReading k β B (S.readN k β B) := by
    filter_upwards [Fib.ev_of hω k₀] with k hk; exact (h1 k hk).1
  refine ⟨b1, b2, r1, ?_, fun f => ?_, fun X f => ?_⟩
  · refine Ultra.norm_map_le _ b1 2 ?_
    filter_upwards [Fib.ev_of hω k₀] with k hk; exact (h1 k hk).2.1
  · have : (S.Kread ω β B).comp (S.KE ω B) = S.Kread ω β B := by
      unfold ScalingSequence.Kread ScalingSequence.KE
      rw [Ultra.map_comp _ _ b1 (LimB.opBdd_EB S B)]
      exact Fib.map_eq_of_ev hω (b1.comp (LimB.opBdd_EB S B)) b1 (k₀ := k₀) fun k hk => (h1 k hk).1.1
    exact congrArg (fun A => A f) this
  · have e1 : (S.KE ω X).comp (S.Kread ω β B) - (S.Kread ω β (nbhd (D / 3) B)).comp ((S.KE ω (liftReg β X)).comp (S.KE ω B)) =
        Ultra.map ω fun k => (S.EB k X).comp (S.readN k β B) - (S.readN k β (nbhd (D / 3) B)).comp ((S.EB k (liftReg β X)).comp (S.EB k B)) := by
      unfold ScalingSequence.Kread ScalingSequence.KE
      rw [Ultra.map_comp _ _ (LimB.opBdd_EB S X) b1, Ultra.map_comp _ _ (LimB.opBdd_EB S _) (LimB.opBdd_EB S B), Ultra.map_comp _ _ b2 ((LimB.opBdd_EB S _).comp (LimB.opBdd_EB S B)),
        Ultra.map_sub _ _ ((LimB.opBdd_EB S X).comp b1) (b2.comp ((LimB.opBdd_EB S _).comp (LimB.opBdd_EB S B)))]
    have e2 : ‖(S.KE ω X).comp (S.Kread ω β B) - (S.Kread ω β (nbhd (D / 3) B)).comp ((S.KE ω (liftReg β X)).comp (S.KE ω B))‖ ≤ C * p * Real.exp (-(T.m / 6 * D)) := by
      rw [e1]
      refine Ultra.norm_map_le _ (((LimB.opBdd_EB S X).comp b1).sub (b2.comp ((LimB.opBdd_EB S _).comp (LimB.opBdd_EB S B)))) _ ?_
      filter_upwards [Fib.ev_of hω k₀] with k hk
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      have := (h1 k hk).2.2.2.2.1 X f
      rwa [e0] at this
    exact ContinuousLinearMap.le_of_opNorm_le _ e2 f

/-- Product maps can be composed. -/
lemma Kread_comp (hω : (ω : Filter ℕ) ≤ atTop) {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] {β : ι → κ} {β' : κ → κ'} {B : Set (ι × Plane)} {B' : Set (κ × Plane)} (hB : B ⊆ liftReg β B')
    (b : Ultra.OpBdd fun k => S.readN k β B) (b' : Ultra.OpBdd fun k => S.readN k β' B') (r : ∀ᶠ k in (ω : Filter ℕ), S.IsReading k β B (S.readN k β B))
    (r' : ∀ᶠ k in (ω : Filter ℕ), S.IsReading k β' B' (S.readN k β' B')) (b'' : Ultra.OpBdd fun k => S.readN k (β' ∘ β) B) (f : S.KK ω ι) :
    S.Kread ω β' B' (S.Kread ω β B f) = S.Kread ω (β' ∘ β) B f := by
  have _ := hω
  have : (S.Kread ω β' B').comp (S.Kread ω β B) = S.Kread ω (β' ∘ β) B := by
    unfold ScalingSequence.Kread
    rw [Ultra.map_comp _ _ b' b]
    refine Ultra.map_congr _ _ (b'.comp b) b'' (tendsto_const_nhds.congr' ?_)
    filter_upwards [r, r'] with k h h'
    rw [(read_comp S k β β' B B' hB h h').2, sub_self, norm_zero]
  exact congrArg (fun A => A f) this

/-- The reading of the copies in themselves is the conditional expectation. -/
lemma readN_id (k : ℕ) {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : S.IsReading k (id : ι → ι) B (S.readN k id B) ∧ S.readN k (id : ι → ι) B = S.EB k B := by
  have h : S.IsReading k (id : ι → ι) B (S.EB k B) := by
    refine ⟨(EB_comp_of_subset S k B B subset_rfl).1, fun g hg _ f hf => ?_⟩
    rw [(EB_eq_self_iff S k B f).2 ⟨g, hg, hf⟩]
    exact hf
  have e := Clus.readN_eq h
  exact ⟨by rw [e]; exact h, e⟩

/-- A product map on a smaller region. -/
lemma Kread_restrict (hω : (ω : Filter ℕ) ≤ atTop) {ι κ : Type} [Fintype ι] [Fintype κ] {β : ι → κ} {A B : Set (ι × Plane)} (hAB : A ⊆ B)
    (b : Ultra.OpBdd fun k => S.readN k β B) (r : ∀ᶠ k in (ω : Filter ℕ), S.IsReading k β B (S.readN k β B)) (b' : Ultra.OpBdd fun k => S.readN k β A) (f : S.KK ω ι) :
    S.Kread ω β B (S.KE ω A f) = S.Kread ω β A f := by
  have b0 : Ultra.OpBdd fun k => S.readN k (id : ι → ι) A := ⟨1, fun k => by change ‖S.readN k (id : ι → ι) A‖ ≤ 1; rw [(readN_id k A).2]; exact norm_EB_le S k A⟩
  have h := Kread_comp hω (β := (id : ι → ι)) (β' := β) (B := A) (B' := B) hAB b0 b (Eventually.of_forall fun k => (readN_id k A).1) r b' f
  have e : S.Kread ω (id : ι → ι) A = S.KE ω A := by
    unfold ScalingSequence.Kread ScalingSequence.KE; congr 1; funext k; exact (readN_id k A).2
  rw [e] at h
  exact h

/-- **Functions of the energy and product maps.** -/
theorem K_prod_fun (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) :
    ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → GoodReg C c β p D B → Function.Surjective β → ∀ f : S.KK ω ι,
      ‖funOf F (KS S ω κ) (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (funOf F (KS S ω ι) (S.KE ω B f))‖ ≤ C * p * Real.exp (-(c * Real.sqrt D)) * ‖f‖ := by
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, h₁⟩ := K_prod (ω := ω) hIn hω
  obtain ⟨C₂, c₂, d₂, k₂, hC₂, hc₂, h₂⟩ := prop_products_fun T hIn a b ha hab
  obtain ⟨D', -, hD'⟩ := funOf_KS (ω := ω) hIn hω (Fib.gevrey_ofEnergy hF)
  refine ⟨max C₁ (max C₂ (C₂ * Λ ^ 3)), min (min c₁ c₂) (c₂ / Real.sqrt Λ), max d₁ d₂, by positivity, by positivity, fun ι κ _ _ β p D B hD hB hβ f => ?_⟩
  set C := max C₁ (max C₂ (C₂ * Λ ^ 3)) with hC
  set c := min (min c₁ c₂) (c₂ / Real.sqrt Λ) with hc
  have hD0 : 0 ≤ D := by linarith [le_max_left d₁ d₂]
  have mono : ∀ {C' c' x : ℝ}, C' ≤ C → c ≤ c' → 0 ≤ x → C' * p * Real.exp (-(c' * x)) ≤ C * p * Real.exp (-(c * x)) := fun hC' hc' hx => by gcongr
  have g1 : GoodReg C₁ c₁ β p D B := ⟨hB.cov, hB.sep, (mono (le_max_left _ _) ((min_le_left _ _).trans (min_le_left _ _)) hD0).trans hB.small⟩
  have g2 : C₂ * p * Real.exp (-(c₂ * D)) ≤ 1 := ((mono ((le_max_left _ _).trans (le_max_right _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hD0).trans hB.small).trans (by norm_num)
  obtain ⟨b1, b2, r1, -, -, -⟩ := h₁ ι κ β p D B ((le_max_left _ _).trans hD) g1
  obtain ⟨-, bκ, eκ, -⟩ := hD' κ
  obtain ⟨-, bι, eι, -⟩ := hD' ι
  have e1 : (funOf F (KS S ω κ)).comp (S.Kread ω β B) - (S.Kread ω β (nbhd (D / 3) B)).comp ((funOf F (KS S ω ι)).comp (S.KE ω B)) =
      Ultra.map ω fun k => (funOf F (S.step1 κ k)).comp (S.readN k β B) - (S.readN k β (nbhd (D / 3) B)).comp ((funOf F (S.step1 ι k)).comp (S.EB k B)) := by
    rw [eκ, eι]
    unfold ScalingSequence.Kread ScalingSequence.KE
    rw [Ultra.map_comp _ _ bκ b1, Ultra.map_comp _ _ bι (LimB.opBdd_EB S B), Ultra.map_comp _ _ b2 (bι.comp (LimB.opBdd_EB S B)), Ultra.map_sub _ _ (bκ.comp b1) (b2.comp (bι.comp (LimB.opBdd_EB S B)))]
  have e2 : ‖(funOf F (KS S ω κ)).comp (S.Kread ω β B) - (S.Kread ω β (nbhd (D / 3) B)).comp ((funOf F (KS S ω ι)).comp (S.KE ω B))‖ ≤ C * p * Real.exp (-(c * Real.sqrt D)) := by
    rw [e1]
    refine Ultra.norm_map_le _ ((bκ.comp b1).sub (b2.comp (bι.comp (LimB.opBdd_EB S B)))) _ ?_
    filter_upwards [Fib.ev_of hω k₂] with k hk
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have h3 := h₂ k hk ι κ β p D Λ F B ((le_max_right _ _).trans hD) hΛ hF hB.cov hB.sep g2 hβ f
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h4 : c₂ * Real.sqrt (D / Λ) = c₂ / Real.sqrt Λ * Real.sqrt D := by rw [Real.sqrt_div' _ (by linarith)]; ring
    rw [h4]
    calc C₂ * p * Λ ^ 3 * Real.exp (-(c₂ / Real.sqrt Λ * Real.sqrt D)) = C₂ * Λ ^ 3 * p * Real.exp (-(c₂ / Real.sqrt Λ * Real.sqrt D)) := by ring
      _ ≤ _ := mono ((le_max_right _ _).trans (le_max_right _ _)) (min_le_right _ _) (Real.sqrt_nonneg _)
  exact ContinuousLinearMap.le_of_opNorm_le _ e2 f

end

end IsingCompleteness.Spc
