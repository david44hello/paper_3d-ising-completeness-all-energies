-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionParts

/-!
# Copies in another order, and the dynamics of some of the copies
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

/-! ### Some of the copies, at all times -/

/-- All sites of the copies in `K`. -/
def copyS {ι : Type} (K : Set ι) : Set (ι × Site) := {z | z.1 ∈ K}

section
variable (S : ScalingSequence) {ι : Type} [Fintype ι] (k : ℕ)

open Classical in
theorem cE_copy_pv (K : Set ι) (F : Finset (ι × Site)) (η : ι → Spins) :
    ∃ c : ℂ, cE (S.lawN ι k) (copyAlg_le (copyS K)) (pv (S.lawN ι k) F η) = c • pv (S.lawN ι k) (F.filter fun z => z.1 ∈ K) η := by
  refine ⟨((∏ i, if i ∈ K then 1 else (S.μ k).real {σ | AgreeOn (slice i F) (η i) σ} : ℝ) : ℂ), ?_⟩
  set c : ℝ := ∏ i, if i ∈ K then 1 else (S.μ k).real {σ | AgreeOn (slice i F) (η i) σ} with hc
  refine cE_unique _ (Submodule.smul_mem _ _ (pv_mem _ ?_ η)) ?_
  · intro z hz
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
  · intro w hw
    refine pats_induction (p := fun w => ⟪pv (S.lawN ι k) F η - (c : ℂ) • pv (S.lawN ι k) (F.filter fun z => z.1 ∈ K) η, w⟫_ℂ = 0) (S.lawN ι k) ?_ ?_ ?_ ?_ ?_ hw
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact inner_zero_right _
    · intro f g hf hg
      rw [inner_add_right, hf, hg, add_zero]
    · intro a f hf
      rw [inner_smul_right, hf, mul_zero]
    · intro G hG ξ
      rw [inner_sub_left, inner_smul_left, inner_pv_pv, inner_pv_pv, real_pat_inter, real_pat_inter, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hc, ← Finset.prod_mul_distrib,
        Complex.ofReal_eq_zero, sub_eq_zero]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ K
      · have e : slice i (F.filter fun z => z.1 ∈ K) = slice i F := by
          ext x
          simp [mem_slice, hi]
        rw [if_pos hi, one_mul, e]
      · have e1 : slice i (F.filter fun z => z.1 ∈ K) = ∅ := by
          ext x
          simp [mem_slice, hi]
        have e2 : slice i G = ∅ := by
          ext x
          simp only [mem_slice, Finset.notMem_empty, iff_false]
          intro hx
          exact hi (hG hx)
        have e3 : ∀ ζ : Spins, {σ : Spins | AgreeOn (∅ : Finset Site) ζ σ} = Set.univ := fun ζ => by ext σ; simp [AgreeOn]
        rw [if_neg hi, e1, e2, e3, e3, Set.inter_univ, Set.inter_univ, probReal_univ, mul_one]

/-- The mean over some of the copies keeps functions of the sites `W`. -/
theorem cE_copy_range (K : Set ι) (W : Set (ι × Site)) {g : S.L2 ι k} (hg : g ∈ lpMeas ℂ ℂ (copyAlg W) 2 (S.lawN ι k)) :
    cE (S.lawN ι k) (copyAlg_le (copyS K)) g ∈ lpMeas ℂ ℂ (copyAlg (W ∩ copyS K)) 2 (S.lawN ι k) := by
  classical
  rw [← cE_eq_iff (copyAlg_le _)]
  refine pats_induction (p := fun g => cE (S.lawN ι k) (copyAlg_le (W ∩ copyS K)) (cE (S.lawN ι k) (copyAlg_le (copyS K)) g) = cE (S.lawN ι k) (copyAlg_le (copyS K)) g) (S.lawN ι k) ?_ ?_ ?_ ?_ ?_ hg
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg]
  · intro a f hf
    rw [map_smul, map_smul, hf]
  · intro F hF η
    obtain ⟨c, hc⟩ := cE_copy_pv S k K F η
    rw [hc, map_smul]
    congr 1
    refine (cE_eq_iff _ _).2 (pv_mem _ ?_ η)
    intro z hz
    have hz' := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    exact ⟨hF hz'.1, hz'.2⟩

/-- `E_W` keeps functions of the copies `K`. -/
theorem cE_copy_range' (K : Set ι) (W : Set (ι × Site)) {g : S.L2 ι k} (hg : g ∈ lpMeas ℂ ℂ (copyAlg (copyS K)) 2 (S.lawN ι k)) :
    cE (S.lawN ι k) (copyAlg_le W) g ∈ lpMeas ℂ ℂ (copyAlg (W ∩ copyS K)) 2 (S.lawN ι k) := by
  rw [← cE_eq_iff (copyAlg_le _)]
  refine ext_inner_left ℂ fun h => ?_
  have hg' := (cE_eq_iff (copyAlg_le (copyS K)) g).2 hg
  have h1 : cE (S.lawN ι k) (copyAlg_le (copyS K)) (cE (S.lawN ι k) (copyAlg_le W) h) ∈ _ := cE_copy_range S k K W (cE_mem _ h)
  have h2 := (cE_comp (copyAlg_mono (Set.inter_subset_left : W ∩ copyS K ⊆ W)) (copyAlg_le W) h).1
  have h3 := (cE_comp (copyAlg_mono (Set.inter_subset_right : W ∩ copyS K ⊆ copyS K)) (copyAlg_le (copyS K)) (cE (S.lawN ι k) (copyAlg_le W) h)).1
  have h4 : cE (S.lawN ι k) (copyAlg_le (copyS K)) (cE (S.lawN ι k) (copyAlg_le W) h) = cE (S.lawN ι k) (copyAlg_le (W ∩ copyS K)) h := by
    rw [← (cE_eq_iff (copyAlg_le (W ∩ copyS K)) _).2 h1, h3, h2]
  have h5 : ∀ x : S.L2 ι k, ⟪x, cE (S.lawN ι k) (copyAlg_le W) g⟫_ℂ = ⟪cE (S.lawN ι k) (copyAlg_le (copyS K)) (cE (S.lawN ι k) (copyAlg_le W) x), g⟫_ℂ := fun x => by
    rw [cE_inner, hg', cE_inner]
  rw [← cE_inner, h5, h5, ← h4]
  congr 1
  have h6 := (cE_comp (copyAlg_mono (Set.inter_subset_left : W ∩ copyS K ⊆ W)) (copyAlg_le W) h).2
  rw [h4, h6, ← h4]
  exact (cE_eq_iff (copyAlg_le (copyS K)) _).2 (cE_mem _ _)

theorem onRow_copy (R : ℕ) (K : Set ι) : onRow R (copyReg K) = rowS ι ∩ copyS K := by
  ext z
  rfl

/-- The dynamics keeps functions of the copies `K`. -/
theorem heatN_copy_range (K : Set ι) (s : ι → ℕ) (f : S.L2 ι k) :
    S.EB k (copyReg K) (S.heatN k s (S.EB k (copyReg K) f)) = S.heatN k s (S.EB k (copyReg K) f) := by
  have h1 : S.EB k Set.univ (S.EB k (copyReg K) f) = S.EB k (copyReg K) f :=
    congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L f) (EB_comp_of_subset S k (copyReg K) Set.univ (Set.subset_univ _)).2
  have h2 : S.compL2 k (shiftTime s) (S.EB k (copyReg K) f) ∈ lpMeas ℂ ℂ (copyAlg (copyS K)) 2 (S.lawN ι k) := by
    refine compL2_mem (mp_time S k s) (A := onRow (S.R k) (copyReg K)) ?_ (cE_mem _ f)
    rw [shiftTime_eq]
    exact comap_act_le _ fun z hz => hz.2
  have e : S.heatN k s (S.EB k (copyReg K) f) = cE (S.lawN ι k) (copyAlg_le (rowS ι)) (S.compL2 k (shiftTime s) (S.EB k (copyReg K) f)) := by
    rw [heatN_apply]
    congr 2
    exact (EB_univ _).symm.trans h1
  rw [e, EB_fix_iff, onRow_copy]
  exact cE_copy_range' S k K (rowS ι) h2

theorem heatN_copy_comm (K : Set ι) (s : ι → ℕ) (hs : (S.heatN (ι := ι) k s).IsPositive) : (S.EB k (copyReg K)).comp (S.heatN k s) = (S.heatN k s).comp (S.EB k (copyReg K)) := by
  have hP := (EB_isSelfAdjoint S k (copyReg K)).isSymmetric
  have hA := hs.isSelfAdjoint.isSymmetric
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
  simp only [ContinuousLinearMap.comp_apply]
  calc ⟪g, S.EB k (copyReg K) (S.heatN k s f)⟫_ℂ = ⟪S.EB k (copyReg K) g, S.heatN k s f⟫_ℂ := (hP g _).symm
    _ = ⟪S.heatN k s (S.EB k (copyReg K) g), f⟫_ℂ := (hA _ f).symm
    _ = ⟪S.EB k (copyReg K) (S.heatN k s (S.EB k (copyReg K) g)), f⟫_ℂ := by rw [heatN_copy_range]
    _ = ⟪S.heatN k s (S.EB k (copyReg K) g), S.EB k (copyReg K) f⟫_ℂ := hP _ f
    _ = ⟪S.EB k (copyReg K) g, S.heatN k s (S.EB k (copyReg K) f)⟫_ℂ := hA _ _
    _ = ⟪g, S.EB k (copyReg K) (S.heatN k s (S.EB k (copyReg K) f))⟫_ℂ := hP g _
    _ = _ := by rw [heatN_copy_range]

/-! ### Copies in another order -/

theorem mp_perm (π : Equiv.Perm ι) : MeasurePreserving (Clus.pull π) (S.lawN ι k) (S.lawN ι k) := ⟨Clus.measurable_pull π, Clus.map_pull_injective S k π.injective⟩

theorem comap_perm (π : Equiv.Perm ι) (W : Set (ι × Site)) : (copyAlg W).comap (Clus.pull π) = copyAlg (Clus.imgSites π W) := by
  refine le_antisymm ?_ (Clus.copyAlg_img_le π W)
  exact measurable_iff_comap_le.1 (Clus.measurable_pull_sites π W)

theorem perm_EB (π : Equiv.Perm ι) (B : Set (ι × Plane)) (f : S.L2 ι k) : S.compL2 k (Clus.pull π) (S.EB k B f) = S.EB k (Clus.imgReg π B) (S.compL2 k (Clus.pull π) f) :=
  compL2_cE (mp_perm S k π) (by rw [comap_perm, Clus.imgSites_onRow]) f

theorem read_perm (π : Equiv.Perm ι) (B : Set (ι × Plane)) : S.IsReading k π B ((S.compL2 k (Clus.pull π)).comp (S.EB k B)) := by
  constructor
  · rw [ContinuousLinearMap.comp_assoc, (EB_comp_of_subset S k B B subset_rfl).1]
  · intro g hg _ f hf
    have h1 : S.EB k B f = f := (EB_eq_self_iff S k B f).2 ⟨g, hg, hf⟩
    rw [ContinuousLinearMap.comp_apply, h1]
    exact (compL2_ae (mp_perm S k π) f).trans ((mp_perm S k π).quasiMeasurePreserving.ae_eq_comp hf)

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem KE_heat_comm (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (K : Set ι) (t : ι → ℝ) (f : S.KK ω ι) :
    S.KE ω (copyReg K) (S.Kheat ω t f) = S.Kheat ω t (S.KE ω (copyReg K) f) := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  have h : (S.KE ω (copyReg K)).comp (S.Kheat ω t) = (S.Kheat ω t).comp (S.KE ω (copyReg K)) := by
    refine (Ultra.map_comp _ _ (opBdd_EB _) (opBdd_heatN _)).trans (Eq.trans ?_ (Ultra.map_comp _ _ (opBdd_heatN _) (opBdd_EB _)).symm)
    refine map_congr_ev ((opBdd_EB _).comp (opBdd_heatN _)) ((opBdd_heatN _).comp (opBdd_EB _)) ?_
    filter_upwards [ev_ge hω k₀] with k hk using heatN_copy_comm S k K _ ((hk₀ k hk ι).heat_pos _)
  exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L f) h

theorem KOcc.heat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {f : S.KK ω ι} (h : KOcc f) (t : ι → ℝ) : KOcc (S.Kheat ω t f) := fun a => by
  rw [KE_heat_comm hIn hω, h a, map_zero]

variable (S ω) in
/-- The copies in another order. -/
noncomputable def Kperm (π : Equiv.Perm ι) : S.KK ω ι →L[ℂ] S.KK ω ι := Ultra.map ω fun k => S.compL2 k (Clus.pull π)

theorem opBdd_perm (π : Equiv.Perm ι) : Ultra.OpBdd fun k => S.compL2 (ι := ι) k (Clus.pull π) := ⟨1, fun k => norm_compL2_le S k _⟩

theorem Kread_perm (π : Equiv.Perm ι) (B : Set (ι × Plane)) (f : S.KK ω ι) : S.Kread ω π B f = Kperm S ω π (S.KE ω B f) ∧ S.Kread ω π B f = S.KE ω (Clus.imgReg π B) (Kperm S ω π f) := by
  have e1 : S.Kread ω π B = (Kperm S ω π).comp (S.KE ω B) := by
    refine Eq.trans ?_ (Ultra.map_comp _ _ (opBdd_perm π) (opBdd_EB B)).symm
    exact congrArg (Ultra.map ω) (funext fun k => Clus.readN_eq (read_perm S k π B))
  have e2 : S.Kread ω π B = (S.KE ω (Clus.imgReg π B)).comp (Kperm S ω π) := by
    refine Eq.trans ?_ (Ultra.map_comp _ _ (opBdd_EB _) (opBdd_perm π)).symm
    refine congrArg (Ultra.map ω) (funext fun k => (Clus.readN_eq (read_perm S k π B)).trans (ContinuousLinearMap.ext fun f => perm_EB S k π B f))
  exact ⟨congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L f) e1, congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L f) e2⟩

/-- **The embedding and the order of the factors.** -/
theorem emb_perm (hω : (ω : Filter ℕ) ≤ atTop) (Em : T.Embedding ω) (π : Equiv.Perm ι) (y : T.HH ι) : Kperm S ω π (Em.emb ι (HT.reindex (E := fun _ => T.H) π y)) = Em.emb ι y := by
  have e : (Kperm S ω π).comp ((Em.emb ι).toContinuousLinearMap.comp (HT.reindex (E := fun _ : ι => T.H) π).toLinearIsometry.toContinuousLinearMap) = (Em.emb ι).toContinuousLinearMap := by
    refine Emb.ext_total T fun B => ?_
    have h1 : ∀ B : ι → LocalFunctional, Em.emb ι (HT.tp fun i => T.vecOf (B i)) = Ultra.mk ω fun k => S.EB k Set.univ (Emb.vec S k (Emb.prodF fun i => Emb.locF S (B i) k)) := fun B => by
      rw [Em.emb_product ι (Emb.cop B) _ B rfl fun k σ => congrFun (Emb.cop_onLattice B k) σ]
      exact congrArg (Ultra.mk ω) (funext fun k => Emb.cop_rowVec B k)
    have h2 : HT.reindex (E := fun _ : ι => T.H) π (HT.tp fun i => T.vecOf (B i)) = HT.tp fun i => T.vecOf (B (π i)) := HT.reindex_tp π _
    change Kperm S ω π (Em.emb ι (HT.reindex (E := fun _ : ι => T.H) π (HT.tp fun i => T.vecOf (B i)))) = Em.emb ι (HT.tp fun i => T.vecOf (B i))
    rw [h2, h1 B, h1 fun i => B (π i)]
    have hb : ∀ B : ι → LocalFunctional, Ultra.Bdd fun k => S.EB k Set.univ (Emb.vec S k (Emb.prodF fun i => Emb.locF S (B i) k)) := fun B => by
      have := Emb.rows_bdd (S := S) B
      refine (this : Ultra.Bdd _).imp fun C hC k => ?_
      have h3 := hC k
      rwa [Emb.rows, Emb.cop_rowVec] at h3
    unfold Kperm
    rw [Ultra.map_mk _ (opBdd_perm π) _ (hb fun i => B (π i))]
    obtain ⟨k₀, hk₀⟩ := Clus.R_pos_eventually T
    refine Ultra.mk_congr _ _ ((opBdd_perm π).apply (hb fun i => B (π i))) (hb B) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev_ge hω k₀] with k hk
    have hR : 1 ≤ S.R k := hk₀ k hk
    symm
    rw [norm_eq_zero, sub_eq_zero, perm_EB]
    have h4 : Clus.imgReg π (Set.univ : Set (ι × Plane)) = Set.univ := by
      ext x
      simp only [Clus.imgReg, Set.mem_ofPred_eq, Set.mem_univ, and_true, iff_true]
      exact ⟨π.symm x.1, π.apply_symm_apply _⟩
    rw [h4]
    congr 1
    have hm : ∀ B : ι → LocalFunctional, MemLp (Emb.prodF fun i => Emb.locF S (B i) k) 2 (S.lawN ι k) := fun B => Emb.Future.memLp fun i => Emb.locF_future _ hR
    refine Lp.ext ((compL2_ae (mp_perm S k π) _).trans (((mp_perm S k π).quasiMeasurePreserving.ae_eq_comp (Emb.coe_vec (hm fun i => B (π i)))).trans ?_))
    have h5 : (Emb.prodF fun i => Emb.locF S (B (π i)) k) ∘ Clus.pull π = Emb.prodF fun i => Emb.locF S (B i) k := funext fun σ => Equiv.prod_comp π fun i => Emb.locF S (B i) k (σ i)
    rw [h5]
    exact (Emb.coe_vec (hm B)).symm
  exact congrArg (fun L : T.HH ι →L[ℂ] S.KK ω ι => L y) e

end

end IsingCompleteness.Mot
