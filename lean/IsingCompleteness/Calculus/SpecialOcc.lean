-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialKK
public import IsingCompleteness.Calculus.Frame

/-!
# The vacuum in one factor

The projection to the vacuum of the factor `i` is, in the ultraproduct, the conditional expectation for the other copies. So product maps with a surjective map of the names map occupied vectors to
occupied ones, up to small errors.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### On the lattice -/

section lattice
variable (S : ScalingSequence) {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_copy {J : Set ι} {i : ι} (hi : i ∈ J) : Measurable[copyAlg (cps J)] fun σ : ι → Spins => σ i :=
  @measurable_pi_iff (ι → Spins) Site (fun _ => Bool) (copyAlg (cps J)) _ _ |>.2 fun x => RowsAux.measurable_spin (cps J) (z := (i, x)) hi

/-- One factor of a product of functions of single copies is replaced by its mean. -/
lemma SE_prodF (i : ι) (G : ι → Spins → ℂ) (hG : ∀ j, Measurable (G j)) (hGb : ∀ j, ∃ M : ℝ, ∀ σ, ‖G j σ‖ ≤ M) :
    Clus.SE S k (cps {i}ᶜ) (Emb.vec S k (Emb.prodF G)) = (∫ σ, G i σ ∂(S.μ k)) • Emb.vec S k (Emb.prodF (Function.update G i fun _ => 1)) := by
  set G' := Function.update G i fun _ => (1 : ℂ) with hG'
  have hm' : ∀ j, Measurable (G' j) := fun j => by
    by_cases h : j = i
    · subst h; rw [hG', Function.update_self]; exact measurable_const
    · rw [hG', Function.update_of_ne h]; exact hG j
  have hb' : ∀ j, ∃ M : ℝ, ∀ σ, ‖G' j σ‖ ≤ M := fun j => by
    by_cases h : j = i
    · subst h; rw [hG', Function.update_self]; exact ⟨1, fun _ => by simp⟩
    · rw [hG', Function.update_of_ne h]; exact hGb j
  have hX := Emb.memLp_of_bdd (S := S) (k := k) (Emb.prodF_measurable hG) (Emb.prodF_bdd hGb)
  have hY := Emb.memLp_of_bdd (S := S) (k := k) (Emb.prodF_measurable hm') (Emb.prodF_bdd hb')
  have hle := copyAlg_le (cps ({i}ᶜ : Set ι))
  have hle' := copyAlg_le (cps ({i} : Set ι))
  have hsplit : ∀ σ : ι → Spins, Emb.prodF G σ = G i (σ i) * Emb.prodF G' σ := fun σ => by
    unfold Emb.prodF
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => G' j (σ j)) (Finset.mem_univ i)]
    have h1 : G' i (σ i) = 1 := by rw [hG', Function.update_self]
    rw [h1, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hG', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hG'm : StronglyMeasurable[copyAlg (cps ({i}ᶜ : Set ι))] (Emb.prodF G') := by
    refine Measurable.stronglyMeasurable ?_
    refine @Finset.measurable_prod _ _ _ _ _ _ (copyAlg (cps ({i}ᶜ : Set ι))) _ _ fun j _ => ?_
    by_cases h : j = i
    · subst h
      have : (fun σ : ι → Spins => G' j (σ j)) = fun _ => 1 := by funext σ; rw [hG', Function.update_self]
      rw [this]; exact measurable_const
    · exact (hm' j).comp (measurable_copy (J := ({i}ᶜ : Set ι)) h)
  have hgi : StronglyMeasurable[copyAlg (cps ({i} : Set ι))] fun σ : ι → Spins => G i (σ i) :=
    ((hG i).comp (measurable_copy (J := ({i} : Set ι)) rfl)).stronglyMeasurable
  have hgint : Integrable (fun σ : ι → Spins => G i (σ i)) (S.lawN ι k) := by
    obtain ⟨M, hM⟩ := hGb i
    exact Integrable.of_bound (hgi.mono hle').aestronglyMeasurable M (Eventually.of_forall fun σ => hM _)
  have hmean : ∫ σ, G i (σ i) ∂(S.lawN ι k) = ∫ σ, G i σ ∂(S.μ k) := by
    have hmp : MeasurePreserving (fun σ : ι → Spins => σ i) (S.lawN ι k) (S.μ k) := measurePreserving_eval (fun _ : ι => S.μ k) i
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hG i).aestronglyMeasurable]
  have h1 := condExp_bilin_of_stronglyMeasurable_right (μ := S.lawN ι k) (m := copyAlg (cps ({i}ᶜ : Set ι))) (ContinuousLinearMap.mul ℝ ℂ) (f := fun σ : ι → Spins => G i (σ i))
    (g := Emb.prodF G') hG'm (by
      have : (fun σ : ι → Spins => (ContinuousLinearMap.mul ℝ ℂ) (G i (σ i)) (Emb.prodF G' σ)) = Emb.prodF G := funext fun σ => (hsplit σ).symm
      rw [this]; exact hX.integrable one_le_two) hgint
  have h2 := condExp_indep_eq hle' hle hgi (indep_copies S k (J := ({i} : Set ι)) (J' := ({i}ᶜ : Set ι)) disjoint_compl_right)
  refine Lp.ext ?_
  have h3 : Clus.SE S k (cps {i}ᶜ) (Emb.vec S k (Emb.prodF G)) =ᵐ[S.lawN ι k] (S.lawN ι k)[Emb.prodF G | copyAlg (cps ({i}ᶜ : Set ι))] := by
    rw [Emb.vec_of hX]
    exact MemLp.condExpL2_ae_eq_condExp (𝕜 := ℂ) hle hX
  have e : (fun σ : ι → Spins => (ContinuousLinearMap.mul ℝ ℂ) (G i (σ i)) (Emb.prodF G' σ)) = Emb.prodF G := funext fun σ => (hsplit σ).symm
  rw [e] at h1
  refine h3.trans (h1.trans ?_)
  filter_upwards [h2, Lp.coeFn_smul (∫ σ, G i σ ∂(S.μ k)) (Emb.vec S k (Emb.prodF G')), Emb.coe_vec hY] with σ a1 a2 a3
  rw [a1, a2, Pi.smul_apply, a3, hmean]
  rfl

end lattice

/-! ### In the limit theory -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

/-- The projection to the vacuum. -/
noncomputable def pvac (T : ScalingLimit S) : T.H →L[ℂ] T.H := (innerSL ℂ T.vac).smulRight T.vac

lemma pvac_apply (v : T.H) : pvac T v = ⟪T.vac, v⟫_ℂ • T.vac := rfl

lemma pvac_vac : pvac T T.vac = T.vac := by
  rw [pvac_apply, inner_self_eq_norm_sq_to_K, T.vac_norm]; simp

lemma pvac_adjoint : ContinuousLinearMap.adjoint (pvac T) = pvac T := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_)
  rw [pvac_apply, pvac_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

open Classical in
/-- The projection to the vacuum of the factor `i`. -/
noncomputable def vpk (T : ScalingLimit S) (i : ι) : T.HH ι →L[ℂ] T.HH ι := HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (pvac T))

lemma vpk_adjoint (i : ι) : ContinuousLinearMap.adjoint (vpk T i) = vpk T i := by
  classical
  unfold vpk
  rw [HT.adjoint_map]
  congr 1; funext j
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact pvac_adjoint
  · rw [Function.update_of_ne h]; exact ContinuousLinearMap.adjoint_id

lemma vecOf_mean (B : LocalFunctional) : Tendsto (fun k => ∫ σ, Emb.locF S B k σ ∂(S.μ k)) atTop (nhds ⟪T.vac, T.vecOf B⟫_ℂ) := by
  have h := T.locVec_inner 0 B.d (fun l => l.elim0) B.f (fun _ => 1) B.F (fun l => l.elim0) B.test (Emb.polyGrowth_of_bdd continuous_const ⟨1, fun _ => by simp⟩) (Emb.polyGrowth_of_bdd B.continuous B.bounded)
  rw [T.locVec_one] at h
  simp only [star_one, one_mul] at h
  exact h

variable (Em : T.Embedding ω)

lemma emb_rows (B : ι → LocalFunctional) : Em.emb ι (HT.tp fun i => T.vecOf (B i)) = Ultra.mk ω (Emb.rows B) :=
  Em.emb_product ι (Emb.cop B) _ B rfl fun k σ => by rw [Emb.cop_onLattice]; rfl

/-- **The vacuum of the factor `i`** in the ultraproduct. -/
lemma emb_vpk (hω : (ω : Filter ℕ) ≤ atTop) (i : ι) (v : T.HH ι) : Em.emb ι (vpk T i v) = S.KE ω (cpl {i}ᶜ) (Em.emb ι v) := by
  classical
  have key : ((Em.emb ι).toContinuousLinearMap).comp (vpk T i) = (S.KE ω (cpl {i}ᶜ)).comp (Em.emb ι).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (Emb.tp_total T ι)) ?_
    rintro _ ⟨B, rfl⟩
    change Em.emb ι (vpk T i (HT.tp fun j => T.vecOf (B j))) = S.KE ω (cpl {i}ᶜ) (Em.emb ι (HT.tp fun j => T.vecOf (B j)))
    set B' : ι → LocalFunctional := Function.update B i Emb.oneL with hB'
    have e1 : vpk T i (HT.tp fun j => T.vecOf (B j)) = ⟪T.vac, T.vecOf (B i)⟫_ℂ • HT.tp fun j => T.vecOf (B' j) := by
      unfold vpk
      rw [HT.map_tp]
      have h1 : (fun j => (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (pvac T) j) (T.vecOf (B j))) =
          Function.update (fun j => T.vecOf (B' j)) i (⟪T.vac, T.vecOf (B i)⟫_ℂ • T.vac) := by
        funext j
        by_cases h : j = i
        · subst h; rw [Function.update_self, Function.update_self]; rfl
        · rw [Function.update_of_ne h, Function.update_of_ne h, hB', Function.update_of_ne h]; rfl
      have h2 : Function.update (fun j => T.vecOf (B' j)) i T.vac = fun j => T.vecOf (B' j) := by
        rw [Function.update_eq_self_iff, hB', Function.update_self, Emb.vecOf_one]
      rw [h1, HT.tp_update_smul, h2]
    rw [e1, map_smul, emb_rows, emb_rows, ScalingSequence.KE, Ultra.map_mk _ (LimB.opBdd_EB S _) _ (Emb.rows_bdd B), ← Ultra.mk_smul _ _ (Emb.rows_bdd B')]
    refine Ultra.mk_congr _ _ ((Emb.rows_bdd B').smul _) ((LimB.opBdd_EB S _).apply (Emb.rows_bdd B)) (Tendsto.mono_left ?_ hω)
    obtain ⟨C, hC⟩ := Emb.rows_bdd (S := S) B'
    have h3 : Tendsto (fun k => ‖⟪T.vac, T.vecOf (B i)⟫_ℂ - ∫ σ, Emb.locF S (B i) k σ ∂(S.μ k)‖ * |C|) atTop (nhds 0) := by
      have h4 := ((tendsto_const_nhds (x := ⟪T.vac, T.vecOf (B i)⟫_ℂ)).sub (vecOf_mean (T := T) (B i))).norm.mul_const |C|
      simpa using h4
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [T.R_tendsto.eventually_ge_atTop 1] with k hR
    have hloc := fun j => Emb.locF_future (S := S) (B j) hR
    have e2 : S.EB k (cpl {i}ᶜ) (Emb.rows (S := S) B k) = (∫ σ, Emb.locF S (B i) k σ ∂(S.μ k)) • Emb.rows (S := S) B' k := by
      have h5 : (fun j => Emb.locF S (B' j) k) = Function.update (fun j => Emb.locF S (B j) k) i fun _ => 1 := by
        funext j
        by_cases h : j = i
        · subst h; rw [hB', Function.update_self, Function.update_self]; rfl
        · rw [hB', Function.update_of_ne h, Function.update_of_ne h]
      have h6 := SE_prodF S k i (fun j => Emb.locF S (B j) k) (fun j => (hloc j).measurable) fun j => (hloc j).bdd
      have h7 : ∀ f : S.L2 ι k, S.EB k (cpl {i}ᶜ) f = S.EB k Set.univ (Clus.SE S k (cps {i}ᶜ) f) := fun f => by
        rw [Clus.EB_eq S k Set.univ, SE_copies, onRow_cpl, Set.univ_inter]; rfl
      rw [Emb.rows, Emb.rows, Emb.cop_rowVec, Emb.cop_rowVec, Clus.EB_mono' S k (Set.subset_univ _), h7, h6, map_smul, h5]
    rw [e2, ← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left ((hC k).trans (le_abs_self C)) (norm_nonneg _)
  exact congrArg (fun A => A v) key

lemma back_inner (f : S.KK ω ι) (v : T.HH ι) : ⟪Em.back ι f, v⟫_ℂ = ⟪f, Em.emb ι v⟫_ℂ := by
  unfold ScalingLimit.Embedding.back
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

lemma back_emb (v : T.HH ι) : Em.back ι (Em.emb ι v) = v :=
  ext_inner_right ℂ fun w => by rw [back_inner, LinearIsometry.inner_map_map]

lemma norm_back_le (f : S.KK ω ι) : ‖Em.back ι f‖ ≤ ‖f‖ := by
  have h : ‖Em.back ι‖ ≤ 1 := by
    unfold ScalingLimit.Embedding.back
    rw [LinearIsometryEquiv.norm_map]
    exact (Em.emb ι).norm_toContinuousLinearMap_le
  simpa using (Em.back ι).le_of_opNorm_le h f

lemma KE_inner (B : Set (ι × Plane)) (f g : S.KK ω ι) : ⟪S.KE ω B f, g⟫_ℂ = ⟪f, S.KE ω B g⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.1 (LimB.KE_selfAdjoint S B)]

lemma vpk_back (hω : (ω : Filter ℕ) ≤ atTop) (i : ι) (f : S.KK ω ι) : vpk T i (Em.back ι f) = Em.back ι (S.KE ω (cpl {i}ᶜ) f) := by
  refine ext_inner_right ℂ fun w => ?_
  rw [back_inner, KE_inner, ← emb_vpk Em hω, ← back_inner, ← ContinuousLinearMap.adjoint_inner_right, vpk_adjoint]

/-! ### Occupied vectors -/

lemma tp_zero {x : ι → T.H} (i : ι) (h : x i = 0) : (HT.tp x : T.HH ι) = 0 := by
  rw [← norm_eq_zero, HT.norm_tp]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, norm_zero])

lemma vpk_occ (i : ι) (v : T.HH ι) : vpk T i (T.occ v) = 0 := by
  classical
  have h : (vpk T i).comp (T.occ (ι := ι)) = 0 := by
    refine HT.ext_clm fun x => ?_
    rw [ContinuousLinearMap.comp_apply, ScalingLimit.occ, HT.map_tp, vpk, HT.map_tp]
    refine tp_zero i ?_
    rw [Function.update_self]
    change pvac T (x i - pvac T (x i)) = 0
    rw [map_sub, pvac_apply (x i), map_smul, pvac_vac, sub_self]
  exact congrArg (fun A => A v) h

lemma vpk_occupied {v : T.HH ι} (h : T.Occupied v) (i : ι) : vpk T i v = 0 := by
  rw [← h, vpk_occ]

lemma norm_one_sub_pvac : ‖ContinuousLinearMap.id ℂ T.H - pvac T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact LimB.norm_sub_proj_le (pvac T) (ContinuousLinearMap.isSelfAdjoint_iff'.2 pvac_adjoint) (ContinuousLinearMap.ext fun w => by
    rw [ContinuousLinearMap.comp_apply, pvac_apply w, map_smul, pvac_vac]) v

lemma norm_occ_le (v : T.HH ι) : ‖T.occ v‖ ≤ ‖v‖ := by
  have h : ‖T.occ (ι := ι)‖ ≤ 1 := (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_one_sub_pvac)
  simpa using (T.occ).le_of_opNorm_le h v

lemma occ_occ (v : T.HH ι) : T.occ (T.occ v) = T.occ v := by
  have h : (T.occ (ι := ι)).comp T.occ = T.occ := by
    unfold ScalingLimit.occ
    rw [HT.map_comp]
    congr 1; funext i
    ext w
    change (w - pvac T w) - pvac T (w - pvac T w) = w - pvac T w
    rw [map_sub, pvac_apply w, map_smul, pvac_vac, sub_self, sub_zero]
  exact congrArg (fun A => A v) h

lemma occupied_occ (v : T.HH ι) : T.Occupied (T.occ v) := occ_occ v

/-- A vector is close to its occupied part if the parts with a vacuum are small. -/
lemma sub_occ_le (v : T.HH ι) : ‖v - T.occ v‖ ≤ ∑ i, ‖vpk T i v‖ := by
  classical
  let A : Finset ι → T.HH ι →L[ℂ] T.HH ι := fun s => HT.map fun i => if i ∈ s then ContinuousLinearMap.id ℂ T.H - pvac T else ContinuousLinearMap.id ℂ T.H
  have hA : ∀ s, ‖A s‖ ≤ 1 := fun s => by
    refine (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    split_ifs
    · exact norm_one_sub_pvac
    · exact ContinuousLinearMap.norm_id_le
  have h0 : ∀ s : Finset ι, ‖v - A s v‖ ≤ ∑ i ∈ s, ‖vpk T i v‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : A ∅ = ContinuousLinearMap.id ℂ _ := by
        simp only [A, Finset.notMem_empty, if_false]; exact HT.map_id
      rw [this]; simp
    | insert i s hi ih =>
      have h1 : A (insert i s) = A s - (A s).comp (vpk T i) := by
        refine HT.ext_clm fun x => ?_
        have e1 : A (insert i s) (HT.tp x) = HT.tp (Function.update (fun j => (if j ∈ s then ContinuousLinearMap.id ℂ T.H - pvac T else ContinuousLinearMap.id ℂ T.H) (x j)) i (x i + (-1 : ℂ) • pvac T (x i))) := by
          change HT.map _ _ = _
          rw [HT.map_tp]
          congr 1; funext j
          by_cases h : j = i
          · subst h
            rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
            change x j - pvac T (x j) = _
            rw [neg_one_smul, sub_eq_add_neg]
          · rw [Function.update_of_ne h]
            simp only [Finset.mem_insert, h, false_or]
        have e2 : A s (HT.tp x) = HT.tp (Function.update (fun j => (if j ∈ s then ContinuousLinearMap.id ℂ T.H - pvac T else ContinuousLinearMap.id ℂ T.H) (x j)) i (x i)) := by
          change HT.map _ _ = _
          rw [HT.map_tp]
          congr 1
          rw [eq_comm, Function.update_eq_self_iff, if_neg hi]; rfl
        have e3 : A s (vpk T i (HT.tp x)) = HT.tp (Function.update (fun j => (if j ∈ s then ContinuousLinearMap.id ℂ T.H - pvac T else ContinuousLinearMap.id ℂ T.H) (x j)) i (pvac T (x i))) := by
          unfold vpk
          rw [HT.map_tp]
          change HT.map _ _ = _
          rw [HT.map_tp]
          congr 1; funext j
          by_cases h : j = i
          · subst h; rw [Function.update_self, Function.update_self, if_neg hi]; rfl
          · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl
        rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, e1, e2, e3, HT.tp_update_add, HT.tp_update_smul, neg_one_smul]
        exact (sub_eq_add_neg _ _).symm
      rw [Finset.sum_insert hi, h1]
      calc ‖v - (A s - (A s).comp (vpk T i)) v‖ = ‖A s (vpk T i v) + (v - A s v)‖ := by
            rw [_root_.sub_apply, ContinuousLinearMap.comp_apply]; congr 1; abel
        _ ≤ ‖A s (vpk T i v)‖ + ‖v - A s v‖ := norm_add_le _ _
        _ ≤ ‖vpk T i v‖ + ∑ i ∈ s, ‖vpk T i v‖ := add_le_add (by simpa using (A s).le_of_opNorm_le (hA s) (vpk T i v)) ih
  have h2 := h0 Finset.univ
  have h3 : A Finset.univ = T.occ := by
    change HT.map _ = HT.map _
    congr 1; funext i; rw [if_pos (Finset.mem_univ i)]; rfl
  rwa [h3] at h2

/-- **Product maps keep vectors occupied**, up to small errors. -/
lemma occ_read (hω : (ω : Filter ℕ) ≤ atTop) {C c p' D d₀ : ℝ} {β : ν → κ} {p : ℕ} {B : Set (ν × Plane)} (hβ : Function.Surjective β)
    (h : ∀ (X : Set (κ × Plane)) (f : S.KK ω ν), ‖S.KE ω X (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.KE ω (liftReg β X) (S.KE ω B f))‖ ≤ C * p * Real.exp (-(c * D)) * ‖f‖)
    {x : T.HH ν} (hx : T.Occupied x) :
    ‖Em.back κ (S.Kread ω β B (Em.emb ν x)) - T.occ (Em.back κ (S.Kread ω β B (Em.emb ν x)))‖ ≤ Fintype.card κ * (C * p * Real.exp (-(c * D)) * ‖x‖) := by
  have _ := p'; have _ := d₀
  refine (sub_occ_le _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
  obtain ⟨i, hi⟩ := hβ k
  rw [vpk_back Em hω]
  refine (norm_back_le Em _).trans ?_
  have h1 := h (cpl {k}ᶜ) (Em.emb ν x)
  have h2 : S.KE ω (liftReg β (cpl {k}ᶜ)) (S.KE ω B (Em.emb ν x)) = 0 := by
    have e1 : liftReg β (cpl {k}ᶜ) = cpl {j | β j ≠ k} := rfl
    have e2 : ∀ f : S.KK ω ν, S.KE ω (cpl {j | β j ≠ k}) (S.KE ω B f) = S.KE ω B (S.KE ω (cpl {j | β j ≠ k}) f) := by
      intro f
      have : (S.KE ω (cpl {j | β j ≠ k})).comp (S.KE ω B) = (S.KE ω B).comp (S.KE ω (cpl {j | β j ≠ k})) := by
        unfold ScalingSequence.KE
        rw [Ultra.map_comp _ _ (LimB.opBdd_EB S _) (LimB.opBdd_EB S _), Ultra.map_comp _ _ (LimB.opBdd_EB S _) (LimB.opBdd_EB S _)]
        congr 1; funext n
        refine ContinuousLinearMap.ext fun f => ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, (EB_copies S n B {j | β j ≠ k} f).1, (EB_copies S n B {j | β j ≠ k} f).2]
      exact congrArg (fun A => A f) this
    have e3 : (cpl {j | β j ≠ k} : Set (ν × Plane)) ⊆ cpl {i}ᶜ := by
      rintro z hz (hzi : z.1 = i)
      exact hz (by rw [hzi]; exact hi)
    rw [e1, e2, ← LimB.KE_apply S e3, ← emb_vpk Em hω, vpk_occupied hx, map_zero, map_zero, map_zero]
  rw [h2, map_zero, sub_zero, LinearIsometry.norm_map] at h1
  exact h1

end

end IsingCompleteness.Spc
