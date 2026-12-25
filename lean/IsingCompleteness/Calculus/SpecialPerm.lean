-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialRead

/-!
# Product maps for one cluster in every factor

If `e` is a bijection between the names of the clusters and the factors, the product map is the renaming of the factors, followed by the projection to the cells.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### On the lattice -/

section lattice
variable (S : ScalingSequence) {ν ι : Type} [Fintype ν] [Fintype ι] (k : ℕ)

omit [Fintype ι] in
lemma copyAlg_univ : copyAlg (Set.univ : Set (ι × Site)) = (inferInstance : MeasurableSpace (ι → Spins)) := by
  refine le_antisymm (copyAlg_le _) ?_
  have h : @Measurable _ _ (copyAlg (Set.univ : Set (ι × Site))) (inferInstance : MeasurableSpace (ι → Spins)) (id : (ι → Spins) → ι → Spins) :=
    @measurable_pi_iff (ι → Spins) ι (fun _ => Spins) (copyAlg Set.univ) _ _ |>.2 fun i =>
      @measurable_pi_iff (ι → Spins) Site (fun _ => Bool) (copyAlg Set.univ) _ _ |>.2 fun x => RowsAux.measurable_spin Set.univ (z := (i, x)) trivial
  intro s hs
  exact h hs

lemma pull_mp (e : ν ≃ ι) : MeasurePreserving (Clus.pull e) (S.lawN ι k) (S.lawN ν k) :=
  (measurePreserving_piCongrLeft (fun _ : ι => S.μ k) e).symm

lemma closeOn_equiv (e : ν ≃ ι) : Clus.CloseOn (copyAlg (Set.univ : Set (ν × Site))) ((S.lawN ι k).map (Clus.pull e)) (S.lawN ν k) 0 := by
  rw [(pull_mp S k e).map_eq]
  intro s _
  simp

/-- The renaming of the copies, on functions of the spins. -/
lemma exists_ren (e : ν ≃ ι) : ∃ J : S.L2 ν k →L[ℂ] S.L2 ι k, Clus.SRead S k e Set.univ 0 J := Clus.exists_sread le_rfl (closeOn_equiv S k e)

variable {S k}

lemma ren_EB {e : ν ≃ ι} {J : S.L2 ν k →L[ℂ] S.L2 ι k} (h : Clus.SRead S k e Set.univ 0 J) (A : Set (ν × Plane)) (f : S.L2 ν k) :
    S.EB k (Clus.imgReg e A) (J f) = J (S.EB k A f) := by
  have h1 := h.ce (N := onRow (S.R k) A) (Set.subset_univ _) (closeOn_equiv S k e) le_rfl zero_le_one (f := f) (by
    rw [Clus.SE_eq_self_iff, copyAlg_univ]; exact (Lp.aestronglyMeasurable f))
  rw [mul_zero, zero_mul] at h1
  have h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  rw [Clus.imgSites_onRow] at h2
  exact h2

/-- The reading of a region under a bijection. -/
lemma readN_equiv {e : ν ≃ ι} {J : S.L2 ν k →L[ℂ] S.L2 ι k} (h : Clus.SRead S k e Set.univ 0 J) (A : Set (ν × Plane)) :
    S.IsReading k e A (S.readN k e A) ∧ S.readN k e A = J.comp (S.EB k A) := by
  have h1 : S.IsReading k e A (J.comp (S.EB k A)) := by
    refine ⟨by rw [ContinuousLinearMap.comp_assoc, (EB_comp_of_subset S k A A subset_rfl).1], fun g hg _ f hf => ?_⟩
    rw [ContinuousLinearMap.comp_apply, (EB_eq_self_iff S k A f).2 ⟨g, hg, hf⟩]
    exact h.ae f g ((hg.mono (RowsAux.copyAlg_mono (Set.subset_univ _)) le_rfl).stronglyMeasurable) hf
  have e1 := Clus.readN_eq h1
  exact ⟨by rw [e1]; exact h1, e1⟩

/-- Renaming the conditional means of product functionals. -/
lemma ren_rows {e : ν ≃ ι} {J : S.L2 ν k →L[ℂ] S.L2 ι k} (h : Clus.SRead S k e Set.univ 0 J) (hR : 1 ≤ S.R k) (B : ν → LocalFunctional) :
    J (Emb.rows (S := S) B k) = Emb.rows (S := S) (fun i => B (e.symm i)) k := by
  have hu : (Clus.imgReg e (Set.univ : Set (ν × Plane))) = Set.univ := by
    ext z; exact ⟨fun _ => trivial, fun _ => ⟨e.symm z.1, e.apply_symm_apply _, trivial⟩⟩
  have hm : ∀ B : ν → LocalFunctional, MemLp (Emb.prodF fun j => Emb.locF S (B j) k) 2 (S.lawN ν k) := fun B => Emb.Future.memLp fun j => Emb.locF_future (S := S) (B j) hR
  have hm' : MemLp (Emb.prodF fun i => Emb.locF S (B (e.symm i)) k) 2 (S.lawN ι k) := Emb.Future.memLp fun i => Emb.locF_future (S := S) (B (e.symm i)) hR
  rw [Emb.rows, Emb.rows, Emb.cop_rowVec, Emb.cop_rowVec, ← ren_EB h, hu]
  congr 1
  have h1 := h.ae (Emb.vec S k (Emb.prodF fun j => Emb.locF S (B j) k)) (Emb.prodF fun j => Emb.locF S (B j) k) (by
    rw [copyAlg_univ]
    exact (Emb.prodF_measurable fun j => (Emb.locF_future (S := S) (B j) hR).measurable).stronglyMeasurable) (Emb.coe_vec (hm B))
  refine Lp.ext (h1.trans (EventuallyEq.trans ?_ (Emb.coe_vec hm').symm))
  refine Eventually.of_forall fun σ => ?_
  change ∏ j, Emb.locF S (B j) k (σ (e j)) = ∏ i, Emb.locF S (B (e.symm i)) k (σ i)
  refine Fintype.prod_equiv e _ _ fun j => ?_
  rw [e.symm_apply_apply]

end lattice

/-! ### In the limit theory -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ν ι : Type} [Fintype ν] [Fintype ι]

/-- The renaming of the factors: `x i` becomes the vector of the factor `e⁻¹ i`. -/
noncomputable def rix (T : ScalingLimit S) (e : ν ≃ ι) : T.HH ι ≃ₗᵢ[ℂ] T.HH ν := HT.reindex (E := fun _ : ι => T.H) e

lemma rix_tp (e : ν ≃ ι) (x : ι → T.H) : rix T e (HT.tp x) = HT.tp fun j => x (e j) := HT.reindex_tp e x

lemma rix_symm_tp (e : ν ≃ ι) (x : ν → T.H) : (rix T e).symm (HT.tp x) = HT.tp fun i => x (e.symm i) := by
  rw [LinearIsometryEquiv.symm_apply_eq, rix_tp]
  congr 1; funext j; rw [e.symm_apply_apply]

lemma rix_map (e : ν ≃ ι) (X : ι → T.H →L[ℂ] T.H) (y : T.HH ι) : rix T e (HT.map X y) = HT.map (fun j => X (e j)) (rix T e y) := by
  have h : ((rix T e).toLinearIsometry.toContinuousLinearMap).comp (HT.map X) = (HT.map fun j => X (e j)).comp (rix T e).toLinearIsometry.toContinuousLinearMap := by
    refine HT.ext_clm fun x => ?_
    change rix T e (HT.map X (HT.tp x)) = HT.map (fun j => X (e j)) (rix T e (HT.tp x))
    rw [HT.map_tp, rix_tp, rix_tp, HT.map_tp]
  exact congrArg (fun A => A y) h

lemma rix_occ (e : ν ≃ ι) (y : T.HH ι) : rix T e (T.occ y) = T.occ (rix T e y) := rix_map e _ y

variable (Em : T.Embedding ω)

/-- **The product map of a bijection** is the renaming and the projection to the region. -/
theorem Kread_equiv (hω : (ω : Filter ℕ) ≤ atTop) (e : ν ≃ ι) (A : Set (ν × Plane)) (x : T.HH ν) :
    S.Kread ω e A (Em.emb ν x) = S.KE ω (Clus.imgReg e A) (Em.emb ι ((rix T e).symm x)) := by
  choose J hJ using fun k => exists_ren S k e
  have hb : Ultra.OpBdd fun k => S.readN k e A := ⟨1, fun k => by
    change ‖S.readN k e A‖ ≤ 1
    rw [(readN_equiv (hJ k) A).2]
    have h1 : ‖J k‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by simpa using (hJ k).norm f
    have h2 := norm_EB_le S k A
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀ h1 (norm_nonneg _) h2)⟩
  have key : (S.Kread ω e A).comp (Em.emb ν).toContinuousLinearMap = (S.KE ω (Clus.imgReg e A)).comp ((Em.emb ι).toContinuousLinearMap.comp (rix T e).symm.toLinearIsometry.toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (Emb.tp_total T ν)) ?_
    rintro _ ⟨B, rfl⟩
    change S.Kread ω e A (Em.emb ν (HT.tp fun j => T.vecOf (B j))) = S.KE ω (Clus.imgReg e A) (Em.emb ι ((rix T e).symm (HT.tp fun j => T.vecOf (B j))))
    rw [rix_symm_tp, emb_rows, emb_rows Em fun i => B (e.symm i), ScalingSequence.Kread, ScalingSequence.KE, Ultra.map_mk _ hb _ (Emb.rows_bdd B), Ultra.map_mk _ (LimB.opBdd_EB S _) _ (Emb.rows_bdd _)]
    refine Ultra.mk_congr _ _ (hb.apply (Emb.rows_bdd B)) ((LimB.opBdd_EB S _).apply (Emb.rows_bdd _)) (Tendsto.mono_left ?_ hω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [T.R_tendsto.eventually_ge_atTop 1] with k hR
    rw [(readN_equiv (hJ k) A).2, ContinuousLinearMap.comp_apply, ← ren_EB (hJ k), ren_rows (hJ k) hR, sub_self, norm_zero]
  exact congrArg (fun A => A x) key

/-- The product map of a bijection in the limit theory. -/
lemma readH_equiv (hω : (ω : Filter ℕ) ≤ atTop) (e : ν ≃ ι) (D : ν → Set Plane) (x : T.HH ν) :
    Em.readH e D x = Em.back ι (S.KE ω (Clus.imgReg e (ownCells D)) (Em.emb ι ((rix T e).symm x))) :=
  congrArg (Em.back ι) (Kread_equiv Em hω e (ownCells D) x)

/-- The part of a vector with one cluster in every factor. -/
lemma part_equiv (hω : (ω : Filter ℕ) ≤ atTop) (e : ν ≃ ι) (D : ν → Set Plane) (y : T.HH ι) :
    Em.part e D y = rix T e (T.occ (Em.back ι (S.KE ω (Clus.imgReg e (ownCells D)) (Em.emb ι y)))) := by
  rw [rix_occ]
  change T.occ (ContinuousLinearMap.adjoint (Em.readH e D) y) = _
  congr 1
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, readH_equiv Em hω, back_inner, KE_inner]
  have h1 : ⟪x, rix T e (Em.back ι (S.KE ω (Clus.imgReg e (ownCells D)) (Em.emb ι y)))⟫_ℂ = ⟪(rix T e).symm x, Em.back ι (S.KE ω (Clus.imgReg e (ownCells D)) (Em.emb ι y))⟫_ℂ := by
    conv_lhs => rw [← (rix T e).apply_symm_apply x]
    exact (rix T e).inner_map_map _ _
  rw [h1, ← inner_conj_symm ((rix T e).symm x), back_inner, inner_conj_symm]

end

end IsingCompleteness.Spc
