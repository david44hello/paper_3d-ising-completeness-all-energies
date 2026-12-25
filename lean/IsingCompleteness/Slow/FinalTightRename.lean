-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalRegular
public import IsingCompleteness.Calculus.SpecialRead
public import IsingCompleteness.Calculus.StepsRows

/-!
# Other names for the factors

`renK e` renames the copies in the ultraproduct by a bijection `e`, and `renH e` renames the factors of the tensor product. They fit together with the embedding, with its adjoint, and with the conditional expectations. The product map of a bijection is `renK`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-! ### On the lattice -/

section lattice
variable (S : ScalingSequence) {ι κ : Type} [Fintype ι] [Fintype κ] (k : ℕ) (e : ι ≃ κ)

theorem pull_mp : MeasurePreserving (Clus.pull e : (κ → Spins) → ι → Spins) (S.lawN κ k) (S.lawN ι k) := by
  refine ⟨Clus.measurable_pull e, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (Clus.measurable_pull e) (MeasurableSet.univ_pi hs)]
  have h1 : (Clus.pull e : (κ → Spins) → ι → Spins) ⁻¹' Set.univ.pi s = Set.univ.pi fun j => s (e.symm j) := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Clus.pull]
    exact ⟨fun h j => by simpa using h (e.symm j), fun h i => by simpa using h (e i)⟩
  rw [h1]
  change Measure.pi (fun _ : κ => S.μ k) _ = _
  rw [Measure.pi_pi]
  exact e.symm.prod_comp fun i => S.μ k (s i)

/-- The copies get other names. -/
noncomputable def renL : S.L2 ι k →L[ℂ] S.L2 κ k := (Lp.compMeasurePreservingₗᵢ ℂ (Clus.pull e) (pull_mp S k e)).toContinuousLinearMap

theorem renL_ae (f : S.L2 ι k) : renL S k e f =ᵐ[S.lawN κ k] fun σ => f (Clus.pull e σ) := Lp.coeFn_compMeasurePreserving f (pull_mp S k e)

theorem renL_norm (f : S.L2 ι k) : ‖renL S k e f‖ = ‖f‖ := (Lp.compMeasurePreservingₗᵢ ℂ (Clus.pull e) (pull_mp S k e)).norm_map f

theorem renL_symm (f : S.L2 κ k) : renL S k e (renL S k e.symm f) = f := by
  refine Lp.ext ?_
  have h1 := (pull_mp S k e).quasiMeasurePreserving.ae_eq_comp (renL_ae S k e.symm f)
  filter_upwards [renL_ae S k e (renL S k e.symm f), h1] with σ h2 h3
  rw [h2]
  refine h3.trans ?_
  have h4 : Clus.pull e.symm (Clus.pull e σ) = σ := funext fun j => congrArg σ (e.apply_symm_apply j)
  simp only [Function.comp_apply, h4]

theorem renL_inner (f : S.L2 ι k) (g : S.L2 κ k) : ⟪renL S k e f, g⟫_ℂ = ⟪f, renL S k e.symm g⟫_ℂ := by
  conv_lhs => rw [← renL_symm S k e g]
  exact (Lp.compMeasurePreservingₗᵢ ℂ (Clus.pull e) (pull_mp S k e)).inner_map_map f _

/-- Functions of a region become functions of the renamed region. -/
theorem renL_fix (B : Set (ι × Plane)) (f : S.L2 ι k) : S.EB k (Clus.imgReg e B) (renL S k e (S.EB k B f)) = renL S k e (S.EB k B f) := by
  obtain ⟨g, hg, hfg⟩ := (EB_eq_self_iff S k B (S.EB k B f)).1 (Clus.EB_idem S k B f)
  refine (EB_eq_self_iff S k _ _).2 ⟨fun σ => g (Clus.pull e σ), ?_, ?_⟩
  · rw [← Clus.imgSites_onRow]
    exact hg.comp (Clus.measurable_pull_sites e _)
  · exact (renL_ae S k e _).trans ((pull_mp S k e).quasiMeasurePreserving.ae_eq_comp hfg)

theorem imgReg_symm (B : Set (ι × Plane)) : Clus.imgReg e.symm (Clus.imgReg e B) = B := by
  ext ⟨i, x⟩
  constructor
  · rintro ⟨j, hj, i', hi', hx⟩
    simp only at hj hi' hx
    rw [← hj, ← hi', Equiv.symm_apply_apply]; exact hx
  · exact fun h => ⟨e i, e.symm_apply_apply i, i, rfl, h⟩

/-- **The conditional expectations are renamed.** -/
theorem renL_EB (B : Set (ι × Plane)) (f : S.L2 ι k) : S.EB k (Clus.imgReg e B) (renL S k e f) = renL S k e (S.EB k B f) := by
  have h1 : S.EB k (Clus.imgReg e B) (renL S k e f) = S.EB k (Clus.imgReg e B) (renL S k e (S.EB k B f)) := by
    refine ext_inner_right ℂ fun g => ?_
    rw [Clus.EB_inner, Clus.EB_inner, renL_inner, renL_inner, Clus.EB_inner]
    congr 1
    have h2 := renL_fix S k e.symm (Clus.imgReg e B) g
    rw [imgReg_symm] at h2
    exact h2.symm
  rw [h1, renL_fix]

theorem renL_reading (B : Set (ι × Plane)) : S.IsReading k e B ((renL S k e).comp (S.EB k B)) := by
  refine ⟨?_, fun g hg _ f hf => ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, (EB_comp_of_subset S k B B subset_rfl).1]
  · have h1 : S.EB k B f = f := (EB_eq_self_iff S k B f).2 ⟨g, hg, hf⟩
    rw [ContinuousLinearMap.comp_apply, h1]
    exact (renL_ae S k e f).trans ((pull_mp S k e).quasiMeasurePreserving.ae_eq_comp hf)

theorem renL_vec {G : ι → Spins → ℂ} (hG : ∀ i, Measurable (G i)) (hGb : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) : renL S k e (Emb.vec S k (Emb.prodF G)) = Emb.vec S k (Emb.prodF fun j => G (e.symm j)) := by
  have hX := Emb.memLp_of_bdd (S := S) (k := k) (Emb.prodF_measurable hG) (Emb.prodF_bdd hGb)
  have hY := Emb.memLp_of_bdd (S := S) (k := k) (Emb.prodF_measurable (G := fun j => G (e.symm j)) fun j => hG _) (Emb.prodF_bdd fun j => hGb _)
  refine Lp.ext ?_
  filter_upwards [renL_ae S k e (Emb.vec S k (Emb.prodF G)), (pull_mp S k e).quasiMeasurePreserving.ae_eq_comp (Emb.coe_vec hX), Emb.coe_vec hY] with σ h1 h2 h3
  rw [h1, h3]
  refine h2.trans ?_
  simp only [Function.comp_apply, Emb.prodF, Clus.pull]
  rw [← e.symm.prod_comp]
  exact Finset.prod_congr rfl fun j _ => by rw [Equiv.apply_symm_apply]

end lattice

/-! ### In the ultraproduct -/

section ultra
variable (S : ScalingSequence) (ω : Ultrafilter ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)

/-- The copies get other names in the ultraproduct. -/
noncomputable def renK : S.KK ω ι →L[ℂ] S.KK ω κ := Ultra.map ω fun k => renL S k e

theorem opBdd_renL : Ultra.OpBdd fun k => renL S k e := ⟨1, fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [renL_norm, one_mul]⟩

theorem renK_norm_le (f : S.KK ω ι) : ‖renK S ω e f‖ ≤ ‖f‖ := by
  have h : ‖renK S ω e‖ ≤ 1 := Ultra.norm_map_le _ (opBdd_renL S e) 1 (Eventually.of_forall fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [renL_norm, one_mul])
  simpa using (renK S ω e).le_of_opNorm_le h f

theorem renK_KE (B : Set (ι × Plane)) (f : S.KK ω ι) : S.KE ω (Clus.imgReg e B) (renK S ω e f) = renK S ω e (S.KE ω B f) := by
  have h : (S.KE ω (Clus.imgReg e B)).comp (renK S ω e) = (renK S ω e).comp (S.KE ω B) := by
    unfold ScalingSequence.KE renK
    rw [Ultra.map_comp _ _ (LimB.opBdd_EB S _) (opBdd_renL S e), Ultra.map_comp _ _ (opBdd_renL S e) (LimB.opBdd_EB S _)]
    congr 1; funext k; ext1 f
    exact renL_EB S k e B f
  exact congrArg (fun A => A f) h

theorem renK_inner (f : S.KK ω ι) (g : S.KK ω κ) : ⟪renK S ω e f, g⟫_ℂ = ⟪f, renK S ω e.symm g⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (renK S ω e) = renK S ω e.symm := by
    unfold renK
    rw [Ultra.adjoint_map _ (opBdd_renL S e)]
    congr 1; funext k
    refine ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun f => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, renL_inner]
  rw [← h, ContinuousLinearMap.adjoint_inner_right]

/-- The product map of a bijection only renames the copies. -/
theorem Kread_equiv (B : Set (ι × Plane)) (f : S.KK ω ι) : S.Kread ω e B f = renK S ω e (S.KE ω B f) := by
  have h : S.Kread ω e B = (renK S ω e).comp (S.KE ω B) := by
    unfold ScalingSequence.Kread ScalingSequence.KE renK
    rw [Ultra.map_comp _ _ (opBdd_renL S e) (LimB.opBdd_EB S _)]
    congr 1; funext k
    exact Clus.readN_eq (renL_reading S k e B)
  rw [h]; rfl

end ultra

section limit
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The factors get other names. -/
noncomputable def renH (T : ScalingLimit S) (e : ι ≃ κ) : T.HH ι ≃ₗᵢ[ℂ] T.HH κ := HT.reindex (E := fun _ : ι => T.H) e.symm

theorem renH_tp (e : ι ≃ κ) (x : ι → T.H) : renH T e (HT.tp x) = HT.tp fun j => x (e.symm j) := HT.reindex_tp e.symm x

/-- An operator that acts in the same way in every factor commutes with the renaming. -/
theorem renH_map (e : ι ≃ κ) (A : T.H →L[ℂ] T.H) (v : T.HH ι) : renH T e (HT.map (fun _ : ι => A) v) = HT.map (fun _ : κ => A) (renH T e v) := by
  have h : ((renH T e).toContinuousLinearEquiv.toContinuousLinearMap).comp (HT.map fun _ : ι => A) = (HT.map fun _ : κ => A).comp (renH T e).toContinuousLinearEquiv.toContinuousLinearMap := HT.ext_clm fun x => by
    change renH T e (HT.map (fun _ : ι => A) (HT.tp x)) = HT.map (fun _ : κ => A) (renH T e (HT.tp x))
    rw [HT.map_tp, renH_tp, renH_tp, HT.map_tp]
  exact congrArg (fun B : T.HH ι →L[ℂ] T.HH κ => B v) h

theorem renH_occ (e : ι ≃ κ) (v : T.HH ι) : renH T e (T.occ v) = T.occ (renH T e v) := renH_map e _ v

theorem renH_symm (e : ι ≃ κ) (v : T.HH κ) : renH T e (renH T e.symm v) = v := by
  have h : ((renH T e).toContinuousLinearEquiv.toContinuousLinearMap).comp ((renH T e.symm).toContinuousLinearEquiv.toContinuousLinearMap) = ContinuousLinearMap.id ℂ (T.HH κ) := HT.ext_clm fun x => by
    change renH T e (renH T e.symm (HT.tp x)) = HT.tp x
    rw [renH_tp, renH_tp]
    congr 1; funext j
    rw [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact congrArg (fun B : T.HH κ →L[ℂ] T.HH κ => B v) h

theorem renH_inner (e : ι ≃ κ) (v : T.HH ι) (u : T.HH κ) : ⟪renH T e v, u⟫_ℂ = ⟪v, renH T e.symm u⟫_ℂ := by
  conv_lhs => rw [← renH_symm e u]
  exact (renH T e).inner_map_map v _

/-- Functions of the total energy commute with the renaming. -/
theorem renH_cfc (e : ι ≃ κ) (g : ℝ → ℝ) (hg : Continuous g) (v : T.HH ι) : renH T e (cfc g (T.stepH ι) v) = cfc g (T.stepH κ) (renH T e v) := by
  exact Emb.cfc_intertwine (renH T e).toContinuousLinearEquiv.toContinuousLinearMap (T.stepH ι) (T.stepH κ) stepH_pos.isSelfAdjoint stepH_pos.isSelfAdjoint (fun x => renH_map e (T.heat 1) x) g hg v

variable (Em : T.Embedding ω)

/-- **The renaming fits together with the embedding.** -/
theorem renK_emb (hω : (ω : Filter ℕ) ≤ atTop) (e : ι ≃ κ) (v : T.HH ι) : renK S ω e (Em.emb ι v) = Em.emb κ (renH T e v) := by
  have key : (renK S ω e).comp (Em.emb ι).toContinuousLinearMap = (Em.emb κ).toContinuousLinearMap.comp (renH T e).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (Emb.tp_total T ι)) ?_
    rintro _ ⟨B, rfl⟩
    change renK S ω e (Em.emb ι (HT.tp fun i => T.vecOf (B i))) = Em.emb κ (renH T e (HT.tp fun i => T.vecOf (B i)))
    rw [renH_tp, Spc.emb_rows, Spc.emb_rows Em fun j => B (e.symm j), renK, Ultra.map_mk _ (opBdd_renL S e) _ (Emb.rows_bdd B)]
    refine Steps.mk_eq_of_ev ((opBdd_renL S e).apply (Emb.rows_bdd B)) (Emb.rows_bdd _) (hω ?_)
    filter_upwards [T.R_tendsto.eventually_ge_atTop 1] with k hR
    have hloc := fun j => Emb.locF_future (S := S) (B j) hR
    rw [Emb.rows, Emb.rows, Emb.cop_rowVec, Emb.cop_rowVec, ← renL_EB, renL_vec S k e (fun j => (hloc j).measurable) fun j => (hloc j).bdd]
    congr 2
    ext ⟨j, x⟩
    exact ⟨fun _ => trivial, fun _ => ⟨e.symm j, e.apply_symm_apply j, trivial⟩⟩
  exact congrArg (fun A => A v) key

theorem back_renK (hω : (ω : Filter ℕ) ≤ atTop) (e : ι ≃ κ) (f : S.KK ω ι) : Em.back κ (renK S ω e f) = renH T e (Em.back ι f) := by
  refine ext_inner_right ℂ fun u => ?_
  rw [Spc.back_inner, renK_inner, renK_emb Em hω, renH_inner, Spc.back_inner]

end limit

end IsingCompleteness.Fin6.Tight
