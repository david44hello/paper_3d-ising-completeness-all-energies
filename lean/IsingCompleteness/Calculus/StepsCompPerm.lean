-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsAna

/-!
# The order of the clusters does not matter

A permutation of the copies acts on the rows, on the ultraproduct and on the tensor product. The product maps, the parts and the quantized functions do not depend on the order of the clusters. So the parts of the image under a symbol are symmetric.
-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps

/-! ### Permutations of the coordinates -/

section coords
variable {ν : Type} [Fintype ν] (π : Equiv.Perm ν)

theorem piCongr_apply {X : Type} (a : ν → X) (i : ν) : Equiv.piCongrLeft (fun _ : ν => X) π.symm a i = a (π i) := by
  have h := Equiv.piCongrLeft_apply_apply (fun _ : ν => X) π.symm a (π i)
  rwa [Equiv.symm_apply_apply] at h

/-- Integrals do not change if the coordinates are permuted. -/
theorem integral_perm {X E : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)] [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (ν → X) → E) : ∫ a : ν → X, g (fun i => a (π i)) = ∫ a, g a := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ν => X) π.symm).integral_comp' g
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact congrArg g (funext fun i => (piCongr_apply π a i).symm)

end coords

/-! ### The rows -/

section rows
variable {S : ScalingSequence} {k : ℕ} {ν κ : Type} [Fintype ν] [Fintype κ]

/-- The configuration with the copies renamed. -/
def perS (π : Equiv.Perm ν) (σ : ν → Spins) : ν → Spins := fun i => σ (π i)

theorem perS_mp (π : Equiv.Perm ν) : MeasurePreserving (perS π) (S.lawN ν k) (S.lawN ν k) := by
  have h := measurePreserving_piCongrLeft (fun _ : ν => S.μ k) π.symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : ν => Spins) π.symm : (ν → Spins) → ν → Spins) = perS π := funext fun σ => funext fun i => piCongr_apply π σ i
  rw [e] at h
  exact h

omit [Fintype ν] in
theorem perS_comap (π : Equiv.Perm ν) (A : Set (ν × Site)) : (copyAlg {z | (π z.1, z.2) ∈ A}).comap (perS π) = copyAlg A := by
  unfold copyAlg
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup₂_le fun z hz => ?_)
  · exact le_iSup₂_of_le (π z.1, z.2) hz le_rfl
  · have h1 : ((π.symm z.1, z.2) : ν × Site) ∈ {z : ν × Site | (π z.1, z.2) ∈ A} := by
      change (π (π.symm z.1), z.2) ∈ A
      rw [Equiv.apply_symm_apply]; exact hz
    refine le_iSup₂_of_le _ h1 (le_of_eq ?_)
    congr 1
    funext σ
    change σ z.1 z.2 = σ (π (π.symm z.1)) z.2
    rw [Equiv.apply_symm_apply]

theorem perS_EB (π : Equiv.Perm ν) (B : Set (ν × Plane)) (f : S.L2 ν k) : S.compL2 k (perS π) (S.EB k (liftReg π B) f) = S.EB k B (S.compL2 k (perS π) f) :=
  RowsAux.compL2_cE (perS_mp π) (perS_comap π (onRow (S.R k) B)) f

theorem perS_inv (π : Equiv.Perm ν) (f : S.L2 ν k) : S.compL2 k (perS π) (S.compL2 k (perS π.symm) f) = f := by
  rw [RowsAux.compL2_comp (perS_mp π) (perS_mp π.symm)]
  have e : perS π.symm ∘ perS π = fun σ : ν → Spins => σ := by
    funext σ i
    change σ (π (π.symm i)) = σ i
    rw [Equiv.apply_symm_apply]
  rw [e]; exact RowsAux.compL2_id f

theorem reading_perm {β : ν → κ} {B : Set (ν × Plane)} {J : S.L2 ν k →L[ℂ] S.L2 κ k} (h : S.IsReading k β B J) (π : Equiv.Perm ν) :
    S.IsReading k (β ∘ π) (liftReg π B) (J.comp (S.compL2 k (perS π))) := by
  refine ⟨ContinuousLinearMap.ext fun f => ?_, fun g hg hb f hf => ?_⟩
  · change J (S.compL2 k (perS π) (S.EB k (liftReg π B) f)) = J (S.compL2 k (perS π) f)
    rw [perS_EB]
    exact congrArg (fun A : S.L2 ν k →L[ℂ] S.L2 κ k => A (S.compL2 k (perS π) f)) h.1
  · have hm : Measurable[copyAlg (onRow (S.R k) B), copyAlg (onRow (S.R k) (liftReg π B))] (perS π) :=
      measurable_iff_comap_le.2 (le_of_eq (perS_comap π (onRow (S.R k) B)))
    have hg' : Measurable[copyAlg (onRow (S.R k) B)] (g ∘ perS π) := hg.comp hm
    obtain ⟨C, hC⟩ := hb
    refine h.2 (g ∘ perS π) hg' ⟨C, fun σ => hC _⟩ (S.compL2 k (perS π) f) ?_
    refine (RowsAux.compL2_ae (perS_mp π) f).trans ?_
    exact hf.comp_tendsto (perS_mp π).quasiMeasurePreserving.tendsto_ae

theorem readN_perm (β : ν → κ) (B : Set (ν × Plane)) (π : Equiv.Perm ν) : S.readN k (β ∘ π) (liftReg π B) = (S.readN k β B).comp (S.compL2 k (perS π)) := by
  classical
  by_cases hex : ∃ J, S.IsReading k β B J
  · obtain ⟨J, hJ⟩ := hex
    rw [Clus.readN_eq hJ]
    exact Clus.readN_eq (reading_perm hJ π)
  · have hex' : ¬ ∃ J, S.IsReading k (β ∘ π) (liftReg π B) J := fun ⟨J, hJ⟩ => hex ⟨_, by
      have h1 := reading_perm hJ π.symm
      have e1 : (β ∘ π) ∘ π.symm = β := funext fun i => congrArg β (π.apply_symm_apply i)
      have e2 : liftReg π.symm (liftReg π B) = B := by
        ext x
        change ((π (π.symm x.1), x.2) : ν × Plane) ∈ B ↔ x ∈ B
        rw [Equiv.apply_symm_apply]
      rw [e1, e2] at h1
      exact h1⟩
    have z1 : S.readN k β B = 0 := by unfold ScalingSequence.readN; exact dif_neg hex
    have z2 : S.readN k (β ∘ π) (liftReg π B) = 0 := by unfold ScalingSequence.readN; exact dif_neg hex'
    rw [z1, z2, ContinuousLinearMap.zero_comp]

end rows

/-! ### The ultraproduct and the limit theory -/

section limit
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ν κ : Type} [Fintype ν] [Fintype κ]

theorem opBdd_per (π : Equiv.Perm ν) : Ultra.OpBdd fun k => S.compL2 (ι := ν) k (perS π) := ⟨1, fun k => LimB.norm_compL2_le S k _⟩

theorem Kread_perm (β : ν → κ) (B : Set (ν × Plane)) (hb : Ultra.OpBdd fun k => S.readN k β B) (π : Equiv.Perm ν) (f : S.KK ω ν) :
    S.Kread ω (β ∘ π) (liftReg π B) (Ultra.map ω (fun k => S.compL2 k (perS π.symm)) f) = S.Kread ω β B f := by
  have h1 : (S.Kread ω (β ∘ π) (liftReg π B)).comp (Ultra.map ω fun k => S.compL2 k (perS π.symm)) = S.Kread ω β B := by
    unfold ScalingSequence.Kread
    simp only [readN_perm]
    rw [← Ultra.map_comp _ _ hb (opBdd_per π), ContinuousLinearMap.comp_assoc, Ultra.map_comp _ _ (opBdd_per π) (opBdd_per π.symm)]
    have e : (fun k => (S.compL2 (ι := ν) k (perS π)).comp (S.compL2 k (perS π.symm))) = fun k => ContinuousLinearMap.id ℂ _ := funext fun k => ContinuousLinearMap.ext fun f => perS_inv π f
    rw [e, Ultra.map_id, ContinuousLinearMap.comp_id]
  exact congrArg (fun A => A f) h1

theorem vec_perm (k : ℕ) (π : Equiv.Perm ν) (X : (ν → Spins) → ℂ) : S.compL2 k (perS π) (Emb.vec S k X) = Emb.vec S k (X ∘ perS π) := by
  by_cases h : MemLp X 2 (S.lawN ν k)
  · exact Emb.compL2_vec (perS_mp π) h
  · have h' : ¬ MemLp (X ∘ perS π) 2 (S.lawN ν k) := fun h1 => h (by
      have h2 := h1.comp_measurePreserving (perS_mp (S := S) (k := k) π.symm)
      have e : (X ∘ perS π) ∘ perS π.symm = X := by
        funext σ
        refine congrArg X (funext fun i => ?_)
        change σ (π.symm (π i)) = σ i
        rw [Equiv.symm_apply_apply]
      rwa [e] at h2)
    have z1 : Emb.vec S k X = 0 := by unfold Emb.vec; exact dif_neg h
    have z2 : Emb.vec S k (X ∘ perS π) = 0 := by unfold Emb.vec; exact dif_neg h'
    rw [z1, z2, map_zero]

/-- The embedding and permutations of the factors. -/
theorem emb_reindex (π : Equiv.Perm ν) (x : T.HH ν) : Em.emb ν (HT.reindex π x) = Ultra.map ω (fun k => S.compL2 k (perS π.symm)) (Em.emb ν x) := by
  let A₁ : T.HH ν →L[ℂ] S.KK ω ν := (Em.emb ν).toContinuousLinearMap.comp ((HT.reindex (E := fun _ : ν => T.H) π).toContinuousLinearEquiv : T.HH ν →L[ℂ] T.HH ν)
  let A₂ : T.HH ν →L[ℂ] S.KK ω ν := (Ultra.map ω fun k => S.compL2 k (perS π.symm)).comp (Em.emb ν).toContinuousLinearMap
  have h : A₁ = A₂ := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (Emb.tp_total T ν)) ?_
    rintro _ ⟨B, rfl⟩
    change Em.emb ν (HT.reindex π (HT.tp fun i => T.vecOf (B i))) = Ultra.map ω (fun k => S.compL2 k (perS π.symm)) (Em.emb ν (HT.tp fun i => T.vecOf (B i)))
    have e1 : (HT.reindex π (HT.tp fun i => T.vecOf (B i)) : T.HH ν) = HT.tp fun i => T.vecOf (B (π i)) := HT.reindex_tp π _
    rw [e1, Em.emb_product ν (Emb.cop B) _ B rfl fun k σ => congrFun (Emb.cop_onLattice B k) σ,
      Em.emb_product ν (Emb.cop fun i => B (π i)) _ (fun i => B (π i)) rfl fun k σ => congrFun (Emb.cop_onLattice (fun i => B (π i)) k) σ,
      Ultra.map_mk _ (opBdd_per π.symm) _ (Emb.rowVec_bdd _)]
    congr 1
    funext k
    rw [Emb.cop_rowVec, Emb.cop_rowVec]
    have h1 := perS_EB (S := S) (k := k) π.symm Set.univ (Emb.vec S k (Emb.prodF fun i => Emb.locF S (B i) k))
    have h2 : liftReg π.symm (Set.univ : Set (ν × Plane)) = Set.univ := rfl
    rw [h2] at h1
    rw [h1, vec_perm]
    congr 2
    funext σ
    change ∏ i, Emb.locF S (B (π i)) k (σ i) = ∏ i, Emb.locF S (B i) k (σ (π.symm i))
    rw [← Equiv.prod_comp π fun i => Emb.locF S (B i) k (σ (π.symm i))]
    simp only [Equiv.symm_apply_apply]
  exact congrArg (fun A : T.HH ν →L[ℂ] S.KK ω ν => A x) h

/-- **The order of the clusters does not matter for the product maps.** -/
theorem readH_perm (β : ν → κ) (D : ν → Set Plane) (hb : Ultra.OpBdd fun k => S.readN k β (ownCells D)) (π : Equiv.Perm ν) (x : T.HH ν) :
    Em.readH (β ∘ π) (fun i => D (π i)) (HT.reindex π x) = Em.readH β D x := by
  rw [readH_apply, readH_apply, emb_reindex]
  exact congrArg _ (Kread_perm β (ownCells D) hb π _)

theorem reindex_map (π : Equiv.Perm ν) (A : ν → T.H →L[ℂ] T.H) (x : T.HH ν) : (HT.reindex π (HT.map A x) : T.HH ν) = HT.map (fun j => A (π j)) (HT.reindex π x : T.HH ν) := by
  let U : T.HH ν →L[ℂ] T.HH ν := ((HT.reindex (E := fun _ : ν => T.H) π).toContinuousLinearEquiv : T.HH ν →L[ℂ] T.HH ν)
  have h : U.comp (HT.map A) = (HT.map fun j => A (π j)).comp U := by
    refine HT.ext_clm fun y => ?_
    change (HT.reindex π (HT.map A (HT.tp y)) : T.HH ν) = HT.map (fun j => A (π j)) (HT.reindex π (HT.tp y) : T.HH ν)
    have e1 : (HT.reindex π (HT.tp y) : T.HH ν) = HT.tp fun i => y (π i) := HT.reindex_tp π y
    have e2 : (HT.reindex π (HT.tp fun i => A i (y i)) : T.HH ν) = HT.tp fun i => A (π i) (y (π i)) := HT.reindex_tp π _
    rw [HT.map_tp, e1, e2, HT.map_tp]
  exact congrArg (fun B : T.HH ν →L[ℂ] T.HH ν => B x) h

/-- **The order of the clusters does not matter for the parts.** -/
theorem part_perm (β : ν → κ) (D : ν → Set Plane) (hb : Ultra.OpBdd fun k => S.readN k β (ownCells D)) (π : Equiv.Perm ν) (v : T.HH κ) :
    (HT.reindex π (Em.part β D v) : T.HH ν) = Em.part (β ∘ π) (fun i => D (π i)) v := by
  have h1 : ∀ a : T.HH ν, (HT.reindex π (T.occ a) : T.HH ν) = T.occ (HT.reindex π a : T.HH ν) := fun a => reindex_map π _ a
  change (HT.reindex π (T.occ (ContinuousLinearMap.adjoint (Em.readH β D) v)) : T.HH ν) = T.occ (ContinuousLinearMap.adjoint (Em.readH (β ∘ π) fun i => D (π i)) v)
  rw [h1]
  congr 1
  refine ext_inner_right ℂ fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x : T.HH ν, (HT.reindex π x : T.HH ν) = y := (HT.reindex (E := fun _ : ν => T.H) π).surjective y
  rw [ContinuousLinearMap.adjoint_inner_left, readH_perm Em β D hb π x, ← ContinuousLinearMap.adjoint_inner_left]
  exact (HT.reindex (E := fun _ : ν => T.H) π).inner_map_map _ _

/-! ### Quantized functions -/

theorem hatF_perm (F : (ν → Pt) → ℂ) (π : Equiv.Perm ν) (a : ν → Vec3 × (ℝ × ℝ)) : hatF (fun l => F fun i => l (π.symm i)) a = hatF F fun i => a (π.symm i) := by
  unfold hatF
  congr 1
  rw [← integral_perm π.symm fun l : ν → Pt => F l * Complex.exp (-(Complex.I * (phase l (fun i => a (π.symm i)) : ℂ)))]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  have e : phase (fun i => l (π.symm i)) (fun i => a (π.symm i)) = phase l a := by
    unfold phase
    exact Equiv.sum_comp π.symm fun i => (l i).1 * (a i).1.2.2 - (l i).2.1 0 * (a i).1.1 - (l i).2.1 1 * (a i).1.2.1 + (l i).2.2 0 * (a i).2.1 + (l i).2.2 1 * (a i).2.2
  simp only [e]

/-- **The order of the clusters does not matter for quantized functions.** -/
theorem quant_perm {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (z : ν → Plane) (L : ℝ) (π : Equiv.Perm ν) (x : T.HH ν) :
    (HT.reindex π (T.quant z L F x) : T.HH ν) = T.quant (fun i => z (π i)) L (fun l => F fun i => l (π.symm i)) (HT.reindex π x : T.HH ν) := by
  let U : T.HH ν →L[ℂ] T.HH ν := ((HT.reindex (E := fun _ : ν => T.H) π).toContinuousLinearEquiv : T.HH ν →L[ℂ] T.HH ν)
  let e : (ν → Pt) ≃ₜ (ν → Pt) :=
    { toFun := fun l i => l (π.symm i)
      invFun := fun l i => l (π i)
      left_inv := fun l => funext fun i => congrArg l (π.symm_apply_apply i)
      right_inv := fun l => funext fun i => congrArg l (π.apply_symm_apply i)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hs' : HasCompactSupport fun l : ν → Pt => F fun i => l (π.symm i) := hs.comp_homeomorph e
  have hF' : ContDiff ℝ (⊤ : ℕ∞) fun l : ν → Pt => F fun i => l (π.symm i) := hF.comp (by fun_prop)
  have h1 : (HT.reindex π (T.quant z L F x) : T.HH ν) = U (T.quant z L F x) := rfl
  rw [h1, quant_apply T hF hs, ← ContinuousLinearMap.integral_comp_comm U (expoN_integrable T hF hs z L x), quant_apply T hF' hs']
  rw [← integral_perm π.symm fun a : ν → Vec3 × (ℝ × ℝ) => U (hatF F a • T.expoN z L a x)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [map_smul, hatF_perm]
  congr 1
  have h2 := reindex_map (T := T) π (fun i => T.expo (z i) L (a (π.symm i))) x
  simp only [Equiv.symm_apply_apply] at h2
  exact h2

end limit

/-! ### The image under a symbol is symmetric -/

section image
variable {𝒯 : Cutting} {n : ℕ}

/-- The clusters of a name in another order. -/
def namesPerm {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} (π : Equiv.Perm (Fin n)) : Names 𝒯 (ι := ι) 𝒩 n ≃ Names 𝒯 (ι := ι) 𝒩 n where
  toFun p := ⟨p.1 ∘ π, p.2.1.comp π.injective, fun i => p.2.2 (π i)⟩
  invFun p := ⟨p.1 ∘ π.symm, p.2.1.comp π.symm.injective, fun i => p.2.2 (π.symm i)⟩
  left_inv p := Subtype.ext (funext fun i => congrArg p.1 (π.apply_symm_apply i))
  right_inv p := Subtype.ext (funext fun i => congrArg p.1 (π.symm_apply_apply i))

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {I J : Idx}
  {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)}

theorem blkF_perm {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hΨ : IsSym P K L A Ψ) (π : Equiv.Perm (Fin n)) (w : I.W) (p : Names 𝒯 (𝒩 w) n) (z : J.W) (q : Names 𝒯 (𝒩' z) n) :
    (fun l => blkF 𝒟 L Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, q⟩ : NIx 𝒯 𝒩' n) fun i => l (π.symm i)) = blkF 𝒟 L Ψ (⟨w, namesPerm π p⟩ : NIx 𝒯 𝒩 n) (⟨z, namesPerm π q⟩ : NIx 𝒯 𝒩' n) := by
  funext l
  by_cases h : ids p = ids q
  · have h' : ids (namesPerm π p) = ids (namesPerm π q) := funext fun i => congrFun h (π i)
    rw [blkF_eq_blk 𝒟 (x := (⟨w, p⟩ : NIx 𝒯 𝒩 n)) (y := (⟨z, q⟩ : NIx 𝒯 𝒩' n)) h, blkF_eq_blk 𝒟 (x := (⟨w, namesPerm π p⟩ : NIx 𝒯 𝒩 n)) (y := (⟨z, namesPerm π q⟩ : NIx 𝒯 𝒩' n)) h']
    rw [Steps.blk_eq, Steps.blk_eq]
    have e1 : cutf 𝒟 n (fun i => l (π.symm i)) = cutf 𝒟 n l := by
      unfold cutf
      have h1 := 𝒟.χ_perm n π.symm l
      have h2 : ∏ i, 𝒟.ρ (l (π.symm i)) = ∏ i, 𝒟.ρ (l i) := Equiv.prod_comp π.symm fun i => 𝒟.ρ (l i)
      rw [h2]
      exact congrArg (· * _) h1
    rw [e1]
    congr 1
    have h3 := hΨ.perm w z n π p.fac q.fac (cfg L (nbase (⟨w, p⟩ : NIx 𝒯 𝒩 n)) fun i => l (π.symm i))
    refine h3.symm.trans ?_
    refine congrArg (Ψ w z n (p.fac ∘ π) (q.fac ∘ π)) (funext fun i => ?_)
    change ptAt (p.base (π i)) L (l (π.symm (π i))) = ptAt (p.base (π i)) L (l i)
    rw [Equiv.symm_apply_apply]
  · have h' : ids (namesPerm π p) ≠ ids (namesPerm π q) := fun h1 => h (funext fun i => by
      have h2 := congrFun h1 (π.symm i)
      change ids p (π (π.symm i)) = ids q (π (π.symm i)) at h2
      rwa [Equiv.apply_symm_apply] at h2)
    rw [blkF_eq_zero 𝒟 (x := (⟨w, p⟩ : NIx 𝒯 𝒩 n)) (y := (⟨z, q⟩ : NIx 𝒯 𝒩' n)) h, blkF_eq_zero 𝒟 (x := (⟨w, namesPerm π p⟩ : NIx 𝒯 𝒩 n)) (y := (⟨z, namesPerm π q⟩ : NIx 𝒯 𝒩' n)) h']

/-- **The image under a symbol is symmetric.** -/
theorem image_perm (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ)
    (hb : ∀ w, ∀ p : Names 𝒯 (𝒩 w) n, Ultra.OpBdd fun k => S.readN k p.fac (ownCells p.cell)) (v : T.Fam I) (z : J.W) (q : Names 𝒯 (𝒩' z) n) (π : Equiv.Perm (Fin n))
    (y : lp (fun _ : NIx 𝒯 𝒩' n => T.HH (Fin n)) 2) (hy : y = blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm h hn v)) :
    (HT.reindex π (y ⟨z, q⟩) : T.HH (Fin n)) = y ⟨z, namesPerm π q⟩ := by
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K n
  have hF := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL le_rfl hΨ
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' n
  have hv := (hC L hL _ _ n _ _ _ A le_rfl hF).2 (ana Em 𝒟 hm h hn v)
  have h1 : ∀ q : Names 𝒯 (𝒩' z) n, HasSum (fun w => ∑ p : Names 𝒯 (𝒩 w) n, T.quant p.base L (blkF 𝒟 L Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, q⟩ : NIx 𝒯 𝒩' n)) (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w)))) (y ⟨z, q⟩) := fun q => by
    obtain ⟨h2, h3, -⟩ := hv ⟨z, q⟩
    have h4 := h2.hasSum
    rw [← h3] at h4
    rw [hy]
    exact h4.sigma fun w => hasSum_fintype _
  let U : T.HH (Fin n) →L[ℂ] T.HH (Fin n) := ((HT.reindex (E := fun _ : Fin n => T.H) π).toContinuousLinearEquiv : T.HH (Fin n) →L[ℂ] T.HH (Fin n))
  have h2 := U.hasSum (h1 q)
  refine h2.unique (HasSum.congr_fun (h1 (namesPerm π q)) fun w => ?_)
  refine (map_sum U _ _).trans ?_
  refine (Finset.sum_congr rfl fun p _ => ?_).trans (Equiv.sum_comp (namesPerm π) fun p : Names 𝒯 (𝒩 w) n =>
    T.quant p.base L (blkF 𝒟 L Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, namesPerm π q⟩ : NIx 𝒯 𝒩' n)) (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w))))
  have h3 := quant_perm (T := T) (hF.smooth (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, q⟩ : NIx 𝒯 𝒩' n)) (hF.mat.compact (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, q⟩ : NIx 𝒯 𝒩' n)) p.base L π (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w)))
  rw [blkF_perm 𝒟 hΨ, part_perm Em p.fac p.cell (hb w p) π] at h3
  exact h3

end image

end IsingCompleteness.StepsComp
