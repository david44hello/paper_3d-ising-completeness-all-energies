-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesAsmEnergy

/-!
# Between the limit theory and the ultraproduct

The energy cutoff of a localized vector of the ultraproduct belongs to the limit theory, and the cutoffs on both sides agree. No factor at all is a special case: there everything is trivial.
-/

@[expose] public section

namespace IsingCompleteness.ScA
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section empty
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- The constant function one in the ultraproduct. -/
noncomputable def oneK (S : ScalingSequence) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι] : S.KK ω ι := Ultra.mk ω (S.oneN ι)

theorem oneN_norm (k : ℕ) : ‖S.oneN ι k‖ = 1 := by
  have h := RowsAux.inner_oneN_oneN S (ι := ι) k
  have h1 : ‖⟪S.oneN ι k, S.oneN ι k⟫_ℂ‖ = ‖S.oneN ι k‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [h, norm_one] at h1
  nlinarith [norm_nonneg (S.oneN ι k)]

theorem oneN_bdd : Ultra.Bdd (S.oneN ι) := ⟨1, fun k => (oneN_norm k).le⟩

/-- `E_∅` is the projection to the constants. -/
theorem KE_empty (f : S.KK ω ι) : S.KE ω (∅ : Set (ι × Plane)) f = ⟪oneK S ω ι, f⟫_ℂ • oneK S ω ι := by
  have hcl : IsClosed {f : S.KK ω ι | S.KE ω (∅ : Set (ι × Plane)) f = ⟪oneK S ω ι, f⟫_ℂ • oneK S ω ι} :=
    isClosed_eq (ContinuousLinearMap.continuous _) (by fun_prop)
  refine Ultra.induction_mk hcl (fun x hx => ?_) f
  have hcl' : IsClosed {g : S.KK ω ι | ⟪g, S.KE ω (∅ : Set (ι × Plane)) (Ultra.mk ω x)⟫_ℂ = ⟪g, ⟪oneK S ω ι, Ultra.mk ω x⟫_ℂ • oneK S ω ι⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine ext_inner_left ℂ fun g => Ultra.induction_mk hcl' (fun y hy => ?_) g
  unfold ScalingSequence.KE
  rw [Ultra.map_mk _ (Emb.opBdd_EB _) x hx, inner_smul_right]
  refine tendsto_nhds_unique (Ultra.inner_mk y _ hy ((Emb.opBdd_EB _).apply hx)) ?_
  refine ((Ultra.inner_mk _ x oneN_bdd hx).mul (Ultra.inner_mk y _ hy oneN_bdd)).congr fun k => ?_
  rw [EB_empty, inner_smul_right]

variable [IsEmpty ι]

theorem EB_of_empty (k : ℕ) (B : Set (ι × Plane)) (x : S.L2 ι k) : S.EB k B x = x := by
  refine (EB_eq_self_iff S k B x).2 ⟨x, ?_, EventuallyEq.rfl⟩
  exact fun s _ => by
    rcases Set.eq_empty_or_nonempty ((x : (ι → Spins) → ℂ) ⁻¹' s) with h | ⟨a, ha⟩
    · rw [h]; exact @MeasurableSet.empty _ (_)
    · have : (x : (ι → Spins) → ℂ) ⁻¹' s = Set.univ := Set.eq_univ_of_forall fun b => by rw [Subsingleton.elim b a]; exact ha
      rw [this]; exact @MeasurableSet.univ _ (_)

theorem KE_of_empty (B : Set (ι × Plane)) (f : S.KK ω ι) : S.KE ω B f = f := by
  have hcl : IsClosed {f : S.KK ω ι | S.KE ω B f = f} := isClosed_eq (ContinuousLinearMap.continuous _) continuous_id
  refine Ultra.induction_mk hcl (fun x hx => ?_) f
  unfold ScalingSequence.KE
  rw [Ultra.map_mk _ (Emb.opBdd_EB _) x hx]
  congr 1; funext k; exact EB_of_empty k B (x k)

end empty

section emb
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]

theorem back_emb (x : T.HH ι) : Em.back ι (Em.emb ι x) = x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [ScalingLimit.Embedding.back, ContinuousLinearMap.adjoint_inner_left]
  exact (Em.emb ι).inner_map_map x y

theorem back_inner (f : S.KK ω ι) (y : T.HH ι) : ⟪Em.back ι f, y⟫_ℂ = ⟪f, Em.emb ι y⟫_ℂ := by
  rw [ScalingLimit.Embedding.back, ContinuousLinearMap.adjoint_inner_left]; rfl

theorem back_norm_le (f : S.KK ω ι) : ‖Em.back ι f‖ ≤ ‖f‖ := by
  have h : ‖Em.back ι‖ ≤ 1 := by
    rw [ScalingLimit.Embedding.back, LinearIsometryEquiv.norm_map]
    exact (Em.emb ι).norm_toContinuousLinearMap_le
  simpa using (Em.back ι).le_of_opNorm_le h f

/-- The energy cutoff on the ultraproduct; the identity if there are no factors. -/
noncomputable def cutK (S : ScalingSequence) (ω : Ultrafilter ℕ) (ψ : ℝ → ℝ) (ι : Type) [Fintype ι] : S.KK ω ι →L[ℂ] S.KK ω ι := by
  classical exact if IsEmpty ι then ContinuousLinearMap.id ℂ _ else PhiK S ω ψ ι

theorem cutK_of_empty [IsEmpty ι] (ψ : ℝ → ℝ) : cutK S ω ψ ι = ContinuousLinearMap.id ℂ _ := by unfold cutK; exact ite_eq_left ‹IsEmpty ι›

theorem cutK_of_nonempty [h : Nonempty ι] (ψ : ℝ → ℝ) : cutK S ω ψ ι = PhiK S ω ψ ι := by unfold cutK; exact ite_eq_right (not_isEmpty_iff.2 h)

variable {m Y Λ d e : ℝ} {ψ : ℝ → ℝ}

theorem tsupport_pos (hm : 0 < m) (h : IsCut m Y Λ d e ψ) : HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioi 0 := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport ψ).trans h.gevrey.2.1), h.gevrey.2.1.trans fun x hx => ?_⟩
  exact lt_of_lt_of_le (by linarith) hx.1

theorem emb_ecut (hm : 0 < m) (h : IsCut m Y Λ d e ψ) (x : T.HH ι) : Em.emb ι (T.ecut ψ ι x) = cutK S ω ψ ι (Em.emb ι x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [ecut_of_empty, cutK_of_empty]; rfl
  · rw [ecut_of_nonempty, cutK_of_nonempty]
    exact Em.emb_fun ι ψ x h.gevrey.1.continuous (tsupport_pos hm h).1 (tsupport_pos hm h).2

theorem cutK_self (ψ : ℝ → ℝ) : ContinuousLinearMap.adjoint (cutK S ω ψ ι) = cutK S ω ψ ι := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.1 ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [cutK_of_empty]; exact IsSelfAdjoint.one _
  · rw [cutK_of_nonempty]; exact cfc_predicate _ _

theorem cutK_norm_le (h : IsCut m Y Λ d e ψ) (f : S.KK ω ι) : ‖cutK S ω ψ ι f‖ ≤ ‖f‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [cutK_of_empty]; exact le_rfl
  · rw [cutK_of_nonempty]
    have h1 : ‖PhiK S ω ψ ι‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun t _ => ?_
      unfold ofEnergy
      split_ifs
      · simp
      · rw [Real.norm_eq_abs, abs_of_nonneg (h.range _).1]; exact (h.range _).2
    simpa using (PhiK S ω ψ ι).le_of_opNorm_le h1 f

theorem cutK_inner (ψ : ℝ → ℝ) (f g : S.KK ω ι) : ⟪cutK S ω ψ ι f, g⟫_ℂ = ⟪f, cutK S ω ψ ι g⟫_ℂ := by
  conv_lhs => rw [← cutK_self ψ]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem ecut_inner (ψ : ℝ → ℝ) (x y : T.HH ι) : ⟪T.ecut ψ ι x, y⟫_ℂ = ⟪x, T.ecut ψ ι y⟫_ℂ := by
  conv_lhs => rw [← ecut_self ψ]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem ecut_back (hm : 0 < m) (h : IsCut m Y Λ d e ψ) (f : S.KK ω ι) : T.ecut ψ ι (Em.back ι f) = Em.back ι (cutK S ω ψ ι f) := by
  refine ext_inner_right ℂ fun y => ?_
  rw [ecut_inner, back_inner, back_inner, cutK_inner, emb_ecut Em hm h]

theorem kheat_self (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ι : Type) [Fintype ι] : IsSelfAdjoint (S.Kheat ω fun _ : ι => 1) := by
  obtain ⟨k₀, hk⟩ := row_facts T hIn.lattice
  refine (Ultra.map_nonneg _ (Emb.opBdd_heat fun k _ => ⌈1 * (S.R k : ℝ)⌉₊) (hω ?_)).isSelfAdjoint
  filter_upwards [eventually_ge_atTop k₀] with k hk'
  exact (hk k hk' ι).heat_pos _

/-- **Cutoffs of localized vectors belong to the limit theory.** -/
theorem exists_emb_cutK (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : 0 < m) (h : IsCut m Y Λ d e ψ) (B : Set (ι × Plane)) (hB : Bornology.IsBounded (Prod.snd '' B))
    (f : S.KK ω ι) : ∃ x : T.HH ι, Em.emb ι x = cutK S ω ψ ι (S.KE ω B f) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨⟪oneK S ω ι, f⟫_ℂ • T.vacN ι, ?_⟩
    rw [cutK_of_empty, map_smul, Em.emb_vac, KE_of_empty]
    have h1 := KE_empty (ω := ω) (S := S) (ι := ι) f
    rw [KE_of_empty] at h1
    exact h1.symm
  · rw [cutK_of_nonempty]
    obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := ι) 1 one_pos B hB
    set F : ℝ → ℝ := fun E => ψ E * Real.exp E with hF
    have hFc : Continuous F := h.gevrey.1.continuous.mul Real.continuous_exp
    have hFs : HasCompactSupport F := (tsupport_pos hm h).1.mul_right
    have hFt : tsupport F ⊆ Set.Ioi 0 := (closure_mono (Function.support_mul_subset_left _ _)).trans (tsupport_pos hm h).2
    refine ⟨funOf F (T.stepH ι) (Q f), ?_⟩
    rw [Em.emb_fun ι F _ hFc hFs hFt, hQ]
    have hsa := kheat_self hIn hω ι
    have hc := Emb.continuous_ofEnergy hFc hFs hFt
    have e1 : ofEnergy ψ = fun t => ofEnergy F t * t := by
      funext t
      unfold ofEnergy
      split_ifs with ht
      · rw [zero_mul]
      · push Not at ht
        simp only [hF]
        rw [Real.exp_neg, Real.exp_log ht, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    unfold PhiK funOf
    rw [e1, cfc_mul (ofEnergy F) (fun t => t) _ hc.continuousOn continuousOn_id, cfc_id' ℝ _ hsa]
    rfl

/-- The cutoff in the limit theory of a localized vector of the ultraproduct. -/
theorem emb_ecut_back (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : 0 < m) (h : IsCut m Y Λ d e ψ) (B : Set (ι × Plane)) (hB : Bornology.IsBounded (Prod.snd '' B))
    (f : S.KK ω ι) : Em.emb ι (T.ecut ψ ι (Em.back ι (S.KE ω B f))) = cutK S ω ψ ι (S.KE ω B f) := by
  obtain ⟨x, hx⟩ := exists_emb_cutK Em hIn hω hm h B hB f
  rw [ecut_back Em hm h, ← hx, back_emb]

end emb

end IsingCompleteness.ScA
