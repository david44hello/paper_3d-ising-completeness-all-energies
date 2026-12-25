-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsLoc

/-!
# Parts and readings of one localized vector

`part_core`: the adjoint of a product map, applied to a localized vector of bounded energy, is close to a vector `F(H) E_Q f`. `read_core`: the same for the product map. Such vectors lie in the limit theory, have bounded energies, and are localized near `Q`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section occ
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem heat_zero : T.heat 0 = ContinuousLinearMap.id ℂ T.H := by
  rw [← T.U_zero]
  refine Rep.ext ((rep_heat T le_rfl).congr fun k _ => ?_) (rep_U T 0)
  simp [eE, mink]

theorem heat_nat_gap (n : ℕ) {ψ : T.H} (h : ⟪T.vac, ψ⟫_ℂ = 0) : ‖T.heat n ψ‖ ≤ Real.exp (-T.m) ^ n * ‖ψ‖ := by
  induction n generalizing ψ with
  | zero => rw [Nat.cast_zero, heat_zero]; simp
  | succ n ih =>
    have h1 : T.heat ((n + 1 : ℕ) : ℝ) ψ = T.heat n (T.heat 1 ψ) := by
      rw [heat_add T n 1 (Nat.cast_nonneg _) zero_le_one]; push_cast; rfl
    have h2 : ⟪T.vac, T.heat 1 ψ⟫_ℂ = 0 := by
      have := (ContinuousLinearMap.isSelfAdjoint_iff'.1 (heat_selfAdjoint T))
      rw [← this, ContinuousLinearMap.adjoint_inner_right, Basics.heat_vac 1 zero_le_one, h]
    rw [h1, pow_succ, mul_assoc]
    exact (ih h2).trans (mul_le_mul_of_nonneg_left (heat_gap T h) (by positivity))

theorem heat_tendsto (ψ : T.H) : Tendsto (fun n : ℕ => (ContinuousLinearMap.id ℂ T.H - T.heat n) ψ) atTop (nhds (offVac T ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm := T.m_pos
  have h1 : ∀ n : ℕ, ‖(ContinuousLinearMap.id ℂ T.H - T.heat n) ψ - offVac T ψ‖ ≤ Real.exp (-T.m) ^ n * ‖offVac T ψ‖ := fun n => by
    have h2 : (ContinuousLinearMap.id ℂ T.H - T.heat n) ψ - offVac T ψ = -T.heat n (offVac T ψ) := by
      rw [offVac_apply, map_sub, map_smul, Basics.heat_vac (n : ℝ) (Nat.cast_nonneg _), _root_.sub_apply, ContinuousLinearMap.id_apply]; abel
    rw [h2, norm_neg]
    exact heat_nat_gap n (inner_vac_offVac T ψ)
  have h3 : Tendsto (fun n : ℕ => Real.exp (-T.m) ^ n * ‖offVac T ψ‖) atTop (nhds (0 * ‖offVac T ψ‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_const _
  rw [zero_mul] at h3
  exact squeeze_zero (fun _ => norm_nonneg _) h1 h3

/-- **The projection to occupied vectors keeps the localization.** -/
theorem occ_local (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)) (b : T.HH ι), d₀ ≤ s → Covered p A →
    ‖Em.emb ι (T.occ b) - S.KE ω (nbhd s A) (Em.emb ι (T.occ b))‖ ≤ 2 ^ Fintype.card ι * (C * p * Real.exp (-(T.m / 2 * s)) * ‖b‖ + ‖Em.emb ι b - S.KE ω A (Em.emb ι b)‖) := by
  classical
  have hm := T.m_pos
  obtain ⟨C, d₀, hC, hd₀, hql⟩ := K_ql T hIn hω (T.m / 2) (half_pos hm) (half_lt_self hm)
  refine ⟨C, d₀, hC, hd₀, fun ι _ p s A b hs hA => ?_⟩
  set δ := ‖Em.emb ι b - S.KE ω A (Em.emb ι b)‖ with hδ
  let R : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd s A)).comp (Em.emb ι).toContinuousLinearMap
  have hR : ∀ x, R x = Em.emb ι x - S.KE ω (nbhd s A) (Em.emb ι x) := fun x => rfl
  -- the heat operators
  have h1 : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → ‖R (T.heatH t b)‖ ≤ C * p * Real.exp (-(T.m / 2 * s)) * ‖b‖ + δ := fun t ht => by
    rw [hR, Em.emb_heat ι t b ht]
    set a := S.KE ω A (Em.emb ι b) with ha
    have e : S.Kheat ω t (Em.emb ι b) - S.KE ω (nbhd s A) (S.Kheat ω t (Em.emb ι b)) =
        (S.Kheat ω t a - S.KE ω (nbhd s A) (S.Kheat ω t a)) + (S.Kheat ω t (Em.emb ι b - a) - S.KE ω (nbhd s A) (S.Kheat ω t (Em.emb ι b - a))) := by
      simp only [map_sub]; abel
    rw [e]
    have h2 := hql ι p s A hs hA t (Em.emb ι b)
    rw [(Em.emb ι).norm_map] at h2
    exact (norm_add_le _ _).trans (add_le_add h2 ((norm_sub_KE_le S _ _).trans (norm_Kheat_apply_le S _ _)))
  set M := C * p * Real.exp (-(T.m / 2 * s)) * ‖b‖ + δ with hM
  -- the product of `1 - e^{-nH}`
  have h2 : ∀ n : ℕ, ‖R (HT.map (fun _ : ι => ContinuousLinearMap.id ℂ T.H - T.heat n) b)‖ ≤ 2 ^ Fintype.card ι * M := fun n => by
    have e1 : HT.map (fun _ : ι => ContinuousLinearMap.id ℂ T.H - T.heat n) = ∑ J : Finset ι, HT.map (J.piecewise (fun _ => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n) := by
      have h3 := (HT.mapMulti (fun _ : ι => T.H) (fun _ : ι => T.H)).map_add_univ (fun _ => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n
      refine Eq.trans ?_ h3
      refine congrArg HT.map (funext fun i => ?_)
      rw [Pi.add_apply, sub_eq_add_neg]
    have e2 : ∀ J : Finset ι, HT.map (J.piecewise (fun _ : ι => ContinuousLinearMap.id ℂ T.H) fun _ => -T.heat n) =
        (∏ i : ι, if i ∈ J then (1 : ℂ) else -1) • T.heatH fun i => if i ∈ J then 0 else (n : ℝ) := fun J => by
      have h3 := (HT.mapMulti (fun _ : ι => T.H) (fun _ : ι => T.H)).map_smul_univ (fun i => if i ∈ J then (1 : ℂ) else -1) fun i => T.heat (if i ∈ J then 0 else (n : ℝ))
      refine Eq.trans (congrArg HT.map (funext fun i => ?_)) h3
      by_cases hi : i ∈ J
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi, ite_eq_left hi, ite_eq_left hi, heat_zero, one_smul]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, ite_eq_right hi, ite_eq_right hi, neg_one_smul]
    rw [e1, _root_.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun J _ => (?_ : _ ≤ M)).trans (le_of_eq ?_))
    · rw [e2, _root_.smul_apply, map_smul, norm_smul, norm_prod, Finset.prod_eq_one fun i _ => by split_ifs <;> simp, one_mul]
      exact h1 _ fun i => by split_ifs <;> positivity
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]; push_cast; ring
  -- the limit
  have h3 : Tendsto (fun n : ℕ => HT.map (fun _ : ι => ContinuousLinearMap.id ℂ T.H - T.heat n) b) atTop (nhds (T.occ b)) := by
    rw [occ_eq]
    refine HT.tendsto_map_apply (fun _ (n : ℕ) => ContinuousLinearMap.id ℂ T.H - T.heat n) (fun _ => offVac T) 2 (fun _ n => ?_) (fun _ ψ => heat_tendsto ψ) b
    refine (norm_sub_le _ _).trans ?_
    have h4 : ‖T.heat (n : ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact norm_heat_le T (Nat.cast_nonneg _) ψ
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := T.H)]
  have h4 := ((R.continuous.tendsto _).comp h3).norm
  exact le_of_tendsto' h4 h2

end occ

/-! ### Functions of the energy -/

section energy
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]

/-- A cutoff that is one between the gap and `Y'` does not change occupied vectors with energies at most `Y'`. -/
theorem funOf_id [Nonempty ι] {F : ℝ → ℝ} {Λ a b Y' : ℝ} (ha : 0 < a) (hF : F ∈ Gevrey Λ a b) (h1 : ∀ E, T.m / 2 ≤ E → E ≤ Y' → F E = 1) {y : T.HH ι} (ho : T.Occupied y) (hy : EnergiesIn (T.stepH ι) (Set.Iic Y') y) :
    funOf F (T.stepH ι) y = y := by
  have hm := T.m_pos
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  by_cases hY : Y' < T.m / 2
  · have : y = 0 := eq_zero_of_energies ho hy (by nlinarith)
    rw [this, map_zero]
  push Not at hY
  have hsa := stepH_isSelfAdjoint T ι
  set g : ℝ → ℝ := fun x => ofEnergy F x - 1 with hg
  have hgc : Continuous g := (Clus.continuous_ofEnergy ha hF).sub continuous_const
  set x₀ := Real.exp (-(T.m / 2)) with hx₀
  set g₁ : ℝ → ℝ := fun x => g (min x x₀) with hg₁
  set g₂ : ℝ → ℝ := fun x => g (max x x₀) - g x₀ with hg₂
  have hc₁ : Continuous g₁ := hgc.comp (continuous_id.min continuous_const)
  have hc₂ : Continuous g₂ := (hgc.comp (continuous_id.max continuous_const)).sub continuous_const
  have e : g = fun x => g₁ x + g₂ x := by
    funext x
    rcases le_total x x₀ with h | h
    · simp [hg₁, hg₂, min_eq_left h, max_eq_right h]
    · simp [hg₁, hg₂, min_eq_right h, max_eq_left h]
  have z₁ : cfc g₁ (T.stepH ι) y = 0 := hy g₁ hc₁ fun E hE => by
    have h2 : min (Real.exp (-E)) x₀ = Real.exp (-max E (T.m / 2)) := by
      rcases le_total E (T.m / 2) with h | h
      · rw [max_eq_right h, min_eq_right (Real.exp_le_exp.2 (neg_le_neg h))]
      · rw [max_eq_left h, min_eq_left (Real.exp_le_exp.2 (neg_le_neg h))]
    simp only [hg₁, h2, hg, ofEnergy]
    rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg, h1 _ (le_max_right _ _) (max_le hE hY), sub_self]
  have z₂ : cfc g₂ (T.stepH ι) y = 0 := by
    rw [show y = T.occ y from ho.symm]
    have hcm : T.m / 2 < Fintype.card ι * T.m := by have := mul_le_mul_of_nonneg_right hcard hm.le; linarith
    refine cfc_occ_eq_zero T ι (Real.exp_lt_exp.2 (neg_lt_neg hcm)) hc₂ (fun x hx => ?_) y
    have hx' : x ≤ x₀ := hx
    simp only [hg₂]
    rw [max_eq_right hx', sub_self]
  have h3 : cfc g (T.stepH ι) y = 0 := by
    rw [e, cfc_add (T.stepH ι) g₁ g₂ hc₁.continuousOn hc₂.continuousOn, _root_.add_apply, z₁, z₂, add_zero]
  have h4 : cfc g (T.stepH ι) = funOf F (T.stepH ι) - 1 := by
    rw [hg, cfc_sub (ofEnergy F) (fun _ => 1) (T.stepH ι) (Clus.continuous_ofEnergy ha hF).continuousOn continuous_const.continuousOn, cfc_const_one ℝ (T.stepH ι) hsa]
    rfl
  rw [h4] at h3
  exact sub_eq_zero.1 h3

/-- The range of a cutoff has bounded energies. -/
theorem funOf_energies {F : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hF : F ∈ Gevrey Λ a b) (x : T.HH ι) : EnergiesIn (T.stepH ι) (Set.Iic b) (funOf F (T.stepH ι) x) := fun g hg h0 => by
  have h1 : cfc g (T.stepH ι) * cfc (ofEnergy F) (T.stepH ι) = 0 := by
    rw [← cfc_mul g (ofEnergy F) (T.stepH ι) hg.continuousOn (Clus.continuous_ofEnergy ha hF).continuousOn]
    have h2 : (fun x => g x * ofEnergy F x) = fun _ => 0 := by
      funext x
      unfold ofEnergy
      split_ifs with hx
      · rw [mul_zero]
      · by_cases h3 : F (-Real.log x) = 0
        · rw [h3, mul_zero]
        · have h4 := (hF.2.1 (subset_tsupport F h3)).2
          have h5 := h0 _ h4
          rw [neg_neg, Real.exp_log (not_le.1 hx)] at h5
          rw [h5, zero_mul]
    rw [h2]; exact cfc_const_zero ℝ (T.stepH ι)
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) h1

theorem KH1_isSelfAdjoint (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : IsSelfAdjoint (KH1 S ω ι) := by
  obtain ⟨k₀, h⟩ := row_facts T hIn
  have hB : Ultra.OpBdd fun k => S.step1 ι k := opBdd_of_large (C := 1) (k₀ := k₀) fun k hk => (h k hk ι).heat_norm _
  rw [KH1_eq, ContinuousLinearMap.isSelfAdjoint_iff', Ultra.adjoint_map _ hB]
  refine Ultra.map_congr _ _ hB.adjoint hB (tendsto_const_nhds.congr' ?_)
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  have h1 : ContinuousLinearMap.adjoint (S.step1 ι k) = S.step1 ι k := ContinuousLinearMap.isSelfAdjoint_iff'.1 ((h k hk ι).heat_pos fun _ => S.R k).isSelfAdjoint
  rw [h1, sub_self, norm_zero]

theorem funOf_K_norm (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : ℝ → ℝ} (hF : ∀ E, 0 ≤ F E ∧ F E ≤ 1) (x : S.KK ω ι) : ‖funOf F (KH1 S ω ι) x‖ ≤ ‖x‖ := by
  have h1 : ‖funOf F (KH1 S ω ι)‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun y _ => ?_
    unfold ofEnergy
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (hF _).1]; exact (hF _).2
  simpa using (funOf F (KH1 S ω ι)).le_of_opNorm_le h1 x

theorem emb_funOf {F : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hF : F ∈ Gevrey Λ a b) (y : T.HH ι) : Em.emb ι (funOf F (T.stepH ι) y) = funOf F (KH1 S ω ι) (Em.emb ι y) :=
  Em.emb_fun ι F y hF.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport F).trans hF.2.1)) (hF.2.1.trans fun _ hx => lt_of_lt_of_le ha hx.1)

/-- **Vectors `F(H) E_Q f` lie in the limit theory** and have bounded energies. -/
theorem exists_low (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hF : F ∈ Gevrey Λ a b) {Q : Set (ι × Plane)} (hQ : Bornology.IsBounded (Prod.snd '' Q)) (f : S.KK ω ι) :
    ∃ x : T.HH ι, Em.emb ι x = funOf F (KH1 S ω ι) (S.KE ω Q f) ∧ EnergiesIn (T.stepH ι) (Set.Iic b) x := by
  obtain ⟨Q', -, hQ', -⟩ := lim_compact Em hIn hω 1 zero_lt_one Q hQ
  set G : ℝ → ℝ := fun E => F E * Real.exp E with hG
  have hGc : Continuous G := hF.1.continuous.mul Real.continuous_exp
  have hGs : Function.support G ⊆ Set.Icc a b := fun E hE => hF.2.1 (subset_tsupport F fun h => hE (by rw [hG]; simp only; rw [h, zero_mul]))
  have hGt : tsupport G ⊆ Set.Icc a b := closure_minimal hGs isClosed_Icc
  have hGk : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hGs
  have hpos : tsupport G ⊆ Set.Ioi 0 := hGt.trans fun _ hx => lt_of_lt_of_le ha hx.1
  have hoc : Continuous (ofEnergy G) := Emb.continuous_ofEnergy hGc hGk hpos
  have hsaK := KH1_isSelfAdjoint (ι := ι) hIn.lattice hω
  have hsa := stepH_isSelfAdjoint T ι
  have e : ofEnergy F = fun x => ofEnergy G x * x := by
    funext x
    unfold ofEnergy
    split_ifs with hx
    · rw [zero_mul]
    · rw [hG]; simp only
      rw [Real.exp_neg, Real.exp_log (not_le.1 hx), mul_assoc, inv_mul_cancel₀ (not_le.1 hx).ne', mul_one]
  have hK : funOf F (KH1 S ω ι) = funOf G (KH1 S ω ι) * KH1 S ω ι := by
    unfold funOf
    rw [e, cfc_mul (ofEnergy G) (fun x : ℝ => x) (KH1 S ω ι) hoc.continuousOn continuous_id.continuousOn, cfc_id' ℝ (KH1 S ω ι) hsaK]
  have hT : funOf F (T.stepH ι) = funOf G (T.stepH ι) * T.stepH ι := by
    unfold funOf
    rw [e, cfc_mul (ofEnergy G) (fun x : ℝ => x) (T.stepH ι) hoc.continuousOn continuous_id.continuousOn, cfc_id' ℝ (T.stepH ι) hsa]
  refine ⟨funOf G (T.stepH ι) (Q' f), ?_, fun g hg h0 => ?_⟩
  · rw [Em.emb_fun ι G _ hGc hGk hpos, hQ', hK]; rfl
  · have h1 : cfc g (T.stepH ι) * cfc (ofEnergy G) (T.stepH ι) = 0 := by
      rw [← cfc_mul g (ofEnergy G) (T.stepH ι) hg.continuousOn hoc.continuousOn]
      have h2 : (fun x => g x * ofEnergy G x) = fun _ => 0 := by
        funext x
        unfold ofEnergy
        split_ifs with hx
        · rw [mul_zero]
        · by_cases h3 : G (-Real.log x) = 0
          · rw [h3, mul_zero]
          · have h5 := h0 _ (hGs h3).2
            rw [neg_neg, Real.exp_log (not_le.1 hx)] at h5
            rw [h5, zero_mul]
      rw [h2]; exact cfc_const_zero ℝ (T.stepH ι)
    exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A (Q' f)) h1

end energy

/-! ### The two core estimates -/

section core
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ν κ : Type} [Fintype ν] [Fintype κ]

theorem back_emb (x : T.HH ν) : Em.back ν (Em.emb ν x) = x := by
  refine ext_inner_right ℂ fun u => ?_
  change ⟪ContinuousLinearMap.adjoint (Em.emb ν).toContinuousLinearMap (Em.emb ν x), u⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (Em.emb ν).inner_map_map x u

theorem back_norm (f : S.KK ω ν) : ‖Em.back ν f‖ ≤ ‖f‖ := by
  have h : ‖Em.back ν‖ ≤ 1 := by
    unfold ScalingLimit.Embedding.back
    rw [LinearIsometryEquiv.norm_map]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  simpa using (Em.back ν).le_of_opNorm_le h f

theorem readH_apply (β : ν → κ) (D : ν → Set Plane) (x : T.HH ν) : Em.readH β D x = Em.back κ (S.Kread ω β (ownCells D) (Em.emb ν x)) := rfl

theorem part_apply (β : ν → κ) (D : ν → Set Plane) (v : T.HH κ) : Em.part β D v = T.occ (Em.back ν (ContinuousLinearMap.adjoint (S.Kread ω β (ownCells D)) (Em.emb κ v))) := by
  unfold ScalingLimit.Embedding.part ScalingLimit.Embedding.readH ScalingLimit.Embedding.back
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem adjoint_norm_le {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {A : X →L[ℂ] Y} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖A x‖ ≤ c * ‖x‖) (y : Y) : ‖ContinuousLinearMap.adjoint A y‖ ≤ c * ‖y‖ := by
  refine (ContinuousLinearMap.adjoint A).le_of_opNorm_le ?_ y
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

variable {β : ν → κ} {B B' B'' : Set (ν × Plane)} {e : ℝ}

theorem KE_adj (A : Set (ν × Plane)) : ContinuousLinearMap.adjoint (S.KE ω A) = S.KE ω A := ContinuousLinearMap.isSelfAdjoint_iff'.1 (KE_selfAdjoint S A)

/-- **The adjoint of a product map**, applied to a localized vector `f` with `F(H) f = f`. -/
theorem part_core (he : 0 ≤ e) {F : ℝ → ℝ} (hF : IsSelfAdjoint (funOf F (KH1 S ω ν))) (hF' : IsSelfAdjoint (funOf F (KH1 S ω κ))) (hFn : ∀ x : S.KK ω ν, ‖funOf F (KH1 S ω ν) x‖ ≤ ‖x‖)
    (n' : ∀ f, ‖S.Kread ω β B' f‖ ≤ 2 * ‖f‖) (n'' : ∀ f, ‖S.Kread ω β B'' f‖ ≤ 2 * ‖f‖) (hsub : ∀ f, S.Kread ω β B' (S.KE ω B f) = S.Kread ω β B f)
    {R : Set (κ × Plane)} {L Q Q₁ : Set (ν × Plane)} (hreg : ∀ f, ‖S.KE ω R (S.Kread ω β B' f) - S.Kread ω β B'' (S.KE ω L (S.KE ω B' f))‖ ≤ e * ‖f‖)
    (hfun : ∀ f, ‖funOf F (KH1 S ω κ) (S.Kread ω β B f) - S.Kread ω β B' (funOf F (KH1 S ω ν) (S.KE ω B f))‖ ≤ e * ‖f‖)
    (hcut : ∀ f, ‖S.KE ω B' (S.KE ω L f) - S.KE ω Q (S.KE ω L f)‖ ≤ e * ‖f‖) (hQB : Q₁ ⊆ B) (hloc : ∀ f, ‖funOf F (KH1 S ω ν) (S.KE ω Q f) - S.KE ω Q₁ (funOf F (KH1 S ω ν) (S.KE ω Q f))‖ ≤ e * ‖f‖)
    {f : S.KK ω κ} {δ : ℝ} (hf : funOf F (KH1 S ω κ) f = f) (hδ : ‖f - S.KE ω R f‖ ≤ δ) :
    ∃ g : S.KK ω ν, ‖g‖ ≤ 2 * ‖f‖ ∧ ‖ContinuousLinearMap.adjoint (S.Kread ω β B) f - funOf F (KH1 S ω ν) (S.KE ω Q g)‖ ≤ 2 * δ + 6 * e * ‖f‖ ∧
      ‖funOf F (KH1 S ω ν) (S.KE ω Q g) - S.KE ω Q₁ (funOf F (KH1 S ω ν) (S.KE ω Q g))‖ ≤ 2 * e * ‖f‖ := by
  set g := ContinuousLinearMap.adjoint (S.Kread ω β B') f with hg
  have hgn : ‖g‖ ≤ 2 * ‖f‖ := adjoint_norm_le (by norm_num) n' f
  set h := ContinuousLinearMap.adjoint (S.Kread ω β B'') f with hh
  have hhn : ‖h‖ ≤ 2 * ‖f‖ := adjoint_norm_le (by norm_num) n'' f
  have hF2 := ContinuousLinearMap.isSelfAdjoint_iff'.1 hF
  have hF2' := ContinuousLinearMap.isSelfAdjoint_iff'.1 hF'
  -- the three identities for adjoints
  have a1 : ContinuousLinearMap.adjoint (S.Kread ω β B) f = S.KE ω B g := by
    have : S.Kread ω β B = (S.Kread ω β B').comp (S.KE ω B) := (ContinuousLinearMap.ext hsub).symm
    rw [this, ContinuousLinearMap.adjoint_comp, KE_adj]; rfl
  have a2 : ‖ContinuousLinearMap.adjoint (S.Kread ω β B') (S.KE ω R f) - S.KE ω B' (S.KE ω L h)‖ ≤ e * ‖f‖ := by
    have h1 := adjoint_norm_le (A := (S.KE ω R).comp (S.Kread ω β B') - (S.Kread ω β B'').comp ((S.KE ω L).comp (S.KE ω B'))) he hreg f
    rwa [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, KE_adj, KE_adj, KE_adj] at h1
  have a3 : ‖ContinuousLinearMap.adjoint (S.Kread ω β B) (funOf F (KH1 S ω κ) f) - S.KE ω B (funOf F (KH1 S ω ν) g)‖ ≤ e * ‖f‖ := by
    have h1 := adjoint_norm_le (A := (funOf F (KH1 S ω κ)).comp (S.Kread ω β B) - (S.Kread ω β B').comp ((funOf F (KH1 S ω ν)).comp (S.KE ω B))) he hfun f
    rwa [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, KE_adj, hF2, hF2'] at h1
  rw [hf] at a3
  -- `g` lives on `Q`
  have a4 : ‖g - S.KE ω Q g‖ ≤ 2 * δ + 3 * e * ‖f‖ := by
    set k := S.KE ω Q (S.KE ω L h) with hk
    have h1 : ‖g - k‖ ≤ 2 * δ + 3 * e * ‖f‖ := by
      have e1 : g - k = ContinuousLinearMap.adjoint (S.Kread ω β B') (f - S.KE ω R f) + (ContinuousLinearMap.adjoint (S.Kread ω β B') (S.KE ω R f) - S.KE ω B' (S.KE ω L h)) + (S.KE ω B' (S.KE ω L h) - k) := by
        rw [map_sub, ← hg]; abel
      rw [e1]
      have h2 := adjoint_norm_le (by norm_num) n' (f - S.KE ω R f)
      have h3 := (hcut h).trans (mul_le_mul_of_nonneg_left hhn he)
      calc _ ≤ 2 * ‖f - S.KE ω R f‖ + e * ‖f‖ + e * (2 * ‖f‖) := (norm_add₃_le).trans (add_le_add (add_le_add h2 a2) h3)
        _ ≤ _ := by linarith
    have h4 : g - S.KE ω Q g = (g - k) - S.KE ω Q (g - k) := by
      rw [map_sub, hk, KE_apply S subset_rfl]; abel
    rw [h4]; exact (norm_sub_KE_le S _ _).trans h1
  have hsm : ‖funOf F (KH1 S ω ν) (S.KE ω Q g) - S.KE ω Q₁ (funOf F (KH1 S ω ν) (S.KE ω Q g))‖ ≤ 2 * e * ‖f‖ :=
    (hloc g).trans (by calc e * ‖g‖ ≤ e * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hgn he
                         _ = _ := by ring)
  refine ⟨g, hgn, ?_, hsm⟩
  set w := funOf F (KH1 S ω ν) (S.KE ω Q g) with hw
  have h5 : ContinuousLinearMap.adjoint (S.Kread ω β B) f - w = (ContinuousLinearMap.adjoint (S.Kread ω β B) f - S.KE ω B (funOf F (KH1 S ω ν) g)) + S.KE ω B (funOf F (KH1 S ω ν) (g - S.KE ω Q g)) - (w - S.KE ω B w) := by
    simp only [map_sub, hw]; abel
  rw [h5]
  have h6 : ‖S.KE ω B (funOf F (KH1 S ω ν) (g - S.KE ω Q g))‖ ≤ 2 * δ + 3 * e * ‖f‖ := (norm_KE_apply_le S _ _).trans ((hFn _).trans a4)
  have h7 : ‖w - S.KE ω B w‖ ≤ 2 * e * ‖f‖ := (norm_sub_KE_mono S hQB w).trans hsm
  calc _ ≤ e * ‖f‖ + (2 * δ + 3 * e * ‖f‖) + 2 * e * ‖f‖ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a3 h6)) h7)
    _ = _ := by ring

/-- **A product map**, applied to a localized vector `f` with `F(H) f = f`. The image lives on the image `X` of the region. -/
theorem read_core {F : ℝ → ℝ} (hFn : ∀ x : S.KK ω κ, ‖funOf F (KH1 S ω κ) x‖ ≤ ‖x‖) (hFn' : ∀ x : S.KK ω ν, ‖funOf F (KH1 S ω ν) x‖ ≤ ‖x‖)
    (n' : ∀ f, ‖S.Kread ω β B' f‖ ≤ 2 * ‖f‖) (hsub : ∀ B₁ ⊆ B, ∀ f, S.Kread ω β B' (S.KE ω B₁ f) = S.Kread ω β B₁ f)
    {A : Set (ν × Plane)} {X : Set (κ × Plane)} (hA : A ⊆ B) (hAX : A ⊆ liftReg β X) (hreg : ∀ f, ‖S.KE ω X (S.Kread ω β B f) - S.Kread ω β B' (S.KE ω (liftReg β X) (S.KE ω B f))‖ ≤ e * ‖f‖)
    (hfun : ∀ f, ‖funOf F (KH1 S ω κ) (S.Kread ω β B f) - S.Kread ω β B' (funOf F (KH1 S ω ν) (S.KE ω B f))‖ ≤ e * ‖f‖)
    {f : S.KK ω ν} {δ : ℝ} (hf : funOf F (KH1 S ω ν) f = f) (hδ : ‖f - S.KE ω A f‖ ≤ δ) :
    ‖S.Kread ω β B f - funOf F (KH1 S ω κ) (S.KE ω X (S.Kread ω β B f))‖ ≤ 8 * δ + 2 * e * ‖f‖ := by
  set a := S.Kread ω β B f with ha
  have haB : a = S.Kread ω β B' (S.KE ω B f) := (hsub B subset_rfl f).symm
  have hBf : ‖f - S.KE ω B f‖ ≤ δ := (norm_sub_KE_mono S hA f).trans hδ
  -- the energy
  have h1 : ‖funOf F (KH1 S ω κ) a - a‖ ≤ 4 * δ + e * ‖f‖ := by
    have e1 : funOf F (KH1 S ω κ) a - a = (funOf F (KH1 S ω κ) a - S.Kread ω β B' (funOf F (KH1 S ω ν) (S.KE ω B f))) - S.Kread ω β B' (funOf F (KH1 S ω ν) (f - S.KE ω B f)) +
        S.Kread ω β B' (f - S.KE ω B f) := by
      rw [haB]; simp only [map_sub, hf]; abel
    rw [e1]
    have h2 := (n' (funOf F (KH1 S ω ν) (f - S.KE ω B f))).trans (mul_le_mul_of_nonneg_left ((hFn' _).trans hBf) (by norm_num))
    have h3 := (n' (f - S.KE ω B f)).trans (mul_le_mul_of_nonneg_left hBf (by norm_num))
    calc _ ≤ e * ‖f‖ + 2 * δ + 2 * δ := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hfun f) h2)) h3)
      _ = _ := by ring
  -- the region
  have h4 : ‖a - S.KE ω X a‖ ≤ 4 * δ + e * ‖f‖ := by
    have h5 : ‖S.KE ω B f - S.KE ω A f‖ ≤ δ := by
      have : S.KE ω B f - S.KE ω A f = S.KE ω B (f - S.KE ω A f) := by rw [map_sub, KE_apply' S hA]
      rw [this]; exact (norm_KE_apply_le S _ _).trans hδ
    have e1 : a - S.KE ω X a = S.Kread ω β B' (S.KE ω B f - S.KE ω A f) - (S.KE ω X a - S.Kread ω β B' (S.KE ω (liftReg β X) (S.KE ω B f))) -
        S.Kread ω β B' (S.KE ω (liftReg β X) (S.KE ω B f - S.KE ω A f)) := by
      have h6 : S.KE ω (liftReg β X) (S.KE ω A f) = S.KE ω A f := KE_apply' S hAX f
      simp only [map_sub, h6, ← haB]; abel
    rw [e1]
    have h6 := (n' (S.KE ω B f - S.KE ω A f)).trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
    have h7 := (n' (S.KE ω (liftReg β X) (S.KE ω B f - S.KE ω A f))).trans (mul_le_mul_of_nonneg_left ((norm_KE_apply_le S _ _).trans h5) (by norm_num))
    calc _ ≤ 2 * δ + e * ‖f‖ + 2 * δ := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h6 (hreg f))) h7)
      _ = _ := by ring
  have e2 : a - funOf F (KH1 S ω κ) (S.KE ω X a) = funOf F (KH1 S ω κ) (a - S.KE ω X a) - (funOf F (KH1 S ω κ) a - a) := by simp only [map_sub]; abel
  rw [e2]
  calc _ ≤ (4 * δ + e * ‖f‖) + (4 * δ + e * ‖f‖) := (norm_sub_le _ _).trans (add_le_add ((hFn _).trans h4) h1)
    _ = _ := by ring

end core

end Steps
end IsingCompleteness
