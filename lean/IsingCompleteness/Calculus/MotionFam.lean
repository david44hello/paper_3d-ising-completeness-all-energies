-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionSmall

/-!
# The scale `L`, occupied factors, and families of states
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Powers of the scale -/

theorem exists_u (L : ℝ) (hL : 1 ≤ L) : ∃ u : ℝ, 1 ≤ u ∧ u = L ^ (1 / 100 : ℝ) ∧ L ^ (1 / 20 : ℝ) = u ^ 5 ∧ L ^ (1 / 4 : ℝ) = u ^ 25 ∧ L ^ (1 / 50 : ℝ) = u ^ 2 ∧ L = u ^ 100 := by
  have h0 : 0 ≤ L := by linarith
  have h : ∀ n : ℕ, (L ^ (1 / 100 : ℝ)) ^ n = L ^ ((n : ℝ) / 100) := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    congr 1
    ring
  refine ⟨L ^ (1 / 100 : ℝ), Real.one_le_rpow hL (by norm_num), rfl, ?_, ?_, ?_, ?_⟩
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- For large scales `u ≥ u₀` there is `L₀` with `L ^ (1/100) ≥ u₀` for `L ≥ L₀`. -/
theorem scale_ge (u₀ : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, u₀ ≤ L ^ (1 / 100 : ℝ) := by
  refine ⟨(max 1 u₀) ^ (100 : ℝ), Real.one_le_rpow (le_max_left _ _) (by norm_num), fun L hL => ?_⟩
  have h0 : 0 ≤ max 1 u₀ := zero_le_one.trans (le_max_left _ _)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hL (show (0 : ℝ) ≤ 1 / 100 by norm_num)
  rw [← Real.rpow_mul h0] at h
  norm_num at h
  exact h.2

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-! ### At most `Y / m` factors are occupied -/

theorem norm_heat_occ (hc : 0 ≤ T.m) (ψ : T.H) (h : ⟪T.vac, ψ⟫_ℂ = 0) : ‖T.heat 1 ψ‖ ≤ Real.exp (-T.m) * ‖ψ‖ := by
  have hfin := T.spec_finite ψ
  have hb : Bd fun k : Vec3 => Complex.exp (-(((1 : ℝ) : ℂ) * (max k.2.2 0 : ℝ))) := bd_heatC (by simp)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← heatC_real 1 zero_le_one]
  unfold heatC
  rw [norm_mulOp_sq hb, mul_pow, ← HR.spec_univ T ψ]
  have hge : ∀ᵐ k ∂(T.spec ψ), T.m ≤ k.2.2 := by
    have h1 : ∀ᵐ k ∂(T.spec ψ), ¬ mass k < T.m := by
      rw [ae_iff]
      simpa only [not_not] using T.gap ψ h
    filter_upwards [h1, ae_cone ψ] with k hk hk'
    refine (not_lt.1 hk).trans ?_
    unfold mass
    refine Real.sqrt_le_iff.2 ⟨hk'.1, ?_⟩
    nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]
  have h2 : ∫ k, ‖Complex.exp (-(((1 : ℝ) : ℂ) * (max k.2.2 0 : ℝ)))‖ ^ 2 ∂(T.spec ψ) ≤ ∫ _, Real.exp (-T.m) ^ 2 ∂(T.spec ψ) := by
    refine integral_mono_ae ?_ (integrable_const _) ?_
    · refine Integrable.of_bound ((hb.1.norm.pow_const 2).aestronglyMeasurable) 1 (ae_of_all _ fun k => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_exp]
      refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      simp
    · filter_upwards [hge] with k hk
      rw [Complex.norm_exp]
      refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) 2
      simp only [Complex.ofReal_one, one_mul, Complex.neg_re, Complex.ofReal_re]
      exact neg_le_neg (hk.trans (le_max_left _ _))
  refine h2.trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]

/-- The projection to the complement of the vacuum in one factor. -/
noncomputable def occ1 (T : ScalingLimit S) : T.H →L[ℂ] T.H := ContinuousLinearMap.id ℂ T.H - (innerSL ℂ T.vac).smulRight T.vac

theorem occ1_apply (ψ : T.H) : occ1 T ψ = ψ - ⟪T.vac, ψ⟫_ℂ • T.vac := rfl

theorem inner_vac_occ1 (ψ : T.H) : ⟪T.vac, occ1 T ψ⟫_ℂ = 0 := by
  rw [occ1_apply, inner_sub_right, inner_smul_right, HR.vac_inner, mul_one, sub_self]

theorem norm_occ1_le (ψ : T.H) : ‖occ1 T ψ‖ ≤ ‖ψ‖ := by
  have h : ⟪⟪T.vac, ψ⟫_ℂ • T.vac, occ1 T ψ⟫_ℂ = 0 := by rw [inner_smul_left, inner_vac_occ1, mul_zero]
  have h1 := @norm_add_sq ℂ _ _ _ _ (⟪T.vac, ψ⟫_ℂ • T.vac) (occ1 T ψ)
  rw [h, map_zero, mul_zero, add_zero, occ1_apply, add_sub_cancel, ← occ1_apply] at h1
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖⟪T.vac, ψ⟫_ℂ • T.vac‖]) (norm_nonneg _)

/-- **Occupied factors**: a nonzero vector that is orthogonal to the vacuum in every factor and has energies at most `Y` has at most `Y / m` factors. -/
theorem occupied_card {ι : Type} [Fintype ι] {Y : ℝ} {v : T.HH ι} (ho : T.Occupied v) (hv : EnergiesIn (T.stepH ι) (Set.Iic Y) v) (h0 : v ≠ 0) : Fintype.card ι * T.m ≤ Y := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have h1 : ‖T.stepH ι v‖ ≤ Real.exp (-(Fintype.card ι * T.m)) * ‖v‖ := by
    have e : T.stepH ι v = HT.map (fun _ : ι => (T.heat 1).comp (occ1 T)) v := by
      have e1 : (T.stepH ι).comp T.occ = HT.map (fun _ : ι => (T.heat 1).comp (occ1 T)) := HT.map_comp _ _
      rw [← e1, ContinuousLinearMap.comp_apply, ho]
    rw [e]
    refine ContinuousLinearMap.le_of_opNorm_le _ ((HT.norm_map_le _).trans ?_) v
    have h2 : ‖(T.heat 1).comp (occ1 T)‖ ≤ Real.exp (-T.m) := ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun ψ =>
      (norm_heat_occ T.m_pos.le _ (inner_vac_occ1 ψ)).trans (mul_le_mul_of_nonneg_left (norm_occ1_le ψ) (Real.exp_pos _).le)
    rw [Finset.prod_const, Finset.card_univ]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨w, hw, hwn⟩ := exists_pow stepH_pos norm_stepH_le hv 1
  rw [pow_one] at hw
  rw [Nat.cast_one, one_mul] at hwn
  have h3 : ‖v‖ ^ 2 ≤ ‖w‖ * ‖T.stepH ι v‖ := by
    have e : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪w, T.stepH ι v⟫_ℂ := by
      have h4 := (stepH_pos (T := T) (ι := ι)).isSelfAdjoint.isSymmetric w v
      change ⟪T.stepH ι w, v⟫_ℂ = ⟪w, T.stepH ι v⟫_ℂ at h4
      rw [← h4, hw, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h5 := congrArg norm e
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h5
    rw [h5]
    exact norm_inner_le_norm _ _
  have h6 : ‖v‖ ^ 2 ≤ Real.exp (Y - Fintype.card ι * T.m) * ‖v‖ ^ 2 := by
    calc ‖v‖ ^ 2 ≤ ‖w‖ * ‖T.stepH ι v‖ := h3
      _ ≤ (Real.exp Y * ‖v‖) * (Real.exp (-(Fintype.card ι * T.m)) * ‖v‖) := mul_le_mul hwn h1 (norm_nonneg _) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  have h7 : 1 ≤ Real.exp (Y - Fintype.card ι * T.m) := by
    by_contra h8
    have := mul_lt_mul_of_pos_right (not_le.1 h8) (show 0 < ‖v‖ ^ 2 by positivity)
    linarith
  have := Real.one_le_exp_iff.1 h7
  linarith

theorem occupied_vac {ι : Type} [Fintype ι] [Nonempty ι] {v : T.HH ι} (ho : T.Occupied v) : ⟪T.vacN ι, v⟫_ℂ = 0 := by
  classical
  have e : ⟪T.vacN ι, T.occ v⟫_ℂ = 0 := by
    have h1 : ContinuousLinearMap.adjoint (T.occ (ι := ι)) (T.vacN ι) = 0 := by
      have h2 : ContinuousLinearMap.adjoint (T.occ (ι := ι)) = HT.map fun _ => ContinuousLinearMap.adjoint (occ1 T) := HT.adjoint_map _
      rw [h2]
      unfold ScalingLimit.vacN
      rw [HT.map_tp]
      have h3 : ContinuousLinearMap.adjoint (occ1 T) T.vac = 0 := ext_inner_right ℂ fun ψ => by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_vac_occ1, inner_zero_left]
      have h4 : ‖(HT.tp fun _ : ι => ContinuousLinearMap.adjoint (occ1 T) T.vac)‖ = 0 := by
        rw [HT.norm_tp, h3, norm_zero, Finset.prod_const, Finset.card_univ, zero_pow Fintype.card_ne_zero]
      exact norm_eq_zero.1 h4
    rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left]
  rwa [show T.occ v = v from ho] at e

/-- An operator that commutes with the projection to the vacuum in every factor keeps occupied vectors. -/
theorem occupied_map {ι : Type} [Fintype ι] {B : ι → T.H →L[ℂ] T.H} (h : ∀ i, (occ1 T).comp (B i) = (B i).comp (occ1 T)) {v : T.HH ι} (hv : T.Occupied v) : T.Occupied (HT.map B v) := by
  have e : (T.occ (ι := ι)).comp (HT.map B) = (HT.map B).comp T.occ := (HT.map_comp _ _).trans ((congrArg HT.map (funext h)).trans (HT.map_comp _ _).symm)
  have h1 := congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e
  simp only [ContinuousLinearMap.comp_apply] at h1
  unfold ScalingLimit.Occupied at hv ⊢
  rw [h1, hv]

/-- A unitary operator that fixes the vacuum commutes with the projection. -/
theorem occ1_comm {B : T.H →L[ℂ] T.H} (h : B T.vac = T.vac) (hu : ∀ x, ‖B x‖ = ‖x‖) : (occ1 T).comp B = B.comp (occ1 T) := by
  ext ψ
  have h1 := (⟨B.toLinearMap, hu⟩ : T.H →ₗᵢ[ℂ] T.H).inner_map_map T.vac ψ
  change ⟪B T.vac, B ψ⟫_ℂ = _ at h1
  rw [h] at h1
  simp only [ContinuousLinearMap.comp_apply, occ1_apply, map_sub, map_smul]
  rw [h1, h]

/-! ### Cells -/

theorem covered_centres {ι : Type} [Fintype ι] (z : ι → Plane) : Covered (Fintype.card ι) (Set.range fun i => ((i, z i) : ι × Plane)) := by
  refine ⟨fun j => ((Fintype.equivFin ι).symm j, z ((Fintype.equivFin ι).symm j)), ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨Fintype.equivFin ι i, by simp, by simp⟩

theorem cov_balls {ι : Type} [Fintype ι] (z : ι → Plane) (R : ℝ) (hR : 0 ≤ R) : Cov (49 * (1 + R) ^ 2 * (Fintype.card ι + 1)) (balls z fun _ => R) := by
  have h1 : Cov ((Fintype.card ι : ℝ) + 1) (Set.range fun i => ((i, z i) : ι × Plane)) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)], Fintype.card ι, by linarith, covered_centres z⟩
  refine (h1.nbhd R hR).mono le_rfl ?_
  intro x hx
  exact ⟨z x.1, ⟨x.1, rfl⟩, hx⟩

/-! ### Families -/

theorem norm_occ_le {ι : Type} [Fintype ι] (v : T.HH ι) : ‖T.occ v‖ ≤ ‖v‖ :=
  (ContinuousLinearMap.le_of_opNorm_le _ (norm_map_le_one fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => (norm_occ1_le ψ).trans_eq (one_mul _).symm) v).trans_eq (one_mul _)

theorem occ1_idem (ψ : T.H) : occ1 T (occ1 T ψ) = occ1 T ψ := by
  rw [occ1_apply (occ1 T ψ), inner_vac_occ1, zero_smul, sub_zero]

theorem occupied_occ {ι : Type} [Fintype ι] (v : T.HH ι) : T.Occupied (T.occ v) := by
  have e : (T.occ (ι := ι)).comp T.occ = T.occ := (HT.map_comp _ _).trans (congrArg HT.map (funext fun _ => ContinuousLinearMap.ext occ1_idem))
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e

end

end IsingCompleteness.Mot
