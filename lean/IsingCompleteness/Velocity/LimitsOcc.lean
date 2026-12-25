-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsState
public import IsingCompleteness.Proofs.Basics

/-!
# Occupied vectors and their energies

The projection `T.occ` commutes with the evolution and with the energy, `e^{-λH}` is close to the projection to the vacuum, and occupied vectors have energies at least `m`.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The projection to the vacuum. -/
noncomputable def vp : T.H →L[ℂ] T.H := (innerSL ℂ T.vac).smulRight T.vac

/-- The projection to the complement of the vacuum. -/
noncomputable def vq : T.H →L[ℂ] T.H := ContinuousLinearMap.id ℂ T.H - vp T

theorem vq_apply (x : T.H) : vq T x = x - ⟪T.vac, x⟫_ℂ • T.vac := rfl

theorem vac_inner_self : ⟪T.vac, T.vac⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, T.vac_norm]
  norm_num

theorem vac_vq (x : T.H) : ⟪T.vac, vq T x⟫_ℂ = 0 := by
  rw [vq_apply, inner_sub_right, inner_smul_right, vac_inner_self, mul_one, sub_self]

theorem vq_vq (x : T.H) : vq T (vq T x) = vq T x := by
  rw [vq_apply T (vq T x), vac_vq, zero_smul, sub_zero]

theorem vq_norm (x : T.H) : ‖vq T x‖ ≤ ‖x‖ := by
  have h1 : ⟪vq T x, ⟪T.vac, x⟫_ℂ • T.vac⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_eq_zero_symm.1 (vac_vq T x), mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
  rw [vq_apply, sub_add_cancel, ← vq_apply] at h2
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 (by nlinarith [mul_self_nonneg ‖⟪T.vac, x⟫_ℂ • T.vac‖])

theorem vq_heat {t : ℝ} (ht : 0 ≤ t) (x : T.H) : vq T (T.heat t x) = T.heat t (vq T x) := by
  have h1 : ⟪T.vac, T.heat t x⟫_ℂ = ⟪T.vac, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, LimB.heat_adjoint T ht, Basics.heat_vac t ht]
  rw [vq_apply, vq_apply, map_sub, map_smul, Basics.heat_vac t ht, h1]

/-- The gap: `e^{-tH}` is at most `e^{-mt}` on the complement of the vacuum. -/
theorem heat_gap {t : ℝ} (ht : 0 ≤ t) (x : T.H) (hx : ⟪T.vac, x⟫_ℂ = 0) : ‖T.heat t x‖ ≤ Real.exp (-(T.m * t)) * ‖x‖ := by
  have h1 := (LimB.rep_heat T ht).comp (LimB.rep_heat T ht) (LimB.measurable_eE _) (LimB.measurable_eE _) 1 (LimB.norm_eE_le (by simpa using ht)) (LimB.norm_eE_le (by simpa using ht)) x
  have h2 : ⟪x, ((T.heat t).comp (T.heat t)) x⟫_ℂ = ((‖T.heat t x‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, LimB.heat_adjoint T ht, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hE : ∀ᵐ k ∂(T.spec x), T.m ≤ k.2.2 := by
    have g1 : ∀ᵐ k ∂(T.spec x), ¬ mass k < T.m := ae_iff.2 (measure_mono_null (fun k hk => not_not.1 hk) (T.gap x hx))
    have g2 : ∀ᵐ k ∂(T.spec x), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := T.spec_cone x
    filter_upwards [g1, g2] with k h3 h4
    have h5 : mass k ≤ k.2.2 := by
      rw [mass, Real.sqrt_le_left h4.1]
      nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]
    exact (not_lt.1 h3).trans h5
  have hn : ∀ k : Vec3, T.m ≤ k.2.2 → ‖LimB.eE (t : ℂ) k‖ ≤ Real.exp (-(T.m * t)) := fun k hk => by
    rw [LimB.eE, Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (-((t : ℂ) * (k.2.2 : ℂ))).re = -(t * k.2.2) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [this]
    nlinarith
  have h3 : ‖T.heat t x‖ ^ 2 ≤ (Real.exp (-(T.m * t)) * ‖x‖) ^ 2 := by
    have h4 : ‖((‖T.heat t x‖ ^ 2 : ℝ) : ℂ)‖ ≤ Real.exp (-(T.m * t)) * Real.exp (-(T.m * t)) * ‖x‖ ^ 2 := by
      rw [← h2, h1, ← LimB.spec_univ]
      refine norm_integral_le_of_norm_le_const (hE.mono fun k hk => ?_)
      rw [norm_mul]
      exact mul_le_mul (hn k hk) (hn k hk) (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
    exact h4.trans (le_of_eq (by ring))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- `e^{-tH}` is close to the projection to the vacuum. -/
theorem heat_near_vp {t : ℝ} (ht : 0 ≤ t) : ‖T.heat t - vp T‖ ≤ Real.exp (-(T.m * t)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => ?_
  have h1 : (T.heat t - vp T) x = T.heat t (vq T x) := by
    rw [vq_apply, map_sub, map_smul, Basics.heat_vac t ht]
    rfl
  rw [h1]
  exact (heat_gap T ht _ (vac_vq T x)).trans (mul_le_mul_of_nonneg_left (vq_norm T x) (Real.exp_pos _).le)

variable {ι : Type} [Fintype ι]

theorem occ_def : (T.occ : T.HH ι →L[ℂ] T.HH ι) = HT.map fun _ => vq T := rfl

theorem occ_occ (x : T.HH ι) : T.occ (T.occ x) = T.occ x := by
  have h1 : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp T.occ = T.occ := by
    rw [occ_def]
    refine (HT.map_comp _ _).trans (congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun x => vq_vq T x))
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) h1

theorem occ_occupied (x : T.HH ι) : T.Occupied (T.occ x) := occ_occ T x

theorem occ_norm (x : T.HH ι) : ‖T.occ x‖ ≤ ‖x‖ := by
  have h1 : ‖(T.occ : T.HH ι →L[ℂ] T.HH ι)‖ ≤ 1 := by
    rw [occ_def]
    refine (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact vq_norm T x
  exact ((T.occ : T.HH ι →L[ℂ] T.HH ι).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

/-- Commuting factors give commuting operators. -/
theorem map_commute {A B : T.H →L[ℂ] T.H} (h : ∀ x, A (B x) = B (A x)) : Commute (HT.map fun _ : ι => A : T.HH ι →L[ℂ] T.HH ι) (HT.map fun _ : ι => B) := by
  change (HT.map fun _ : ι => A : T.HH ι →L[ℂ] T.HH ι).comp (HT.map fun _ : ι => B) = (HT.map fun _ : ι => B : T.HH ι →L[ℂ] T.HH ι).comp (HT.map fun _ : ι => A)
  rw [HT.map_comp, HT.map_comp]
  exact congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun x => h x)

theorem occ_step : Commute (T.stepH ι) (T.occ : T.HH ι →L[ℂ] T.HH ι) := map_commute T fun x => (vq_heat T zero_le_one x).symm

theorem step_selfAdjoint : IsSelfAdjoint (T.stepH ι) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.2 ?_
  refine (HT.adjoint_map _).trans (congrArg HT.map (funext fun i => LimB.heat_adjoint T zero_le_one))

/-- Functions of the energy commute with the projection. -/
theorem occ_cfc (g : ℝ → ℝ) (x : T.HH ι) : T.occ (cfc g (T.stepH ι) x) = cfc g (T.stepH ι) (T.occ x) :=
  (congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) ((occ_step T (ι := ι)).cfc_real g).eq).symm

/-- **Occupied vectors have no energies below `m`.** -/
theorem occ_low [Nonempty ι] {v : T.HH ι} (hv : T.Occupied v) {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x ≤ Real.exp (-T.m), g x = 0) : cfc g (T.stepH ι) v = 0 := by
  let B : T.HH ι →L[ℂ] T.HH ι := (T.stepH ι).comp T.occ
  have hB : B = HT.map fun _ : ι => (T.heat 1).comp (vq T) := HT.map_comp _ _
  have hBs : IsSelfAdjoint B := by
    rw [hB]
    refine ContinuousLinearMap.isSelfAdjoint_iff'.2 ?_
    refine (HT.adjoint_map _).trans (congrArg HT.map (funext fun i => ?_))
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
    have h1 : ∀ x y : T.H, ⟪T.heat 1 x, y⟫_ℂ = ⟪x, T.heat 1 y⟫_ℂ := fun x y => by rw [← ContinuousLinearMap.adjoint_inner_right, LimB.heat_adjoint T zero_le_one]
    have h2 : ∀ x y : T.H, ⟪vq T x, y⟫_ℂ = ⟪x, vq T y⟫_ℂ := fun x y => by
      rw [vq_apply, vq_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    change ⟪T.heat 1 (vq T x), y⟫_ℂ = ⟪x, T.heat 1 (vq T y)⟫_ℂ
    rw [h1, h2, vq_heat T zero_le_one]
  have hBn : ‖B‖ ≤ Real.exp (-T.m) := by
    rw [hB]
    refine (HT.norm_map_le _).trans ?_
    have h1 : ‖(T.heat 1).comp (vq T)‖ ≤ Real.exp (-T.m) := ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => by
      have := heat_gap T zero_le_one _ (vac_vq T x)
      rw [mul_one] at this
      exact this.trans (mul_le_mul_of_nonneg_left (vq_norm T x) (Real.exp_pos _).le)
    have h2 : Real.exp (-T.m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [T.m_pos])
    rw [Finset.prod_const, Finset.card_univ]
    calc ‖(T.heat 1).comp (vq T)‖ ^ Fintype.card ι ≤ Real.exp (-T.m) ^ Fintype.card ι := pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ ≤ Real.exp (-T.m) ^ 1 := pow_le_pow_of_le_one (Real.exp_pos _).le h2 Fintype.card_pos
      _ = _ := pow_one _
  have h1 : T.occ (cfc g (T.stepH ι) v) = cfc g B (T.occ v) := Emb.cfc_intertwine T.occ (T.stepH ι) B (step_selfAdjoint T) hBs (fun x => by
    have := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) (occ_step T (ι := ι)).eq
    change T.occ (T.stepH ι x) = T.stepH ι (T.occ (T.occ x))
    rw [occ_occ]
    exact this.symm) g hg v
  have h2 : cfc g B = 0 := by
    have h3 : cfc g B = cfc (fun _ : ℝ => (0 : ℝ)) B := cfc_congr fun x hx => h0 x (UltraCore.spectrum_mem_Icc B _ hBn x hx).2
    rw [h3, cfc_const_zero]
  rw [occ_cfc, hv, h2] at h1
  exact h1

/-- An occupied vector with energies at most `Y'` does not change under a function of the energy that is one on `[a, Y']`, `a < m`. -/
theorem occ_fun [Nonempty ι] {v : T.HH ι} (hv : T.Occupied v) {Y' a : ℝ} (ha : a ≤ T.m) (haY : a ≤ Y') (hE : EnergiesIn (T.stepH ι) (Iic Y') v) {φ : ℝ → ℝ} (hφ : Continuous (ofEnergy φ))
    (h1 : ∀ E ∈ Icc a Y', φ E = 1) : funOf φ (T.stepH ι) v = v := by
  let g : ℝ → ℝ := fun x => 1 - ofEnergy φ x
  have hg : Continuous g := continuous_const.sub hφ
  have hg0 : ∀ E ∈ Icc a Y', g (Real.exp (-E)) = 0 := fun E hE' => by
    have : ofEnergy φ (Real.exp (-E)) = φ E := by rw [ofEnergy, if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg]
    simp only [g, this, h1 E hE', sub_self]
  let g₁ : ℝ → ℝ := fun x => g (min x (Real.exp (-Y')))
  let g₂ : ℝ → ℝ := fun x => g x - g₁ x
  have hg₁ : Continuous g₁ := hg.comp (continuous_id.min continuous_const)
  have hg₂ : Continuous g₂ := hg.sub hg₁
  have e1 : cfc g₁ (T.stepH ι) v = 0 := hE g₁ hg₁ fun E hE' => by
    have : Real.exp (-Y') ≤ Real.exp (-E) := Real.exp_le_exp.2 (neg_le_neg (mem_Iic.1 hE'))
    simp only [g₁, min_eq_right this]
    exact hg0 Y' ⟨haY, le_rfl⟩
  have e2 : cfc g₂ (T.stepH ι) v = 0 := occ_low T hv hg₂ fun x hx => by
    simp only [g₂, g₁]
    rcases le_total x (Real.exp (-Y')) with hxY | hxY
    · rw [min_eq_left hxY, sub_self]
    · rw [min_eq_right hxY, hg0 Y' ⟨haY, le_rfl⟩, sub_zero]
      have hx0 : 0 < x := (Real.exp_pos _).trans_le hxY
      have h2 : -Real.log x ≤ Y' := by
        have := Real.log_le_log (Real.exp_pos _) hxY
        rw [Real.log_exp] at this
        linarith
      have h3 : a ≤ -Real.log x := by
        have := Real.log_le_log hx0 hx
        rw [Real.log_exp] at this
        linarith
      have := hg0 (-Real.log x) ⟨h3, h2⟩
      rwa [neg_neg, Real.exp_log hx0] at this
  have e3 : cfc g (T.stepH ι) v = 0 := by
    have h2 : g = fun x => g₁ x + g₂ x := by
      funext x
      simp only [g₂]
      ring
    rw [h2, cfc_add (T.stepH ι) g₁ g₂ hg₁.continuousOn hg₂.continuousOn, _root_.add_apply, e1, e2, add_zero]
  have e4 : cfc g (T.stepH ι) = 1 - funOf φ (T.stepH ι) := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (ofEnergy φ) (T.stepH ι) continuousOn_const hφ.continuousOn, cfc_const_one ℝ (T.stepH ι) (step_selfAdjoint T)]
    rfl
  rw [e4] at e3
  exact (sub_eq_zero.1 e3).symm

theorem heat_U {t : ℝ} (ht : 0 ≤ t) (a : Vec3) (x : T.H) : T.heat t (T.U a x) = T.U a (T.heat t x) := by
  have hm : Measurable fun k : Vec3 => Complex.exp (Complex.I * (mink k a : ℝ)) := by unfold mink; fun_prop
  have hn : ∀ k : Vec3, 0 ≤ k.2.2 → ‖Complex.exp (Complex.I * (mink k a : ℝ))‖ ≤ 1 := fun k _ => by
    rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  have h1 := (LimB.rep_heat T ht).comp (LimB.rep_U T a) (LimB.measurable_eE _) hm 1 (LimB.norm_eE_le (by simpa using ht)) hn
  have h2 := (LimB.rep_U T a).comp (LimB.rep_heat T ht) hm (LimB.measurable_eE _) 1 hn (LimB.norm_eE_le (by simpa using ht))
  have h3 := LimB.Rep.ext h1 (h2.congr fun k _ => mul_comm _ _)
  exact congrArg (fun A : T.H →L[ℂ] T.H => A x) h3

/-- The evolution commutes with functions of the energy and with the projection. -/
theorem evol_cfc (s : ℝ) (g : ℝ → ℝ) (x : T.HH ι) : T.evol s (cfc g (T.stepH ι) x) = cfc g (T.stepH ι) (T.evol s x) := by
  have h1 : Commute (T.stepH ι) (T.evol s : T.HH ι →L[ℂ] T.HH ι) := map_commute T fun x => heat_U T zero_le_one _ x
  exact (congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) (h1.cfc_real g).eq).symm

theorem evol_occ (s : ℝ) (x : T.HH ι) : T.evol s (T.occ x) = T.occ (T.evol s x) := by
  have h1 : Commute (T.evol s : T.HH ι →L[ℂ] T.HH ι) T.occ := map_commute T fun x => by
    have h2 : ⟪T.vac, T.U (0, 0, -s) x⟫_ℂ = ⟪T.vac, x⟫_ℂ := by
      have := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.U (0, 0, -s))).1 (T.U_norm _) T.vac x
      rwa [HR.U_vac] at this
    change T.U (0, 0, -s) (vq T x) = vq T (T.U (0, 0, -s) x)
    rw [vq_apply, vq_apply, map_sub, map_smul, HR.U_vac, h2]
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) h1.eq

end

end IsingCompleteness.Vel
