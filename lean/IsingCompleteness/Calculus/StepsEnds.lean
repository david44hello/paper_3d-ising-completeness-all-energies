-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Block

/-!
# The first and the last step of the operators

The projection to occupied vectors commutes with functions of the total energy, and on occupied vectors of `n` factors the energy is at least `n m`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section one
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The projection of one factor to the complement of the vacuum. -/
noncomputable def offVac : T.H →L[ℂ] T.H := ContinuousLinearMap.id ℂ T.H - (innerSL ℂ T.vac).smulRight T.vac

theorem offVac_apply (ψ : T.H) : offVac T ψ = ψ - ⟪T.vac, ψ⟫_ℂ • T.vac := rfl

theorem vac_inner_vac : ⟪T.vac, T.vac⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, T.vac_norm]; simp

theorem inner_vac_offVac (ψ : T.H) : ⟪T.vac, offVac T ψ⟫_ℂ = 0 := by
  rw [offVac_apply, inner_sub_right, inner_smul_right, vac_inner_vac, mul_one, sub_self]

theorem offVac_of_inner {ψ : T.H} (h : ⟪T.vac, ψ⟫_ℂ = 0) : offVac T ψ = ψ := by
  rw [offVac_apply, h, zero_smul, sub_zero]

theorem offVac_idem : (offVac T).comp (offVac T) = offVac T :=
  ContinuousLinearMap.ext fun ψ => offVac_of_inner T (inner_vac_offVac T ψ)

theorem offVac_inner (ψ φ : T.H) : ⟪offVac T ψ, φ⟫_ℂ = ⟪ψ, offVac T φ⟫_ℂ := by
  rw [offVac_apply, offVac_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem offVac_adjoint : ContinuousLinearMap.adjoint (offVac T) = offVac T := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ => ?_).symm
  exact offVac_inner T ψ φ

theorem offVac_norm_le (ψ : T.H) : ‖offVac T ψ‖ ≤ ‖ψ‖ := by
  have h : ‖offVac T ψ‖ ^ 2 ≤ ‖ψ‖ * ‖offVac T ψ‖ := by
    have h1 : (⟪ψ, offVac T ψ⟫_ℂ) = ((‖offVac T ψ‖ ^ 2 : ℝ) : ℂ) := by
      have : offVac T ψ = offVac T (offVac T ψ) := congrArg (fun A : T.H →L[ℂ] T.H => A ψ) (offVac_idem T).symm
      rw [this, ← offVac_inner, inner_self_eq_norm_sq_to_K, ← this]; simp
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ψ (offVac T ψ)
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  rcases (norm_nonneg (offVac T ψ)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · rw [pow_two] at h; exact le_of_mul_le_mul_right h h0

theorem heat_selfAdjoint : IsSelfAdjoint (T.heat 1) := (Emb.heat_positive T 1 zero_le_one).isSelfAdjoint

theorem heat_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ψ : T.H) : T.heat s (T.heat t ψ) = T.heat (s + t) ψ := by
  let L : T.H →L[ℂ] T.H := T.heat s ∘L T.heat t - T.heat (s + t)
  have h1 : Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
      (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = T.locVec d f F} ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, f, F, hf, hF, rfl⟩
    change T.heat s (T.heat t (T.locVec d f F)) - T.heat (s + t) (T.locVec d f F) = 0
    rw [T.heat_locVec t d f F ht hf hF, T.heat_locVec s d _ F hs (fun i => Emb.isTest_translate (hf i) _ ht) hF,
      T.heat_locVec (s + t) d f F (add_nonneg hs ht) hf hF, sub_eq_zero]
    congr 1
    funext i x
    simp only [translate]
    congr 1
    ext
    · simp
    · simp
    · simp only [Prod.snd_sub]
      ring
  have h2 := Submodule.topologicalClosure_minimal _ h1 L.isClosed_ker
  rw [T.locVec_dense] at h2
  have h3 : ψ ∈ LinearMap.ker L.toLinearMap := h2 trivial
  rw [LinearMap.mem_ker] at h3
  exact sub_eq_zero.1 h3

theorem norm_sq_spec (ψ : T.H) : ‖ψ‖ ^ 2 = ∫ _k : Vec3, (1 : ℝ) ∂(T.spec ψ) := by
  have h1 := T.spec_U ψ 0
  rw [T.U_zero] at h1
  have h2 : ∀ k : Vec3, mink k 0 = 0 := fun k => by simp [mink]
  simp only [h2, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h1
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_one]
  rw [← h1, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]; simp

theorem heat_sq_spec (ψ : T.H) : ‖T.heat 1 ψ‖ ^ 2 = ∫ k : Vec3, Real.exp (-(2 * k.2.2)) ∂(T.spec ψ) := by
  refine Complex.ofReal_injective ?_
  rw [← T.spec_heat ψ 2 (by norm_num)]
  have h1 : T.heat 2 ψ = T.heat 1 (T.heat 1 ψ) := by
    rw [heat_add T 1 1 zero_le_one zero_le_one]; norm_num
  have h2 : ⟪ψ, T.heat 1 (T.heat 1 ψ)⟫_ℂ = ⟪T.heat 1 ψ, T.heat 1 ψ⟫_ℂ := by
    have := (ContinuousLinearMap.isSelfAdjoint_iff'.1 (heat_selfAdjoint T))
    conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_left, this]
  rw [h1, h2, inner_self_eq_norm_sq_to_K]; simp

theorem heat_le_of_ae (ψ : T.H) (y : ℝ) (h : ∀ᵐ k ∂(T.spec ψ), y ≤ k.2.2) : ‖T.heat 1 ψ‖ ≤ Real.exp (-y) * ‖ψ‖ := by
  haveI := T.spec_finite ψ
  have hle : ∀ᵐ k ∂(T.spec ψ), Real.exp (-(2 * k.2.2)) ≤ Real.exp (-y) ^ 2 * 1 := by
    filter_upwards [h] with k hk
    rw [mul_one, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have hint : Integrable (fun k : Vec3 => Real.exp (-(2 * k.2.2))) (T.spec ψ) := by
    refine (integrable_const (Real.exp (-y) ^ 2 * 1)).mono' (by fun_prop) ?_
    filter_upwards [hle] with k hk
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h3 : ‖T.heat 1 ψ‖ ^ 2 ≤ (Real.exp (-y) * ‖ψ‖) ^ 2 := by
    rw [heat_sq_spec, mul_pow, norm_sq_spec, ← integral_const_mul]
    exact integral_mono_ae hint ((integrable_const _).const_mul _) hle
  exact le_of_sq_le_sq h3 (by positivity)

/-- The gap: `e^{-H}` is at most `e^{-m}` on the vectors orthogonal to the vacuum. -/
theorem heat_gap {ψ : T.H} (h : ⟪T.vac, ψ⟫_ℂ = 0) : ‖T.heat 1 ψ‖ ≤ Real.exp (-T.m) * ‖ψ‖ := by
  refine heat_le_of_ae T ψ T.m ?_
  have hc : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := T.spec_cone ψ
  have hg : ∀ᵐ k ∂(T.spec ψ), ¬ mass k < T.m := by
    have := T.gap ψ h
    rw [ae_iff]; simpa using this
  filter_upwards [hc, hg] with k hk hk'
  have h1 : mass k ≤ k.2.2 := by
    unfold mass
    refine (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1] : _ ≤ k.2.2 ^ 2)).trans ?_
    rw [Real.sqrt_sq hk.1]
  linarith [not_lt.1 hk']

theorem heat_offVac : (T.heat 1).comp (offVac T) = (offVac T).comp (T.heat 1) := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  have h2 : ⟪T.vac, T.heat 1 ψ⟫_ℂ = ⟪T.vac, ψ⟫_ℂ := by
    have := (ContinuousLinearMap.isSelfAdjoint_iff'.1 (heat_selfAdjoint T))
    conv_lhs => rw [← this, ContinuousLinearMap.adjoint_inner_right, Basics.heat_vac 1 zero_le_one]
  simp only [ContinuousLinearMap.comp_apply, offVac_apply, map_sub, map_smul, h2, Basics.heat_vac (T := T) 1 zero_le_one]

end one

section calculus
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- If the powers of `A` decrease on `v` like `y ^ n`, functions that vanish up to a number larger than `y` vanish on `v`. -/
theorem cfc_eq_zero {A : X →L[ℂ] X} (hA : IsSelfAdjoint A) {y x₀ : ℝ} (hy : 0 ≤ y) (hx : y < x₀) {v : X} (hv : ∀ n : ℕ, ‖(A ^ n) v‖ ≤ y ^ n * ‖v‖)
    {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x ≤ x₀, g x = 0) : cfc g A v = 0 := by
  have hx₀ : 0 < x₀ := hy.trans_lt hx
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := -‖A‖) (b := ‖A‖)).exists_bound_of_continuousOn hg.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨by simp, by simp⟩)
  have hpos : ∀ x : ℝ, 0 < max x x₀ := fun x => lt_max_of_lt_right hx₀
  have key : ∀ n : ℕ, ‖cfc g A v‖ ≤ G * ‖v‖ * (y / x₀) ^ n := fun n => by
    set h : ℝ → ℝ := fun x => g x * ((max x x₀)⁻¹) ^ n with hh
    have hc : Continuous h := hg.mul (((continuous_id.max continuous_const).inv₀ fun x => (hpos x).ne').pow n)
    have e : g = fun x => h x * x ^ n := by
      funext x
      rcases le_total x x₀ with hle | hle
      · simp [hh, h0 x hle]
      · simp only [hh, max_eq_left hle]
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (hx₀.trans_le hle).ne', one_pow, mul_one]
    have e2 : cfc g A = cfc h A * A ^ n := by
      conv_lhs => rw [e]
      rw [cfc_mul h (fun x : ℝ => x ^ n) A hc.continuousOn (continuous_id.pow n).continuousOn, cfc_pow_id A n hA]
    have h1 : ‖cfc h A‖ ≤ G * (x₀⁻¹) ^ n := by
      refine norm_cfc_le (by positivity) fun x hxs => ?_
      have hxA : |x| ≤ ‖A‖ := by
        rcases subsingleton_or_nontrivial X with hs | hs
        · have : Subsingleton (X →L[ℂ] X) := ⟨fun a b => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
          rw [spectrum.of_subsingleton] at hxs
          exact absurd hxs (Set.notMem_empty x)
        · exact spectrum.norm_le_norm_of_mem hxs
      rw [hh, norm_mul]
      refine mul_le_mul (hG x (abs_le.1 hxA)) ?_ (norm_nonneg _) hG0
      rw [norm_pow, Real.norm_of_nonneg (inv_nonneg.2 (hpos x).le)]
      exact pow_le_pow_left₀ (inv_nonneg.2 (hpos x).le) (inv_anti₀ hx₀ (le_max_right _ _)) n
    rw [e2]
    calc ‖cfc h A ((A ^ n) v)‖ ≤ G * (x₀⁻¹) ^ n * (y ^ n * ‖v‖) := (cfc h A).le_of_opNorm_le_of_le h1 (hv n)
      _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring
  have hlim : Tendsto (fun n : ℕ => G * ‖v‖ * (y / x₀) ^ n) atTop (nhds (G * ‖v‖ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hx₀).2 hx)).const_mul _
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim key)

end calculus

section many
variable {S : ScalingSequence} (T : ScalingLimit S) (ι : Type) [Fintype ι]

theorem stepH_isPositive : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => Emb.heat_positive T 1 zero_le_one

theorem stepH_isSelfAdjoint : IsSelfAdjoint (T.stepH ι) := (stepH_isPositive T ι).isSelfAdjoint

theorem occ_eq : (T.occ : T.HH ι →L[ℂ] T.HH ι) = HT.map fun _ => offVac T := rfl

theorem occ_occ : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp T.occ = T.occ := by
  rw [occ_eq, HT.map_comp]; exact congrArg HT.map (funext fun _ => offVac_idem T)

theorem occ_occ_apply (v : T.HH ι) : T.occ (T.occ v) = T.occ v := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A v) (occ_occ T ι)

theorem occupied_occ (v : T.HH ι) : T.Occupied (T.occ v) := occ_occ_apply T ι v

theorem occ_adjoint : ContinuousLinearMap.adjoint (T.occ : T.HH ι →L[ℂ] T.HH ι) = T.occ := by
  rw [occ_eq, HT.adjoint_map]; exact congrArg HT.map (funext fun _ => offVac_adjoint T)

theorem occ_norm : ‖(T.occ : T.HH ι →L[ℂ] T.HH ι)‖ ≤ 1 := by
  rw [occ_eq]
  refine (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact offVac_norm_le T ψ

theorem occ_norm_le (v : T.HH ι) : ‖T.occ v‖ ≤ ‖v‖ := by simpa using (T.occ : T.HH ι →L[ℂ] T.HH ι).le_of_opNorm_le (occ_norm T ι) v

theorem stepH_occ : (T.stepH ι).comp T.occ = T.occ.comp (T.stepH ι) := by
  rw [occ_eq, ScalingLimit.stepH, HT.map_comp, HT.map_comp]; exact congrArg HT.map (funext fun _ => heat_offVac T)

theorem commute_occ : Commute (T.stepH ι) (T.occ : T.HH ι →L[ℂ] T.HH ι) := stepH_occ T ι

/-- On occupied vectors of `n` factors `e^{-H}` is at most `e^{-n m}`. -/
theorem stepH_gap (v : T.HH ι) : ‖T.stepH ι (T.occ v)‖ ≤ Real.exp (-T.m) ^ Fintype.card ι * ‖T.occ v‖ := by
  have h1 : T.stepH ι (T.occ v) = ((T.stepH ι).comp T.occ) (T.occ v) := by rw [ContinuousLinearMap.comp_apply, occ_occ_apply]
  rw [h1, occ_eq, ScalingLimit.stepH, HT.map_comp]
  refine ContinuousLinearMap.le_of_opNorm_le _ ((HT.norm_map_le _).trans ?_) _
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun ψ => ?_
  exact (heat_gap T (inner_vac_offVac T ψ)).trans (mul_le_mul_of_nonneg_left (offVac_norm_le T ψ) (Real.exp_pos _).le)

theorem stepH_pow_gap (v : T.HH ι) (n : ℕ) : ‖(T.stepH ι ^ n) (T.occ v)‖ ≤ (Real.exp (-T.m) ^ Fintype.card ι) ^ n * ‖T.occ v‖ := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have h1 : (T.stepH ι ^ (n + 1)) (T.occ v) = (T.stepH ι ^ n) (T.occ (T.stepH ι v)) := by
      rw [pow_succ]
      change (T.stepH ι ^ n) ((T.stepH ι).comp T.occ v) = _
      rw [stepH_occ]; rfl
    rw [h1, pow_succ, mul_assoc]
    refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 : T.occ (T.stepH ι v) = T.stepH ι (T.occ v) := (congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A v) (stepH_occ T ι)).symm
    rw [h2]
    exact stepH_gap T ι v

theorem cfc_occ_eq_zero {x₀ : ℝ} (hx : Real.exp (-(Fintype.card ι * T.m)) < x₀) {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x ≤ x₀, g x = 0) (v : T.HH ι) :
    cfc g (T.stepH ι) (T.occ v) = 0 := by
  refine cfc_eq_zero (stepH_isSelfAdjoint T ι) (by positivity) ?_ (stepH_pow_gap T ι v) hg h0
  rwa [← Real.exp_nat_mul, show ((Fintype.card ι : ℕ) : ℝ) * -T.m = -(Fintype.card ι * T.m) by ring]

/-- Functions of the total energy commute with the projection to occupied vectors. -/
theorem funOf_occ (F : ℝ → ℝ) : (funOf F (T.stepH ι)).comp T.occ = (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (funOf F (T.stepH ι)) :=
  ((commute_occ T ι).cfc_real (ofEnergy F)).eq

theorem ecut_occ (F : ℝ → ℝ) : (T.ecut F ι).comp T.occ = (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (T.ecut F ι) := by
  unfold ScalingLimit.ecut
  split_ifs
  · rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  · exact funOf_occ T ι F

theorem ecut_norm {F : ℝ → ℝ} (hF : ∀ E, 0 ≤ F E ∧ F E ≤ 1) : ‖T.ecut F ι‖ ≤ 1 := by
  unfold ScalingLimit.ecut
  split_ifs
  · exact ContinuousLinearMap.norm_id_le
  · refine norm_cfc_le zero_le_one fun x _ => ?_
    unfold ofEnergy
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (hF _).1]; exact (hF _).2

theorem ecut_adjoint (F : ℝ → ℝ) : ContinuousLinearMap.adjoint (T.ecut F ι) = T.ecut F ι := by
  unfold ScalingLimit.ecut
  split_ifs
  · exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (IsSelfAdjoint.one (T.HH ι →L[ℂ] T.HH ι))
  · exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (cfc_predicate (ofEnergy F) (T.stepH ι))

theorem gevrey_zero {F : ℝ → ℝ} {Λ a b E : ℝ} (hF : F ∈ Gevrey Λ a b) (hE : b < E) : F E = 0 := by
  by_contra h
  exact absurd (hF.2.1 (subset_tsupport F h)).2 (not_le.2 hE)

/-- If there are more factors than the bound of the energies allows, the cutoff of the energy vanishes on occupied vectors. -/
theorem ecut_occ_eq_zero {F : ℝ → ℝ} {Λ a b y : ℝ} (ha : 0 < a) (hF : F ∈ Gevrey Λ a b) (hb : b < y) (hy : 0 < y) (h : y < Fintype.card ι * T.m) : (T.ecut F ι).comp T.occ = 0 := by
  have hne : ¬ IsEmpty ι := fun he => by
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at h; linarith
  have e : T.ecut F ι = funOf F (T.stepH ι) := by unfold ScalingLimit.ecut; exact dite_eq_right hne
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, e]
  refine cfc_occ_eq_zero T ι (Real.exp_lt_exp.2 (neg_lt_neg h)) (Clus.continuous_ofEnergy ha hF) (fun x hx => ?_) v
  unfold ofEnergy
  split_ifs with h0
  · rfl
  · refine gevrey_zero hF (hb.trans_le ?_)
    have := (Real.log_le_iff_le_exp (not_le.1 h0)).2 hx
    linarith

end many

section ends
variable {S : ScalingSequence} {T : ScalingLimit S} {P : CalcParam} (𝒟 : OpData P) (ι : Type) [Fintype ι]

theorem n₀_large (hm : P.m = T.m) (h : P.n₀ < Fintype.card ι) : 11 / 10 * P.Y < Fintype.card ι * T.m := by
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have h1 : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _
  have h2 : (P.n₀ : ℝ) < Fintype.card ι := by exact_mod_cast h
  rw [div_le_iff₀ P.m_pos] at h1
  rw [← hm]
  nlinarith [P.m_pos]

theorem ends_zero (hm : P.m = T.m) (h : P.n₀ < Fintype.card ι) : 𝒟.ends T ι = 0 := by
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  obtain ⟨Λ, hΛ⟩ := 𝒟.φ_gevrey
  exact ecut_occ_eq_zero T ι (by linarith [P.m_pos]) hΛ (by linarith : _ < 11 / 10 * P.Y) (by linarith) (n₀_large ι hm h)

theorem first_zero {ω : Ultrafilter ℕ} (Em : T.Embedding ω) (hm : P.m = T.m) (h : P.n₀ < Fintype.card ι) (B : Set (ι × Plane)) : 𝒟.first Em B = 0 := by
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  obtain ⟨Λ, hΛ⟩ := 𝒟.φ₁_gevrey
  unfold OpData.first
  rw [← ContinuousLinearMap.comp_assoc, ← ecut_occ, ecut_occ_eq_zero T ι (by linarith [P.m_pos]) hΛ (by linarith : _ < 11 / 10 * P.Y) (by linarith) (n₀_large ι hm h),
    ContinuousLinearMap.zero_comp]

theorem ends_norm : ‖𝒟.ends T ι‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_one₀ (ecut_norm T ι 𝒟.φ_range) (norm_nonneg _) (occ_norm T ι)

theorem ends_norm_le (v : T.HH ι) : ‖𝒟.ends T ι v‖ ≤ ‖v‖ := by simpa using (𝒟.ends T ι).le_of_opNorm_le (ends_norm 𝒟 ι) v

theorem ends_adjoint : ContinuousLinearMap.adjoint (𝒟.ends T ι) = 𝒟.ends T ι := by
  unfold OpData.ends
  rw [ContinuousLinearMap.adjoint_comp, occ_adjoint, ecut_adjoint, ecut_occ]

theorem ends_occupied (v : T.HH ι) : T.Occupied (𝒟.ends T ι v) := by
  have e : 𝒟.ends T ι = T.occ.comp (T.ecut 𝒟.φ ι) := ecut_occ T ι 𝒟.φ
  rw [e]; exact occupied_occ T ι _

end ends

end Steps
end IsingCompleteness
