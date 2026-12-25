-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyOcc

/-!
# Cutoffs of the energy

Cutoffs with a given width, the gap on occupied vectors, and the cutoffs of localized vectors of the ultraproduct, which belong to the limit theory.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Cutoffs -/

/-- A cutoff of the energy that is one on `[m / 2, d]` and zero above `e`. -/
structure IsCut (m Y Λ d e : ℝ) (ψ : ℝ → ℝ) : Prop where
  gevrey : ψ ∈ Gevrey Λ (m / 4) (21 / 20 * Y)
  one_le : 1 ≤ Λ
  range : ∀ E, 0 ≤ ψ E ∧ ψ E ≤ 1
  one : ∀ E, m / 2 ≤ E → E ≤ d → ψ E = 1
  zero : ∀ E, e < E → ψ E = 0

/-- Cutoffs of width `w` exist, with a Gevrey constant of the order `1 / w`. -/
theorem exists_cut (m Y : ℝ) (hm : 0 < m) (hY : m ≤ Y) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ d w, m ≤ d → d ≤ 26 / 25 * Y → 0 < w → w ≤ Y / 100 → ∃ ψ, IsCut m Y (A₀ * (1 + 1 / w)) d (d + w) ψ := by
  have hY0 : 0 < Y := hm.trans_le hY
  obtain ⟨A, G, hA, hG, hG01, hG1⟩ := exists_gevrey_cutoff (m / 4) (m / 2) (209 / 200 * Y) (21 / 20 * Y) (by linarith) (by linarith) (by linarith)
  obtain ⟨B, F, hB, hF, hF01, hF1⟩ := exists_gevrey_cutoff 0 1 2 3 one_pos one_le_two (by norm_num)
  obtain ⟨hGs, hGt, hGb⟩ := hG
  obtain ⟨hFs, hFt, hFb⟩ := hF
  refine ⟨A + B, by linarith, fun d w hd hd' hw hw' => ?_⟩
  set H : ℝ → ℝ := fun x => F (w⁻¹ * x + (2 - w⁻¹ * d)) with hH
  have hHs : ContDiff ℝ (⊤ : ℕ∞) H := hFs.comp (by fun_prop)
  have harg : ∀ x, w⁻¹ * x + (2 - w⁻¹ * d) = (x - d) / w + 2 := fun x => by field_simp; ring
  have hH1 : ∀ x, d - w ≤ x → x ≤ d → H x = 1 := fun x h1 h2 => by
    simp only [hH, harg]
    refine hF1 _ ⟨?_, ?_⟩
    · have : -1 ≤ (x - d) / w := by rw [le_div_iff₀ hw]; linarith
      linarith
    · have : (x - d) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      linarith
  have hH0 : ∀ x, d + w < x → H x = 0 := fun x hx => by
    simp only [hH, harg]
    by_contra hne
    have := (hFt (subset_tsupport F (Function.mem_support.2 hne))).2
    have h2 : 1 < (x - d) / w := by rw [lt_div_iff₀ hw]; linarith
    linarith
  set ψ : ℝ → ℝ := fun x => if x ≤ d then G x else H x with hψ
  have hG1' : ∀ x, m / 2 ≤ x → x ≤ d → G x = 1 := fun x h1 h2 => hG1 x ⟨h1, by linarith⟩
  have hloc : ∀ x, ψ =ᶠ[nhds x] G ∨ ψ =ᶠ[nhds x] H := fun x => by
    rcases lt_or_ge x d with hx | hx
    · left; filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [hψ, if_pos (le_of_lt hy)]
    · right
      filter_upwards [Ioi_mem_nhds (show max (m / 2) (d - w) < x from max_lt (by linarith) (by linarith))] with y hy
      by_cases hyd : y ≤ d
      · simp only [hψ, if_pos hyd]
        rw [hG1' y ((le_max_left _ _).trans (le_of_lt hy)) hyd, hH1 y ((le_max_right _ _).trans (le_of_lt hy)) hyd]
      · simp only [hψ, if_neg hyd]
  have hw1 : 0 < 1 / w := by positivity
  have hΛ1 : A ≤ (A + B) * (1 + 1 / w) := by nlinarith
  have hΛ2 : B ≤ (A + B) * (1 + 1 / w) := by nlinarith
  have hΛ3 : B * w⁻¹ ≤ (A + B) * (1 + 1 / w) := by rw [← one_div]; nlinarith
  have hΛ0 : 1 ≤ (A + B) * (1 + 1 / w) := by linarith
  refine ⟨ψ, ⟨⟨?_, ?_, ?_⟩, hΛ0, fun E => ?_, fun E h1 h2 => ?_, fun E hE => ?_⟩⟩
  · exact contDiff_iff_contDiffAt.2 fun x => (hloc x).elim (fun h => hGs.contDiffAt.congr_of_eventuallyEq h) fun h => hHs.contDiffAt.congr_of_eventuallyEq h
  · refine closure_minimal (fun x hx => ?_) isClosed_Icc
    rw [Function.mem_support] at hx
    by_cases hxd : x ≤ d
    · simp only [hψ, if_pos hxd] at hx
      exact hGt (subset_tsupport G (Function.mem_support.2 hx))
    · simp only [hψ, if_neg hxd] at hx
      refine ⟨by linarith, ?_⟩
      by_contra hc
      exact hx (hH0 x (by linarith))
  · intro k x
    have hfac : (0 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by positivity
    rcases hloc x with h | h
    · rw [h.iteratedDeriv_eq k]
      exact (hGb k x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hΛ1 _) hfac)
    · rw [h.iteratedDeriv_eq k]
      have e1 : iteratedDeriv k H x = w⁻¹ ^ k * iteratedDeriv k F (w⁻¹ * x + (2 - w⁻¹ * d)) := by
        have h1 : ContDiff ℝ k (fun z => F (z + (2 - w⁻¹ * d))) := (hFs.comp (by fun_prop)).of_le (by exact_mod_cast le_top)
        have h2 := congrFun (iteratedDeriv_comp_const_mul h1 w⁻¹) x
        simp only [hH]
        rw [h2, iteratedDeriv_comp_add_const]
      have hw0 : 0 ≤ w⁻¹ := by positivity
      rw [e1, abs_mul, abs_of_nonneg (by positivity)]
      calc w⁻¹ ^ k * |iteratedDeriv k F (w⁻¹ * x + (2 - w⁻¹ * d))| ≤ w⁻¹ ^ k * (B ^ (k + 1) * (k.factorial : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hFb k _) (by positivity)
        _ = (B * w⁻¹) ^ k * B * (k.factorial : ℝ) ^ 2 := by rw [mul_pow, pow_succ]; ring
        _ ≤ ((A + B) * (1 + 1 / w)) ^ k * ((A + B) * (1 + 1 / w)) * (k.factorial : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hΛ3 _) hΛ2 (by linarith) (by positivity)) hfac
        _ = _ := by rw [← pow_succ]
  · by_cases hE : E ≤ d
    · simp only [hψ, if_pos hE]; exact hG01 E
    · simp only [hψ, if_neg hE]; exact hF01 _
  · simp only [hψ, if_pos h2]; exact hG1' E h1 h2
  · have : ¬E ≤ d := by linarith
    simp only [hψ, if_neg this]; exact hH0 E hE

theorem IsCut.cont {m Y Λ d e : ℝ} {ψ : ℝ → ℝ} (hm : 0 < m) (h : IsCut m Y Λ d e ψ) : Continuous (ofEnergy ψ) := Clus.continuous_ofEnergy (by linarith) h.gevrey

/-! ### The energy in the limit theory -/

section energy
variable {S : ScalingSequence} (T : ScalingLimit S)

theorem heat_vac (t : ℝ) (ht : 0 ≤ t) : T.heat t T.vac = T.vac := by
  have h1 := T.locVec_one fun l => l.elim0
  have h2 := T.heat_locVec t 0 (fun l => l.elim0) (fun _ => 1) ht (fun l => l.elim0) (Emb.polyGrowth_of_bdd continuous_const ⟨1, fun _ => by simp⟩)
  rw [T.locVec_one, T.locVec_one] at h2
  exact h2

/-- The projection to the complement of the vacuum. -/
noncomputable def offVac : T.H →L[ℂ] T.H := ContinuousLinearMap.id ℂ T.H - (innerSL ℂ T.vac).smulRight T.vac

theorem offVac_ap (x : T.H) : offVac T x = x - ⟪T.vac, x⟫_ℂ • T.vac := rfl

theorem vac_inner : ⟪T.vac, T.vac⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, T.vac_norm]; simp

theorem offVac_perp (x : T.H) : ⟪T.vac, offVac T x⟫_ℂ = 0 := by
  rw [offVac_ap, inner_sub_right, inner_smul_right, vac_inner, mul_one, sub_self]

theorem offVac_idem : (offVac T).comp (offVac T) = offVac T := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, offVac_ap T (offVac T x), offVac_perp, zero_smul, sub_zero]

theorem offVac_heat (t : ℝ) (ht : 0 ≤ t) : (offVac T).comp (T.heat t) = (T.heat t).comp (offVac T) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h := (Emb.heat_positive T t ht).isSelfAdjoint
  have h1 : ⟪T.vac, T.heat t x⟫_ℂ = ⟪T.vac, x⟫_ℂ := by
    conv_lhs => rw [← ContinuousLinearMap.isSelfAdjoint_iff'.1 h]
    rw [ContinuousLinearMap.adjoint_inner_right, heat_vac T t ht]
  simp only [ContinuousLinearMap.comp_apply, offVac_ap, h1, map_sub, map_smul, heat_vac T t ht]

theorem offVac_norm_le : ‖offVac T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h2 : ⟪⟪T.vac, x⟫_ℂ • T.vac, offVac T x⟫_ℂ = 0 := by rw [inner_smul_left, offVac_perp, mul_zero]
  have h3 := norm_add_sq (𝕜 := ℂ) (⟪T.vac, x⟫_ℂ • T.vac) (offVac T x)
  rw [h2, show ⟪T.vac, x⟫_ℂ • T.vac + offVac T x = x by rw [offVac_ap]; abel] at h3
  simp only [map_zero, mul_zero, add_zero] at h3
  rw [one_mul]
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖⟪T.vac, x⟫_ℂ • T.vac‖]) (norm_nonneg x)

/-- **The gap**: on the complement of the vacuum the energy is at least `m`. -/
theorem heat_offVac_norm : ‖(T.heat 1).comp (offVac T)‖ ≤ Real.exp (-T.m) := by
  set A := (T.heat 1).comp (offVac T) with hA
  have hpos : A.IsPositive := by
    have h1 : A = (offVac T).comp ((T.heat 1).comp (ContinuousLinearMap.adjoint (offVac T))) := by
      have hself : ContinuousLinearMap.adjoint (offVac T) = offVac T := by
        refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, offVac_ap, offVac_ap, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
        ring
      rw [hself, ← ContinuousLinearMap.comp_assoc, offVac_heat T 1 zero_le_one, ContinuousLinearMap.comp_assoc, offVac_idem]
    rw [h1]
    exact (Emb.heat_positive T 1 zero_le_one).conj_adjoint _
  have hq : ∀ x, (⟪x, A x⟫_ℂ).re ≤ Real.exp (-T.m) * ‖x‖ ^ 2 := fun x => by
    have e0 : ⟪x, A x⟫_ℂ = ⟪offVac T x, T.heat 1 (offVac T x)⟫_ℂ := by
      have : A x = offVac T (T.heat 1 (offVac T x)) := by
        have h1 := congrArg (fun E => E (offVac T x)) (offVac_heat T 1 zero_le_one)
        simp only [ContinuousLinearMap.comp_apply] at h1
        rw [h1]
        have h2 := congrArg (fun E => E x) (offVac_idem T)
        simp only [ContinuousLinearMap.comp_apply] at h2
        rw [h2]; rfl
      rw [this, offVac_ap T (T.heat 1 (offVac T x)), offVac_ap T x]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
      rw [← inner_conj_symm x T.vac]
      ring
    set y := offVac T x
    have hy : T.spec y {k | mass k < T.m} = 0 := T.gap y (offVac_perp T x)
    have := T.spec_finite y
    have hcone := T.spec_cone y
    rw [e0, T.spec_heat y 1 zero_le_one, Complex.ofReal_re]
    have hE : ∀ᵐ k ∂(T.spec y), T.m ≤ k.2.2 := by
      have h1 : ∀ᵐ k ∂(T.spec y), ¬mass k < T.m := by rw [ae_iff]; simpa using hy
      have h2 : ∀ᵐ k ∂(T.spec y), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by rw [ae_iff]; exact hcone
      filter_upwards [h1, h2] with k hk1 hk2
      push Not at hk1
      have h3 : mass k ≤ k.2.2 := by
        unfold mass
        refine Real.sqrt_le_iff.2 ⟨hk2.1, ?_⟩
        nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]
      exact hk1.trans h3
    have hb : ∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec y) ≤ ∫ _, Real.exp (-T.m) ∂(T.spec y) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun k => (Real.exp_pos _).le) (integrable_const _) ?_
      filter_upwards [hE] with k hk
      exact Real.exp_le_exp.2 (by linarith)
    refine hb.trans ?_
    rw [integral_const, smul_eq_mul]
    have htot : (T.spec y).real Set.univ ≤ ‖x‖ ^ 2 := by
      have h1 := T.spec_heat y 0 le_rfl
      have h2 := T.spec_U y 0
      simp only [T.U_zero, ContinuousLinearMap.id_apply] at h2
      have h3 : ⟪y, y⟫_ℂ = ((T.spec y).real Set.univ : ℂ) := by
        rw [h2]
        have : ∀ k : Vec3, Complex.exp (Complex.I * (mink k 0 : ℝ)) = 1 := fun k => by simp [mink]
        simp only [this, integral_const, Complex.real_smul, mul_one]
      have h4 : (T.spec y).real Set.univ = ‖y‖ ^ 2 := by
        have := congrArg Complex.re h3
        rw [inner_self_eq_norm_sq_to_K] at this
        have h5 : (((‖y‖ : ℂ)) ^ 2).re = ‖y‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        simpa [h5] using this.symm
      rw [h4]
      have := (offVac T).le_of_opNorm_le (offVac_norm_le T) x
      rw [one_mul] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith [Real.exp_pos (-T.m)]
  -- a positive operator is bounded by its quadratic form
  have h0 : (0 : T.H →L[ℂ] T.H) ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.2 hpos
  refine (CStarAlgebra.norm_le_iff_le_algebraMap A (Real.exp_pos (-T.m)).le h0).2 ?_
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  have e1 : algebraMap ℝ (T.H →L[ℂ] T.H) (Real.exp (-T.m)) = ((Real.exp (-T.m) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ T.H := by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  have hs : IsSelfAdjoint (algebraMap ℝ (T.H →L[ℂ] T.H) (Real.exp (-T.m))) := (IsSelfAdjoint.all (Real.exp (-T.m))).algebraMap _
  refine ⟨hs.sub hpos.isSelfAdjoint, fun x => ?_⟩
  have h1 : (⟪x, (algebraMap ℝ (T.H →L[ℂ] T.H) (Real.exp (-T.m)) - A) x⟫_ℂ).re = Real.exp (-T.m) * ‖x‖ ^ 2 - (⟪x, A x⟫_ℂ).re := by
    rw [e1]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, Complex.sub_re]
    rw [inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    congr 2
    change (((‖x‖ : ℝ) : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hsa := (hs.sub hpos.isSelfAdjoint)
  have h2 : ⟪(algebraMap ℝ (T.H →L[ℂ] T.H) (Real.exp (-T.m)) - A) x, x⟫_ℂ = ⟪x, (algebraMap ℝ (T.H →L[ℂ] T.H) (Real.exp (-T.m)) - A) x⟫_ℂ := by
    conv_lhs => rw [← ContinuousLinearMap.isSelfAdjoint_iff'.1 hsa]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have h3 : ((⟪x, (algebraMap ℝ (T.H →L[ℂ] T.H) (Real.exp (-T.m)) - A) x⟫_ℂ).re : ℂ) = ⟪x, (algebraMap ℝ (T.H →L[ℂ] T.H) (Real.exp (-T.m)) - A) x⟫_ℂ := by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [inner_conj_symm, h2]
  rw [h2, ← h3, h1]
  exact_mod_cast sub_nonneg.2 (hq x)

variable {T} {ι : Type} [Fintype ι]

theorem occ_eq : (T.occ : T.HH ι →L[ℂ] T.HH ι) = HT.map fun _ => offVac T := rfl

theorem occ_idem (x : T.HH ι) : T.occ (T.occ x) = T.occ x := by
  have : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp T.occ = T.occ := by
    rw [occ_eq, HT.map_comp]; simp only [offVac_idem]
  exact congrArg (fun E => E x) this

theorem occ_norm_le (x : T.HH ι) : ‖T.occ x‖ ≤ ‖x‖ := by
  have h : ‖(T.occ : T.HH ι →L[ℂ] T.HH ι)‖ ≤ 1 :=
    (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => offVac_norm_le T)
  simpa using (T.occ : T.HH ι →L[ℂ] T.HH ι).le_of_opNorm_le h x

theorem stepH_pos : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => Emb.heat_positive T 1 zero_le_one

/-- Functions of the energy commute with the projection to occupied vectors. -/
theorem occ_cfc (g : ℝ → ℝ) (hg : Continuous g) (x : T.HH ι) : T.occ (cfc g (T.stepH ι) x) = cfc g (T.stepH ι) (T.occ x) := by
  refine Emb.cfc_intertwine T.occ _ _ stepH_pos.isSelfAdjoint stepH_pos.isSelfAdjoint (fun y => ?_) g hg x
  have : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (T.stepH ι) = (T.stepH ι).comp T.occ := by
    rw [occ_eq, ScalingLimit.stepH, HT.map_comp, HT.map_comp]
    simp only [offVac_heat T 1 zero_le_one]
  exact congrArg (fun E => E y) this

/-- **An occupied vector of `n` factors has energy at least `n m`.** -/
theorem occ_gap (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ t, 0 ≤ t → t ≤ Real.exp (-(T.m * Fintype.card ι)) → g t = 0) (x : T.HH ι) :
    cfc g (T.stepH ι) (T.occ x) = 0 := by
  set A' : T.HH ι →L[ℂ] T.HH ι := (T.stepH ι).comp T.occ with hA'
  have hA2 : A' = HT.map fun _ => (T.heat 1).comp (offVac T) := by rw [hA', occ_eq, ScalingLimit.stepH, HT.map_comp]
  have hpos : A'.IsPositive := by
    rw [hA2]
    refine HT.map_nonneg _ fun _ => ?_
    have hself : ContinuousLinearMap.adjoint (offVac T) = offVac T := by
      refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, offVac_ap, offVac_ap, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    have h1 : (T.heat 1).comp (offVac T) = (offVac T).comp ((T.heat 1).comp (ContinuousLinearMap.adjoint (offVac T))) := by
      rw [hself, ← ContinuousLinearMap.comp_assoc, offVac_heat T 1 zero_le_one, ContinuousLinearMap.comp_assoc, offVac_idem]
    rw [h1]
    exact (Emb.heat_positive T 1 zero_le_one).conj_adjoint _
  have hn : ‖A'‖ ≤ Real.exp (-(T.m * Fintype.card ι)) := by
    rw [hA2]
    refine (HT.norm_map_le _).trans ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => heat_offVac_norm T).trans_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    congr 1; ring
  have h1 := Emb.cfc_intertwine T.occ (T.stepH ι) A' stepH_pos.isSelfAdjoint hpos.isSelfAdjoint (fun y => by
    have : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (T.stepH ι) = A'.comp T.occ := by
      rw [hA2, occ_eq, ScalingLimit.stepH, HT.map_comp, HT.map_comp]
      congr 1; funext i
      rw [offVac_heat T 1 zero_le_one, ContinuousLinearMap.comp_assoc, offVac_idem]
    exact congrArg (fun E => E y) this) g hg x
  have h2 : cfc g A' = 0 := by
    rw [← cfc_zero ℝ A']
    refine cfc_congr fun t ht => ?_
    have h3 := UltraCore.spectrum_mem_Icc A' _ hn t ht
    have h4 := spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hpos) ht
    exact h0 t h4 h3.2
  rw [← occ_cfc g hg, h1, h2]; rfl

variable {m Y Λ d e : ℝ} {ψ : ℝ → ℝ}

theorem ecut_of_empty [IsEmpty ι] (ψ : ℝ → ℝ) : T.ecut ψ ι = ContinuousLinearMap.id ℂ _ := by unfold ScalingLimit.ecut; exact ite_eq_left ‹IsEmpty ι›

theorem ecut_of_nonempty [h : Nonempty ι] (ψ : ℝ → ℝ) : T.ecut ψ ι = funOf ψ (T.stepH ι) := by
  unfold ScalingLimit.ecut; exact ite_eq_right (not_isEmpty_iff.2 h)

theorem ecut_occ (hm : 0 < m) (h : IsCut m Y Λ d e ψ) (x : T.HH ι) : T.occ (T.ecut ψ ι x) = T.ecut ψ ι (T.occ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [ecut_of_empty]; rfl
  · rw [ecut_of_nonempty]; exact occ_cfc _ (h.cont hm) x

theorem ecut_self (ψ : ℝ → ℝ) : ContinuousLinearMap.adjoint (T.ecut ψ ι) = T.ecut ψ ι := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.1 ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [ecut_of_empty]; exact IsSelfAdjoint.one _
  · rw [ecut_of_nonempty]; exact cfc_predicate _ _

theorem ecut_norm_le (h : IsCut m Y Λ d e ψ) (x : T.HH ι) : ‖T.ecut ψ ι x‖ ≤ ‖x‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [ecut_of_empty]; exact le_rfl
  · rw [ecut_of_nonempty]
    have h1 : ‖funOf ψ (T.stepH ι)‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun t _ => ?_
      unfold ofEnergy
      split_ifs
      · simp
      · rw [Real.norm_eq_abs, abs_of_nonneg (h.range _).1]; exact (h.range _).2
    simpa using (funOf ψ (T.stepH ι)).le_of_opNorm_le h1 x

/-- The cutoff bounds the energies. -/
theorem ecut_energies (hm : 0 < m) (h : IsCut m Y Λ d e ψ) (he : 0 ≤ e) (x : T.HH ι) : EnergiesIn (T.stepH ι) (Set.Iic e) (T.ecut ψ ι x) := by
  intro g hg h0
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : T.stepH ι = 1 := by
      unfold ScalingLimit.stepH
      have : (fun _ : ι => T.heat 1) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun i => isEmptyElim i
      rw [this, HT.map_id]; rfl
    have h2 : g 1 = 0 := by simpa using h0 0 he
    rw [h1, cfc_apply_one, h2, map_zero]; rfl
  · rw [ecut_of_nonempty]
    unfold funOf
    have h1 : cfc g (T.stepH ι) (cfc (ofEnergy ψ) (T.stepH ι) x) = (cfc g (T.stepH ι) * cfc (ofEnergy ψ) (T.stepH ι)) x := rfl
    rw [h1, ← cfc_mul g _ _ hg.continuousOn (h.cont hm).continuousOn]
    have h2 : (fun t => g t * ofEnergy ψ t) = fun _ => 0 := by
      funext t
      unfold ofEnergy
      split_ifs with ht
      · rw [mul_zero]
      · push Not at ht
        rcases le_or_gt (-Real.log t) e with h3 | h3
        · have := h0 _ h3
          rw [neg_neg, Real.exp_log ht] at this
          rw [this, zero_mul]
        · rw [h.zero _ h3, mul_zero]
    rw [h2, cfc_const_zero]; rfl

/-- The cutoff does nothing on occupied vectors with energies where it is one. -/
theorem ecut_fix (hm : 0 < m) (hmT : m = T.m) (h : IsCut m Y Λ d e ψ) {Y' : ℝ} (hY : Y' ≤ d) (hd : m ≤ d) (x : T.HH ι) (hx : EnergiesIn (T.stepH ι) (Set.Iic Y') x) :
    T.ecut ψ ι (T.occ x) = T.occ x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [ecut_of_empty]; rfl
  rw [ecut_of_nonempty]
  have hc := h.cont hm
  set r := Real.exp (-d) with hr
  set r' := Real.exp (-(m / 2)) with hr'
  have hr0 : 0 < r := Real.exp_pos _
  have hrr : r ≤ r' := Real.exp_le_exp.2 (by linarith)
  have hone : ∀ t, r ≤ t → t ≤ r' → ofEnergy ψ t = 1 := fun t h1 h2 => by
    have ht : 0 < t := hr0.trans_le h1
    unfold ofEnergy
    rw [ite_eq_right (not_le.2 ht)]
    refine h.one _ ?_ ?_
    · have := (Real.log_le_iff_le_exp ht).2 h2; linarith
    · have := (Real.le_log_iff_exp_le ht).2 h1; linarith
  -- the part above the energies of `x`, and the part below the gap
  set g₁ : ℝ → ℝ := fun t => ofEnergy ψ (min t r) - 1 with hg₁
  set g₂ : ℝ → ℝ := fun t => ofEnergy ψ (max t r) - 1 with hg₂
  have hc₁ : Continuous g₁ := (hc.comp (continuous_id.min continuous_const)).sub continuous_const
  have hc₂ : Continuous g₂ := (hc.comp (continuous_id.max continuous_const)).sub continuous_const
  have hsum : ofEnergy ψ = fun t => 1 + (g₁ t + g₂ t) := by
    funext t
    simp only [hg₁, hg₂]
    rcases le_total t r with ht | ht
    · rw [min_eq_left ht, max_eq_right ht, hone r le_rfl hrr]; ring
    · rw [min_eq_right ht, max_eq_left ht, hone r le_rfl hrr]; ring
  have k₁ : cfc g₁ (T.stepH ι) (T.occ x) = 0 := by
    rw [← occ_cfc g₁ hc₁, hx g₁ hc₁ fun E hE => ?_, map_zero]
    have : r ≤ Real.exp (-E) := Real.exp_le_exp.2 (by linarith [Set.mem_Iic.1 hE])
    simp only [hg₁, min_eq_right this, hone r le_rfl hrr, sub_self]
  have k₂ : cfc g₂ (T.stepH ι) (T.occ x) = 0 := by
    refine occ_gap g₂ hc₂ (fun t ht0 ht => ?_) x
    have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h1 : t ≤ r' := ht.trans (Real.exp_le_exp.2 (by rw [← hmT]; nlinarith))
    simp only [hg₂]
    rw [hone _ (le_max_right _ _) (max_le h1 hrr), sub_self]
  unfold funOf
  have hsa := (stepH_pos (T := T) (ι := ι)).isSelfAdjoint
  rw [hsum, cfc_const_add (1 : ℝ) (fun t => g₁ t + g₂ t) (T.stepH ι) (hc₁.add hc₂).continuousOn, cfc_add (T.stepH ι) g₁ g₂ hc₁.continuousOn hc₂.continuousOn, map_one]
  simp only [ContinuousLinearMap.add_apply, k₁, k₂, add_zero]
  rfl

/-- Too many factors: the cutoff gives zero. -/
theorem ecut_many (hm : 0 < m) (hmT : m = T.m) (h : IsCut m Y Λ d e ψ) (hc : e < m * Fintype.card ι) (hι : Nonempty ι) (x : T.HH ι) : T.ecut ψ ι (T.occ x) = 0 := by
  rw [ecut_of_nonempty]
  refine occ_gap _ (h.cont hm) (fun t ht0 ht => ?_) x
  unfold ofEnergy
  split_ifs with h0
  · rfl
  · push Not at h0
    refine h.zero _ (hc.trans_le ?_)
    have := (Real.log_le_iff_le_exp h0).2 ht
    rw [← hmT] at this; linarith

end energy

end IsingCompleteness.Asm
