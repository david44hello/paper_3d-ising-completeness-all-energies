-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutTensor

/-!
# The energies of a tensor product

1. If the energies of the factors are at most `y i`, the total energy is at most `∑ y i`.
2. If the total energy of a tensor product of vectors orthogonal to the vacuum is at most `Y`, there are bounds `y i` for the factors with `∑ y i ≤ 2 Y`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section general
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A vector that is `e^{-nH}` of a vector of the norm at most `C e^{y n}`, for every `n`, has energies at most `y`. -/
lemma energiesIn_of_pow {A : X →L[ℂ] X} (hA : A.IsPositive) (hA1 : ‖A‖ ≤ 1) {y C : ℝ} {f : X} (h : ∀ n : ℕ, ∃ f' : X, (A ^ n) f' = f ∧ ‖f'‖ ≤ C * Real.exp (y * n)) :
    EnergiesIn A (Set.Iic y) f := by
  intro g hg h0
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hC : 0 ≤ C := by
    obtain ⟨f', -, h1⟩ := h 0
    simpa using (norm_nonneg _).trans h1
  set a := Real.exp (-y) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hga : ∀ s, a ≤ s → g s = 0 := fun s hs => by
    have hs0 := ha0.trans_le hs
    have h1 := h0 (-Real.log s) (by
      have h2 := Real.log_le_log ha0 hs
      rw [ha, Real.log_exp] at h2
      exact neg_le.1 h2 |>.trans le_rfl)
    rwa [neg_neg, Real.exp_log hs0] at h1
  have hspec : ∀ s ∈ spectrum ℝ A, 0 ≤ s ∧ s ≤ 1 := fun s hs => by
    refine ⟨spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hA) hs, ?_⟩
    rcases subsingleton_or_nontrivial X with hX | hX
    · exfalso
      have : Subsingleton (X →L[ℂ] X) := ⟨fun P Q => ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
      rw [spectrum.of_subsingleton] at hs
      exact hs
    · exact (le_abs_self s).trans ((spectrum.norm_le_norm_of_mem hs).trans hA1)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  -- the bound for every `ε`
  have key : ∀ ε > 0, ‖cfc g A f‖ ≤ ε * C := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := a)) ε hε
    rw [hga a le_rfl] at hη'
    set b := max 0 (a - η) with hb
    have hb0 : 0 ≤ b := le_max_left _ _
    have hba : b < a := max_lt ha0 (by linarith)
    have hq : b / a < 1 := (div_lt_one ha0).2 hba
    have hlim : Tendsto (fun n : ℕ => (ε + M * (b / a) ^ n) * C) atTop (nhds ((ε + M * 0) * C)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb0 ha0.le) hq).const_mul M |>.const_add ε).mul_const C
    rw [mul_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    obtain ⟨f', hf', hn⟩ := h n
    have h1 : cfc g A f = cfc (fun s => g s * s ^ n) A f' := by
      rw [cfc_mul g (fun s : ℝ => s ^ n) A hg.continuousOn (continuous_id.pow n).continuousOn, cfc_pow_id A n hsa, ← hf']
      rfl
    have h2 : ‖cfc (fun s => g s * s ^ n) A‖ ≤ ε * a ^ n + M * b ^ n := by
      refine norm_cfc_le (by positivity) fun s hs => ?_
      obtain ⟨hs0, hs1⟩ := hspec s hs
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hs0]
      rcases le_or_gt a s with h3 | h3
      · rw [hga s h3, norm_zero, zero_mul]; positivity
      · rcases le_or_gt s b with h4 | h4
        · have h5 : ‖g s‖ * s ^ n ≤ M * b ^ n := mul_le_mul (hM s ⟨hs0, hs1⟩) (pow_le_pow_left₀ hs0 h4 n) (by positivity) hM0
          have h6 : 0 ≤ ε * a ^ n := by positivity
          linarith
        · have h5 : ‖g s‖ ≤ ε := by
            have h6 : dist s a < η := by
              rw [Real.dist_eq, abs_lt]
              have := (le_max_right 0 (a - η)).trans_lt h4
              constructor <;> linarith
            have := hη' h6
            rw [dist_zero_right] at this
            exact this.le
          have h6 : ‖g s‖ * s ^ n ≤ ε * a ^ n := mul_le_mul h5 (pow_le_pow_left₀ hs0 h3.le n) (by positivity) hε.le
          have h7 : 0 ≤ M * b ^ n := by positivity
          linarith
    rw [h1]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h2 _).trans ?_
    have han : Real.exp (y * n) = (a ^ n)⁻¹ := by
      rw [ha, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [han] at hn
    have han0 : 0 < a ^ n := by positivity
    calc (ε * a ^ n + M * b ^ n) * ‖f'‖ ≤ (ε * a ^ n + M * b ^ n) * (C * (a ^ n)⁻¹) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (ε + M * (b / a) ^ n) * C := by rw [div_pow]; field_simp
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := key (ε / (C + 1)) (by positivity)
  refine h1.trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end general

variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι]

lemma norm_heat_le (T : ScalingLimit S) : ‖T.heat 1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h1 := cfc_id' ℝ (T.heat 1) (TraceclassAux.heat_selfAdjoint T)
  have hsa := TraceclassAux.heat_selfAdjoint T
  have h2 : ‖T.heat 1 x‖ ^ 2 = ∫ k, Real.exp (-k.2.2) * Real.exp (-k.2.2) ∂(T.spec x) := by
    have h3 := TraceclassAux.inner_cfc_heat T (f := fun t => t * t) (continuous_id.mul continuous_id) x
    have h4 : cfc (fun t : ℝ => t * t) (T.heat 1) = T.heat 1 * T.heat 1 := by
      rw [cfc_mul (fun t : ℝ => t) (fun t => t) (T.heat 1) continuousOn_id continuousOn_id, h1]
    rw [h4] at h3
    have h5 : ⟪x, (T.heat 1 * T.heat 1) x⟫_ℂ = ⟪T.heat 1 x, T.heat 1 x⟫_ℂ := (hsa.isSymmetric x (T.heat 1 x)).symm
    rw [h5, inner_self_eq_norm_sq_to_K] at h3
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow]
    exact h3
  have hfin := T.spec_finite x
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h2, ← HR.spec_univ T x]
  have h6 : ∫ k, Real.exp (-k.2.2) * Real.exp (-k.2.2) ∂(T.spec x) ≤ ∫ _k, (1 : ℝ) ∂(T.spec x) := by
    refine integral_mono_ae (TraceclassAux.integrable_expE T (f := fun t => t * t) (continuous_id.mul continuous_id) x) (integrable_const _) ?_
    filter_upwards [TraceclassAux.exp_mem T x] with k hk
    exact mul_le_one₀ hk.2 hk.1 hk.2
  refine h6.trans (le_of_eq ?_)
  simp

/-- The spectral projections of energy and momentum commute with `e^{-H}`. -/
lemma E_heat {B : Set Vec3} (hB : MeasurableSet B) (u : T.H) : T.E B (T.heat 1 u) = T.heat 1 (T.E B u) := by
  have hBc := hB.compl
  have hsum : ∀ φ : T.H, T.E B φ + T.E Bᶜ φ = φ := fun φ => by
    rw [← HR.E_union T hB hBc disjoint_compl_right, Set.union_compl_self, HR.E_univ]
  have hrest : ∀ {A : Set Vec3} (_ : MeasurableSet A) (φ : T.H), T.spec (T.E A φ) = (T.spec φ).restrict A := fun {A} hA φ =>
    Measure.ext fun D hD => by rw [HR.spec_E_apply T hA hD, Measure.restrict_apply hD]
  have hform : ∀ {A : Set Vec3} (_ : MeasurableSet A) (φ : T.H), ⟪φ, T.E A (T.heat 1 (T.E A φ))⟫_ℂ = ((∫ k in A, Real.exp (-(1 * k.2.2)) ∂(T.spec φ) : ℝ) : ℂ) := fun {A} hA φ => by
    rw [← T.E_symm A hA, T.spec_heat _ 1 zero_le_one, hrest hA]
  have h1 := HR.clm_eq_of_form T (A := (T.E B).comp ((T.heat 1).comp (T.E B)) + (T.E Bᶜ).comp ((T.heat 1).comp (T.E Bᶜ))) (B := T.heat 1) fun φ => by
    change ⟪φ, T.E B (T.heat 1 (T.E B φ)) + T.E Bᶜ (T.heat 1 (T.E Bᶜ φ))⟫_ℂ = _
    have hint : Integrable (fun k : Vec3 => Real.exp (-(1 * k.2.2))) (T.spec φ) := by
      simpa only [one_mul] using TraceclassAux.integrable_expE T (f := fun s => s) continuous_id φ
    rw [inner_add_right, hform hB, hform hBc, T.spec_heat φ 1 zero_le_one, ← Complex.ofReal_add, integral_add_compl hB hint]
  have h2 : ∀ φ, T.E B (T.heat 1 (T.E B φ)) + T.E Bᶜ (T.heat 1 (T.E Bᶜ φ)) = T.heat 1 φ := h1
  have hd : ∀ {A D : Set Vec3} (_ : MeasurableSet A) (_ : MeasurableSet D) (_ : A ∩ D = ∅) (φ : T.H), T.E A (T.E D φ) = 0 := fun hA hD h φ => by
    rw [← T.E_inter _ _ hA hD, h, HR.E_empty]
  have hi : ∀ {A : Set Vec3} (_ : MeasurableSet A) (φ : T.H), T.E A (T.E A φ) = T.E A φ := fun hA φ => by
    rw [← T.E_inter _ _ hA hA, Set.inter_self]
  have e1 : T.E B (T.heat 1 u) = T.E B (T.heat 1 (T.E B u)) := by
    rw [← h2 u, map_add, hi hB, hd hB hBc (Set.inter_compl_self B), add_zero]
  have e2 : T.heat 1 (T.E B u) = T.E B (T.heat 1 (T.E B u)) := by
    conv_lhs => rw [← h2 (T.E B u)]
    rw [hi hB, hd hBc hB (Set.compl_inter_self B), map_zero, map_zero, add_zero]
  rw [e1, ← e2]

lemma out_stepH_positive : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => Emb.heat_positive T 1 zero_le_one

lemma norm_stepH_le : ‖T.stepH ι‖ ≤ 1 :=
  (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_heat_le T)

lemma stepH_pow_tp (n : ℕ) (x : ι → T.H) : (T.stepH ι ^ n) (HT.tp x) = HT.tp fun i => (T.heat 1 ^ n) (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change T.stepH ι ((T.stepH ι ^ n) (HT.tp x)) = _
    rw [ih, ScalingLimit.stepH, HT.map_tp]
    refine congrArg HT.tp (funext fun i => ?_)
    rw [pow_succ']
    rfl

/-- Bounds in the spectral measure and in the functional calculus. -/
lemma energiesIn_heat {y : ℝ} {x : T.H} (h : T.spec x {k | y < k.2.2} = 0) : EnergiesIn (T.heat 1) (Set.Iic y) x := fun _ hg h0 => cfc_heat_eq_zero h hg h0

/-- **The energies of a tensor product** are at most the sum of the bounds. -/
theorem energiesIn_tp {y : ι → ℝ} {x : ι → T.H} (h : ∀ i, T.spec (x i) {k | y i < k.2.2} = 0) : EnergiesIn (T.stepH ι) (Set.Iic (∑ i, y i)) (HT.tp x) := by
  refine energiesIn_of_pow (C := ∏ i, ‖x i‖) out_stepH_positive norm_stepH_le fun n => ?_
  choose u hu hun using fun i => Clus.energy_inv (Emb.heat_positive T 1 zero_le_one) (energiesIn_heat (h i)) n
  refine ⟨HT.tp u, ?_, ?_⟩
  · rw [stepH_pow_tp]; simp only [hu]
  · rw [HT.norm_tp]
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hun i).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm, Finset.sum_mul]

/-- A lower bound for the total energy. -/
lemma sum_le_of_energiesIn {Y : ℝ} {x : ι → T.H} (hE : EnergiesIn (T.stepH ι) (Set.Iic Y) (HT.tp x)) {a : ι → ℝ} (ha : ∀ i, T.spec (x i) {k | a i < k.2.2} ≠ 0) : ∑ i, a i ≤ Y := by
  by_contra hlt
  push Not at hlt
  have hmeas : ∀ i, MeasurableSet {k : Vec3 | a i < k.2.2} := fun i => measurableSet_lt measurable_const (by fun_prop)
  set Q : ι → T.H →L[ℂ] T.H := fun i => T.E {k | a i < k.2.2} with hQ
  have hQh : ∀ i v, Q i (T.heat 1 v) = T.heat 1 (Q i v) := fun i v => E_heat (hmeas i) v
  let g : ℝ → ℝ := fun s => max 0 (Real.exp (-Y) - s)
  have hg : Continuous g := by fun_prop
  have h0 : cfc g (T.stepH ι) (HT.tp x) = 0 := hE g hg fun E hE' => max_eq_left (by
    have := Real.exp_le_exp.2 (neg_le_neg (show E ≤ Y from hE')); linarith)
  have hsa : IsSelfAdjoint (T.stepH ι) := out_stepH_positive.isSelfAdjoint
  set v := HT.tp fun i => Q i (x i) with hv
  have h1 : cfc g (T.stepH ι) v = 0 := by
    have h2 := Emb.cfc_intertwine (HT.map Q) (T.stepH ι) (T.stepH ι) hsa hsa (fun u => by
      have h3 : (HT.map Q).comp (T.stepH ι) = (T.stepH ι).comp (HT.map Q) := by
        unfold ScalingLimit.stepH
        rw [HT.map_comp, HT.map_comp]
        exact congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun w => hQh i w)
      exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L u) h3) g hg (HT.tp x)
    rw [h0, map_zero, HT.map_tp] at h2
    exact h2.symm
  -- the value of the energy in `v`
  have h2 : cfc (fun s : ℝ => Real.exp (-Y) - s) (T.stepH ι) ≤ cfc g (T.stepH ι) :=
    cfc_mono (fun s _ => le_max_right _ _) (by fun_prop) hg.continuousOn
  have h3 : cfc (fun s : ℝ => Real.exp (-Y) - s) (T.stepH ι) = algebraMap ℝ _ (Real.exp (-Y)) - T.stepH ι := by
    rw [cfc_sub (fun _ => Real.exp (-Y)) (fun s : ℝ => s) (T.stepH ι) continuousOn_const continuousOn_id, cfc_const _ (T.stepH ι) hsa, cfc_id' ℝ (T.stepH ι) hsa]
  have h4 := (ContinuousLinearMap.le_def.1 h2).re_inner_nonneg_right v
  rw [h3] at h4
  have h5 : (cfc g (T.stepH ι) - (algebraMap ℝ (T.HH ι →L[ℂ] T.HH ι) (Real.exp (-Y)) - T.stepH ι)) v = T.stepH ι v - ((Real.exp (-Y) : ℝ) : ℂ) • v := by
    change cfc g (T.stepH ι) v - ((algebraMap ℝ (T.HH ι →L[ℂ] T.HH ι) (Real.exp (-Y))) v - T.stepH ι v) = _
    rw [h1, Algebra.algebraMap_eq_smul_one]
    change 0 - (Real.exp (-Y) • v - T.stepH ι v) = _
    rw [zero_sub, neg_sub]
    rfl
  rw [h5, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h4
  have h6 : ⟪v, T.stepH ι v⟫_ℂ = ((∏ i, ∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec (Q i (x i))) : ℝ) : ℂ) := by
    rw [hv, ScalingLimit.stepH, HT.map_tp, HT.inner_tp, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => T.spec_heat _ 1 zero_le_one
  have h7 : ∏ i, ∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec (Q i (x i))) ≤ Real.exp (-∑ i, a i) * ‖v‖ ^ 2 := by
    rw [hv, HT.norm_tp, ← Finset.prod_pow, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun k => (Real.exp_pos _).le) fun i _ => ?_
    have hfin := T.spec_finite (Q i (x i))
    have h8 : ∀ᵐ k ∂(T.spec (Q i (x i))), Real.exp (-(1 * k.2.2)) ≤ Real.exp (-a i) := by
      have h9 : T.spec (Q i (x i)) {k | a i < k.2.2}ᶜ = 0 := by
        rw [HR.spec_E_apply T (hmeas i) (hmeas i).compl, Set.compl_inter_self, measure_empty]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h9] with k hk
      have hk' : a i < k.2.2 := not_not.1 hk
      refine Real.exp_le_exp.2 ?_
      linarith
    have hint : Integrable (fun k : Vec3 => Real.exp (-(1 * k.2.2))) (T.spec (Q i (x i))) := by
      simpa only [one_mul] using TraceclassAux.integrable_expE T (f := fun s => s) continuous_id (Q i (x i))
    refine (integral_mono_ae hint (integrable_const _) h8).trans (le_of_eq ?_)
    rw [integral_const, HR.spec_univ, smul_eq_mul, mul_comm]
  have hvn : 0 < ‖v‖ ^ 2 := by
    rw [hv, HT.norm_tp]
    refine pow_pos (Finset.prod_pos fun i _ => norm_pos_iff.2 fun h8 => ha i ?_) 2
    exact HR.spec_eq_zero T (hmeas i) h8
  rw [h6] at h4
  have h8 : 0 ≤ ∏ i, ∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec (Q i (x i))) - Real.exp (-Y) * ‖v‖ ^ 2 := by
    have e : ((∏ i, ∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec (Q i (x i))) : ℝ) : ℂ) - ((Real.exp (-Y) : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2 =
        ((∏ i, ∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec (Q i (x i))) - Real.exp (-Y) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    have h10 : 0 ≤ (((∏ i, ∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec (Q i (x i))) : ℝ) : ℂ) - ((Real.exp (-Y) : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2).re := h4
    rwa [e, Complex.ofReal_re] at h10
  have h9 : Real.exp (-∑ i, a i) < Real.exp (-Y) := Real.exp_lt_exp.2 (neg_lt_neg hlt)
  nlinarith

/-- **Bounds for the energies of the factors**, from a bound for the total energy. -/
theorem exists_bounds {Y : ℝ} {x : ι → T.H} (hE : EnergiesIn (T.stepH ι) (Set.Iic Y) (HT.tp x)) (h0 : ∀ i, x i ≠ 0) (hvac : ∀ i, ⟪T.vac, x i⟫_ℂ = 0)
    (hb : ∀ i, ∃ y : ℝ, T.spec (x i) {k | y < k.2.2} = 0) : ∃ y : ι → ℝ, (∀ i, T.m ≤ y i ∧ T.spec (x i) {k | y i < k.2.2} = 0) ∧ ∑ i, y i ≤ 2 * Y := by
  have hm := T.m_pos
  have hge : ∀ i (y : ℝ), T.spec (x i) {k | y < k.2.2} = 0 → T.m ≤ y := fun i y hy => by
    by_contra hlt
    have h1 : ∀ᵐ k ∂(T.spec (x i)), False := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy, ae_gap (hvac i)] with k a1 a2
      exact hlt (a2.trans (not_lt.1 a1))
    have h2 : T.spec (x i) Set.univ = 0 := by simpa using ae_iff.1 h1
    have h3 := HR.spec_univ T (x i)
    rw [measureReal_def, h2, ENNReal.toReal_zero] at h3
    exact h0 i (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3.symm))
  have key : ∀ i, ∃ y : ℝ, T.spec (x i) {k | y < k.2.2} = 0 ∧ T.spec (x i) {k | y / 2 < k.2.2} ≠ 0 := fun i => by
    set s := {y : ℝ | T.spec (x i) {k | y < k.2.2} = 0} with hs
    have hne : s.Nonempty := hb i
    have hbd : BddBelow s := ⟨T.m, fun y hy => hge i y hy⟩
    have h1 : T.m ≤ sInf s := le_csInf hne fun y hy => hge i y hy
    obtain ⟨y, hy, hy2⟩ := exists_lt_of_csInf_lt hne (show sInf s < 2 * sInf s by linarith)
    exact ⟨y, hy, fun h2 => absurd (csInf_le hbd h2) (by linarith)⟩
  choose y hy1 hy2 using key
  refine ⟨y, fun i => ⟨hge i _ (hy1 i), hy1 i⟩, ?_⟩
  have h1 := sum_le_of_energiesIn hE hy2
  rw [← Finset.sum_div] at h1
  linarith

/-- A tensor product of vectors orthogonal to the vacuum is occupied. -/
lemma occupied_tp {x : ι → T.H} (h : ∀ i, ⟪T.vac, x i⟫_ℂ = 0) : T.Occupied (HT.tp x) := by
  rw [ScalingLimit.Occupied, ScalingLimit.occ, HT.map_tp]
  refine congrArg HT.tp (funext fun i => ?_)
  simp [h i]

end IsingCompleteness.VelMain
