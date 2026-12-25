-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockClose

/-!
# The operator of a product of matrices of functions

The density of the product `blkMul G F` is the convolution of the densities. So the operator of the product is the double integral of the densities with the motions `G(a + b)`, and the product of the operators is the same integral with `G(a) G(b)`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

/-- A sum of integrals over any index set. -/
theorem integral_tsum_any {J X E : Type} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : J → X → E) (hi : ∀ j, Integrable (f j) μ)
    (hs : Summable fun j => ∫ x, ‖f j x‖ ∂μ) (h0 : ∀ j, ∫ x, ‖f j x‖ ∂μ = 0 → ∀ x, f j x = 0) : ∑' j, ∫ x, f j x ∂μ = ∫ x, ∑' j, f j x ∂μ := by
  set s : Set J := {j | ∫ x, ‖f j x‖ ∂μ ≠ 0} with hsdef
  have hc : s.Countable := hs.countable_support
  have hc' : Countable s := hc.to_subtype
  have h1 : ∀ j ∉ s, ∀ x, f j x = 0 := fun j hj => h0 j (not_not.1 hj)
  have e1 : ∀ g : J → E, (∀ j ∉ s, g j = 0) → ∑' j, g j = ∑' j : s, g j := fun g hg =>
    (tsum_subtype_eq_of_support_subset fun j hj => by_contra fun h => hj (hg j h)).symm
  rw [e1 _ fun j hj => by simp [h1 j hj], integral_tsum_of_summable_integral_norm (fun j : s => hi j) (hs.subtype s)]
  exact integral_congr_ae (Eventually.of_forall fun x => (e1 _ fun j hj => h1 j hj x).symm)

section scalar
variable {ν : Type} [Fintype ν]

/-- The density of a product of two functions. -/
theorem hat_mul {F G : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFs : HasCompactSupport F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGs : HasCompactSupport G) (σ : ν → Par) :
    ∫ b, hatF G (σ - b) * hatF F b = hatF (fun l => G l * F l) σ := by
  have hFi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFs
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGs
  have hh := hatF_integrable hF hFs
  have hi : Integrable (Function.uncurry fun (l : ν → Pt) (b : ν → Par) => G l * Complex.exp (-(Complex.I * (phase l (σ - b) : ℂ))) * hatF F b) (volume.prod volume) := by
    refine (hGi.norm.mul_prod hh.norm).mono' ?_ (Eventually.of_forall fun q => ?_)
    · refine AEStronglyMeasurable.mul (hGi.aestronglyMeasurable.comp_fst.mul (Continuous.aestronglyMeasurable ?_)) hh.aestronglyMeasurable.comp_snd
      have h1 := continuous_phase.comp (Continuous.prodMk (continuous_fst (X := ν → Pt) (Y := ν → Par)) (continuous_const.sub continuous_snd : Continuous fun q : (ν → Pt) × (ν → Par) => σ - q.2))
      exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp h1)).neg)
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_exp_phase, mul_one]
  have h1 := integral_integral_swap hi
  have h2 : ∀ b, ∫ l, G l * Complex.exp (-(Complex.I * (phase l (σ - b) : ℂ))) * hatF F b = ((cF ν : ℝ) : ℂ)⁻¹ * (hatF G (σ - b) * hatF F b) := fun b => by
    rw [integral_mul_const]
    have h3 : hatF G (σ - b) = ((cF ν : ℝ) : ℂ) * ∫ l, G l * Complex.exp (-(Complex.I * (phase l (σ - b) : ℂ))) := by unfold hatF cF; push_cast; rfl
    have h4 : ((cF ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast cF_pos.ne'
    rw [h3]; field_simp
  have h5 : ∀ l, ∫ b, G l * Complex.exp (-(Complex.I * (phase l (σ - b) : ℂ))) * hatF F b = G l * F l * Complex.exp (-(Complex.I * (phase l σ : ℂ))) := fun l => by
    rw [inversion hF.continuous hFi hh l, mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only
    have h6 : Complex.exp (-(Complex.I * (phase l (σ - b) : ℂ))) = Complex.exp (Complex.I * (phase l b : ℂ)) * Complex.exp (-(Complex.I * (phase l σ : ℂ))) := by
      rw [← Complex.exp_add, phase_sub_right]; congr 1; push_cast; ring
    rw [h6]; ring
  simp only [h2, h5] at h1
  rw [integral_const_mul] at h1
  have h4 : ((cF ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast cF_pos.ne'
  have h7 : hatF (fun l => G l * F l) σ = ((cF ν : ℝ) : ℂ) * ∫ l, G l * F l * Complex.exp (-(Complex.I * (phase l σ : ℂ))) := by unfold hatF cF; push_cast; rfl
  rw [h7, h1, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]

end scalar

section mat
variable {H W W' W'' : Type} {n : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {z'' : W'' → Fin n → Plane}
  {R lam A A' : ℝ} {K : ℕ → ℝ} {F : W → W' → (Fin n → Pt) → ℂ} {G : W' → W'' → (Fin n → Pt) → ℂ}

/-- The profile with its constant. -/
noncomputable def rhoP (R : ℝ) (K : ℕ → ℝ) (n M : ℕ) (A lam : ℝ) (a : Fin n → Par) : ℝ := hatC R K n M * A * prof M lam a

theorem rhoP_int (R : ℝ) (K : ℕ → ℝ) {n M : ℕ} (hM : 5 * n < M) (A : ℝ) {lam : ℝ} (hl : 0 < lam) : Integrable (rhoP R K n M A lam) := (prof_integrable (by rwa [Fintype.card_fin]) hl).const_mul _

theorem prof_le_one (M : ℕ) (lam : ℝ) (a : Fin n → Par) : prof M lam a ≤ 1 := by
  unfold prof
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (lam⁻¹ • a)]) (by simp)

theorem prof_continuous (M : ℕ) (lam : ℝ) : Continuous (prof (ν := Fin n) M lam) := by
  have h1 : Continuous fun a : Fin n → Par => 1 + ‖lam⁻¹ • a‖ := continuous_const.add (continuous_const_smul _).norm
  exact h1.rpow_const fun a => Or.inl (ne_of_gt (show (0 : ℝ) < 1 + ‖lam⁻¹ • a‖ by positivity))

/-- The convolution of the two profiles. -/
theorem conv_int (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (σ : Fin n → Par) : Integrable fun b => rhoP R K n (5 * n + 1) A' lam (σ - b) * rhoP R K n (5 * n + 1) A lam b := by
  refine ((rhoP_int (M := 5 * n + 1) R K (by omega) A hF.lam_pos).const_mul (hatC R K n (5 * n + 1) * A')).mono' ?_ (Eventually.of_forall fun b => ?_)
  · unfold rhoP
    exact ((continuous_const.mul ((prof_continuous _ _).comp (continuous_const.sub continuous_id))).mul (continuous_const.mul (prof_continuous _ _))).aestronglyMeasurable
  · have h1 : 0 ≤ rhoP R K n (5 * n + 1) A' lam (σ - b) := hG.rho_nonneg _ _
    have h2 : 0 ≤ rhoP R K n (5 * n + 1) A lam b := hF.rho_nonneg _ _
    rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
    refine mul_le_mul_of_nonneg_right ?_ h2
    exact mul_le_of_le_one_right (mul_nonneg (hatC_nonneg _ _ _ _) hG.amp) (prof_le_one _ _ _)

/-- The finite sums of the products of the densities. -/
theorem sum_conv_le (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (σ : Fin n → Par) (w : W) (t : Finset W') (s : Finset W'') :
    ∑ w' ∈ t, ∑ w'' ∈ s, ∫ b, ‖hatF (G w' w'') (σ - b) * hatF (F w w') b‖ ≤ ∫ b, rhoP R K n (5 * n + 1) A' lam (σ - b) * rhoP R K n (5 * n + 1) A lam b := by
  have hi : ∀ w' w'', Integrable fun b => ‖hatF (G w' w'') (σ - b) * hatF (F w w') b‖ := fun w' w'' => by
    refine (((hF.hat_integrable w w').norm.const_mul (hatC R K n (5 * n + 1) * A')).mono' (((hG.hat_continuous w' w'').comp (continuous_const.sub continuous_id)).mul (hF.hat_continuous w w')).norm.aestronglyMeasurable
      (Eventually.of_forall fun b => ?_))
    rw [norm_norm, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hG.hat_le (5 * n + 1) w' w'' (σ - b)).trans (mul_le_of_le_one_right (mul_nonneg (hatC_nonneg _ _ _ _) hG.amp) (prof_le_one _ _ _))) (norm_nonneg _)
  simp only [← integral_finsetSum _ fun w'' _ => hi _ w'']
  rw [← integral_finsetSum _ fun w' _ => integrable_finsetSum _ fun w'' _ => hi w' w'']
  refine integral_mono (integrable_finsetSum _ fun w' _ => integrable_finsetSum _ fun w'' _ => hi w' w'') (conv_int hF hG σ) fun b => ?_
  simp only [norm_mul]
  calc ∑ w' ∈ t, ∑ w'' ∈ s, ‖hatF (G w' w'') (σ - b)‖ * ‖hatF (F w w') b‖ = ∑ w' ∈ t, (∑ w'' ∈ s, ‖hatF (G w' w'') (σ - b)‖) * ‖hatF (F w w') b‖ := Finset.sum_congr rfl fun w' _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ w' ∈ t, rhoP R K n (5 * n + 1) A' lam (σ - b) * ‖hatF (F w w') b‖ := Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_right (hG.hat_row _ w' s _) (norm_nonneg _)
    _ = rhoP R K n (5 * n + 1) A' lam (σ - b) * ∑ w' ∈ t, ‖hatF (F w w') b‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hF.hat_row _ w t b) (hG.rho_nonneg _ _)

/-- The product of two functions of the matrices. -/
theorem pair_smooth (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (w : W) (w' : W') (w'' : W'') (σ : Fin n → Par) :
    ∫ b, hatF (G w' w'') (σ - b) * hatF (F w w') b = hatF (fun l => G w' w'' l * F w w' l) σ := hat_mul (hF.smooth w w') (hF.compact w w') (hG.smooth w' w'') (hG.compact w' w'') σ

/-- The density of the product matrix is the sum of the convolutions. -/
theorem hat_blkMul (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (w : W) (w'' : W'') : Integrable (blkMul G F w w'') ∧ ∀ σ : Fin n → Par,
    hatF (blkMul G F w w'') σ = ∑' w', ∫ b, hatF (G w' w'') (σ - b) * hatF (F w w') b := by
  have hGb : ∀ w' l, ‖G w' w'' l‖ ≤ K 0 * A' := fun w' l => by simpa using hG.row 0 w' l {w''}
  have hFs : ∀ l (t : Finset W'), ∑ w' ∈ t, ‖F w w' l‖ ≤ K 0 * A := fun l t => by simpa using hF.row 0 w l t
  have hGi : ∀ w', Integrable fun l => G w' w'' l * F w w' l := fun w' => ((hG.smooth w' w'').continuous.mul (hF.smooth w w').continuous).integrable_of_hasCompactSupport (hF.compact w w').mul_left
  set V := volume.real (Metric.closedBall (0 : Fin n → Pt) R) with hV
  have hsum : Summable fun w' => ∫ l, ‖G w' w'' l * F w w' l‖ := by
    refine summable_of_sum_le (c := V * (|K 0 * A'| * (K 0 * A))) (fun _ => integral_nonneg fun _ => norm_nonneg _) fun t => ?_
    rw [← integral_finsetSum _ fun w' _ => (hGi w').norm]
    have h1 : ∫ l, ∑ w' ∈ t, ‖G w' w'' l * F w w' l‖ = ∫ l in Metric.closedBall (0 : Fin n → Pt) R, ∑ w' ∈ t, ‖G w' w'' l * F w w' l‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun l hl => Finset.sum_eq_zero fun w' _ => by
        have : F w w' l = 0 := by by_contra h0; exact hl (by simpa using hF.supp w w' l h0)
        rw [this, mul_zero, norm_zero]).symm
    rw [h1]
    refine (setIntegral_mono_on (g := fun _ => |K 0 * A'| * (K 0 * A)) ((integrable_finsetSum _ fun w' _ => (hGi w').norm).integrableOn) (integrableOn_const (measure_closedBall_lt_top).ne) Metric.isClosed_closedBall.measurableSet fun l _ => ?_).trans
      (le_of_eq (by rw [setIntegral_const, smul_eq_mul]))
    simp only [norm_mul]
    calc ∑ w' ∈ t, ‖G w' w'' l‖ * ‖F w w' l‖ ≤ ∑ w' ∈ t, |K 0 * A'| * ‖F w w' l‖ := Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_right ((hGb w' l).trans (le_abs_self _)) (norm_nonneg _)
      _ = |K 0 * A'| * ∑ w' ∈ t, ‖F w w' l‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hFs l t) (abs_nonneg _)
  have hzero : ∀ w', ∫ l, ‖G w' w'' l * F w w' l‖ = 0 → ∀ l, G w' w'' l * F w w' l = 0 := fun w' h l => by
    have hc : Continuous fun l => ‖G w' w'' l * F w w' l‖ := ((hG.smooth w' w'').continuous.mul (hF.smooth w w').continuous).norm
    have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hGi w').norm).1 h
    have h2 := (Continuous.ae_eq_iff_eq (μ := volume) hc continuous_zero).1 h1
    exact norm_eq_zero.1 (congrFun h2 l)
  have hexp : ∀ (σ : Fin n → Par) (l : Fin n → Pt), ‖Complex.exp (-(Complex.I * (phase l σ : ℂ)))‖ = 1 := fun σ l => norm_exp_phase _
  -- the product matrix is integrable
  have hpt : ∀ l (t : Finset W'), ∑ w' ∈ t, ‖G w' w'' l * F w w' l‖ ≤ |K 0 * A'| * (K 0 * A) := fun l t => by
    simp only [norm_mul]
    calc ∑ w' ∈ t, ‖G w' w'' l‖ * ‖F w w' l‖ ≤ ∑ w' ∈ t, |K 0 * A'| * ‖F w w' l‖ := Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_right ((hGb w' l).trans (le_abs_self _)) (norm_nonneg _)
      _ = |K 0 * A'| * ∑ w' ∈ t, ‖F w w' l‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hFs l t) (abs_nonneg _)
  have hps : ∀ l, Summable fun w' => ‖G w' w'' l * F w w' l‖ := fun l => summable_of_sum_le (fun _ => norm_nonneg _) (hpt l)
  have hint : Integrable (blkMul G F w w'') := by
    set s : Set W' := {w' | ∫ l, ‖G w' w'' l * F w w' l‖ ≠ 0} with hsdef
    have hc' : Countable s := (hsum.countable_support).to_subtype
    have h1 : ∀ w' ∉ s, ∀ l, G w' w'' l * F w w' l = 0 := fun w' hw' => hzero w' (not_not.1 hw')
    have h2 : blkMul G F w w'' = fun l => ∑' w' : s, G w' w'' l * F w w' l := funext fun l =>
      (tsum_subtype_eq_of_support_subset fun w' hw' => by_contra fun h => hw' (h1 w' h l)).symm
    have hmeas : AEStronglyMeasurable (blkMul G F w w'') volume := by
      rw [h2]
      refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun (t : Finset s) l => ∑ w' ∈ t, G w' w'' l * F w w' l) (fun t => ?_) (Eventually.of_forall fun l => ((hps l).of_norm.subtype s).hasSum)
      exact (integrable_finsetSum t fun w' _ => hGi w').aestronglyMeasurable
    have hb : Integrable (Set.indicator (Metric.closedBall (0 : Fin n → Pt) R) fun _ => |K 0 * A'| * (K 0 * A)) :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const (measure_closedBall_lt_top).ne)
    refine hb.mono' hmeas (Eventually.of_forall fun l => ?_)
    by_cases hl : l ∈ Metric.closedBall (0 : Fin n → Pt) R
    · rw [Set.indicator_of_mem hl]
      exact (norm_tsum_le_tsum_norm (hps l)).trans ((hps l).tsum_le_of_sum_le (hpt l))
    · rw [Set.indicator_of_notMem hl]
      have h0 : blkMul G F w w'' l = 0 := by
        unfold blkMul
        refine (tsum_congr fun w' => ?_).trans tsum_zero
        have : F w w' l = 0 := by by_contra h0; exact hl (by simpa using hF.supp w w' l h0)
        rw [this, mul_zero]
      rw [h0, norm_zero]
  refine ⟨hint, fun σ => ?_⟩
  have hi' : ∀ w', Integrable fun l => G w' w'' l * F w w' l * Complex.exp (-(Complex.I * (phase l σ : ℂ))) := fun w' => by
    refine (hGi w').norm.mono' ((hGi w').aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)) (Eventually.of_forall fun l => by rw [norm_mul _ (Complex.exp _), hexp, mul_one])
    have := continuous_phase.comp (Continuous.prodMk (continuous_id (X := Fin n → Pt)) (continuous_const (y := σ)))
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp this)).neg)
  have hn : ∀ w', ∫ l, ‖G w' w'' l * F w w' l * Complex.exp (-(Complex.I * (phase l σ : ℂ)))‖ = ∫ l, ‖G w' w'' l * F w w' l‖ := fun w' =>
    integral_congr_ae (Eventually.of_forall fun l => by simp only [norm_mul _ (Complex.exp _), hexp, mul_one])
  have h3 := integral_tsum_any (μ := volume) (fun w' l => G w' w'' l * F w w' l * Complex.exp (-(Complex.I * (phase l σ : ℂ)))) hi' (by simpa only [hn] using hsum) fun w' h l => by
    rw [hzero w' (by rwa [hn] at h) l, zero_mul]
  have h4 : ∀ f : (Fin n → Pt) → ℂ, hatF f σ = ((cF (Fin n) : ℝ) : ℂ) * ∫ l, f l * Complex.exp (-(Complex.I * (phase l σ : ℂ))) := fun f => by unfold hatF cF; push_cast; rfl
  rw [h4]
  simp only [pair_smooth hF hG, h4]
  rw [tsum_mul_left, h3]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only [blkMul]
  rw [tsum_mul_right]

end mat

end Blk

end IsingCompleteness
