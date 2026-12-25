-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersScalar

/-!
# Smooth steps in the plane of the momenta

`stp ε P` is a smooth step function on the plane, close to the indicator of the quadrant with the corner `P`. Its mixed derivative `ker ε P` is an approximate identity at `P`.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The derivative of the smooth step. -/
noncomputable def dst (x : ℝ) : ℝ := deriv Real.smoothTransition x

lemma st_hasDeriv (x : ℝ) : HasDerivAt Real.smoothTransition (dst x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt

lemma dst_continuous : Continuous dst := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)

lemma dst_zero {x : ℝ} (h : x < 0 ∨ 1 < x) : dst x = 0 := by
  unfold dst
  rcases h with h | h
  · have : Real.smoothTransition =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

lemma dst_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |dst x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn dst_continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [dst_zero (by by_contra h; push Not at h; exact hx ⟨h.1, h.2⟩), abs_zero]; exact le_max_right _ _

/-- The step of width `ε` at `a`. -/
noncomputable def st1 (ε a x : ℝ) : ℝ := Real.smoothTransition ((x - a) / ε)

/-- Its derivative. -/
noncomputable def dst1 (ε a x : ℝ) : ℝ := dst ((x - a) / ε) / ε

lemma st1_hasDeriv (ε a x : ℝ) : HasDerivAt (st1 ε a) (dst1 ε a x) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x - a) / ε) (1 / ε) x := ((hasDerivAt_id x).sub_const a).div_const ε
  have h2 := (st_hasDeriv ((x - a) / ε)).comp x h1
  rw [mul_one_div] at h2
  exact h2

lemma st1_contDiff (ε a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (st1 ε a) := Real.smoothTransition.contDiff.comp (by fun_prop)

lemma st1_mem (ε a x : ℝ) : 0 ≤ st1 ε a x ∧ st1 ε a x ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma dst1_continuous (ε a : ℝ) : Continuous (dst1 ε a) := (dst_continuous.comp (by fun_prop)).div_const _

lemma dst1_zero {ε a x : ℝ} (hε : 0 < ε) (h : ε < |x - a|) : dst1 ε a x = 0 := by
  unfold dst1
  rw [dst_zero, zero_div]
  rcases lt_abs.1 h with h | h
  · right; rwa [lt_div_iff₀ hε, one_mul]
  · left; exact div_neg_of_neg_of_pos (by linarith) hε

lemma dst1_integrable {ε : ℝ} (hε : 0 < ε) (a : ℝ) : Integrable (dst1 ε a) := by
  refine (dst1_continuous ε a).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall a ε) fun x hx => dst1_zero hε ?_)
  rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hx; exact hx

lemma dst1_integral {ε : ℝ} (hε : 0 < ε) (a : ℝ) : ∫ x, dst1 ε a x = 1 := by
  have h0 : Tendsto (st1 ε a) atBot (nhds 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot a] with x hx
    exact (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)).symm)
  have h1 : Tendsto (st1 ε a) atTop (nhds 1) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (a + ε)] with x hx
    exact (Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)).symm)
  rw [integral_of_hasDerivAt_of_tendsto (st1_hasDeriv ε a) (dst1_integrable hε a) h0 h1, sub_zero]

/-- The smooth step in the plane. -/
noncomputable def stp (ε : ℝ) (P p : ℝ × ℝ) : ℝ := st1 ε P.1 p.1 * st1 ε P.2 p.2

/-- The mixed derivative of the smooth step. -/
noncomputable def ker (ε : ℝ) (P p : ℝ × ℝ) : ℝ := dst1 ε P.1 p.1 * dst1 ε P.2 p.2

lemma stp_contDiff (ε : ℝ) (P : ℝ × ℝ) : ContDiff ℝ (⊤ : ℕ∞) (stp ε P) :=
  ((st1_contDiff ε P.1).comp contDiff_fst).mul ((st1_contDiff ε P.2).comp contDiff_snd)

lemma stp_mem (ε : ℝ) (P p : ℝ × ℝ) : 0 ≤ stp ε P p ∧ stp ε P p ≤ 1 :=
  ⟨mul_nonneg (st1_mem _ _ _).1 (st1_mem _ _ _).1, (mul_le_mul (st1_mem _ _ _).2 (st1_mem _ _ _).2 (st1_mem _ _ _).1 zero_le_one).trans (mul_one 1).le⟩

lemma ker_continuous (ε : ℝ) (P : ℝ × ℝ) : Continuous (ker ε P) :=
  ((dst1_continuous _ _).comp continuous_fst).mul ((dst1_continuous _ _).comp continuous_snd)

lemma ker_zero {ε : ℝ} (hε : 0 < ε) {P p : ℝ × ℝ} (h : p ∉ Metric.closedBall P ε) : ker ε P p = 0 := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, not_and_or, not_le, not_le, Real.dist_eq, Real.dist_eq] at h
  unfold ker
  rcases h with h | h
  · rw [dst1_zero hε h, zero_mul]
  · rw [dst1_zero hε h, mul_zero]

lemma ker_integral {ε : ℝ} (hε : 0 < ε) (P : ℝ × ℝ) : ∫ p, ker ε P p = 1 := by
  have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (dst1 ε P.1) (dst1 ε P.2)
  rw [dst1_integral hε, dst1_integral hε, one_mul] at h
  exact h

lemma volume_square {ε : ℝ} (hε : 0 < ε) (P : ℝ × ℝ) : (volume : Measure (ℝ × ℝ)).real (Metric.closedBall P ε) = (2 * ε) ^ 2 := by
  have h : Metric.closedBall P ε = Metric.closedBall P.1 ε ×ˢ Metric.closedBall P.2 ε := (closedBall_prod_same P.1 P.2 ε).symm
  rw [h, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), pow_two]

/-- **Averages with the kernel** converge at almost every point. -/
lemma ker_ae_tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {u : ℝ × ℝ → E} (hu : LocallyIntegrable u) :
    ∀ᵐ P : ℝ × ℝ, Tendsto (fun ε : ℝ => ∫ p, ker ε P p • u p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (u P)) := by
  obtain ⟨M, hM0, hM⟩ := dst_bound
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure (ℝ × ℝ))) hu 1] with P hP
  have h1 := hP (l := nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun _ => P) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Metric.mem_closedBall_self (by simpa using (le_of_lt hε)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using h1.const_mul (4 * M ^ 2))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hB : MeasurableSet (Metric.closedBall P ε) := Metric.isClosed_closedBall.measurableSet
  have hi : IntegrableOn u (Metric.closedBall P ε) := hu.integrableOn_isCompact (isCompact_closedBall P ε)
  have hK : ∀ p, |ker ε P p| ≤ M ^ 2 / ε ^ 2 := fun p => by
    unfold ker dst1
    rw [abs_mul, abs_div, abs_div, abs_of_pos hε, div_mul_div_comm, ← pow_two ε]
    exact div_le_div_of_nonneg_right (by rw [pow_two]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0) (by positivity)
  have hzero : ∀ g : ℝ × ℝ → E, ∫ p, ker ε P p • g p = ∫ p in Metric.closedBall P ε, ker ε P p • g p := fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [ker_zero hε hp, zero_smul]).symm
  have hki : ∀ g : ℝ × ℝ → E, IntegrableOn g (Metric.closedBall P ε) → IntegrableOn (fun p => ker ε P p • g p) (Metric.closedBall P ε) := fun g hg =>
    hg.bdd_smul (M ^ 2 / ε ^ 2) (ker_continuous ε P).aestronglyMeasurable (Eventually.of_forall hK)
  have hc : IntegrableOn (fun _ : ℝ × ℝ => u P) (Metric.closedBall P ε) := integrableOn_const (measure_closedBall_lt_top).ne
  have h2 : (∫ p, ker ε P p • u p) - u P = ∫ p in Metric.closedBall P ε, ker ε P p • (u p - u P) := by
    have h3 : u P = ∫ p, ker ε P p • u P := by rw [integral_smul_const, ker_integral hε, one_smul]
    conv_lhs => rw [h3]
    rw [hzero, hzero, ← integral_sub (hki u hi) (hki _ hc)]
    simp only [smul_sub]
  rw [h2, setAverage_eq, volume_square hε, smul_eq_mul]
  calc ‖∫ p in Metric.closedBall P ε, ker ε P p • (u p - u P)‖ ≤ ∫ p in Metric.closedBall P ε, M ^ 2 / ε ^ 2 * ‖u p - u P‖ := by
        refine norm_integral_le_of_norm_le ((hi.sub hc).norm.const_mul _) (Eventually.of_forall fun p => ?_)
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hK p) (norm_nonneg _)
    _ = 4 * M ^ 2 * (((2 * id ε) ^ 2)⁻¹ * ∫ p in Metric.closedBall P (id ε), ‖u p - u P‖) := by
        rw [integral_const_mul]; simp only [id]; field_simp; ring

/-! ### The steps converge -/

/-- The indicator of the quadrant with the corner `P`. -/
noncomputable def quad (P p : ℝ × ℝ) : ℝ := if P.1 < p.1 ∧ P.2 < p.2 then 1 else 0

lemma st1_tendsto {a x : ℝ} (h : x ≠ a) : Tendsto (fun y : ℝ × ℝ => st1 y.1 y.2 x) (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhds a) (nhds (if a < x then 1 else 0)) := by
  have hε : ∀ᶠ y : ℝ × ℝ in nhdsWithin 0 (Set.Ioi 0) ×ˢ nhds a, 0 < y.1 := tendsto_fst.eventually self_mem_nhdsWithin
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_right (not_lt.2 h.le)]
    filter_upwards [hε, tendsto_snd.eventually (Ioi_mem_nhds h)] with y h1 h2
    exact (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by have : x < y.2 := h2; linarith) h1.le)).symm
  · rw [ite_eq_left h]
    have h3 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), e < (x - a) / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [hε, tendsto_snd.eventually (Iio_mem_nhds (show a < a + (x - a) / 2 by linarith)), tendsto_fst.eventually h3] with y h1 h2 h4
    have h2 : y.2 < a + (x - a) / 2 := h2
    exact (Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ h1]; linarith)).symm

/-- The filter of small widths and corners near `P`. -/
noncomputable def sm (P : ℝ × ℝ) : Filter (ℝ × (ℝ × ℝ)) := nhdsWithin 0 (Set.Ioi 0) ×ˢ nhds P

lemma stp_tendsto_L2 (P : ℝ × ℝ) {D : Set (ℝ × ℝ)} (hD : IsCompact D) :
    Tendsto (fun x : ℝ × (ℝ × ℝ) => ∫ p in D, (stp x.1 x.2 p - quad P p) ^ 2) (sm P) (nhds 0) := by
  have hq : ∀ p, 0 ≤ quad P p ∧ quad P p ≤ 1 := fun p => by unfold quad; split_ifs <;> simp
  have hqm : Measurable (quad P) := Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)) measurable_const measurable_const
  have : IsCountablyGenerated (sm P) := by unfold sm; infer_instance
  have h0 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ P.1 ∧ p.2 ≠ P.2 := by
    have h1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ P.1 := Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume P.1)
    have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ P.2 := Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume P.2)
    filter_upwards [h1, h2] with p h1 h2 using ⟨h1, h2⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict D) (l := sm P) (F := fun x p => (stp x.1 x.2 p - quad P p) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (Eventually.of_forall fun x => (((stp_contDiff x.1 x.2).continuous.measurable.sub hqm).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun x => Eventually.of_forall fun p => by
      have h1 := stp_mem x.1 x.2 p
      have h2 := hq p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (integrableOn_const hD.measure_lt_top.ne) (by
      filter_upwards [ae_restrict_of_ae h0] with p hp
      have e1 : Tendsto (fun x : ℝ × (ℝ × ℝ) => (x.1, x.2.1)) (sm P) (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhds P.1) :=
        tendsto_fst.prodMk (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
      have e2 : Tendsto (fun x : ℝ × (ℝ × ℝ) => (x.1, x.2.2)) (sm P) (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhds P.2) :=
        tendsto_fst.prodMk (continuous_snd.continuousAt.tendsto.comp tendsto_snd)
      have h3 := ((st1_tendsto hp.1).comp e1).mul ((st1_tendsto hp.2).comp e2)
      have h4 : (if P.1 < p.1 then (1 : ℝ) else 0) * (if P.2 < p.2 then 1 else 0) = quad P p := by
        unfold quad; by_cases a1 : P.1 < p.1 <;> by_cases a2 : P.2 < p.2 <;> simp [a1, a2]
      rw [h4] at h3
      have h5 := (h3.sub_const (quad P p)).pow 2
      simpa [stp, Function.comp_def] using h5)
  simpa using h

end IsingCompleteness.Fib
