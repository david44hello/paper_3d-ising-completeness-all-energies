-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockApply

/-!
# The box of motions
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section box
variable {ν : Type} [Fintype ν]

/-- The indicator function of the box. -/
noncomputable def chi (r : ℝ) (a : ν → Par) : ℝ := Set.indicator (Metric.closedBall 0 r) (fun _ => 1) a

/-- The volume of the box. -/
noncomputable def vbox (ν : Type) [Fintype ν] (r : ℝ) : ℝ := volume.real (Metric.closedBall (0 : ν → Par) r)

theorem chi_nonneg (r : ℝ) (a : ν → Par) : 0 ≤ chi r a := Set.indicator_nonneg (fun _ _ => zero_le_one) _
theorem chi_le (r : ℝ) (a : ν → Par) : chi r a ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) a
theorem chi_measurable (r : ℝ) : Measurable (chi (ν := ν) r) := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
theorem chi_mem {r : ℝ} {a : ν → Par} (h : ‖a‖ ≤ r) : chi r a = 1 := Set.indicator_of_mem (by simpa using h) _
theorem chi_not_mem {r : ℝ} {a : ν → Par} (h : ¬ ‖a‖ ≤ r) : chi r a = 0 := Set.indicator_of_notMem (by simpa using h) _

theorem chi_sq (r : ℝ) (a : ν → Par) : chi r a ^ 2 = chi r a := by
  by_cases h : ‖a‖ ≤ r
  · rw [chi_mem h, one_pow]
  · rw [chi_not_mem h]; norm_num

theorem chi_integrable (r : ℝ) : Integrable (chi (ν := ν) r) :=
  (integrableOn_const (μ := volume) (measure_closedBall_lt_top (x := (0 : ν → Par)) (r := r)).ne).integrable_indicator Metric.isClosed_closedBall.measurableSet

theorem chi_integral (r : ℝ) : ∫ a : ν → Par, chi r a = vbox ν r := by
  unfold chi vbox
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

theorem vbox_eq {r : ℝ} (hr : 0 ≤ r) : vbox ν r = r ^ (5 * Fintype.card ν) * volume.real (Metric.ball (0 : ν → Par) 1) := by
  unfold vbox
  rw [Measure.addHaar_real_closedBall _ _ hr, finrank_par]

theorem vbox_pos {r : ℝ} (hr : 0 < r) : 0 < vbox ν r := by
  rw [vbox_eq hr.le]
  exact mul_pos (pow_pos hr _) (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)

/-- The part of the box that stays in the box. -/
noncomputable def omg (r : ℝ) (b : ν → Par) : ℝ := (vbox ν r)⁻¹ * ∫ a, chi r (b + a) * chi r a

theorem omg_int (r : ℝ) (b : ν → Par) : Integrable fun a : ν → Par => chi r (b + a) * chi r a := by
  refine (chi_integrable r).mono' (((chi_measurable r).comp (measurable_const.add measurable_id)).mul (chi_measurable r)).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _))]
  exact mul_le_of_le_one_left (chi_nonneg _ _) (chi_le _ _)

theorem omg_bound {r : ℝ} (hr : 0 < r) (b : ν → Par) : 0 ≤ 1 - omg r b ∧ 1 - omg r b ≤ 5 * Fintype.card ν * ‖b‖ / r := by
  have hV := vbox_pos (ν := ν) hr
  have h1 : ∫ a : ν → Par, chi r (b + a) * chi r a ≤ vbox ν r := by
    rw [← chi_integral]
    exact integral_mono (omg_int r b) (chi_integrable r) fun a => mul_le_of_le_one_left (chi_nonneg _ _) (chi_le _ _)
  have h2 : 1 - 5 * Fintype.card ν * ‖b‖ / r ≤ omg r b := by
    by_cases hb : ‖b‖ ≤ r
    · have h3 : vbox ν (r - ‖b‖) ≤ ∫ a : ν → Par, chi r (b + a) * chi r a := by
        rw [← chi_integral]
        refine integral_mono (chi_integrable _) (omg_int r b) fun a => ?_
        by_cases ha : ‖a‖ ≤ r - ‖b‖
        · simp only
          rw [chi_mem ha, chi_mem (show ‖b + a‖ ≤ r by linarith [norm_add_le b a]), chi_mem (show ‖a‖ ≤ r by linarith [norm_nonneg b]), one_mul]
        · simp only
          rw [chi_not_mem ha]; exact mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _)
      have h4 : (1 - ‖b‖ / r) ^ (5 * Fintype.card ν) * vbox ν r = vbox ν (r - ‖b‖) := by
        rw [vbox_eq hr.le, vbox_eq (by linarith), ← mul_assoc, ← mul_pow, sub_mul, div_mul_cancel₀ _ hr.ne', one_mul]
      have h5 : 1 + ((5 * Fintype.card ν : ℕ) : ℝ) * (-(‖b‖ / r)) ≤ (1 + -(‖b‖ / r)) ^ (5 * Fintype.card ν) := one_add_mul_le_pow (by
        have : ‖b‖ / r ≤ 1 := (div_le_one hr).2 hb
        linarith) _
      have h6 : (1 - ‖b‖ / r) ^ (5 * Fintype.card ν) ≤ omg r b := by
        unfold omg
        rw [le_inv_mul_iff₀ hV, mul_comm, h4]; exact h3
      refine le_trans (le_of_eq ?_) (h5.trans ((le_of_eq (by rw [sub_eq_add_neg])).trans h6))
      push_cast; ring
    · have h3 : 0 ≤ omg r b := mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun a => mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _))
      rcases isEmpty_or_nonempty ν with hν | hν
      · exact absurd (by rw [show b = 0 from Subsingleton.elim _ _, norm_zero]; exact hr.le) hb
      · have h4 : (1 : ℝ) ≤ Fintype.card ν := by exact_mod_cast Fintype.card_pos
        have h5 : 1 ≤ 5 * Fintype.card ν * ‖b‖ / r := by
          rw [le_div_iff₀ hr]
          nlinarith [not_le.1 hb, norm_nonneg b]
        linarith
  refine ⟨?_, by linarith⟩
  have h3 : omg r b ≤ 1 := by
    unfold omg
    rw [inv_mul_le_iff₀ hV, mul_one]; exact h1
  linarith

theorem omg_measurable (r : ℝ) : AEStronglyMeasurable (omg (ν := ν) r) volume := by
  have h1 : AEStronglyMeasurable (fun p : (ν → Par) × (ν → Par) => chi r (p.1 + p.2) * chi r p.2) (volume.prod volume) :=
    (((chi_measurable r).comp (measurable_fst.add measurable_snd)).mul ((chi_measurable r).comp measurable_snd)).aestronglyMeasurable
  exact (h1.integral_prod_right').const_mul _

end box

end Blk

end IsingCompleteness
