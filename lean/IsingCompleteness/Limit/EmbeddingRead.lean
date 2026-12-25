-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ReadingsN

/-!
# The probabilities of the noisy readings as functions of the readings

They are continuous, they add up to one, and each of them is zero everywhere or positive everywhere.
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators
open MeasureTheory Filter ReadingsAux ProbabilityTheory

variable {r : ℕ}

/-- The probability of the set `A` for a Gaussian vector with the mean `y` and the variances `v`. -/
noncomputable def gp (v : Fin r → NNReal) (A : Set (Fin r → ℝ)) (y : Fin r → ℝ) : ℝ := (Measure.pi fun l => gaussianReal (y l) (v l)).real A

theorem gp_nonneg (v : Fin r → NNReal) (A : Set (Fin r → ℝ)) (y : Fin r → ℝ) : 0 ≤ gp v A y := measureReal_nonneg

theorem gp_le_one (v : Fin r → NNReal) (A : Set (Fin r → ℝ)) (y : Fin r → ℝ) : gp v A y ≤ 1 := measureReal_le_one

/-- The set in the coordinates of the standard normal vector. -/
def scaled (v : Fin r → NNReal) (A : Set (Fin r → ℝ)) : Set (Fin r → ℝ) := {z | (fun l => Real.sqrt (v l) * z l) ∈ A}

theorem scaled_measurable (v : Fin r → NNReal) {A : Set (Fin r → ℝ)} (hA : MeasurableSet A) : MeasurableSet (scaled v A) :=
  (measurable_pi_iff.2 fun l => measurable_const.mul (measurable_pi_apply l) : Measurable fun (z : Fin r → ℝ) (l : Fin r) => Real.sqrt (v l) * z l) hA

/-- The probability as an integral with a density that depends on the mean. -/
theorem gp_eq (v : Fin r → NNReal) (hv : ∀ l, 0 < v l) {A : Set (Fin r → ℝ)} (hA : MeasurableSet A) (y : Fin r → ℝ) :
    gp v A y = ∫ z, shiftD (fun l => y l / Real.sqrt (v l)) z * (scaled v A).indicator (fun _ => (1 : ℝ)) z ∂(stdN (Fin r)) := by
  have hs : ∀ l, Real.sqrt (v l) ≠ 0 := fun l => (Real.sqrt_pos.2 (NNReal.coe_pos.2 (hv l))).ne'
  have hm : Measurable fun (n : Fin r → ℝ) (l : Fin r) => y l + Real.sqrt (v l) * n l :=
    measurable_pi_iff.2 fun l => measurable_const.add (measurable_const.mul (measurable_pi_apply l))
  rw [← integral_shift _ _ (measurable_const.indicator (scaled_measurable v hA))]
  unfold gp
  rw [pi_gauss_affine, map_measureReal_apply hm hA, ← integral_indicator_one (hm hA)]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  have e : (fun l => Real.sqrt (v l) * (y l / Real.sqrt (v l) + n l)) = fun l => y l + Real.sqrt (v l) * n l := funext fun l => by
    have := hs l
    field_simp
  have h : (n ∈ (fun (n : Fin r → ℝ) (l : Fin r) => y l + Real.sqrt (v l) * n l) ⁻¹' A) ↔ (fun x => y x / Real.sqrt (v x) + n x) ∈ scaled v A := by
    change _ ↔ (fun l => Real.sqrt (v l) * (y l / Real.sqrt (v l) + n l)) ∈ A
    rw [e]; rfl
  by_cases hn : n ∈ (fun (n : Fin r → ℝ) (l : Fin r) => y l + Real.sqrt (v l) * n l) ⁻¹' A
  · rw [Set.indicator_of_mem hn]; beta_reduce; rw [Set.indicator_of_mem (h.1 hn)]; rfl
  · rw [Set.indicator_of_notMem hn]; beta_reduce; rw [Set.indicator_of_notMem fun h' => hn (h.2 h')]

/-- Each probability vanishes everywhere or is positive everywhere. -/
theorem gp_zero_or_pos (v : Fin r → NNReal) (hv : ∀ l, 0 < v l) {A : Set (Fin r → ℝ)} (hA : MeasurableSet A) : (∀ y, gp v A y = 0) ∨ ∀ y, 0 < gp v A y := by
  have hAm := scaled_measurable v hA
  by_cases h0 : stdN (Fin r) (scaled v A) = 0
  · left
    intro y
    rw [gp_eq v hv hA]
    refine integral_eq_zero_of_ae ?_
    have : ∀ᵐ z ∂(stdN (Fin r)), z ∉ scaled v A := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with z hz
    rw [Set.indicator_of_notMem hz, mul_zero]; rfl
  · right
    intro y
    rw [gp_eq v hv hA, integral_pos_iff_support_of_nonneg]
    · have : Function.support (fun z => shiftD (fun l => y l / Real.sqrt (v l)) z * (scaled v A).indicator (fun _ => (1 : ℝ)) z) = scaled v A := by
        ext z
        rw [Function.mem_support]
        by_cases hz : z ∈ scaled v A
        · simp [hz, (shiftD_pos _ z).ne']
        · simp [hz]
      rw [this]
      exact pos_iff_ne_zero.2 h0
    · exact fun z => mul_nonneg (shiftD_pos _ z).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · refine integrable_shiftD_mul _ _ (measurable_const.indicator hAm) 1 fun z => ?_
      by_cases hz : z ∈ scaled v A <;> simp [hz]

theorem shiftD_le {M : ℝ} {a : Fin r → ℝ} (ha : ∀ l, |a l| ≤ M) (z : Fin r → ℝ) : shiftD a z ≤ ∏ l, (Real.exp (M * z l) + Real.exp (-M * z l)) := by
  unfold shiftD
  refine Finset.prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l _ => ?_
  have h1 : a l * z l - a l ^ 2 / 2 ≤ M * |z l| := by
    have a1 : a l * z l ≤ |a l| * |z l| := by rw [← abs_mul]; exact le_abs_self _
    have a2 := mul_le_mul_of_nonneg_right (ha l) (abs_nonneg (z l))
    have a3 := sq_nonneg (a l)
    linarith
  refine (Real.exp_le_exp.2 h1).trans ?_
  rcases abs_cases (z l) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem bound_integrable (M : ℝ) : Integrable (fun z : Fin r → ℝ => ∏ l, (Real.exp (M * z l) + Real.exp (-M * z l))) (stdN (Fin r)) :=
  Integrable.fintype_prod (𝕜 := ℝ) (f := fun (_ : Fin r) (t : ℝ) => Real.exp (M * t) + Real.exp (-M * t)) fun _ =>
    (integrable_exp_mul_gaussianReal M).add (integrable_exp_mul_gaussianReal (-M))

/-- The probabilities are continuous in the mean. -/
theorem gp_continuous (v : Fin r → NNReal) (hv : ∀ l, 0 < v l) {A : Set (Fin r → ℝ)} (hA : MeasurableSet A) : Continuous (gp v A) := by
  have hAm := scaled_measurable v hA
  set H := (scaled v A).indicator (fun _ => (1 : ℝ)) with hH
  have hHm : Measurable H := measurable_const.indicator hAm
  have hHb : ∀ z, |H z| ≤ 1 := fun z => by by_cases hz : z ∈ scaled v A <;> simp [hH, hz]
  have h1 : Continuous fun a : Fin r → ℝ => ∫ z, shiftD a z * H z ∂(stdN (Fin r)) := by
    rw [continuous_iff_continuousAt]
    intro a₀
    refine continuousAt_of_dominated (bound := fun z => ∏ l, (Real.exp ((‖a₀‖ + 1) * z l) + Real.exp (-(‖a₀‖ + 1) * z l))) ?_ ?_ (bound_integrable _) ?_
    · exact Eventually.of_forall fun a => ((continuous_shiftD a).measurable.mul hHm).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds a₀ one_pos] with a ha
      refine Eventually.of_forall fun z => ?_
      have h2 : ∀ l, |a l| ≤ ‖a₀‖ + 1 := fun l => by
        rw [← Real.norm_eq_abs]
        refine (norm_le_pi_norm a l).trans ?_
        have := norm_add_le (a - a₀) a₀
        rw [sub_add_cancel] at this
        rw [Metric.mem_ball, dist_eq_norm] at ha
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (shiftD_pos a z)]
      exact (mul_le_of_le_one_right (shiftD_pos a z).le (hHb z)).trans (shiftD_le h2 z)
    · refine Eventually.of_forall fun z => Continuous.continuousAt ?_
      unfold shiftD
      fun_prop
  have h2 : gp v A = (fun a : Fin r → ℝ => ∫ z, shiftD a z * H z ∂(stdN (Fin r))) ∘ fun y l => y l / Real.sqrt (v l) := funext fun y => gp_eq v hv hA y
  rw [h2]
  exact h1.comp (by fun_prop)

/-- The probabilities of the values add up to one. -/
theorem gp_sum (v : Fin r → NNReal) {q : ℕ} {b : (Fin r → ℝ) → Fin q} (hb : Measurable b) (y : Fin r → ℝ) : ∑ x, gp v (b ⁻¹' {x}) y = 1 := by
  unfold gp
  rw [← measureReal_biUnion_finset (fun x _ x' _ h => Set.disjoint_left.2 fun z h1 h2 => h (h1.symm.trans h2)) fun x _ => hb (measurableSet_singleton x)]
  have : (⋃ x ∈ (Finset.univ : Finset (Fin q)), b ⁻¹' {x}) = Set.univ := by ext z; simp
  rw [this, probReal_univ]

end IsingCompleteness.Emb
