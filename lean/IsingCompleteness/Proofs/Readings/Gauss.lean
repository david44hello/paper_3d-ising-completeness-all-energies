-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import IsingCompleteness.Proofs.TwoCopies
public import IsingCompleteness.Proofs.Readings.Weights

/-!
# Standard normal variables: linear images, shifts, and Bayes' rule for observed spins
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter ProbabilityTheory

/-- The standard normal law on `ℝ^κ`. -/
noncomputable def stdN (κ : Type) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (κ : Type) [Fintype κ] : IsProbabilityMeasure (stdN κ) := by unfold stdN; infer_instance

section
variable {κ : Type} [Fintype κ]

theorem stdN_char (c : κ → ℝ) :
    ∫ x, Complex.exp (((∑ j, c j * x j : ℝ) : ℂ) * Complex.I) ∂(stdN κ) = Complex.exp (((-(∑ j, c j ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 : ∀ x : κ → ℝ, Complex.exp (((∑ j, c j * x j : ℝ) : ℂ) * Complex.I) =
      ∏ j, Complex.exp ((c j : ℂ) * (x j : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  have h2 : ∀ j, ∫ t : ℝ, Complex.exp ((c j : ℂ) * (t : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (((-(c j ^ 2) / 2 : ℝ) : ℂ)) := by
    intro j
    have := charFun_gaussianReal (μ := 0) (v := 1) (c j)
    rw [charFun_apply_real] at this
    rw [this]
    congr 1
    push_cast
    ring
  simp only [h1]
  unfold stdN
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun j (t : ℝ) => Complex.exp ((c j : ℂ) * (t : ℂ) * Complex.I))]
  simp only [h2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem measurable_mulVec {ι : Type} [Fintype ι] (A : Matrix ι κ ℝ) : Measurable fun x : κ → ℝ => A.mulVec x := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold Matrix.mulVec dotProduct
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _

/-- Two linear images of standard normal vectors with the same covariance have the same law. -/
theorem stdN_map_eq {ι κ' : Type} [Fintype ι] [Fintype κ'] (A : Matrix ι κ ℝ) (B : Matrix ι κ' ℝ)
    (h : A * A.transpose = B * B.transpose) :
    (stdN κ).map (fun x => A.mulVec x) = (stdN κ').map fun x => B.mulVec x := by
  classical
  haveI : IsProbabilityMeasure ((stdN κ).map fun x => A.mulVec x) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mulVec A).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((stdN κ').map fun x => B.mulVec x) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mulVec B).aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual ?_
  funext L
  have hL : ∀ y : ι → ℝ, L y = ∑ i, L (Pi.single i 1) * y i := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (y i) : ι → ℝ) = y i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ {κ'' : Type} [Fintype κ''] (D : Matrix ι κ'' ℝ),
      charFunDual ((stdN κ'').map fun x => D.mulVec x) L =
        Complex.exp (((-(∑ i, ∑ i', L (Pi.single i 1) * L (Pi.single i' 1) * (D * D.transpose) i i') / 2 : ℝ) : ℂ)) := by
    intro κ'' _ D
    rw [charFunDual_apply, integral_map (measurable_mulVec D).aemeasurable (by fun_prop)]
    have e1 : ∀ x : κ'' → ℝ, L (D.mulVec x) = ∑ j, (∑ i, L (Pi.single i 1) * D i j) * x j := by
      intro x
      rw [hL]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [e1]
    rw [stdN_char]
    congr 4
    have e2 : ∀ j, (∑ i, L (Pi.single i 1) * D i j) ^ 2 =
        ∑ i, ∑ i', L (Pi.single i 1) * L (Pi.single i' 1) * (D i j * D i' j) := by
      intro j
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    simp only [e2, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [key A, key B, h]

/-! ### Shifts -/

theorem pdf_shift (a z : ℝ) : gaussianPDFReal 0 1 z * Real.exp (a * z - a ^ 2 / 2) = gaussianPDFReal a 1 z := by
  simp only [gaussianPDFReal_def, NNReal.coe_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem gauss_set (a : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    ENNReal.ofReal (∫ z in S, Real.exp (a * z - a ^ 2 / 2) ∂(gaussianReal 0 1)) = gaussianReal a 1 S := by
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  have e : ∫ z in S, Real.exp (a * z - a ^ 2 / 2) ∂(gaussianReal 0 1) = ∫ z in S, gaussianPDFReal a 1 z := by
    rw [← integral_indicator hS, ← integral_indicator hS, integral_gaussianReal_eq_integral_smul h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S
    · simp only [Set.indicator_of_mem hz, smul_eq_mul]
      exact pdf_shift a z
    · simp only [Set.indicator_of_notMem hz, smul_eq_mul, mul_zero]
  rw [e, gaussianReal_apply_eq_integral a h1 S]

theorem gauss_one (a : ℝ) : ∫ z, Real.exp (a * z - a ^ 2 / 2) ∂(gaussianReal 0 1) = 1 := by
  have h := gauss_set a Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ] at h
  exact ENNReal.ofReal_eq_one.1 h

/-- The density of the shifted standard normal law. -/
noncomputable def shiftD (a z : κ → ℝ) : ℝ := ∏ x, Real.exp (a x * z x - a x ^ 2 / 2)

theorem shiftD_eq (a z : κ → ℝ) : shiftD a z = Real.exp (∑ x, a x * z x - (∑ x, a x ^ 2) / 2) := by
  unfold shiftD
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_div]

theorem shiftD_pos (a z : κ → ℝ) : 0 < shiftD a z := Finset.prod_pos fun _ _ => Real.exp_pos _

theorem continuous_shiftD (a : κ → ℝ) : Continuous (shiftD a) := by unfold shiftD; fun_prop

theorem integral_shiftD (a : κ → ℝ) : ∫ z, shiftD a z ∂(stdN κ) = 1 :=
  (integral_fintype_prod_eq_prod (𝕜 := ℝ) fun x t => Real.exp (a x * t - a x ^ 2 / 2)).trans
    (Finset.prod_eq_one fun x _ => gauss_one (a x))

theorem integrable_shiftD (a : κ → ℝ) : Integrable (shiftD a) (stdN κ) := by
  by_contra hn
  exact one_ne_zero ((integral_shiftD a).symm.trans (integral_undef hn))

theorem pi_restrict (μ : κ → Measure ℝ) [∀ x, SigmaFinite (μ x)] (S : κ → Set ℝ) :
    (Measure.pi μ).restrict (Set.univ.pi S) = Measure.pi fun x => (μ x).restrict (S x) := by
  symm
  refine Measure.pi_eq fun T hT => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hT), ← Set.pi_inter_distrib, Measure.pi_pi]
  exact Finset.prod_congr rfl fun x _ => (Measure.restrict_apply (hT x)).symm

theorem pi_gauss_density (a : κ → ℝ) :
    Measure.pi (fun x => gaussianReal (a x) 1) = (stdN κ).withDensity fun z => ENNReal.ofReal (shiftD a z) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  have hi : Integrable (shiftD a) ((stdN κ).restrict (Set.univ.pi S)) :=
    (integrable_shiftD a).mono_measure Measure.restrict_le_self
  have e2 : ∫ z in Set.univ.pi S, shiftD a z ∂(stdN κ) =
      ∏ x, ∫ t in S x, Real.exp (a x * t - a x ^ 2 / 2) ∂(gaussianReal 0 1) := by
    unfold stdN
    rw [pi_restrict]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) fun x t => Real.exp (a x * t - a x ^ 2 / 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => (shiftD_pos a z).le), e2,
    ENNReal.ofReal_prod_of_nonneg fun x _ => integral_nonneg fun t => (Real.exp_pos _).le]
  exact Finset.prod_congr rfl fun x _ => gauss_set (a x) (S x) (hS x)

theorem measurable_shift (a : κ → ℝ) : Measurable fun (n : κ → ℝ) (x : κ) => a x + n x :=
  measurable_pi_iff.2 fun x => measurable_const.add (measurable_pi_apply x)

theorem pi_gauss_map (a : κ → ℝ) :
    Measure.pi (fun x => gaussianReal (a x) 1) = (stdN κ).map fun n x => a x + n x := by
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply (measurable_shift a) (MeasurableSet.univ_pi hS)]
  have e : (fun (n : κ → ℝ) (x : κ) => a x + n x) ⁻¹' (Set.univ.pi S) =
      Set.univ.pi fun x => (fun t : ℝ => a x + t) ⁻¹' S x := by
    ext n
    simp only [Set.mem_preimage, Set.mem_univ_pi]
  unfold stdN
  rw [e, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h : (gaussianReal 0 1).map (fun t : ℝ => a x + t) = gaussianReal (a x) 1 := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [← h, Measure.map_apply (measurable_const_add (a x)) (hS x)]

/-- **The shift** of a standard normal vector by `a` is the change of density by `shiftD a`. -/
theorem integral_shift (a : κ → ℝ) (H : (κ → ℝ) → ℝ) (hH : Measurable H) :
    ∫ n, H (fun x => a x + n x) ∂(stdN κ) = ∫ z, shiftD a z * H z ∂(stdN κ) := by
  have e1 : ∫ n, H (fun x => a x + n x) ∂(stdN κ) = ∫ z, H z ∂((stdN κ).map fun n x => a x + n x) :=
    (integral_map (measurable_shift a).aemeasurable hH.aestronglyMeasurable).symm
  rw [e1, ← pi_gauss_map, pi_gauss_density, integral_withDensity_eq_integral_toReal_smul
    (continuous_shiftD a).measurable.ennreal_ofReal (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (ENNReal.ofReal (shiftD a z)).toReal • H z = shiftD a z * H z
  rw [ENNReal.toReal_ofReal (shiftD_pos a z).le, smul_eq_mul]

theorem integrable_shiftD_mul (a : κ → ℝ) (H : (κ → ℝ) → ℝ) (hH : Measurable H) (M : ℝ) (hM : ∀ z, |H z| ≤ M) :
    Integrable (fun z => shiftD a z * H z) (stdN κ) :=
  ((integrable_shiftD a).mul_const M).mono' ((continuous_shiftD a).measurable.mul hH).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (shiftD_pos a z)]
      exact mul_le_mul_of_nonneg_left (hM z) (shiftD_pos a z).le)

end

end ReadingsAux
end IsingCompleteness
