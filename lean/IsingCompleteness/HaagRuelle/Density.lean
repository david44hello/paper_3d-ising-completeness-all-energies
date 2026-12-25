-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Disjointed
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import IsingCompleteness.HaagRuelle.OneParticle

/-!
# Separated pairs of letters are total

1. A vector on a compact part `Q` of an odd shell is a limit of linear combinations of vectors of letters with cutoffs near `Q`: a smooth
 cutoff that is `1` on `Q` does not change the vector, and the vectors of an odd number of fields with compact tests are total among the odd ones.
2. A one-particle vector with velocities in a compact set `K` is a limit of vectors of letters with velocities in any neighbourhood of `K`.
3. The symmetric tensors of separated pairs of letters are total: the plane of the velocities is divided into finitely many sets of small
 measure. Different sets give separated letters, and the diagonal terms are small.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap Manifold ContDiff
open MeasureTheory Filter Topology

variable {S : ScalingSequence} (T : ScalingLimit S)

/-! ### Cutoffs -/

/-- Projections on an increasing sequence of sets. -/
lemma E_tendsto {A : ℕ → Set Vec3} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) {ψ : T.H}
    (h : T.spec ψ (⋃ n, A n)ᶜ = 0) : Tendsto (fun n => T.E (A n) ψ) atTop (𝓝 ψ) := by
  have h1 : Tendsto (fun n => T.spec ψ (A n)) atTop (𝓝 (T.spec ψ (⋃ n, A n))) := tendsto_measure_iUnion_atTop hmono
  have h2 : T.spec ψ (⋃ n, A n) = T.spec ψ Set.univ := by
    rw [← measure_add_measure_compl (MeasurableSet.iUnion hA), h, add_zero]
  rw [h2] at h1
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top (T.spec ψ) Set.univ)).comp h1
  have h4 : Tendsto (fun n => ‖ψ - T.E (A n) ψ‖ ^ 2) atTop (𝓝 0) := by
    have h5 := (tendsto_const_nhds (x := (T.spec ψ Set.univ).toReal)).sub h3
    rw [sub_self] at h5
    refine h5.congr fun n => ?_
    rw [norm_sub_E_sq T (hA n), measureReal_compl (hA n)]
    rfl
  have h6 : Tendsto (fun n => ‖ψ - T.E (A n) ψ‖) atTop (𝓝 0) := by
    have h7 := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at h7
    refine h7.congr fun n => ?_
    simp [Real.sqrt_sq]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (h6.congr fun n => norm_sub_rev _ _)

/-- Inner regularity for the projections on sets of velocities. -/
lemma E_inner_regular {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (a : T.H) :
    ∃ K : ℕ → Set (ℝ × ℝ), (∀ n, K n ⊆ B ∧ IsCompact (K n)) ∧
      Tendsto (fun n => T.E (vv ⁻¹' K n) a) atTop (𝓝 (T.E (vv ⁻¹' B) a)) := by
  have : IsFiniteMeasure ((T.spec a).map vv) := Measure.isFiniteMeasure_map _ _
  have h1 : ∀ n : ℕ, ∃ K, K ⊆ B ∧ IsCompact K ∧ (T.spec a).map vv (B \ K) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n => hB.exists_isCompact_sdiff_lt (measure_ne_top _ _)
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose K hK1 hK2 hK3 using h1
  refine ⟨K, fun n => ⟨hK1 n, hK2 n⟩, ?_⟩
  have hm : ∀ C : Set (ℝ × ℝ), MeasurableSet C → MeasurableSet (vv ⁻¹' C) := fun C hC => measurable_vv hC
  have h2 : ∀ n, ‖T.E (vv ⁻¹' K n) a - T.E (vv ⁻¹' B) a‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have hd : MeasurableSet (B \ K n) := MeasurableSet.diff hB (hK2 n).measurableSet
    have h3 : T.E (vv ⁻¹' B) a = T.E (vv ⁻¹' K n) a + T.E (vv ⁻¹' (B \ K n)) a := by
      rw [← E_union T (hm _ (hK2 n).measurableSet) (hm _ hd) (Disjoint.preimage _ Set.disjoint_sdiff_right),
        ← Set.preimage_union, Set.union_sdiff_cancel (hK1 n)]
    rw [h3, sub_add_cancel_left, norm_neg, norm_E_sq T (hm _ hd), measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← Measure.map_apply measurable_vv hd]
    exact (hK3 n).le
  have h4 : Tendsto (fun n => ‖T.E (vv ⁻¹' K n) a - T.E (vv ⁻¹' B) a‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity) h2 tendsto_one_div_add_atTop_nhds_zero_nat
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
  rw [Real.sqrt_zero] at h5
  exact tendsto_iff_norm_sub_tendsto_zero.2 (h5.congr fun n => by simp [Real.sqrt_sq])

end IsingCompleteness.HR
