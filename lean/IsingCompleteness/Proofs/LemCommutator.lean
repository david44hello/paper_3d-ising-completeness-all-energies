-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import IsingCompleteness.Defs.AllInputs
public import IsingCompleteness.Proofs.Filter

/-!
# Spectral measures, projections and translates of test functions
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

namespace LemCommutatorAux
open scoped ContDiff

/-! ### Fourier series in one and two variables -/

/-- Lebesgue measure on the plane is a Haar measure. -/
local instance haar_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-! ### Derivatives of cut off waves -/

section spectral
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma inner_E_E {A : Set Vec3} (hA : MeasurableSet A) (x y : T.H) : ⟪T.E A x, T.E A y⟫_ℂ = ⟪x, T.E A y⟫_ℂ := by
  rw [T.E_symm A hA, ← T.E_inter A A hA hA, Set.inter_self]

lemma spec_real {A : Set Vec3} (hA : MeasurableSet A) (x : T.H) : (T.spec x).real A = ‖T.E A x‖ ^ 2 := by
  have h : (((T.spec x).real A : ℝ) : ℂ) = ((‖T.E A x‖ ^ 2 : ℝ) : ℂ) := by
    rw [T.spec_E A hA, ← inner_E_E T hA, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact_mod_cast h

end spectral

/-! ### Uniqueness of the spectral measures and the spin flip -/

section flip
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma E_univ (x : T.H) : T.E Set.univ x = x := by
  have h1 : (T.spec x).real Set.univ = ‖x‖ ^ 2 := by
    have h := T.spec_U x 0
    rw [T.U_zero] at h
    have h2 : ∀ k : Vec3, mink k 0 = 0 := fun k => by simp [mink]
    simp only [h2, Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const,
      ContinuousLinearMap.id_apply] at h
    rw [inner_self_eq_norm_sq_to_K] at h
    have h3 : ((‖x‖ ^ 2 : ℝ) : ℂ) = (((T.spec x).real Set.univ : ℝ) : ℂ) := by
      rw [Complex.real_smul, mul_one] at h
      rw [← h]
      norm_cast
    exact_mod_cast h3.symm
  have h2 : ‖x - T.E Set.univ x‖ ^ 2 = 0 := by
    have h3 : ⟪x, T.E Set.univ x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [← T.spec_E _ MeasurableSet.univ, h1]
    rw [@norm_sub_sq ℂ, h3, ← spec_real T MeasurableSet.univ, h1]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))).symm

lemma spec_univ (x : T.H) : (T.spec x).real Set.univ = ‖x‖ ^ 2 := by
  rw [spec_real T MeasurableSet.univ, E_univ]

end flip

section pairs

lemma isPosTest_translate {f : Vec3 → ℝ} (hf : IsPosTest f) {a : Vec3} (ha : 0 ≤ a.2.2) : IsPosTest (translate a f) := by
  have e : translate a f = f ∘ (Homeomorph.subRight a) := rfl
  refine ⟨⟨hf.1.1.comp (contDiff_id.sub contDiff_const), ?_⟩, ?_⟩
  · rw [e]
    exact hf.1.2.comp_homeomorph _
  · rw [e, tsupport_comp_eq_preimage]
    intro x hx
    have h1 := hf.2 hx
    have h2 : 0 < x.2.2 - a.2.2 := h1
    change 0 < x.2.2
    linarith

end pairs

/-! ### Products of cutoffs -/

section setting
variable {S : ScalingSequence} {T : ScalingLimit S}

lemma ae_cone (ψ : T.H) : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := T.spec_cone ψ

lemma mass_le {k : Vec3} (hk : 0 ≤ k.2.2) : mass k ≤ k.2.2 := by
  unfold mass
  refine Real.sqrt_le_iff.2 ⟨hk, ?_⟩
  nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]

end setting

end LemCommutatorAux

end IsingCompleteness
