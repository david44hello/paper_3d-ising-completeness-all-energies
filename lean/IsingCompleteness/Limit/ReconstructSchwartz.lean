-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A criterion for Schwartz functions

A family of bounded differentiable functions that is closed under the derivatives in the directions of a basis and under the
multiplication by the coordinates consists of Schwartz functions.
-/

@[expose] public section

namespace IsingCompleteness.Rec
open scoped BigOperators SchwartzMap ContDiff
open Filter Topology

section criterion
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A family of functions that is closed under derivatives and multiplication by coordinates. -/
structure Closed (b : ι → E) (c : ι → E →L[ℝ] ℝ) (P : (E → ℂ) → Prop) : Prop where
  basis : ∀ x, x = ∑ i, c i x • b i
  diff : ∀ F, P F → Differentiable ℝ F
  bound : ∀ F, P F → ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C
  deriv : ∀ F, P F → ∀ i, P fun x => fderiv ℝ F x (b i)
  coord : ∀ F, P F → ∀ i, P fun x => (c i x : ℂ) * F x

variable {b : ι → E} {c : ι → E →L[ℝ] ℝ} {P : (E → ℂ) → Prop}

/-- `z ↦ c i · z`. -/
noncomputable def rk (c : ι → E →L[ℝ] ℝ) (i : ι) : ℂ →L[ℝ] (E →L[ℝ] ℂ) := ContinuousLinearMap.smulRightL ℝ E ℂ (c i)

lemma rk_apply (i : ι) (z : ℂ) (x : E) : rk c i z x = c i x • z := rfl

lemma Closed.fderiv_eq (h : Closed b c P) (F : E → ℂ) :
    fderiv ℝ F = fun x => ∑ i, rk c i (fderiv ℝ F x (b i)) := by
  funext x
  ext y
  rw [ContinuousLinearMap.sum_apply]
  conv_lhs => rw [h.basis y, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, rk_apply]

lemma Closed.smooth_nat (h : Closed b c P) (m : ℕ) : ∀ F, P F → ContDiff ℝ m F := by
  induction m with
  | zero => exact fun F hF => contDiff_zero.mpr (h.diff F hF).continuous
  | succ m ih =>
    intro F hF
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨h.diff F hF, by simp, ?_⟩
    rw [h.fderiv_eq F]
    exact ContDiff.sum fun i _ => (rk c i).contDiff.comp (ih _ (h.deriv F hF i))

lemma Closed.smooth (h : Closed b c P) {F : E → ℂ} (hF : P F) : ContDiff ℝ ∞ F :=
  contDiff_infty.mpr fun m => h.smooth_nat m F hF

lemma Closed.decay_zero (h : Closed b c P) (k : ℕ) : ∀ F, P F → ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖F x‖ ≤ C := by
  induction k with
  | zero => exact fun F hF => by simpa using h.bound F hF
  | succ k ih =>
    intro F hF
    choose C hC using fun i => ih _ (h.coord F hF i)
    refine ⟨∑ i, C i * ‖b i‖, fun x => ?_⟩
    have h1 : ‖x‖ ≤ ∑ i, |c i x| * ‖b i‖ := by
      conv_lhs => rw [h.basis x]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    calc ‖x‖ ^ (k + 1) * ‖F x‖ = ‖x‖ ^ k * ‖F x‖ * ‖x‖ := by ring
      _ ≤ ‖x‖ ^ k * ‖F x‖ * ∑ i, |c i x| * ‖b i‖ := by gcongr
      _ = ∑ i, ‖x‖ ^ k * ‖(c i x : ℂ) * F x‖ * ‖b i‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hC i x) (norm_nonneg _)

lemma Closed.decay (h : Closed b c P) (k m : ℕ) : ∀ F, P F → ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F x‖ ≤ C := by
  induction m with
  | zero => exact fun F hF => by simpa using h.decay_zero k F hF
  | succ m ih =>
    intro F hF
    choose C hC using fun i => ih _ (h.deriv F hF i)
    refine ⟨∑ i, ‖rk c i‖ * C i, fun x => ?_⟩
    have hs : ∀ i, ContDiff ℝ ∞ fun x => fderiv ℝ F x (b i) := fun i => h.smooth (h.deriv F hF i)
    have h1 : ‖iteratedFDeriv ℝ (m + 1) F x‖ ≤ ∑ i, ‖rk c i‖ * ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ F x (b i)) x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, show iteratedFDeriv ℝ m (fderiv ℝ F) x = _ from
        congrArg (fun Φ : E → E →L[ℝ] ℂ => iteratedFDeriv ℝ m Φ x) (h.fderiv_eq F)]
      have h2 : ∀ i, ContDiff ℝ ∞ fun x => rk c i (fderiv ℝ F x (b i)) := fun i => (rk c i).contDiff.comp (hs i)
      rw [iteratedFDeriv_fun_sum_apply fun i _ => ((h2 i).of_le (by exact_mod_cast le_top)).contDiffAt]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (rk c i).norm_iteratedFDeriv_comp_left (hs i).contDiffAt (by exact_mod_cast le_top)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (m + 1) F x‖
        ≤ ‖x‖ ^ k * ∑ i, ‖rk c i‖ * ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ F x (b i)) x‖ := by gcongr
      _ = ∑ i, ‖rk c i‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ F x (b i)) x‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg (rk c i))

/-- **The criterion.** -/
theorem Closed.exists_schwartz (h : Closed b c P) {F : E → ℂ} (hF : P F) : ∃ G : 𝓢(E, ℂ), ∀ x, G x = F x :=
  ⟨⟨F, h.smooth hF, fun k m => h.decay k m F hF⟩, fun _ => rfl⟩

end criterion

end IsingCompleteness.Rec
