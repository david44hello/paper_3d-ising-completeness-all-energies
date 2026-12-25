-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large scales

The lemmas on numbers of `SpecialFam.lean`, without the imports of that file.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Filter

lemma rpow_small (K : ℝ) {ε r s : ℝ} (hε : 0 < ε) (hrs : r < s) : ∀ᶠ L : ℝ in atTop, K * L ^ r ≤ ε * L ^ s := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hrs)).eventually_ge_atTop (K / ε), eventually_gt_atTop 0] with L h1 h2
  have h3 : L ^ s = L ^ r * L ^ (s - r) := by rw [← Real.rpow_add h2]; congr 1; ring
  rw [div_le_iff₀ hε] at h1
  rw [h3]
  nlinarith [Real.rpow_pos_of_pos h2 r]

lemma log_small (K : ℝ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) : ∀ᶠ L : ℝ in atTop, K * Real.log L ≤ ε * L ^ s := by
  filter_upwards [((isLittleO_log_rpow_atTop hs).const_mul_left K).def hε, eventually_ge_atTop 0] with L h1 h2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg h2 _)] at h1
  exact (le_abs_self _).trans h1

/-- The same without cells. -/
lemma asy' (M : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : ∀ᶠ L : ℝ in atTop, L ^ M * Real.exp (-(c * L ^ ρ)) ≤ 1 := by
  filter_upwards [log_small M hc hρ, eventually_gt_atTop 0] with L h1 h4
  rw [Real.rpow_def_of_pos h4 M, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  linarith

/-- An exponentially small number is negligible. -/
lemma asy_neg (M N : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : ∀ᶠ L : ℝ in atTop, L ^ M * Real.exp (-(c * L ^ ρ)) ≤ L ^ (-N) := by
  filter_upwards [asy' (M + N) hc hρ, eventually_gt_atTop 0] with L h1 h4
  rw [Real.rpow_neg h4.le, le_inv_comm₀ (by positivity) (by positivity)]
  rw [Real.rpow_add h4] at h1
  rw [le_inv_comm₀ (by positivity) (by positivity)]
  rw [← one_div, le_div_iff₀ (by positivity)]
  calc _ = L ^ M * L ^ N * Real.exp (-(c * L ^ ρ)) := by ring
    _ ≤ 1 := h1

end IsingCompleteness.Bst
