-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsNum

/-!
# Numbers for the image of a state

The motions are used at the scale `L / 256`, because `(L / 256)^{1/4} = L^{1/4} / 4`.
-/

@[expose] public section

namespace IsingCompleteness
namespace BlkSt
open Filter

theorem quarter {L : ℝ} (hL : 0 ≤ L) : (L / 256) ^ (1 / 4 : ℝ) = L ^ (1 / 4 : ℝ) / 4 := by
  rw [Real.div_rpow hL (by norm_num)]
  congr 1
  rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem twentieth {L : ℝ} (hL : 0 ≤ L) : L ^ (1 / 20 : ℝ) / 2 ≤ (L / 256) ^ (1 / 20 : ℝ) := by
  rw [Real.div_rpow hL (by norm_num)]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  calc (256 : ℝ) ^ (1 / 20 : ℝ) = 2 ^ (8 / 20 : ℝ) := by
        rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

theorem smaller {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e) : (L / 256) ^ e ≤ L ^ e := Real.rpow_le_rpow (by positivity) (by linarith) he

/-- The exponentially small numbers win against powers and smaller exponentials. -/
theorem ev_exp (C D c : ℝ) (hD : 0 ≤ D) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ C * L ^ D * Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := by
  filter_upwards [Steps.ev_dom (2 / c * (|C| + D + 1)) (1 / 20) (1 / 25) (by norm_num) (by norm_num)] with L h
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have hX : 0 ≤ L ^ (1 / 25 : ℝ) := by positivity
  refine ⟨hL, ?_⟩
  have h1 : (|C| + D + 1) * (1 + Real.log L + L ^ (1 / 25 : ℝ)) ≤ c / 2 * L ^ (1 / 20 : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ c / 2 by positivity)
    calc _ = c / 2 * (2 / c * (|C| + D + 1) * (1 + Real.log L + L ^ (1 / 25 : ℝ))) := by field_simp
      _ ≤ _ := h2
  have h3 : |C| + D * Real.log L + L ^ (1 / 25 : ℝ) ≤ (|C| + D + 1) * (1 + Real.log L + L ^ (1 / 25 : ℝ)) := by
    have := abs_nonneg C
    nlinarith [mul_nonneg this hlog, mul_nonneg this hX, mul_nonneg hD hX]
  calc _ ≤ Real.exp |C| * Real.exp (D * Real.log L) * Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
        rw [Real.rpow_def_of_pos hL0, mul_comm (Real.log L)]
        gcongr
        exact Steps.le_exp_abs C
    _ = Real.exp (|C| + D * Real.log L + L ^ (1 / 25 : ℝ) - c * L ^ (1 / 20 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The energies grow by less than the allowance. -/
theorem ev_energy : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ (L / 256) ^ (-(1 / 2) : ℝ) ≤ 1 / (8 * Real.log L) := by
  filter_upwards [Steps.ev_dom 128 (1 / 2) 0 le_rfl (by norm_num), eventually_gt_atTop 1] with L h h1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_pos h1
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Real.rpow_zero] at h2
  have e : (L / 256) ^ (1 / 2 : ℝ) = L ^ (1 / 2 : ℝ) / 16 := by
    rw [Real.div_rpow hL0.le (by norm_num)]
    congr 1
    rw [show (256 : ℝ) = 16 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.rpow_neg (by positivity), e, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ h2
  linarith

/-- The cells are small in comparison with the reach of the motions. -/
theorem ev_reach (ε δ : ℝ) (hδ : 0 < δ) : ∀ᶠ L : ℝ in atTop, ε * L ≤ (L / 256) ^ (1 + 2 * δ) := by
  have h1 : Tendsto (fun L : ℝ => (L / 256) ^ (2 * δ)) atTop atTop := (tendsto_rpow_atTop (by positivity : 0 < 2 * δ)).comp (tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [h1.eventually_ge_atTop (256 * ε), eventually_ge_atTop 1] with L h2 h3
  have hL : 0 < L / 256 := by positivity
  rw [Real.rpow_add hL, Real.rpow_one]
  calc ε * L = L / 256 * (256 * ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hL.le

theorem pow_scale {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) {n n₁ : ℕ} (hn : n ≤ n₁) : (L ^ δ) ^ (5 * n) ≤ L ^ (5 * n₁ * δ) := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  have : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
  push_cast
  nlinarith

/-- The decay of the densities beyond `(L / 256)^{2δ}`. -/
theorem cut_small {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1) {n n₁ M N : ℕ} (hn : n ≤ n₁) (hM : (N : ℝ) + 5 * n₁ * δ ≤ δ * M) :
    (L ^ δ / (L / 256) ^ (2 * δ)) ^ M * (L ^ δ) ^ (5 * n) ≤ 256 ^ M * L ^ (-(N : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ δ / (L / 256) ^ (2 * δ) ≤ 256 * L ^ (-δ) := by
    rw [Real.div_rpow hL0.le (by norm_num), div_div_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hL0, show -δ + 2 * δ = δ by ring, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (256 : ℝ) ^ (2 * δ) ≤ 256 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 256 := Real.rpow_one _
  calc _ ≤ (256 * L ^ (-δ)) ^ M * L ^ (5 * n₁ * δ) := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 M) (pow_scale hL hδ hn) (by positivity) (by positivity)
    _ = 256 ^ M * L ^ (-δ * M + 5 * n₁ * δ) := by rw [mul_pow, ← Real.rpow_mul_natCast hL0.le, mul_assoc, ← Real.rpow_add hL0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)

end BlkSt
end IsingCompleteness
