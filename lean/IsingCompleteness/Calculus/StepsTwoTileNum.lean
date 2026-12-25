-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoBase

/-!
# Two cuttings: the numbers for the sum over the pieces
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open Filter

/-- The numbers for `tile_main`. -/
theorem ev_tile (N₀ : ℕ) (ε K₁ c₀ c₁ d₀ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ d₀ ≤ 1 / 4 * L ^ (1 / 3 : ℝ) ∧ ε * L ≤ Real.exp ((1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) ∧
    ((N₀ : ℝ) + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) ≤ Real.exp ((1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) ∧ ((N₀ : ℝ) + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) ∧ 6 * stp L ≤ L ^ (1 / 3 : ℝ) / 16 ∧
    1 / 4 * L ^ (1 / 3 : ℝ) / 8 ≤ L ^ (1 / 3 : ℝ) / 16 - 3 * stp L ∧ L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) / 16 - 3 * stp L ∧
    4 * K₁ * (Real.exp (3 * N₀ * L ^ (1 / 40 : ℝ)) * Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp ((1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 9 : ℝ))) * Real.exp (-(1 / 2 * L ^ (1 / 11 : ℝ))) ≤ Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) ∧
    16 * Real.exp (-(c₁ * (1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ))) ≤ Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) ∧
    8 * (N₀ + 1) * Real.exp (3 * N₀ * L ^ (1 / 40 : ℝ)) * Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) := by
  have q1 : (0 : ℝ) < (1 / 4) ^ (1 / 10 : ℝ) := by positivity
  have q3 : (0 : ℝ) < (1 / 4) ^ (1 / 3 : ℝ) := by positivity
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop (4 * d₀), ev_dom 1 (1 / 40) 0 le_rfl (by norm_num), tw_ev_exp (|ε| + (N₀ + 1)) 2 ((1 / 4) ^ (1 / 10 : ℝ)) (1 / 30) (1 / 40) q1 (by norm_num) (by norm_num),
    ev_dom ((N₀ : ℝ) + 1) (1 / 40) 0 le_rfl (by norm_num), ev_dom 1000 (1 / 3) (1 / 4) (by norm_num) (by norm_num), tw_ev_exp (4 * |K₁|) (3 * N₀ + 2 + c₀ / 2) (1 / 2) (1 / 11) (1 / 20) (by norm_num) (by norm_num) (by norm_num),
    tw_ev_exp 16 (c₀ / 2) (c₁ * (1 / 4) ^ (1 / 3 : ℝ)) (1 / 9) (1 / 20) (by positivity) (by norm_num) (by norm_num), tw_ev_exp (8 * (N₀ + 1)) (3 * N₀) (c₀ / 2) (1 / 20) (1 / 40) (by positivity) (by norm_num) (by norm_num)] with L h1 h2 h3 h4 h5 h6 h7 h8
  have hL : 1 ≤ L := h2.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have hN : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have e1 : ∀ e : ℝ, (1 / 4 * L ^ (1 / 3 : ℝ)) ^ e = (1 / 4) ^ e * L ^ (1 / 3 * e) := fun e => by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hL0.le]
  have hX : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
  have hd : (1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ) = (1 / 4) ^ (1 / 10 : ℝ) * L ^ (1 / 30 : ℝ) := by rw [e1]; norm_num
  have h9 : (|ε| + (N₀ + 1)) * Real.exp (2 * L ^ (1 / 40 : ℝ)) ≤ Real.exp ((1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := by
    rw [hd]
    have := h3.2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at this
    exact this
  have hLe : L ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)) := by
    have h10 := h2.2
    rw [Real.rpow_zero] at h10
    calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
      _ ≤ _ := Real.exp_le_exp.2 (((by linarith : Real.log L ≤ 1 * (1 + Real.log L + 1)).trans h10).trans (le_mul_of_one_le_left hX one_le_two))
  have hs : stp L = L ^ (1 / 4 : ℝ) / 16 := rfl
  have h4' : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have h11 : 1000 * L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by nlinarith [h5.2]
  have h12 : 1 ≤ L ^ (1 / 20 : ℝ) := Real.one_le_rpow hL (by norm_num)
  refine ⟨hL, by linarith, ?_, ?_, ?_, by rw [hs]; linarith, by rw [hs]; linarith, by rw [hs]; linarith, ?_, ?_, ?_⟩
  · refine le_trans ?_ h9
    calc ε * L ≤ |ε| * Real.exp (2 * L ^ (1 / 40 : ℝ)) := mul_le_mul (le_abs_self _) hLe hL0.le (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ε]) (Real.exp_pos _).le) h9
  · have h10 := h4.2
    rw [Real.rpow_zero] at h10
    have h13 : (N₀ : ℝ) + 1 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
      have h14 := Real.add_one_le_exp (L ^ (1 / 40 : ℝ))
      exact ((le_mul_of_one_le_right (by positivity) (by linarith)).trans h10).trans ((le_add_of_nonneg_right zero_le_one).trans h14)
    calc _ ≤ Real.exp (L ^ (1 / 40 : ℝ)) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := mul_le_mul_of_nonneg_right h13 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · -- the terms with the errors of the rows
    have g1 : Real.exp (3 * N₀ * L ^ (1 / 40 : ℝ)) * Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp ((1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 9 : ℝ)) ≤ Real.exp ((3 * N₀ + 2) * L ^ (1 / 20 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have a1 : L ^ (1 / 40 : ℝ) ≤ L ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      have a2 : L ^ (1 / 25 : ℝ) ≤ L ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      have a3 : (1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 9 : ℝ) ≤ L ^ (1 / 20 : ℝ) := by
        rw [e1]
        have a4 : ((1 : ℝ) / 4) ^ (1 / 9 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
        have a5 : L ^ (1 / 3 * (1 / 9) : ℝ) ≤ L ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        have a6 : 0 ≤ L ^ (1 / 3 * (1 / 9) : ℝ) := by positivity
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a1 (show 0 ≤ 3 * (N₀ : ℝ) by positivity)]
    have g2 := h6.2
    have g3 : Real.exp ((3 * N₀ + 2 + c₀ / 2) * L ^ (1 / 20 : ℝ)) = Real.exp ((3 * N₀ + 2) * L ^ (1 / 20 : ℝ)) * Real.exp (c₀ / 2 * L ^ (1 / 20 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [g3] at g2
    have g4 : Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * Real.exp (c₀ / 2 * L ^ (1 / 20 : ℝ)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have g5 := Real.exp_pos (-(c₀ / 2 * L ^ (1 / 20 : ℝ)))
    calc _ ≤ 4 * |K₁| * Real.exp ((3 * N₀ + 2) * L ^ (1 / 20 : ℝ)) * Real.exp (-(1 / 2 * L ^ (1 / 11 : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul (by linarith [le_abs_self K₁]) g1 (by positivity) (by positivity)
      _ = Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * (4 * |K₁| * (Real.exp ((3 * N₀ + 2) * L ^ (1 / 20 : ℝ)) * Real.exp (c₀ / 2 * L ^ (1 / 20 : ℝ))) * Real.exp (-(1 / 2 * L ^ (1 / 11 : ℝ)))) := by
          linear_combination -(4 * |K₁| * Real.exp ((3 * N₀ + 2) * L ^ (1 / 20 : ℝ)) * Real.exp (-(1 / 2 * L ^ (1 / 11 : ℝ)))) * g4
      _ ≤ Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * 1 := mul_le_mul_of_nonneg_left g2 g5.le
      _ = _ := mul_one _
  · have hd3 : (1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) = (1 / 4) ^ (1 / 3 : ℝ) * L ^ (1 / 9 : ℝ) := by rw [e1]; norm_num
    have g2 := h7.2
    have g4 : Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * Real.exp (c₀ / 2 * L ^ (1 / 20 : ℝ)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have g5 := Real.exp_pos (-(c₀ / 2 * L ^ (1 / 20 : ℝ)))
    rw [hd3, ← mul_assoc]
    calc _ = Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * (16 * Real.exp (c₀ / 2 * L ^ (1 / 20 : ℝ)) * Real.exp (-(c₁ * (1 / 4) ^ (1 / 3 : ℝ) * L ^ (1 / 9 : ℝ)))) := by
          linear_combination -(16 * Real.exp (-(c₁ * (1 / 4) ^ (1 / 3 : ℝ) * L ^ (1 / 9 : ℝ)))) * g4
      _ ≤ Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * 1 := mul_le_mul_of_nonneg_left g2 g5.le
      _ = _ := mul_one _
  · have g2 := h8.2
    have g4 : Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) = Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    have g5 := Real.exp_pos (-(c₀ / 2 * L ^ (1 / 20 : ℝ)))
    rw [g4]
    calc _ = Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * (8 * (N₀ + 1) * Real.exp (3 * N₀ * L ^ (1 / 40 : ℝ)) * Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ Real.exp (-(c₀ / 2 * L ^ (1 / 20 : ℝ))) * 1 := mul_le_mul_of_nonneg_left g2 g5.le
      _ = _ := mul_one _

/-- Constants are absorbed by the number of the cells. -/
theorem const_exp {L c a : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) : c * Real.exp (a * L ^ (1 / 40 : ℝ)) ≤ Real.exp ((c + a) * L ^ (1 / 40 : ℝ)) := by
  have hX : 1 ≤ L ^ (1 / 40 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h1 : c ≤ Real.exp (c * L ^ (1 / 40 : ℝ)) := by
    have h2 := Real.add_one_le_exp (c * L ^ (1 / 40 : ℝ))
    have h3 : c ≤ c * L ^ (1 / 40 : ℝ) := le_mul_of_one_le_right hc hX
    exact h3.trans ((le_add_of_nonneg_right zero_le_one).trans h2)
  calc _ ≤ Real.exp (c * L ^ (1 / 40 : ℝ)) * Real.exp (a * L ^ (1 / 40 : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_mul]

end Steps
end IsingCompleteness
