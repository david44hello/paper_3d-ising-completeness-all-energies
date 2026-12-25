-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Numbers for large scales

At the scale `L` there are at most `e^{3 L^{1/40}}` regions, the distances are at least `L^{1/4} / 16`, and the Gevrey constants are at most a multiple of `log L`. All errors of the rows are then at most `e^{-L^{1/11}}`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open Filter

/-- Smaller powers and logarithms are small in comparison with a power. -/
theorem ev_dom (K a b : ℝ) (hb : 0 ≤ b) (hab : b < a) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ K * (1 + Real.log L + L ^ b) ≤ L ^ a := by
  have ha : 0 < a := hb.trans_lt hab
  have h1 := (tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop (4 * |K|)
  have h2 := (isLittleO_log_rpow_atTop ha).bound (show (0 : ℝ) < 1 / (2 * (|K| + 1)) by positivity)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with L h3 h4 h5
  have hL : 0 < L := by linarith
  refine ⟨h5, ?_⟩
  have hlog : 0 ≤ Real.log L := Real.log_nonneg h5
  have hLb : 1 ≤ L ^ b := Real.one_le_rpow h5 hb
  have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL a
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hLa.le] at h4
  have h6 : L ^ a = L ^ (a - b) * L ^ b := by rw [← Real.rpow_add hL]; congr 1; ring
  have h7 : 4 * |K| * L ^ b ≤ L ^ a := by rw [h6]; exact mul_le_mul_of_nonneg_right h3 (by linarith)
  have h8 : |K| * Real.log L ≤ L ^ a / 2 := by
    calc |K| * Real.log L ≤ (|K| + 1) * (1 / (2 * (|K| + 1)) * L ^ a) := mul_le_mul (by linarith) h4 hlog (by positivity)
      _ = _ := by field_simp
  have h9 : |K| * 1 ≤ |K| * L ^ b := mul_le_mul_of_nonneg_left hLb (abs_nonneg K)
  calc K * (1 + Real.log L + L ^ b) ≤ |K| * (1 + Real.log L + L ^ b) := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
    _ ≤ L ^ a := by nlinarith

theorem ev_scale (K : ℝ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ K ≤ L ^ (1 / 4 : ℝ) / 16 := by
  filter_upwards [ev_dom (16 * |K|) (1 / 4) 0 le_rfl (by norm_num)] with L h
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  have h2 : 0 ≤ Real.log L := Real.log_nonneg h.1
  rw [Real.rpow_zero] at h1
  have h3 : 16 * |K| ≤ 16 * |K| * (1 + Real.log L + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  rw [le_div_iff₀ (by norm_num)]
  calc K * 16 ≤ 16 * |K| := by linarith [le_abs_self K]
    _ ≤ _ := h3.trans h1

/-- Constants are exponentials. -/
theorem le_exp_abs (C : ℝ) : C ≤ Real.exp |C| := (le_abs_self C).trans (by linarith [Real.add_one_le_exp |C|])

/-- Errors that are exponentially small in a distance. -/
theorem ev_dist (C c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ p t : ℝ, 0 ≤ p → p ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → L ^ (1 / 4 : ℝ) / 16 ≤ t → C * p * Real.exp (-(c * t)) ≤ Real.exp (-L ^ (1 / 11 : ℝ)) := by
  filter_upwards [ev_dom (16 / c * (|C| + 4)) (1 / 4) (1 / 11) (by norm_num) (by norm_num)] with L h p t hp hpL ht
  have hL : 1 ≤ L := h.1
  have hlog := Real.log_nonneg hL
  have h1 : L ^ (1 / 40 : ℝ) ≤ L ^ (1 / 11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : 1 ≤ L ^ (1 / 11 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h3 : (|C| + 4) * (1 + Real.log L + L ^ (1 / 11 : ℝ)) ≤ c * t := by
    have h4 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ c / 16 by positivity)
    calc _ = c / 16 * (16 / c * (|C| + 4) * (1 + Real.log L + L ^ (1 / 11 : ℝ))) := by field_simp
      _ ≤ c / 16 * L ^ (1 / 4 : ℝ) := h4
      _ = c * (L ^ (1 / 4 : ℝ) / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hc.le
  calc C * p * Real.exp (-(c * t)) ≤ Real.exp |C| * Real.exp (3 * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * t)) := by
        gcongr
        exact le_exp_abs C
    _ = Real.exp (|C| + 3 * L ^ (1 / 40 : ℝ) - c * t) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [abs_nonneg C])

/-- The products of rows exist: the smallness condition. -/
theorem ev_read (C c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ p D : ℝ, 0 ≤ p → p ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → L ^ (1 / 4 : ℝ) / 16 ≤ D → D ≤ L → C * (p * (2 * ⌈D / 3⌉₊ + 1) ^ 2) * Real.exp (-(c * D)) ≤ 1 / 2 := by
  filter_upwards [ev_dom (16 / c * (|C| + 10)) (1 / 4) (1 / 11) (by norm_num) (by norm_num)] with L h p D hp hpL hD hDL
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  have hlog := Real.log_nonneg hL
  have h1 : L ^ (1 / 40 : ℝ) ≤ L ^ (1 / 11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : 1 ≤ L ^ (1 / 11 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h3 : (|C| + 10) * (1 + Real.log L + L ^ (1 / 11 : ℝ)) ≤ c * D := by
    have h4 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ c / 16 by positivity)
    calc _ = c / 16 * (16 / c * (|C| + 10) * (1 + Real.log L + L ^ (1 / 11 : ℝ))) := by field_simp
      _ ≤ c / 16 * L ^ (1 / 4 : ℝ) := h4
      _ = c * (L ^ (1 / 4 : ℝ) / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD hc.le
  have h5 : (2 * (⌈D / 3⌉₊ : ℝ) + 1) ^ 2 ≤ Real.exp (4 + 2 * Real.log L) := by
    have h6 : (⌈D / 3⌉₊ : ℝ) ≤ D / 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h7 : 2 * (⌈D / 3⌉₊ : ℝ) + 1 ≤ 4 * L := by linarith
    have h8 : (4 : ℝ) * L ≤ Real.exp (2 + Real.log L) := by
      rw [Real.exp_add, Real.exp_log hL0]
      refine mul_le_mul_of_nonneg_right ?_ hL0.le
      have h9 := Real.add_one_le_exp (1 : ℝ)
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc _ ≤ Real.exp (2 + Real.log L) ^ 2 := pow_le_pow_left₀ (by positivity) (h7.trans h8) 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h6 : C * (p * (2 * ⌈D / 3⌉₊ + 1) ^ 2) * Real.exp (-(c * D)) ≤ Real.exp (-1) := by
    calc _ ≤ Real.exp |C| * (Real.exp (3 * L ^ (1 / 40 : ℝ)) * Real.exp (4 + 2 * Real.log L)) * Real.exp (-(c * D)) := by
          gcongr
          exact le_exp_abs C
      _ = Real.exp (|C| + (3 * L ^ (1 / 40 : ℝ) + (4 + 2 * Real.log L)) - c * D) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) hlog])
  refine h6.trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

/-- Errors of the functions of the energy with a Gevrey constant of the order `log L`. -/
theorem ev_gevrey (C c A : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ p t Λ : ℝ, 0 ≤ p → p ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → 1 ≤ Λ → Λ ≤ A * Real.log L → L ^ (1 / 4 : ℝ) / 16 ≤ t →
    C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (t / Λ))) ≤ Real.exp (-L ^ (1 / 11 : ℝ)) := by
  filter_upwards [ev_dom (4 / c * (|C| + 7)) (23 / 200) (1 / 11) (by norm_num) (by norm_num), ev_dom |A| (1 / 50) 0 le_rfl (by norm_num)] with L h h' p t Λ hp hpL hΛ hΛL ht
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have hΛ0 : 0 < Λ := by linarith
  have h1 : L ^ (1 / 40 : ℝ) ≤ L ^ (1 / 11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : 1 ≤ L ^ (1 / 11 : ℝ) := Real.one_le_rpow hL (by norm_num)
  -- the Gevrey constant is at most a small power
  have h3 : Λ ≤ L ^ (1 / 50 : ℝ) := by
    refine hΛL.trans (le_trans ?_ h'.2)
    rw [Real.rpow_zero]
    calc A * Real.log L ≤ |A| * Real.log L := mul_le_mul_of_nonneg_right (le_abs_self A) hlog
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg A)
  have h4 : L ^ (23 / 200 : ℝ) / 4 ≤ Real.sqrt (t / Λ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, le_div_iff₀ hΛ0]
    have e1 : (L ^ (23 / 200 : ℝ)) ^ 2 = L ^ (23 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have e2 : L ^ (23 / 100 : ℝ) * L ^ (1 / 50 : ℝ) = L ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    rw [e1]
    calc L ^ (23 / 100 : ℝ) / 4 ^ 2 * Λ ≤ L ^ (23 / 100 : ℝ) / 4 ^ 2 * L ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = L ^ (1 / 4 : ℝ) / 16 := by rw [← e2]; ring
      _ ≤ t := ht
  have h5 : (|C| + 7) * (1 + Real.log L + L ^ (1 / 11 : ℝ)) ≤ c * Real.sqrt (t / Λ) := by
    have h6 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ c / 4 by positivity)
    calc _ = c / 4 * (4 / c * (|C| + 7) * (1 + Real.log L + L ^ (1 / 11 : ℝ))) := by field_simp
      _ ≤ c / 4 * L ^ (23 / 200 : ℝ) := h6
      _ = c * (L ^ (23 / 200 : ℝ) / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc.le
  have h7 : Λ ^ 3 ≤ Real.exp (3 * L ^ (1 / 11 : ℝ)) := by
    have h8 : Λ ≤ Real.exp (L ^ (1 / 11 : ℝ)) := h3.trans ((Real.rpow_le_rpow_of_exponent_le hL (show (1 / 50 : ℝ) ≤ 1 / 11 by norm_num)).trans (by linarith [Real.add_one_le_exp (L ^ (1 / 11 : ℝ))]))
    calc _ ≤ Real.exp (L ^ (1 / 11 : ℝ)) ^ 3 := pow_le_pow_left₀ hΛ0.le h8 3
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc _ ≤ Real.exp |C| * Real.exp (3 * L ^ (1 / 40 : ℝ)) * Real.exp (3 * L ^ (1 / 11 : ℝ)) * Real.exp (-(c * Real.sqrt (t / Λ))) := by
        gcongr
        exact le_exp_abs C
    _ = Real.exp (|C| + 3 * L ^ (1 / 40 : ℝ) + 3 * L ^ (1 / 11 : ℝ) - c * Real.sqrt (t / Λ)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) hlog])

/-- The numbers of the unit balls that cover the cells and their neighborhoods. -/
theorem ev_cover (N ε : ℝ) : ∀ᶠ L : ℝ in atTop, N * (25 * (1 + max (ε * L) 1) ^ 2) * Real.exp (L ^ (1 / 40 : ℝ)) * (4 * L) ^ 4 ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
  filter_upwards [ev_dom (|N| + 2 * |ε| + 40) (1 / 40) 0 le_rfl (by norm_num)] with L h
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have h1 := h.2
  rw [Real.rpow_zero] at h1
  have h2 : 1 + max (ε * L) 1 ≤ Real.exp (|ε| + 2 + Real.log L) := by
    have h3 : max (ε * L) 1 ≤ (|ε| + 1) * L := max_le (by nlinarith [le_abs_self ε]) (by nlinarith [abs_nonneg ε])
    rw [Real.exp_add, Real.exp_log hL0]
    calc 1 + max (ε * L) 1 ≤ (|ε| + 2 + 1) * L := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hL0.le
  have h4 : (4 : ℝ) * L ≤ Real.exp (3 + Real.log L) := by
    rw [Real.exp_add, Real.exp_log hL0]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (3 : ℝ)]) hL0.le
  have h5 : 0 ≤ 1 + max (ε * L) 1 := by have := le_max_right (ε * L) 1; linarith
  calc _ ≤ Real.exp |N| * (Real.exp 24 * Real.exp (|ε| + 2 + Real.log L) ^ 2) * Real.exp (L ^ (1 / 40 : ℝ)) * Real.exp (3 + Real.log L) ^ 4 := by
        gcongr
        · exact le_exp_abs N
        · linarith [Real.add_one_le_exp (24 : ℝ)]
    _ = Real.exp (|N| + (24 + 2 * (|ε| + 2 + Real.log L)) + L ^ (1 / 40 : ℝ) + 4 * (3 + Real.log L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h6 : (|N| + 2 * |ε| + 40) * (1 + Real.log L + 1) = 2 * (|N| + 2 * |ε| + 40) + (|N| * Real.log L + 2 * (|ε| * Real.log L) + 40 * Real.log L) := by ring
        have h7 := mul_nonneg (abs_nonneg N) hlog
        have h8 := mul_nonneg (abs_nonneg ε) hlog
        have h9 : |N| + 2 * |ε| + 40 + 40 * Real.log L ≤ L ^ (1 / 40 : ℝ) := by
          refine le_trans ?_ h1
          rw [h6]; linarith [abs_nonneg N, abs_nonneg ε]
        have h10 : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
        have h11 : |N| + (24 + 2 * (|ε| + 2 + Real.log L)) + 4 * (3 + Real.log L) ≤ L ^ (1 / 40 : ℝ) := by linarith
        linarith

end Steps
end IsingCompleteness
