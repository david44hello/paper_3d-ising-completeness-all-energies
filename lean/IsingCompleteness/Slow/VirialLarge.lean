-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialScales

/-!
# Large times, and the integral over the time
-/

@[expose] public section

namespace IsingCompleteness
open Filter MeasureTheory

namespace Virial

/-- The first scale of the tower is small compared to the time. -/
theorem ev_lam_le {L δ : ℝ} (hL : 1 ≤ L) : ∀ᶠ t : ℝ in atTop, nextScale L (4 * t ^ (1 + δ)) ≤ t ^ (1 / 4 : ℝ) := by
  have hb : 0 < (1 / 2 : ℝ) ^ (1 / 100 : ℝ) := by positivity
  filter_upwards [ev_exp (1 + δ) 4 hb (show (0 : ℝ) < 1 / 400 by norm_num), (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop L, eventually_gt_atTop 0] with t h1 h2 ht
  by_contra hlt
  obtain ⟨j, hj, -, hj2⟩ := nextScale_spec hL (4 * t ^ (1 + δ))
  rw [not_le, hj] at hlt
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by
    rcases j with _ | j
    · simp at hlt; linarith
    · rfl⟩
  have h3 : 1 / 2 * t ^ (1 / 4 : ℝ) ≤ 2 ^ i * L := by rw [pow_succ] at hlt; linarith
  have h4 : (1 / 2 : ℝ) ^ (1 / 100 : ℝ) * t ^ (1 / 400 : ℝ) = (1 / 2 * t ^ (1 / 4 : ℝ)) ^ (1 / 100 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]; norm_num
  have h5 := hj2 i (h1.trans (Real.exp_le_exp.2 (by rw [h4]; exact Real.rpow_le_rpow (by positivity) h3 (by norm_num))))
  omega

theorem lam_tendsto {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) : Tendsto (fun t : ℝ => nextScale L (4 * t ^ (1 + δ))) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have h1 : Tendsto (fun t : ℝ => 4 * t ^ (1 + δ)) atTop atTop := (tendsto_rpow_atTop (by linarith)).const_mul_atTop (by norm_num)
  filter_upwards [h1.eventually_gt_atTop (Real.exp (|R| ^ (1 / 100 : ℝ)))] with t ht
  by_contra hlt
  obtain ⟨j, hj, hj1, -⟩ := nextScale_spec hL (4 * t ^ (1 + δ))
  rw [← hj] at hj1
  have h2 : nextScale L (4 * t ^ (1 + δ)) ≤ |R| := (not_le.1 hlt).le.trans (le_abs_self R)
  have h3 := Real.exp_le_exp.2 (Real.rpow_le_rpow (by linarith [le_nextScale hL (4 * t ^ (1 + δ))]) h2 (show (0 : ℝ) ≤ 1 / 100 by norm_num))
  linarith

theorem eps_tendsto {g : ℝ} (hg : 0 < g) : Tendsto (fun t : ℝ => t * Real.exp (-(t ^ g))) atTop (nhds 0) := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / g) 1 one_pos).comp (tendsto_rpow_atTop hg))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp, neg_mul, one_mul]
  rw [← Real.rpow_mul ht.le, mul_one_div_cancel hg.ne', Real.rpow_one]

/-- What is used of a large time. -/
structure Large (L δ ε c₅ c'' R Q ℓ t : ℝ) : Prop where
  one : 1 ≤ t
  lamR : R ≤ nextScale L (4 * t ^ (1 + δ))
  lamr : nextScale L (4 * t ^ (1 + δ)) ≤ c₅ * (ε * t)
  lamt : nextScale L (4 * t ^ (1 + δ)) ≤ t
  rate : 1 * (nextScale L (4 * t ^ (1 + δ)) ^ 3) ^ (1 / 20 : ℝ) ≤ c'' * t ^ (1 / 20 : ℝ)
  exp : t ≤ Real.exp (nextScale L (4 * t ^ (1 + δ)) ^ (1 / 40 : ℝ))
  small : Q * (nextScale L (4 * t ^ (1 + δ)) ^ (-(1 / 4) : ℝ) + nextScale L (4 * t ^ (1 + δ)) ^ (-(δ / 2)) + 1 / nextScale L (4 * t ^ (1 + δ)) + t * Real.exp (-(t ^ (δ / 5)))) ≤ ℓ
  quarter : t * Real.exp (-(t ^ (δ / 5))) ≤ 1 / 4

theorem ev_large {L δ ε c₅ c'' ℓ : ℝ} (R Q : ℝ) (hL : 1 ≤ L) (hδ : 0 < δ) (hε : 0 < ε) (hc₅ : 0 < c₅) (hc'' : 0 < c'') (hℓ : 0 < ℓ) : ∀ᶠ t : ℝ in atTop, Large L δ ε c₅ c'' R Q ℓ t := by
  have hlam := lam_tendsto hL hδ
  have heps := eps_tendsto (show 0 < δ / 5 by positivity)
  have h1 : Tendsto (fun t : ℝ => Q * (nextScale L (4 * t ^ (1 + δ)) ^ (-(1 / 4) : ℝ) + nextScale L (4 * t ^ (1 + δ)) ^ (-(δ / 2)) + 1 / nextScale L (4 * t ^ (1 + δ)) + t * Real.exp (-(t ^ (δ / 5))))) atTop (nhds 0) := by
    have a1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp hlam
    have a2 := (tendsto_rpow_neg_atTop (show 0 < δ / 2 by positivity)).comp hlam
    have a3 : Tendsto (fun t : ℝ => 1 / nextScale L (4 * t ^ (1 + δ))) atTop (nhds 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp hlam
    simpa using (((a1.add a2).add a3).add heps).const_mul Q
  have e1 := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually_ge_atTop (1 / (c₅ * ε))
  have e2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 80 by norm_num)).eventually_ge_atTop (1 / c'')
  filter_upwards [ev_lam_le (δ := δ) hL, hlam.eventually_ge_atTop R, e1, e2, h1.eventually (ge_mem_nhds hℓ), heps.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)), eventually_ge_atTop 1] with t g1 g2 g3 g4 g5 g6 ht
  have ht0 : 0 < t := by linarith
  have hl1 : 1 ≤ nextScale L (4 * t ^ (1 + δ)) := hL.trans (le_nextScale hL _)
  have k1 : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by rw [← Real.rpow_add ht0]; norm_num
  have k2 : 0 < t ^ (1 / 4 : ℝ) := by positivity
  refine ⟨ht, g2, g1.trans ?_, g1.trans ?_, ?_, ?_, g5, g6⟩
  · rw [div_le_iff₀ (by positivity)] at g3
    calc t ^ (1 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) * (t ^ (3 / 4 : ℝ) * (c₅ * ε)) := le_mul_of_one_le_right k2.le g3
      _ = c₅ * (ε * (t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ))) := by ring
      _ = _ := by rw [k1]
  · calc t ^ (1 / 4 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ = t := Real.rpow_one t
  · rw [one_mul]
    have k3 : (nextScale L (4 * t ^ (1 + δ)) ^ 3) ^ (1 / 20 : ℝ) ≤ ((t ^ (1 / 4 : ℝ)) ^ 3) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by linarith) g1 3) (by norm_num)
    have k4 : ((t ^ (1 / 4 : ℝ)) ^ 3) ^ (1 / 20 : ℝ) = t ^ (3 / 80 : ℝ) := by
      rw [← Real.rpow_natCast (t ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]; norm_num
    have k5 : t ^ (1 / 20 : ℝ) = t ^ (1 / 80 : ℝ) * t ^ (3 / 80 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
    rw [k4] at k3
    refine k3.trans ?_
    rw [k5, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rwa [div_le_iff₀ hc'', mul_comm] at g4
  · obtain ⟨j, hj, hj1, -⟩ := nextScale_spec hL (4 * t ^ (1 + δ))
    rw [← hj] at hj1
    have k6 : t ≤ 4 * t ^ (1 + δ) := by
      have : t ^ (1 : ℝ) ≤ t ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
      rw [Real.rpow_one] at this
      linarith [Real.rpow_nonneg ht0.le (1 + δ)]
    exact k6.trans (hj1.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num))))

/-- The integral of the inequality for one unit of time. -/
theorem integral_step {a q y : ℝ → ℝ} (ha : Continuous a) (hq : Continuous q) (hy : Continuous y) {t E R c : ℝ} (ht : 0 ≤ t) (h1 : ∀ s, 0 ≤ s → s ≤ t → 2 * q s - 2 * c * y s - E ≤ a (s + 1) - a s) (h2 : ∀ s, 0 ≤ s → s ≤ t + 1 → |a s| ≤ R) :
    2 * ∫ s in (0 : ℝ)..t, q s ≤ 2 * c * (∫ s in (0 : ℝ)..t, y s) + E * t + 2 * R := by
  have hi : ∀ {f : ℝ → ℝ} (_ : Continuous f) (x x' : ℝ), IntervalIntegrable f volume x x' := fun hf x x' => hf.intervalIntegrable x x'
  have h3 : ∫ s in (0 : ℝ)..t, (2 * q s - 2 * c * y s - E) ≤ ∫ s in (0 : ℝ)..t, (a (s + 1) - a s) :=
    intervalIntegral.integral_mono_on ht (hi (by fun_prop) _ _) (hi (by fun_prop) _ _) fun s hs => h1 s hs.1 hs.2
  have h4 : ∫ s in (0 : ℝ)..t, (2 * q s - 2 * c * y s - E) = 2 * (∫ s in (0 : ℝ)..t, q s) - 2 * c * (∫ s in (0 : ℝ)..t, y s) - E * t := by
    rw [intervalIntegral.integral_sub (hi (by fun_prop) _ _) (hi (by fun_prop) _ _), intervalIntegral.integral_sub (hi (by fun_prop) _ _) (hi (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp; ring
  have h5 : ∫ s in (0 : ℝ)..t, (a (s + 1) - a s) = (∫ s in t..(t + 1), a s) - ∫ s in (0 : ℝ)..1, a s := by
    rw [intervalIntegral.integral_sub (hi (by fun_prop) _ _) (hi ha _ _), intervalIntegral.integral_comp_add_right (fun s => a s) 1, zero_add]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hi ha 0 1) (hi ha 1 t)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hi ha 1 t) (hi ha t (t + 1))
    linarith
  have h6 : ‖∫ s in t..(t + 1), a s‖ ≤ R * |t + 1 - t| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
    rw [Set.uIoc_of_le (by linarith)] at hs
    exact h2 s (by linarith [hs.1]) hs.2
  have h7 : ‖∫ s in (0 : ℝ)..1, a s‖ ≤ R * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact h2 s hs.1.le (by linarith [hs.2])
  rw [add_sub_cancel_left, abs_one, mul_one, Real.norm_eq_abs] at h6
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h7
  rw [h4, h5] at h3
  linarith [(abs_le.1 h6).2, (abs_le.1 h7).1]

end Virial

end IsingCompleteness
