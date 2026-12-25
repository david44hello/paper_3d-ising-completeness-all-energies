-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Two lemmas on real functions that change slowly in the logarithm of the time
-/

@[expose] public section

namespace IsingCompleteness.Vel
open Set Filter

/-- A bounded function that does not decrease in steps of one, and changes by at most `C / t` in shorter steps, converges. -/
theorem lim_of_mono {p : ℝ → ℝ} {C s : ℝ} (hs : 1 ≤ s) (hC : 0 ≤ C) (b : ∀ t ≥ s, |p t| ≤ C) (m : ∀ t ≥ s, p t ≤ p (t + 1)) (l : ∀ t ≥ s, ∀ τ, 0 ≤ τ → τ ≤ 1 → |p (t + τ) - p t| ≤ C / t) :
    ∃ L, Tendsto p atTop (nhds L) := by
  let a : ℕ → ℝ := fun n => p (s + n)
  have h1 : Monotone a := monotone_nat_of_le_succ fun n => by
    have := m (s + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    change p (s + n) ≤ p (s + ((n + 1 : ℕ) : ℝ))
    push_cast
    rwa [← add_assoc]
  have h2 : BddAbove (range a) := ⟨C, by
    rintro _ ⟨n, rfl⟩
    exact (abs_le.1 (b (s + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]))).2⟩
  have h3 := tendsto_atTop_ciSup h1 h2
  refine ⟨⨆ n, a n, ?_⟩
  let N : ℝ → ℕ := fun t => ⌊t - s⌋₊
  have h4 : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  have h5 : Tendsto (fun t => a (N t)) atTop (nhds (⨆ n, a n)) := h3.comp h4
  have h6 : Tendsto (fun t => p t - a (N t)) atTop (nhds 0) := by
    have h7 : Tendsto (fun t : ℝ => C / (t - 1)) atTop (nhds 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    refine squeeze_zero_norm' ?_ h7
    filter_upwards [eventually_ge_atTop (s + 1)] with t ht
    have h8 : (N t : ℝ) ≤ t - s := Nat.floor_le (by linarith)
    have h9 : t - s < N t + 1 := Nat.lt_floor_add_one _
    have h10 := l (s + N t) (by linarith [Nat.cast_nonneg (α := ℝ) (N t)]) (t - (s + N t)) (by linarith) (by linarith)
    rw [add_sub_cancel] at h10
    rw [Real.norm_eq_abs]
    exact h10.trans (div_le_div_of_nonneg_left hC (by linarith) (by linarith))
  have h11 := h5.add h6
  rw [add_zero] at h11
  exact h11.congr fun t => by ring

/-- If the sum of `b (t + n) / (t + n)` is small and `b` changes slowly, then `b` tends to zero. -/
theorem vanish {b p : ℝ → ℝ} {C s L : ℝ} (hs : 1 ≤ s) (hC : 0 ≤ C) (hp : Tendsto p atTop (nhds L)) (h0 : ∀ t ≥ s, 0 ≤ b t) (step : ∀ t ≥ s, b t / (t + 1) ≤ p (t + 1) - p t)
    (l : ∀ t ≥ s, ∀ τ, 0 ≤ τ → τ ≤ 1 → |b (t + τ) - b t| ≤ C / t) : Tendsto b atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c := min (ε / (2 * (C + 1))) 1
  have hc : 0 < c := lt_min (by positivity) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hc2 : C * c ≤ ε / 2 := by
    have h1 : c ≤ ε / (2 * (C + 1)) := min_le_left _ _
    have h2 : c * (2 * (C + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hp (c * ε / 32) (by positivity)
  refine ⟨max (max T s) (2 / c), fun t ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
  have ht0 : 0 < t := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 t ht2)]
  by_contra hb
  push Not at hb
  let N := ⌊c * t⌋₊
  have hN1 : (N : ℝ) ≤ c * t := Nat.floor_le (by positivity)
  have hN2 : c * t < N + 1 := Nat.lt_floor_add_one _
  have hct : 2 ≤ c * t := by rwa [div_le_iff₀ hc, mul_comm] at ht3
  have hNt : (N : ℝ) ≤ t := hN1.trans (by nlinarith)
  have key : ∀ n : ℕ, n ≤ N → b t - n * (C / t) ≤ b (t + n) ∧ n * (ε / (4 * t)) ≤ p (t + n) - p t := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hn)
      have hn' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 := l (t + n) (by linarith) 1 zero_le_one le_rfl
      have h4 := step (t + n) (by linarith)
      have h5 : C / (t + n) ≤ C / t := div_le_div_of_nonneg_left hC ht0 (by linarith)
      have h6 : (n : ℝ) * (C / t) ≤ ε / 2 := by
        have h7 : (n : ℝ) ≤ c * t := by linarith
        calc (n : ℝ) * (C / t) ≤ c * t * (C / t) := mul_le_mul_of_nonneg_right h7 (by positivity)
          _ = C * c := by field_simp
          _ ≤ _ := hc2
      have h8 : ε / 2 ≤ b (t + n) := by linarith
      have h9 : ε / (4 * t) ≤ b (t + n) / (t + n + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      rw [← add_assoc]
      constructor
      · linarith [(abs_le.1 h3).1]
      · linarith
  have h10 := (key N le_rfl).2
  have h11 : c * ε / 8 ≤ N * (ε / (4 * t)) := by
    have h12 : c * t / 2 ≤ N := by linarith
    calc c * ε / 8 = c * t / 2 * (ε / (4 * t)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h12 (by positivity)
  have h13 := hT t ht1
  have h14 := hT (t + N) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [Real.dist_eq] at h13 h14
  have h15 := (abs_lt.1 h13).1
  have h16 := (abs_lt.1 h14).2
  have h17 : 0 < c * ε := by positivity
  linarith

/-- Telescoping: steps of one that are dominated by the increments of another function. -/
theorem telescope_le {x p : ℝ → ℝ} {s C C' : ℝ} (h1 : ∀ t ≥ s, |x (t + 1) - x t| ≤ C * (p (t + 1) - p t)) (h2 : ∀ t ≥ s, ∀ τ, 0 ≤ τ → τ ≤ 1 → |x (t + τ) - x t| ≤ C' / t) (hC' : 0 ≤ C') (hs : 1 ≤ s) :
    ∀ t₁ ≥ s, ∀ t ≥ t₁, ∃ N : ℕ, t₁ + N ≤ t ∧ t ≤ t₁ + N + 1 ∧ |x t - x t₁| ≤ C * (p (t₁ + N) - p t₁) + C' / t₁ := by
  intro t₁ ht₁ t ht
  let N := ⌊t - t₁⌋₊
  have hN1 : (N : ℝ) ≤ t - t₁ := Nat.floor_le (by linarith)
  have hN2 : t - t₁ < N + 1 := Nat.lt_floor_add_one _
  refine ⟨N, by linarith, by linarith, ?_⟩
  have key : ∀ n : ℕ, |x (t₁ + n) - x t₁| ≤ C * (p (t₁ + n) - p t₁) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 := h1 (t₁ + n) (by linarith)
      push_cast
      rw [← add_assoc]
      have h4 : x (t₁ + n + 1) - x t₁ = (x (t₁ + n + 1) - x (t₁ + n)) + (x (t₁ + n) - x t₁) := by ring
      rw [h4]
      refine (abs_add_le _ _).trans ((add_le_add h3 ih).trans (le_of_eq (by ring)))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h5 := h2 (t₁ + N) (by linarith) (t - (t₁ + N)) (by linarith) (by linarith)
  rw [add_sub_cancel] at h5
  have h6 : C' / (t₁ + N) ≤ C' / t₁ := div_le_div_of_nonneg_left hC' (by linarith) (by linarith)
  have h7 : x t - x t₁ = (x t - x (t₁ + N)) + (x (t₁ + N) - x t₁) := by ring
  rw [h7]
  refine (abs_add_le _ _).trans ?_
  linarith [key N]

end IsingCompleteness.Vel
