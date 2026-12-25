-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Filter
public import IsingCompleteness.Defs.AllInputs

/-!
# Lemma 2.3: polynomials in the transfer matrix
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Filter

section

/-- With `l = ⌈K₀ log w⌉` and `N = ⌊√w⌋ - l` the factor `C^l e^{-c √N}` is at most `e^{-w^{1/5}}` for large `w`. -/
private lemma negligible_factor {C c K₀ : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hK₀ : 0 < K₀) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, 1 ≤ shortTime K₀ w ∧ shortTime K₀ w + 1 ≤ ⌊Real.sqrt w⌋₊ ∧
      C ^ shortTime K₀ w * Real.exp (-(c * Real.sqrt (⌊Real.sqrt w⌋₊ - shortTime K₀ w : ℕ))) ≤ Real.exp (-((w : ℝ) ^ (1 / 5 : ℝ))) := by
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  set M : ℝ := 2 * K₀ + 4 + 2 * ((K₀ + 1) * Real.log C + 1) / c with hM
  have hM4 : 2 * K₀ + 4 ≤ M := le_add_of_nonneg_right (by positivity)
  have hMc : (K₀ + 1) * Real.log C + 1 ≤ c * M / 2 := by
    have h1 : 2 * ((K₀ + 1) * Real.log C + 1) / c ≤ M := le_add_of_nonneg_left (by positivity)
    rw [div_le_iff₀ hc] at h1
    linarith
  have e1 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 5 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).bound one_pos
  have e2 : ∀ᶠ x : ℝ in Filter.atTop, M ≤ x ^ (1 / 20 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually_ge_atTop M
  have e3 : ∀ᶠ w : ℕ in Filter.atTop, ‖Real.log (w : ℝ)‖ ≤ 1 * ‖(w : ℝ) ^ (1 / 5 : ℝ)‖ ∧ M ≤ (w : ℝ) ^ (1 / 20 : ℝ) ∧ (2 : ℝ) ≤ w :=
    tendsto_natCast_atTop_atTop.eventually (e1.and (e2.and (Filter.eventually_ge_atTop 2)))
  obtain ⟨w₀, hw₀⟩ := Filter.eventually_atTop.mp e3
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hw₀ w hw
  have hx0 : (0 : ℝ) < w := by linarith
  have hx1 : (1 : ℝ) ≤ w := by linarith
  set u : ℝ := (w : ℝ) ^ (1 / 5 : ℝ) with hu
  set v : ℝ := (w : ℝ) ^ (1 / 20 : ℝ) with hv
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 (by norm_num)
  have hv0 : 0 < v := Real.rpow_pos_of_pos hx0 _
  have hsqrt : Real.sqrt w = (u * v) ^ 2 := by
    rw [hu, hv, ← Real.rpow_add hx0, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlog0 : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogu : Real.log w ≤ u := by
    rwa [one_mul, Real.norm_of_nonneg hlog0.le, Real.norm_of_nonneg (by linarith)] at h1
  have hl1 : 1 ≤ shortTime K₀ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hK₀ hlog0)).ne'
  have hlu : (shortTime K₀ w : ℝ) ≤ K₀ * u + 1 := by
    have := (Nat.ceil_lt_add_one (mul_nonneg hK₀.le hlog0.le)).le
    unfold shortTime
    nlinarith
  have huv : (2 * K₀ + 4) * u ≤ u * v := by nlinarith
  have huv1 : 1 ≤ u * v := by nlinarith
  have hbig : (u * v) ^ 2 / 2 + (2 : ℝ) + K₀ * u ≤ (u * v) ^ 2 := by nlinarith
  have hfloor : (u * v) ^ 2 - 1 < (⌊Real.sqrt w⌋₊ : ℝ) := by rw [← hsqrt]; linarith [Nat.lt_floor_add_one (Real.sqrt w)]
  have hle : shortTime K₀ w + 1 ≤ ⌊Real.sqrt w⌋₊ := by
    have h4 : (shortTime K₀ w : ℝ) < ⌊Real.sqrt w⌋₊ := by nlinarith
    exact_mod_cast h4
  refine ⟨hl1, hle, ?_⟩
  have hN : (u * v / 2) ^ 2 ≤ ((⌊Real.sqrt w⌋₊ - shortTime K₀ w : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    nlinarith
  have hroot : u * v / 2 ≤ Real.sqrt ((⌊Real.sqrt w⌋₊ - shortTime K₀ w : ℕ) : ℝ) := Real.le_sqrt_of_sq_le hN
  have hCexp : C ^ shortTime K₀ w = Real.exp (shortTime K₀ w * Real.log C) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [hCexp, ← Real.exp_add, Real.exp_le_exp]
  have a1 : (shortTime K₀ w : ℝ) * Real.log C ≤ (K₀ + 1) * u * Real.log C := mul_le_mul_of_nonneg_right (by nlinarith) hlogC
  have a2 : c * (u * v / 2) ≤ c * Real.sqrt ((⌊Real.sqrt w⌋₊ - shortTime K₀ w : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hroot hc.le
  have a3 : ((K₀ + 1) * Real.log C + 1) * u ≤ c * v / 2 * u := by
    refine mul_le_mul_of_nonneg_right (hMc.trans ?_) (by linarith)
    have := mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  nlinarith

/-- **Lemma 2.3, polynomials in the transfer matrix.** -/
theorem lem_filter_proof (A a b : ℝ) (hA : 1 ≤ A) (ha : 0 < a) (hab : a < b) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ (∀ F ∈ Gevrey A a b, ∀ l N : ℕ, 1 ≤ l → 1 ≤ N → ∃ q : ℕ → ℝ,
      (∀ E : ℝ, 0 ≤ E → |∑ k ∈ Finset.Icc l (l + N), q k * Real.exp (-(E)) ^ k - F E| ≤
        C ^ l * Real.exp (-(c * Real.sqrt N)) * Real.exp (-(l * E))) ∧ ∑ k ∈ Finset.Icc l (l + N), |q k| ≤ C ^ (l + N)) ∧
      ∀ K₀ : ℝ, 0 < K₀ → ∃ w₀ : ℕ, ∀ w ≥ w₀, 1 ≤ shortTime K₀ w ∧ shortTime K₀ w + 1 ≤ ⌊Real.sqrt w⌋₊ ∧
        C ^ shortTime K₀ w * Real.exp (-(c * Real.sqrt (⌊Real.sqrt w⌋₊ - shortTime K₀ w : ℕ))) ≤ Real.exp (-((w : ℝ) ^ (1 / 5 : ℝ))) := by
  obtain ⟨C, c, hC, hc, h⟩ := filter_polynomial A a b hA ha hab
  refine ⟨C, c, hC, hc, fun F hF l N hl hN => ?_, fun K₀ hK₀ => negligible_factor hC hc hK₀⟩
  obtain ⟨q, hq, hs⟩ := h F hF l N hl hN
  refine ⟨q, fun E hE => ?_, hs⟩
  have key : ∀ k : ℕ, Real.exp (-E) ^ k = Real.exp (-(k * E)) := fun k => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simpa only [key] using hq E hE

end

end IsingCompleteness
