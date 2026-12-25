-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import IsingCompleteness.Proofs.PinsCylinder
public import IsingCompleteness.Proofs.PinsInfinite
public import IsingCompleteness.Defs.Challenge

/-!
# Lemma 2.1: mixing with pinned spins
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The error term increases with the constant. -/
private theorem pins_error_mono {C C' : ℝ} (hC : C ≤ C') (p : ℕ) (t : ℝ) :
    C * (p : ℝ) * Real.exp t ≤ C' * (p : ℝ) * Real.exp t :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg p)) (Real.exp_pos t).le

/-- The bound in the bulk is monotone in the constant. -/
private theorem pinsBulk_mono {S : ScalingSequence} {k : ℕ} {d C C' ν : ℝ} (hC : C ≤ C')
    (h : S.PinsBulk k d C ν) : S.PinsBulk k d C' ν := by
  intro p U V N hUV hUN hVN hcov hdist η
  exact (h p U V N hUV hUN hVN hcov hdist η).trans (pins_error_mono hC p _)

/-- The bound on the cylinder is monotone in the constant. -/
private theorem perronPins_mono {n : ℕ} {β : ℝ} {P : Perron n β} {R : ℕ} {d C C' ν : ℝ} (hC : C ≤ C')
    (h : P.Pins R d C ν) : P.Pins R d C' ν := by
  intro J p U V N hUV hUN hVN hcov hdist η
  exact (h J p U V N hUV hUN hVN hcov hdist η).trans (pins_error_mono hC p _)

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **Lemma 2.1, mixing with pinned spins.** -/
theorem lem_pins_proof (hExt : ExtremalAssignments) (hCmp : ExteriorComparison T) (ν : ℝ) (hν : 0 < ν)
    (hνm : ν < T.m) :
    ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ (k : ℕ) (d : ℝ), k₀ ≤ k → d₀ ≤ d →
      S.PinsBulk k d C ν ∧ S.PinsBulkInfinite k d C ν ∧
      ∀ w : ℕ, 3 * d ≤ w → ∀ P : Perron (S.R k * w) (S.β k), P.Pins (S.R k) d C ν := by
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := pins_bulk T hExt hCmp ν hν hνm
  obtain ⟨C₂, d₂, k₂, _, _, h₂⟩ := pins_cylinder T hExt hCmp ν hν hνm
  have hCpos : 0 < max C₁ C₂ := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
  refine ⟨max C₁ C₂, max d₁ d₂, max k₁ k₂, hCpos, le_trans hd₁ (le_max_left d₁ d₂), ?_⟩
  intro k d hk hd
  have hb : S.PinsBulk k d (max C₁ C₂) ν :=
    pinsBulk_mono (le_max_left C₁ C₂)
      (h₁ k d (le_trans (le_max_left k₁ k₂) hk) (le_trans (le_max_left d₁ d₂) hd))
  refine ⟨hb, pins_infinite_of_finite S k d (max C₁ C₂) ν hCpos.le hb, ?_⟩
  intro w hw P
  exact perronPins_mono (le_max_right C₁ C₂)
    (h₂ k w d (le_trans (le_max_right k₁ k₂) hk) (le_trans (le_max_right d₁ d₂) hd) hw P)

end

end IsingCompleteness
