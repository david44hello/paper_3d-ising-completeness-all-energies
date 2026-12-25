-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Patches

/-!
# Finite readings: the choice of the parameters
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-- The numbers of the screening step: a fine partition into patches makes the bound small. -/
theorem patch_numbers (E C₄ c₁ ε : ℝ) (a : ℕ) (hE : 0 < E) (hc₁ : 0 < c₁) (hε : 0 < ε) (X : ℝ) : ∃ M : ℕ, 3 ≤ M ∧ X ≤ M ∧
    E ^ 4 * (((2 * a + 1) * M) ^ 3 * (E * (|C₄| * (6 / (c₁ * M)) ^ 4 * (2 * E)))) ≤ ε := by
  set Q₀ : ℝ := E ^ 4 * (2 * a + 1) ^ 3 * (E * (|C₄| * (6 / c₁) ^ 4 * (2 * E))) with hQ
  have hQ0 : 0 ≤ Q₀ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (max 3 (max X (Q₀ / ε)))
  have h1 := (le_max_left _ _).trans hM
  have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have h3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : (0 : ℝ) < M := by linarith
  refine ⟨M, by exact_mod_cast h1, h2, ?_⟩
  have e : E ^ 4 * (((2 * a + 1) * M) ^ 3 * (E * (|C₄| * (6 / (c₁ * M)) ^ 4 * (2 * E)))) = Q₀ / M := by
    rw [hQ]; field_simp
  rw [e, div_le_iff₀ hM0]
  rwa [div_le_iff₀ hε, mul_comm] at h3

/-- The error of the finite partition can be made small. -/
theorem bin_numbers (Am E ε : ℝ) (hE : 0 < E) (hε : 0 < ε) : ∃ η ε₁ : ℝ, 0 < η ∧ 0 < ε₁ ∧ 2 * E ^ 2 * binError Am η ε₁ ≤ ε := by
  set X : ℝ := Real.sqrt (2 * Real.exp (2 * (12 ^ 2 * Am))) with hX
  have hX0 : 0 < X := Real.sqrt_pos.2 (by positivity)
  set y : ℝ := ε / (8 * E ^ 2) with hy
  have hy0 : 0 < y := by positivity
  refine ⟨(y ^ 4 / X) ^ 2, ε / (4 * E ^ 2), by positivity, by positivity, le_of_eq ?_⟩
  unfold binError
  rw [← hX, Real.sqrt_sq (by positivity), div_mul_cancel₀ _ hX0.ne', show y ^ 4 = (y ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.sqrt_sq hy0.le, hy]
  field_simp
  ring

/-- The parameters of the grid. -/
theorem grid_numbers (t η B u : ℝ) (a : ℕ) (hη : 0 < η) (hB : 0 ≤ B) (hu : 0 < u) : ∃ s η₁ : ℝ, 0 < s ∧ s ≤ 1 / 4 ∧ 0 < η₁ ∧
    ∀ H : ℝ, ∃ m : ℕ, 1 ≤ m ∧ 1 / (m : ℝ) ≤ u / 2 ∧
      t ^ 2 * (B * (6 * s * (2 * a + 1) ^ 3) + (2 * a + 1) ^ 3 * (2 * η₁ + 24000 * (2 * a + 5) ^ 2 * H ^ 2 / m)) < η := by
  set P : ℝ := t ^ 2 * (B * (6 * (2 * a + 1) ^ 3)) with hP
  set P' : ℝ := t ^ 2 * (2 * a + 1) ^ 3 with hP'
  have hP0 : 0 ≤ P := by positivity
  have hP0' : 0 ≤ P' := by positivity
  refine ⟨min (1 / 4) (η / (4 * (P + 1))), η / (8 * (P' + 1)), by positivity, min_le_left _ _, by positivity, fun H => ?_⟩
  set T : ℝ := P' * (24000 * (2 * a + 5) ^ 2 * H ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max (2 / u) (4 * T / η)))
  have h1 := (le_max_left _ _).trans hm
  have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have h3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hm0 : (0 : ℝ) < m := by linarith
  refine ⟨m, by exact_mod_cast h1, ?_, ?_⟩
  · rw [div_le_div_iff₀ hm0 two_pos, one_mul]
    rwa [div_le_iff₀ hu, mul_comm] at h2
  · set s := min (1 / 4) (η / (4 * (P + 1))) with hs
    have k1 : P * s ≤ η / 4 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hP0).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have k2 : P' * (2 * (η / (8 * (P' + 1)))) ≤ η / 4 := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have k3 : T / m ≤ η / 4 := by
      rw [div_le_iff₀ hm0]
      rw [div_le_iff₀ hη] at h3
      linarith
    have e : t ^ 2 * (B * (6 * s * (2 * a + 1) ^ 3) + (2 * a + 1) ^ 3 * (2 * (η / (8 * (P' + 1))) +
        24000 * (2 * a + 5) ^ 2 * H ^ 2 / m)) = P * s + P' * (2 * (η / (8 * (P' + 1)))) + T / m := by
      rw [hP, hT]
      ring
    rw [e]
    linarith

theorem ratio_le {R M c₁ : ℝ} (hR : 0 < R) (hM : 0 < M) (h : 6 ≤ c₁ * M) : 3 * (R / M) ≤ c₁ * R / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ hM two_pos]
  nlinarith

theorem ratio_le_self {R M : ℝ} (hR : 0 < R) (hM : 3 ≤ M) : 3 * (R / M) ≤ R := by
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

end ReadingsAux
end IsingCompleteness
