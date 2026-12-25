-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalLate
public import IsingCompleteness.Slow.FinalTotals
public import IsingCompleteness.Slow.FinalKin
public import IsingCompleteness.Slow.FinalTight

/-!
# The four steps of the towers

`exists_towers` chooses the parameters of the calculus and the cut for a bound `y` of the energies and collects the steps. The steps themselves are the theorems `step_late`, `step_curve`, `step_total`, `step_kin` and `step_tight`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ}

/-- Late vectors are dense (from `late_states`). -/
theorem step_late (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) {y : ℝ} (hy : y ≤ P.Y / 8) : StepLate Em P y := step_late_proof hIn hω hm hy

/-- **Step 1** (from `split_state`, `split_evol`, `Calculus.norm_le`; Lemma 6.9 of the paper). -/
theorem step_curve (hm : P.m = T.m) (h : CutFits Z P c C) : ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepCurve 𝒞 Z C₃ L := step_curve_proof 𝒞 hm h

/-- **Step 2** (from `split_value` and `Calculus.totals`; Lemma 6.14 (i) of the paper). -/
theorem step_total (hm : P.m = T.m) (h : CutFits Z P c C) : ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepTotal 𝒞 Z C₃ L := step_total_proof 𝒞 hm h

/-- **Step 3** (from the virial estimate and the slowness; Lemma 6.14 (iii) of the paper). -/
theorem step_kin (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) {c₀ y : ℝ} (hc₀ : 0 < c₀) (hy : P.Y = 8 * y) :
    ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepKin 𝒦 c₀ y (𝒦 P hm) Z C₃ L := step_kin_proof 𝒦 h𝒦 hIn hω hm h hc₀ hy

/-- **Step 4** (Lemmas 6.12 and 6.14 (iv) of the paper, with Lemma 6.2). -/
theorem step_tight (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) (X : Wigner T) : ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepTight X 𝒞 Z C₃ L := step_tight_proof 𝒞 hIn hω hm h X

/-- The parameters of the calculus for the constants `c` of the cut. -/
theorem exists_param {m Y c : ℝ} (hm : 0 < m) (hY : m ≤ Y) (hc : 0 < c) : ∃ P : CalcParam, P.m = m ∧ P.Y = Y ∧ P.ε₂ ≤ c / 8 := by
  have hb : 0 < 1000 * (1 + Y / m) ^ 4 := by
    have : 0 ≤ Y / m := div_nonneg (hm.le.trans hY) hm.le
    positivity
  exact ⟨⟨m, Y, (1000 * (1 + Y / m) ^ 4)⁻¹, c / 32, c / 8, hm, hY, inv_pos.2 hb, (inv_mul_cancel₀ hb.ne').le, by positivity, by linarith⟩, rfl, rfl, le_rfl⟩

/-- **All steps together**, for a bound `y` of the energies. -/
theorem exists_towers (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (X : Wigner T) {c₀ y : ℝ} (hc₀ : 0 < c₀) (hy : T.m ≤ y) :
    ∃ (P : CalcParam) (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ), 1 ≤ L ∧ StepCurve 𝒞 Z C₃ L ∧ StepTotal 𝒞 Z C₃ L ∧ StepKin 𝒦 c₀ y 𝒞 Z C₃ L ∧ StepTight X 𝒞 Z C₃ L ∧ StepLate Em P y := by
  have hY : T.m ≤ 8 * y := by linarith [T.m_pos]
  obtain ⟨Z, c, C, hc, hfit⟩ := exists_cutFits T.m (8 * y) T.m_pos hY
  obtain ⟨P, hPm, hPY, hPε⟩ := exists_param T.m_pos hY hc
  have h := hfit P hPm hPY hPε
  obtain ⟨A₁, h1⟩ := step_curve (𝒦 P hPm) hPm h
  obtain ⟨A₂, h2⟩ := step_total (𝒦 P hPm) hPm h
  obtain ⟨A₃, h3⟩ := step_kin 𝒦 h𝒦 hIn hω hPm h hc₀ hPY
  obtain ⟨A₄, h4⟩ := step_tight (𝒦 P hPm) hIn hω hPm h X
  let C₃ := max (max A₁ A₂) (max A₃ A₄)
  obtain ⟨L₁, h1⟩ := h1 C₃ ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨L₂, h2⟩ := h2 C₃ ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨L₃, h3⟩ := h3 C₃ ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨L₄, h4⟩ := h4 C₃ ((le_max_right _ _).trans (le_max_right _ _))
  let L := max 1 (max (max L₁ L₂) (max L₃ L₄))
  have b : max (max L₁ L₂) (max L₃ L₄) ≤ L := le_max_right _ _
  exact ⟨P, 𝒦 P hPm, Z, C₃, L, le_max_left _ _, h1 L (((le_max_left _ _).trans (le_max_left _ _)).trans b), h2 L (((le_max_right _ _).trans (le_max_left _ _)).trans b),
    h3 L (((le_max_left _ _).trans (le_max_right _ _)).trans b), h4 L (((le_max_right _ _).trans (le_max_right _ _)).trans b), step_late hIn hω hPm (by rw [hPY]; linarith)⟩

end

end IsingCompleteness.Fin6
