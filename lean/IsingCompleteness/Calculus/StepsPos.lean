-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsPosMain

/-!
# One cutting: positivity and norms

The two parts are proved in `StepsPosMain.lean`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **Positivity and norms** for one cutting. -/
theorem opCut_pos (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (A q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' →
    IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      (∀ Ψ : Sym I I, IsSym P K L A Ψ → Ψ.Nonneg P → -(C * A * q ^ 2 * L ^ (-(P.δ / 2))) ≤ (⟪v, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ v⟫_ℂ).re) ∧
      ∀ (Ψ : Sym I J) (s : ℝ), IsSym P K L A Ψ → Ψ.SupLE P s → ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v‖ ≤ (s + C * A * L ^ (-(P.δ / 4))) * q := by
  intro c hc
  obtain ⟨C₁, hC₁, h₁⟩ := StepsPos.pos_part Em 𝒟 hIn hω hm K c hc
  obtain ⟨C₂, hC₂, h₂⟩ := StepsPos.norm_part Em 𝒟 hIn hω hm K c hc
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (h₁.and (h₂.and (eventually_gt_atTop 0)))
  refine ⟨C₁ + C₂, L₀, fun L hL 𝒯 I J 𝒩 𝒩' A q v hfit h𝒩 h𝒩' hv => ?_⟩
  obtain ⟨h₁, h₂, hL0⟩ := h L hL
  have hq := Steps.state_nonneg Em hv
  refine ⟨fun Ψ hΨ hΨ0 => le_trans (neg_le_neg ?_) (h₁ 𝒯 I 𝒩 A q v hfit h𝒩 hv Ψ hΨ hΨ0), fun Ψ s hΨ hs => (h₂ 𝒯 I J 𝒩 𝒩' A q v hfit h𝒩 h𝒩' hv Ψ s hΨ hs).trans ?_⟩
  · have hA := hΨ.amp
    gcongr
    linarith
  · have hA := hΨ.amp
    gcongr
    linarith

end

end IsingCompleteness
