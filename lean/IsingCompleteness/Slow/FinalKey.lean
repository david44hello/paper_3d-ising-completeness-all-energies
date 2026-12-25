-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalPair
public import IsingCompleteness.Slow.FinalUncut

/-!
# The key estimate from two independent statements

A *localized family* `X` has a component for every component `w` of the family and every choice `z` of one lattice point for every factor: a vector with bounded energies that lives, up to tails `e^{-c √s}` at the distance `s`, in the balls of radius `R` about the points `σ z_i`.

(A) `loc_pair`: the pairing of a localized family with an arbitrary family `b` is bounded by the compact operators of Lemma 6.2 in one factor. This is a statement about the limit theory and the conditional expectations only, there is no calculus in it.
(B) `uncut_localized`: `W⁺ Π₁ W v` is nearly the sum over `z` of a localized family (Lemma 6.12 of the paper). This is a statement about the calculus.

`key_tight_of_loc` proves the key estimate `KeyTight` from (A) and (B).
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- **The key estimate** from (A) and (B). -/
theorem key_tight_of_loc (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) (X : Wigner T) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : KeyTight X 𝒞 Z C₃ := by
  obtain ⟨C₂, c₂, hC₂, hc₂, hB⟩ := uncut_localized 𝒞 hIn hω hm hZ hC₃
  obtain ⟨C₁, hC₁, hA⟩ := loc_pair (Em := Em) hIn hω X hc₂ hC₂ (2 * P.Y)
  refine ⟨C₁ * C₂, by positivity, fun ε hε => ?_⟩
  obtain ⟨σ₀, hσ₀, hA⟩ := hA (ε / (2 * (C₂ + 1))) (by positivity)
  obtain ⟨M₀, hM₀, hB⟩ := hB (ε / 2) (by positivity)
  refine ⟨max σ₀ M₀, fun M hM => ?_⟩
  obtain ⟨t, ht, hb, htp, hA⟩ := hA (C₂ * Real.exp (M ^ (1 / 100 : ℝ)))
  refine ⟨t, ht, hb, htp, fun ρs I B X₀ hBX hadm v Y' q hY' hY hv s b hs => ?_⟩
  obtain ⟨σ, R, V, hσ, hR0, hR1, hR2, hV, hsum⟩ := hB M ((le_max_right _ _).trans hM) ρs I B X₀ hBX hadm v Y' q hY' hY hv
  obtain ⟨F, hF⟩ := (hsum b).exists
  have h1 := hA σ R (C₂ * q) I V (((le_max_left _ _).trans hM).trans hσ) hR0 hR1 hR2 hV s b hs F
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  set u := 𝒞.back Z C₃ ρs I B (compP T _ (fun j => ¬ isCut (𝒞.orig Z C₃ ρs I B) j) ((𝒞.tower Z C₃ ρs I B).map v))
  set y := ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ
  have h2 : ‖⟪b, u⟫_ℂ‖ ≤ ‖⟪b, u⟫_ℂ - y‖ + ‖y‖ := by
    have := norm_add_le (⟪b, u⟫_ℂ - y) y
    rwa [sub_add_cancel] at this
  have h3 : ε / (2 * (C₂ + 1)) * (C₂ * q) * ‖b‖ ≤ ε / 2 * q * ‖b‖ := by
    have e1 : ε / (2 * (C₂ + 1)) * (C₂ * q) = ε / 2 * q * (C₂ / (C₂ + 1)) := by field_simp
    have e2 : C₂ / (C₂ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [e1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) e2) (norm_nonneg _)
  refine h2.trans ((add_le_add hF h1).trans ?_)
  have e3 : C₁ * (C₂ * q) * Real.sqrt (qf (selOp T I s (fibOp X ht hb)) b) = C₁ * C₂ * q * Real.sqrt (qf (selOp T I s (fibOp X ht hb)) b) := by ring
  rw [e3]
  linarith

end

end IsingCompleteness.Fin6
