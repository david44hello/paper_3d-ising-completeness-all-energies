-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKey
public import IsingCompleteness.Slow.FinalValue

/-!
# Step 4: the number of the factors, and clusters of a fixed size
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ}

/-- **The key estimate** (Lemma 6.12 of the paper with Lemma 6.2). -/
theorem key_tight (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) (X : Wigner T) : ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, KeyTight X 𝒞 Z C₃ :=
  ⟨C + 3, fun _ hC₃ => key_tight_of_loc 𝒞 hIn hω hm h X hC₃⟩

/-- **Step 4: the number of the factors, and clusters of a fixed size** (Lemmas 6.12 and 6.14 (iv) of the paper, with Lemma 6.2). -/
theorem step_tight_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) (X : Wigner T) : ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepTight X 𝒞 Z C₃ L := by
  obtain ⟨C₀, hk⟩ := key_tight 𝒞 hIn hω hm h X
  exact ⟨max C₀ (C + 3), fun C₃ hC₃ => step_tight_of_key X 𝒞 hm h ((le_max_right _ _).trans hC₃) (hk C₃ ((le_max_left _ _).trans hC₃))⟩

end

end IsingCompleteness.Fin6
