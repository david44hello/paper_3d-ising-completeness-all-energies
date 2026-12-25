-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutSteps

/-!
# The part without cuts is a localized family

By induction over the list, from the last scale to the first. The constant `A` of the localized family does not grow.
(1) No step (`[]`): replace `v_w` by `φ(H) E_{B w} v_w`; the spacing `σ` is the radius of the balls.
(2) The last step `ρ_n`: the state `S v` is localized about the positions of the splitting map, so `σ = ρ_n`; `S⁺` keeps it localized at the scale `ρ_n` (`Calculus.localize`), then replace it as in (1).
(3) An earlier step `ρ ≥ σ²`: at the scale `λ = √ρ` the symbol `j_one ϖ_p` of `S_ρ⁺` is nearly the number `ϖ_p(σ z / ρ)` on the component `z`, up to `λ / ρ`. So `S_ρ⁺ ∑_z X_z ≈ ∑_z ∑_p ϖ_p(σ z / ρ) X_{p,z}`, and this is a localized family again with the same constant, because `∑_p ϖ_p² = 1`.
Sum first over the `z` in cells of side `λ`, so that only boundedly many cells overlap; use `Calculus.scale` from `ρ` to `λ`, and `norm_le` for the difference of the symbols.
The components `p` far from the old regions are negligible, because the region `adjReg` of the state is empty there and the vectors are occupied.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- **(B) The part without cuts is a localized family.** -/
theorem uncut_localized (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 0 < c₂ ∧ ∀ ε > 0, ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
    ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X₀ : ℝ), InBalls X₀ B → Adm C₃ M ρs X₀ → ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS ρs) * Y' ≤ P.Y / 2 → IsState Em 1 (topS M ρs) Y' q B v →
      ∃ (σ R : ℝ) (V : T.Fam (posI I)), M ≤ σ ∧ 0 ≤ R ∧ R ≤ C₂ * σ ∧ R ≤ C₂ * Real.exp (M ^ (1 / 100 : ℝ)) ∧ LocFam Em σ R (C₂ * q) c₂ (2 * P.Y) V ∧
        ∀ b : T.Fam I, ∀ᶠ F : Finset (posI I).W in atTop,
          ‖⟪b, 𝒞.back Z C₃ ρs I B (compP T _ (fun j => ¬ isCut (𝒞.orig Z C₃ ρs I B) j) ((𝒞.tower Z C₃ ρs I B).map v))⟫_ℂ - ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ‖ ≤ ε * q * ‖b‖ :=
  uncut_localized_proof 𝒞 hIn hω hm hZ hC₃

end

end IsingCompleteness.Fin6
