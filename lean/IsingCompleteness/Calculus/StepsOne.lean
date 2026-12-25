-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneId

/-!
# One cutting: the identity, and functions of the total energies and momenta
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **The identity, and functions of the total energies and momenta** for one cutting. -/
theorem opCut_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ c > 0, ∀ N : ℕ,
    (∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag fun _ _ _ _ => 1) v - v‖ ≤ C * q * L ^ (-(N : ℝ))) ∧
    ∀ (k : ℕ) (h : 𝓢(Fin k → Vec3, ℂ)), ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (e : ∀ w, I.ι w ≃ Fin k) (D : T.Fam I →L[ℂ] T.Fam I) (q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 →
      (∀ u w, D u w = ∫ a : Fin k → Vec3, h a • (HT.map fun i => T.U (a (e w i))) (u w)) → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
        ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) v - D v‖ ≤
          C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, h₁, H₁⟩ := StepsOne.one_cut Em hIn hω hm
  obtain ⟨C₂, h₂, H₂⟩ := StepsOne.tot_cut Em hIn hω hm
  refine ⟨C₁ + C₂, by linarith, fun 𝒟 hεκ c hc N => ?_⟩
  have hε := 𝒟.ε₁_pos
  exact ⟨H₁ 𝒟 (by nlinarith) c hc N, H₂ 𝒟 (by nlinarith) c hc N⟩

end

end IsingCompleteness
