-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Assembly
public import IsingCompleteness.Slow.Final

/-!
# Asymptotic completeness at all energies in the three-dimensional Ising scaling limit
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **Theorem 1.1: asymptotic completeness at all energies.** -/
theorem asymptotic_completeness (hIn : LimitInputs T) (hW : WignerRealization T) : T.AsymptoticallyComplete := by
  obtain ⟨X⟩ := hW
  have hω : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Em⟩ := exists_embedding T hIn hω
  obtain ⟨𝒦, h𝒦⟩ := exists_calculus_proof Em hIn hω
  exact complete_of_slow 𝒦 h𝒦 hIn hω (slow_isParticle 𝒦 h𝒦 hIn hω X 1 one_pos)

/-- **Corollary 6.16: the masses accumulate only at sums of at least two masses.** -/
theorem masses_accumulate (hIn : LimitInputs T) (hW : WignerRealization T) : T.MassesDiscrete := by
  obtain ⟨X⟩ := hW
  have hω : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Em⟩ := exists_embedding T hIn hω
  obtain ⟨𝒦, h𝒦⟩ := exists_calculus_proof Em hIn hω
  exact masses_discrete 𝒦 h𝒦 hIn hω X

end

end IsingCompleteness
