-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTightEnd

/-!
# Localized families
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- One component for every component `w` and every choice of a lattice point for every factor of `w`. -/
abbrev posI (I : Idx) : Idx := ⟨Σ w : I.W, (I.ι w → ℤ × ℤ), fun x => I.ι x.1⟩

/-- The balls of radius `r` about the points `σ z_i`. -/
def posReg (I : Idx) (σ r : ℝ) : Reg (posI I) := fun x => balls (fun i => (σ * (x.2 i).1, σ * (x.2 i).2)) fun _ => r

/-- **Localized families** with the spacing `σ`, the radius `R`, the size `A`, the rate `c` of the tails, and energies at most `Y`. -/
structure LocFam (Em : T.Embedding ω) (σ R A c Y : ℝ) {I : Idx} (X : T.Fam (posI I)) : Prop where
  size : 0 ≤ A
  norm : ‖X‖ ≤ A
  occupied : ∀ x, T.Occupied (X x)
  energy : ∀ x, EnergiesIn (T.stepH ((posI I).ι x)) (Set.Iic Y) (X x)
  summable : ∀ s ≥ 0, Summable fun x => ‖Em.emb _ (X x) - S.KE ω (posReg I σ (R + s) x) (Em.emb _ (X x))‖ ^ 2
  tail : ∀ s ≥ 0, tailSq Em (posReg I σ (R + s)) X ≤ (A * Real.exp (-(c * Real.sqrt s))) ^ 2

end

end IsingCompleteness.Fin6
