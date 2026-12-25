-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalStep
public import IsingCompleteness.Velocity.MainState

/-!
# Late vectors are dense

`late_states` for one factor, with the bounds that the towers use.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- Late vectors are dense among the vectors with bounded energies. -/
theorem step_late_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) {y : ℝ} (hy : y ≤ P.Y / 8) : StepLate Em P y := by
  intro u h0 hE hu ε hε
  have hocc : T.Occupied (T.comp1 (ι := Unit) (T.toFam u)) := by
    have h1 := VelMain.occupied_up h0
    rw [← VelMain.toFam_apply] at h1
    exact h1
  have hen : EnergiesIn (T.stepH Unit) (Set.Iic y) (T.comp1 (ι := Unit) (T.toFam u)) := by
    have h1 := VelMain.energiesIn_up hE
    rw [← VelMain.toFam_apply] at h1
    exact h1
  obtain ⟨u', c', t₀, hc', h1, h2, h3⟩ := late_states (Em := Em) hIn hω hm Unit (T.toFam u) hocc y hy hen ε hε
  have hu1 : ‖T.toFam u‖ ≤ 1 := by rw [T.toFam.norm_map]; exact hu
  refine ⟨u', ⟨h2.trans hu1, c', hc', t₀, fun t ht s hs hst => ?_⟩, h1⟩
  obtain ⟨u'', h4, h5⟩ := h3 t ht s hs hst
  exact ⟨u'', IsState.relax h4 (by linarith) ((add_le_add hu1 le_rfl).trans one_add_one_eq_two.le) le_rfl, h5⟩

end

end IsingCompleteness.Fin6
