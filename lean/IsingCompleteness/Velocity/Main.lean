-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.Outgoing
public import IsingCompleteness.Velocity.Chain
public import IsingCompleteness.Velocity.Incoming

/-!
# Scattering states, and completeness if slow states are particles (Section 5.10 of the paper)
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- **Theorem 5.23 with Corollary 5.24 and Proposition 5.21:** if every slow vector is a particle state, the theory is asymptotically complete. -/
theorem complete_of_slow (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hslow : ∀ u, IsSlow 𝒦 1 u → u ∈ T.particles) : T.AsymptoticallyComplete := by
  have hout : ∀ F : BosonFock T.particles, ∃ W : F.space →ₗᵢ[ℂ] T.H, ScalingLimit.IsScattering F atTop W ∧ Function.Surjective W := fun F => by
    obtain ⟨W, hW⟩ := VelMain.exists_outgoing 𝒦 h𝒦 hIn hω F
    exact ⟨W, hW, VelMain.outgoing_surjective 𝒦 h𝒦 hIn hω hslow F W hW⟩
  obtain ⟨F₀⟩ := VelMain.nonempty_bosonFock T.particles
  obtain ⟨W₀, hW₀, hs₀⟩ := hout F₀
  refine ⟨⟨F₀⟩, fun F => ?_, VelMain.mass_ac hW₀ hs₀⟩
  obtain ⟨Wp, hp, hps⟩ := hout F
  obtain ⟨Wm, hm, hms⟩ := VelMain.exists_incoming hIn hout F
  exact ⟨Wp, Wm, hp, hm, hps, hms⟩

end

end IsingCompleteness
