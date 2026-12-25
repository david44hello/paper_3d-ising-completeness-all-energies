-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutBoost
public import IsingCompleteness.Velocity.ChainSlow

/-!
# The outgoing map is onto if slow vectors are particle states (Lemma 5.22 and Theorem 5.23)
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- **Lemma 5.22 and Theorem 5.23:** the outgoing scattering map is onto if slow vectors are particle states. -/
theorem outgoing_surjective (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hslow : ∀ u, IsSlow 𝒦 1 u → u ∈ T.particles)
    (F : BosonFock T.particles) (W : F.space →ₗᵢ[ℂ] T.H) (hW : ScalingLimit.IsScattering F atTop W) : Function.Surjective W :=
  surjective_of_step hW fun _ _ _ hu0 hu hy hyy hE hind => hslow _ (slow_of_orth 𝒦 h𝒦 hIn hω hW hu0 hu hy hyy hE hind)

end

end IsingCompleteness.VelMain
