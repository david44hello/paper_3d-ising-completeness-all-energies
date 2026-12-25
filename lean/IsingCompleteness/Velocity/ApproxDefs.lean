-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainSlow
public import IsingCompleteness.Velocity.MainFock

/-!
# Particle states with velocities in disjoint sets, and their outgoing states
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n n' : ℕ}

/-- The particle states `x i` have bounded energies and velocities in the compact subsets `K i` of the bounded open sets `D i`, whose closures are disjoint. -/
structure Adapted (T : ScalingLimit S) (D K : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.H) : Prop where
  particle : ∀ i, x i ∈ T.particles
  region : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ K i ⊆ D i
  disjoint : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))
  velocity : ∀ i, T.VelocityIn (x i) (K i)

/-- `w` is the outgoing state of the particles `x i`: the limit for all localized approximations over the sets `D i`. -/
def IsOut (T : ScalingLimit S) (D : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.H) (w : T.H) : Prop :=
  ∀ A, T.Localizes atTop D x A → Tendsto (fun t => T.U (0, 0, t) (T.vecOf (LocalFunctional.product (A t)))) atTop (nhds w)

end

end IsingCompleteness.VelMain
