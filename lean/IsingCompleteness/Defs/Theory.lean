-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import IsingCompleteness.Defs.Lattice
public import IsingCompleteness.Defs.Challenge

/-!
# The quantum field theory of the scaling limit

`ScalingLimit S` holds the Hilbert space, the field, the symmetries and the energy-momentum spectrum
that are reconstructed from the scaling limit of the sequence `S`, with the properties that are proved
in D. Goel, *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*
(doi:10.5281/zenodo.25438636), cited as [Stable]. Then come the notions of the main theorem.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

/-! ### Tests, momenta and masses -/

/-- The velocity of a particle of mass `μ` with the momentum of `k`. -/
noncomputable def velocity (μ : ℝ) (k : Vec3) : ℝ × ℝ :=
  (k.1 / omega μ (k.1, k.2.1), k.2.1 / omega μ (k.1, k.2.1))

/-! ### The theory -/

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The states that are odd under the spin flip. -/
noncomputable def ScalingLimit.oddSpace : Submodule ℂ T.H :=
  LinearMap.ker (T.flip + ContinuousLinearMap.id ℂ T.H).toLinearMap

/-- `μ` is the mass of an odd mass shell below `3m`. -/
def ScalingLimit.IsOddMass (μ : ℝ) : Prop := 0 < μ ∧ μ < 3 * T.m ∧ T.massSpace {μ} ⊓ T.oddSpace ≠ ⊥

end

end IsingCompleteness
