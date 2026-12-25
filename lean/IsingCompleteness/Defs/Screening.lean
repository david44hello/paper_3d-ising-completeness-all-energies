-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import IsingCompleteness.Defs.Pairs
public import IsingCompleteness.Defs.Challenge

/-!
# Cited results on noisy observations of the spins, and finite readings

The inputs of Lemma 2.4: the critical pair correlation and its scales, the stability of the pair correlation below the correlation length,
the oscillation after noisy observations, the conditional odds, and the moment kernels at criticality. Sources: [Stable]
doi:10.5281/zenodo.25438636, [Therm] Hexagon 2612.03280v1, [Huang] Hexagon 2612.02399v2.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

/-! ### Finite readings -/

/-- A closed box in space-time. -/
def box (lo hi : Vec3) : Set Vec3 := Set.Icc lo hi

/-- The integral of the step field over a box: `S⁻¹` times the sum of the `σ_i` with the share of the cell of `i` in the box. -/
noncomputable def stepIntegral (S : ScalingSequence) (k : ℕ) (lo hi : Vec3) (σ : Spins) : ℝ :=
  (S.fieldScale k)⁻¹ * ∑ᶠ i : Site, (S.R k : ℝ) ^ 3 * (volume (box lo hi ∩
    {x : Vec3 | |x.1 - i.1 / S.R k| ≤ 1 / (2 * S.R k) ∧ |x.2.1 - i.2.1 / S.R k| ≤ 1 / (2 * S.R k) ∧
      |x.2.2 - i.2.2 / S.R k| ≤ 1 / (2 * S.R k)})).toReal * spin (σ i)

/-- The sites whose rescaled position lies in `A`. -/
def sitesIn (S : ScalingSequence) (k : ℕ) (A : Set Vec3) : Set Site :=
  {i | ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) ∈ A}

end IsingCompleteness
