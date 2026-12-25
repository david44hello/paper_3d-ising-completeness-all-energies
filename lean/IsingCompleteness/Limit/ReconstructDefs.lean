-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Defs.Theory

/-!
# The energy-momentum multiplier of ordered Euclidean products
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory

/-- The energy-momentum multiplier of a product of fields at ordered Euclidean times: the field number `l` stands at the time `τ_l`,
and `e^{-(τ_l - τ_{l-1}) H}` in front of it, with `τ_{-1} = 0`, multiplies by `e^{-(τ_l - τ_{l-1}) s_l}`, where `s_l` is the energy that the
fields `l, …, n - 1` add to the vacuum. Energies are not negative, so a smooth cutoff `θ (s_l)` changes nothing. -/
noncomputable def euclideanMultiplier (n : ℕ) (f : Fin n → Vec3 → ℝ) (θ : ℝ → ℝ) (k : Fin n → Vec3) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (3 * n))⁻¹ * ∫ x : Fin n → Vec3, ∏ l : Fin n,
    let s : ℝ := ∑ i ∈ Finset.Ici l, (k i).2.2
    let before : ℝ := if h : 0 < l.1 then (x ⟨l.1 - 1, by omega⟩).2.2 else 0
    ((f l (x l) * θ s * Real.exp (-(((x l).2.2 - before) * s)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1 : ℝ) : ℂ)))

end IsingCompleteness
