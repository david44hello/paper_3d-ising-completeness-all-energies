-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PT.Moment

@[expose] public section

namespace IsingCompleteness.PairTorus
open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Filter

/-! ### Local functionals on the lattice -/

section functional

/-- The supports of all tests lie in a cylinder of radius `ρ`, at times between `t₀` and `t₁`. -/
def Supp (A : OddLocal) (ρ : ℕ) (t₀ t₁ : ℝ) : Prop :=
  ∀ c ∈ A, ∀ i, ∀ x ∈ tsupport (c.2.f i), |x.1| ≤ ρ ∧ |x.2.1| ≤ ρ ∧ t₀ < x.2.2 ∧ x.2.2 < t₁

end functional

end IsingCompleteness.PairTorus
