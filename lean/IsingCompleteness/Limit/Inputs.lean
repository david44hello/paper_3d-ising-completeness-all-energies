-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Defs
public import IsingCompleteness.Rows.Clusters
public import IsingCompleteness.Defs.Challenge

/-!
# The cited results of Section 4
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section

/-- The balls of radius `r i` about `z i` in the copy `i`. -/
def balls {ι : Type} (z : ι → Plane) (r : ι → ℝ) : Set (ι × Plane) := {x | dist x.2 (z x.1) ≤ r x.1}

end

end IsingCompleteness
