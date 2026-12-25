-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockTaylor

/-!
# Taylor expansions of products of several groups

`Tame V τ m e x` says that after at most `m` small motions of the groups `V j` the averages still change the vector `x` by at most `e`. The averages keep this property, so a product of the groups can be expanded one factor after the other.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section
variable {X J : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (V : J → UGroup X)

variable {V τ}

/-! ### Ordered products -/

variable (V) in
/-- The ordered product of the groups in the list, with the parameters `r`. -/
noncomputable def prodV (r : J → ℝ) : List J → X →L[ℂ] X
  | [] => ContinuousLinearMap.id ℂ X
  | j :: l => ((V j).op (r j)).comp (prodV r l)

/-- The first differences of an ordered product. -/
theorem prodV_diff (r : J → ℝ) (l : List J) (x : X) : ‖prodV V r l x - x‖ ≤ (l.map fun j => 2 * ‖x - Blk.smo (V j) 0 x‖ + cG 1 * ‖x‖ * |r j|).sum := by
  induction l with
  | nil => simp [prodV]
  | cons j l ih =>
    have e : prodV V r (j :: l) x - x = (V j).op (r j) (prodV V r l x - x) + ((V j).op (r j) x - x) := by
      rw [prodV, ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [e, List.map_cons, List.sum_cons, add_comm (2 * _ + _)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (op_diff (V j) x (r j)))
    rw [(V j).norm]; exact ih

end

end Blk

end IsingCompleteness
