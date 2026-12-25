-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Defs.Screening
public import IsingCompleteness.Defs.Challenge

/-!
# The generator of Euclidean rotations
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The generator of the rotations in the plane of the Euclidean time `τ` and the space direction `i`:
`(x_i ∂_τ - τ ∂_i) f`. -/
noncomputable def rotationGen (i : Fin 2) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (if i = 0 then x.1 else x.2.1) * fderiv ℝ f x (0, 0, 1) -
    x.2.2 * fderiv ℝ f x (if i = 0 then (1, 0, 0) else (0, 1, 0))

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The derivative of boosts on products of fields at ordered Euclidean times: boosts can be differentiated there, and the derivative
is `i` times the sum over the fields of the vectors in which one test `f_l` is replaced by `rotationGen i f_l`.
Proved from `ScalingLimit.field_laplace` as `ScalingLimit.euclideanBoosts` in `Limit/ReconstructBoosts.lean`. -/
def EuclideanBoosts : Prop :=
  ∀ (i : Fin 2) (n : ℕ) (f : Fin n → Vec3 → ℝ), (∀ l, IsPosTest (f l)) →
    (∀ l l', l < l' → ∀ x ∈ tsupport (f l), ∀ y ∈ tsupport (f l'), x.2.2 < y.2.2) →
      HasDerivAt (fun η : ℝ => T.boost i η (T.locVec n f fun x => ((∏ l, x l : ℝ) : ℂ)))
        (Complex.I • ∑ l, T.locVec n (Function.update f l (rotationGen i (f l))) fun x => ((∏ l', x l' : ℝ) : ℂ)) 0

end

end IsingCompleteness
