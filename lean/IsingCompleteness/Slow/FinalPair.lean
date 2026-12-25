-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalPairSum

/-!
# The pairing with a localized family

Take the selected factor `i = s w`. Write `X_{w,z} = ∑_m (E_{m+1} - E_m) X_{w,z}` with the conditional expectations `E_m` of the product of the balls of radius `R + m`. Only finitely many `m` matter for a given `ε`, because the tails are summable.
For fixed `m` use Cauchy-Schwarz in `(w, z)`. In the factors different from `i` the sum over the points is bounded (Bessel's inequality for conditional expectations of far balls on vectors orthogonal to the vacuum).
In the factor `i` a unit square at every lattice point turns the sum over `z_i` into the integral over `x` in `fibers_int`, with a cutoff `φ` that is one on `[m, Y + 1]`; so `φ(H_i) X = X`, and `b` needs no regularity.
The conditional expectation on a product of balls is a tensor product of positive operators in the factors, so the sum over all `z` is a tensor product of sums, and the bounds in the single factors can be multiplied.

* `FinalPairTensor`: the conditional expectation as a tensor product, sums and inequalities of tensor products.
* `FinalPairBessel`: Bessel's inequality over the lattice points in one factor (`ball_bessel`).
* `FinalPairFibers`: Lemma 6.2 with the existence of the integral, and the sum over the lattice points in the selected factor (`fiber_sum`).
* `FinalPairComp`: the sum over the lattice points of all factors in one component (`comp_sum`).
* `FinalPairSum`: the shells, the sum over the components, and the proof.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- **(A) The pairing with a localized family.** `C₁` does not depend on the precision `ε`, and the compact operators depend only on `ε` and on the bound `R₁` of the radius. -/
theorem loc_pair (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (X : Wigner T) {c C₂ : ℝ} (hc : 0 < c) (hC₂ : 0 ≤ C₂) (Y : ℝ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε > 0, ∃ σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ R₁ : ℝ,
    ∃ (t : ℝ × ℝ → X.h →L[ℂ] X.h) (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C), (∀ p, IsCompactOperator (t p) ∧ (t p).IsPositive) ∧
      ∀ (σ R A : ℝ) (I : Idx) (V : T.Fam (posI I)), σ₀ ≤ σ → 0 ≤ R → R ≤ C₂ * σ → R ≤ R₁ → LocFam Em σ R A c Y V → ∀ (s : ∀ w, Option (I.ι w)) (b : T.Fam I), (∀ w, s w = none → b w = 0) →
        ∀ F : Finset (posI I).W, ‖∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ‖ ≤ C₁ * A * Real.sqrt (qf (selOp T I s (fibOp X ht hb)) b) + ε * A * ‖b‖ := by
  -- the sign of `C₂` is not needed
  have _ := hC₂
  exact FPair.loc_pair_proof hIn hω X hc Y

end

end IsingCompleteness.Fin6
