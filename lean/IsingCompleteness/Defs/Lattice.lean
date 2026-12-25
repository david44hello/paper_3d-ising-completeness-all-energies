-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import IsingCompleteness.Defs.FiniteRow
public import IsingCompleteness.Defs.Cutoffs
public import IsingCompleteness.Defs.Challenge

/-!
# The Ising model on `ℤ³`, its scaling sequence, and the periodic row

The third coordinate is Euclidean time. Lengths are in lattice steps here; in the paper they are in
units of the scale `R`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

/-! ### Patches and distances in infinite volume -/

/-- `A` is covered by `p` patches: cubes of radius `r` lattice steps. -/
def CoveredBy (r p : ℕ) (A : Set Site) : Prop :=
  ∃ z : Fin p → Site, ∀ x ∈ A, ∃ i, siteDist x (z i) ≤ r

/-- The spins on the set `A`, as a sigma-algebra on configurations. -/
@[reducible] def spinsOn (A : Set Site) : MeasurableSpace Spins :=
  ⨆ x ∈ A, MeasurableSpace.comap (fun σ : Spins => σ x) ⊤

/-! ### The periodic row -/

/-- The energies `-R log (λ_i / λ)` of the periodic row, for the even states other than the vacuum and
for the odd states, with multiplicity. A real number `E` is listed as often as the space of even or odd
solutions `f` of `T f = λ e^{-E/R} f` has dimensions; the vacuum is left out. -/
noncomputable def torusMultiplicity (R n : ℕ) (β : ℝ) (P : Perron n β) (odd : Bool) (E : ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ
    {f : Row (Square n) → ℝ | (transfer n β).mulVec f = (P.lam * Real.exp (-(E / R))) • f ∧
      (∀ σ, f (flipRow σ) = (if odd then -1 else 1) * f σ) ∧ ∑ σ, P.vec σ * f σ = 0})

/-- `X` lists the energies of the periodic row of side `n` at the scale `R`. -/
def IsTorusSpectrum (R n : ℕ) (β : ℝ) (P : Perron n β) (X : ParitySpectrum) : Prop :=
  (∀ E, X.even.count E = torusMultiplicity R n β P false E) ∧
  (∀ E, X.odd.count E = torusMultiplicity R n β P true E)

end IsingCompleteness
