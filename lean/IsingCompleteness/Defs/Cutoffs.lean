-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Cutoffs and spectra

The Gevrey classes of energy cutoffs (Lemma 2.3 of the paper), and sums over the energies of the
even and the odd states of a finite torus.
-/

@[expose] public section

namespace IsingCompleteness

/-- The class `𝒢_A[a, b]`: smooth real functions with support in `[a, b]` and
`|F⁽ᵏ⁾| ≤ A^(k+1) (k!)²` for all `k`. -/
def Gevrey (A a b : ℝ) : Set (ℝ → ℝ) :=
  {F | ContDiff ℝ (⊤ : ℕ∞) F ∧ tsupport F ⊆ Set.Icc a b ∧
    ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k F x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2}

/-- The energies of a finite system, with multiplicity, for the even states without the vacuum and
for the odd states. -/
structure ParitySpectrum where
  /-- energies of the even states other than the vacuum -/
  even : Multiset ℝ
  /-- energies of the odd states -/
  odd : Multiset ℝ

/-- The first time `l = ⌈K log w⌉` at which the traces on a torus of side `w` are small. -/
noncomputable def shortTime (K : ℝ) (w : ℕ) : ℕ := ⌈K * Real.log w⌉₊

end IsingCompleteness
