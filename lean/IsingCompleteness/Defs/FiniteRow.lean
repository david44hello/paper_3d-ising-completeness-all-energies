-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import IsingCompleteness.Defs.Challenge

/-!
# Finite spin rows

A finite probability law on spin configurations, conditional expectation given the spins on a set of
sites, and a symmetric density for two rows that does not change if both rows are flipped. The
periodic rows of the Ising model (Section 2 of the paper) are the example that is used.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators

/-- The function `f` depends only on the spins in `A`. -/
def DependsOnSites {V : Type*} (A : Finset V) (f : Row V → ℝ) : Prop :=
  ∀ σ τ, AgreeOn A σ τ → f σ = f τ

end IsingCompleteness
