-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.SpanModel

/-!
# Smooth wave functions of local vectors, and how derivations of the tests act on them
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section waves
variable {S : ScalingSequence} {T : ScalingLimit S} {Mstar : ℝ} (M : ShellModel T Mstar)

/-- `Φ j A` is the smooth version of the component `j` of the wave function of `A Ω`. -/
structure IsWaves (Φ : Fin M.n → OddLocal → ℝ × ℝ → ℂ) : Prop where
  smooth : ∀ j A, ContDiff ℝ (⊤ : ℕ∞) (Φ j A)
  ae : ∀ j A, ∀ᵐ p, Vj M j (vecA T A) p = Φ j A p
  cut : ∀ j (R : ℕ), ∃ χ : ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
    ∀ A, ∀ p ∈ Metric.ball (0 : ℝ × ℝ) R, Φ j A p = back (Vj M j) χ (vecA T A) p

end waves

end IsingCompleteness.Span
