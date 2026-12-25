-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Families of square integrable functions that are closed under weak derivatives are smooth

The functions live on the plane, and each value of the smooth version is an absolutely convergent integral of bounded linear
functionals. So smooth versions of differentiable families are differentiable in the parameter.
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators InnerProductSpace Topology FourierTransform
open MeasureTheory Filter

/-- The characters of the plane. -/
noncomputable def chr (ξ : ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp ((-(2 * Real.pi * (p.1 * ξ.re + p.2 * ξ.im)) : ℝ) * Complex.I)

section functionals
variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  (V : ℋ →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))

/-- The Fourier transform of the function `V v` with a cutoff. -/
noncomputable def TT (χ : ℝ × ℝ → ℂ) (v : ℋ) (ξ : ℂ) : ℂ := ∫ p, chr ξ p * χ p * V v p

/-- The Fourier integral that gives back the cut function. -/
noncomputable def back (χ : ℝ × ℝ → ℂ) (v : ℋ) (p : ℝ × ℝ) : ℂ := ∫ ξ : ℂ, star (chr ξ p) * TT V χ v ξ

end functionals

end IsingCompleteness.Span
