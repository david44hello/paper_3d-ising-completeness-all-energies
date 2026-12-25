-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import IsingCompleteness.Proofs.PT.Bulk

@[expose] public section

namespace IsingCompleteness.PairTorus
open scoped BigOperators InnerProductSpace Matrix SchwartzMap
open MeasureTheory Filter

instance haar_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

instance haar_planes : (volume : Measure ((ℝ × ℝ) × ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure

end IsingCompleteness.PairTorus
