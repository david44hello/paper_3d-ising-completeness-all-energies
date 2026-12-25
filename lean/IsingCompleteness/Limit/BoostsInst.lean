-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Embedding

/-!
# Instances for the tensor product

All of Mathlib contains a second norm on algebraic tensor products. These instances keep the one of `HT`.
-/

@[expose] public section

namespace IsingCompleteness.LimB

variable {S : ScalingSequence} (T : ScalingLimit S) (ι : Type) [Fintype ι]

noncomputable instance instHH1 : NormedAddCommGroup (T.HH ι) := inferInstance
noncomputable instance instHH2 : InnerProductSpace ℂ (T.HH ι) := inferInstance
instance instHH3 : CompleteSpace (T.HH ι) := inferInstance
noncomputable instance instHH4 : SeminormedAddCommGroup (T.HH ι) := inferInstance
noncomputable instance instHH5 : AddCommMonoid (T.HH ι) := inferInstance
noncomputable instance instHH6 : Module ℂ (T.HH ι) := inferInstance
noncomputable instance instHH7 : NormedSpace ℂ (T.HH ι) := inferInstance
noncomputable instance instHH8: TopologicalSpace (T.HH ι) := inferInstance
noncomputable instance instHH9 : AddCommGroup (T.HH ι) := inferInstance
noncomputable instance instHH10 : Norm (T.HH ι) := NormedAddCommGroup.toNorm
noncomputable instance instHH11 : PseudoMetricSpace (T.HH ι) := SeminormedAddCommGroup.toPseudoMetricSpace
noncomputable instance instHH12 : UniformSpace (T.HH ι) := inferInstance
noncomputable instance instHH13 : Inner ℂ (T.HH ι) := InnerProductSpace.toInner

end IsingCompleteness.LimB
