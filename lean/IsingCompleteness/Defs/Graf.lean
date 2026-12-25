-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Clusters of a configuration and the convex function that merges close clusters

A configuration is a finite family of points with an energy `E c > 0` and a vector `k c` of the plane; the position of the point is
`k c / E c`. A partition `a` of the points has the value `∑_C |k_C|² / E_C - ε² #a`, and `R` is the mean of the largest value after a small
random change, one independent number for every set of points. `ε` is the resolution. With `ε = L` and `k = E x` this is the function `F_L`
of the last section up to a term that does not depend on the partition.
-/

@[expose] public section

namespace IsingCompleteness.Graf
open scoped BigOperators
open MeasureTheory

/-- The plane. -/
abbrev V2 := EuclideanSpace ℝ (Fin 2)

/-- The law of the noise: a probability measure on the line with a smooth even density that is positive exactly on `(-1, 1)`. -/
structure Noise where
  /-- the density -/
  den : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) den
  even : ∀ x, den (-x) = den x
  pos : ∀ x, 0 < den x ↔ |x| < 1
  nonneg : ∀ x, 0 ≤ den x
  mass : ∫ x, den x = 1

/-- The noise as a measure. -/
noncomputable def Noise.law (θ : Noise) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (θ.den x)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partitions of all points. -/
abbrev Part (ι : Type*) [Fintype ι] [DecidableEq ι] := Finpartition (Finset.univ : Finset ι)

/-- `|k_C|² / E_C` for a cluster `C`. -/
noncomputable def part (E : ι → ℝ) (k : ι → V2) (C : Finset ι) : ℝ := ‖∑ c ∈ C, k c‖ ^ 2 / ∑ c ∈ C, E c

/-- `u_a = ∑_C |k_C|² / E_C - ε² #a`. -/
noncomputable def val (ε : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : ℝ :=
  ∑ C ∈ a.parts, part E k C - ε ^ 2 * a.parts.card

/-- The value of the partition with the noise `h`, one number for every set of points. -/
noncomputable def noisy (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (h : Finset ι → ℝ) (a : Part ι) : ℝ :=
  val ε E k a + σ * ε ^ 2 * ∑ C ∈ a.parts, h C

variable (θ : Noise)

/-- The convex function `R_σ`. -/
noncomputable def R (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) : ℝ :=
  ∫ h, ⨆ a : Part ι, noisy ε σ E k h a ∂(Measure.pi fun _ : Finset ι => θ.law)

/-- The weight `w_a`: the probability that `a` has the largest value. -/
noncomputable def weight (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : ℝ :=
  (Measure.pi fun _ : Finset ι => θ.law).real {h | ∀ b, b ≠ a → noisy ε σ E k h b < noisy ε σ E k h a}

/-- The position of a point. -/
noncomputable def pos (E : ι → ℝ) (k : ι → V2) (c : ι) : V2 := (E c)⁻¹ • k c

/-- Energies between `m₀` and `Y` with a sum of at most `Y`. -/
def Admissible (m₀ Y : ℝ) (E : ι → ℝ) : Prop := (∀ c, m₀ ≤ E c) ∧ ∑ c, E c ≤ Y

/-- Two points are in the same cluster of `a`. -/
def Same (a : Part ι) (c c' : ι) : Prop := ∃ C ∈ a.parts, c ∈ C ∧ c' ∈ C

/-- `a` is `σ`-relevant: its value is within `2 σ ε² (#ι + 1)` of the largest one. -/
def Relevant (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : Prop :=
  ∀ b : Part ι, val ε E k b - 2 * σ * ε ^ 2 * (Fintype.card ι + 1) ≤ val ε E k a

/-- `|η|²_A`: the sum of `|η_C|²` over the clusters of all `σ`-relevant partitions. -/
noncomputable def etaSq (ε σ : ℝ) (E : ι → ℝ) (k η : ι → V2) : ℝ := by
  classical exact ∑ a : Part ι, if Relevant ε σ E k a then ∑ C ∈ a.parts, ‖∑ c ∈ C, η c‖ ^ 2 else 0

end

/-- `E'`, `k'` arise from `E`, `k` if the points with the same image under `π` are replaced by their sum. -/
def Merged {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (π : ι → κ) (E : ι → ℝ) (k : ι → V2)
    (E' : κ → ℝ) (k' : κ → V2) : Prop :=
  (∀ j, E' j = ∑ c with π c = j, E c) ∧ ∀ j, k' j = ∑ c with π c = j, k c

/-- The partition of the points that a partition of the merged points gives. -/
noncomputable def pullback {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (π : ι → κ) (b : Part κ) : Part ι := by
  classical exact Finpartition.ofSetoid (Setoid.comap π (Setoid.mk (fun x y => ∃ C ∈ b.parts, x ∈ C ∧ y ∈ C)
    ⟨fun x => ⟨b.part x, b.part_mem.2 (Finset.mem_univ x), b.mem_part (Finset.mem_univ x), b.mem_part (Finset.mem_univ x)⟩,
      fun ⟨C, hC, hx, hy⟩ => ⟨C, hC, hy, hx⟩, fun {x y z} ⟨C, hC, hx, hy⟩ ⟨D, hD, hy', hz⟩ => ⟨C, hC, hx, by
        rwa [b.eq_of_mem_parts hC hD hy hy']⟩⟩))

end IsingCompleteness.Graf
