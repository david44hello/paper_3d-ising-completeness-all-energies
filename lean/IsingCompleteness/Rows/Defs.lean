-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import IsingCompleteness.Defs.Localization

/-!
# The infinite row and its independent copies

`ι` is a finite set of names of independent copies of the Ising model in the bulk at the scale `k`. A region is a set of pairs `(i, x)`, a copy and a point of
the plane in units of the scale; it stands for the sites `(R x, 0)` of the row at time zero in the copy `i`. With one copy this is the row of the paper, and with several copies it
is the product space on which the states of several clusters live.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The plane with the maximum norm. -/
abbrev Plane := ℝ × ℝ

section
variable (S : ScalingSequence) (ι : Type) [Fintype ι]

instance ScalingSequence.instProb (k : ℕ) : IsProbabilityMeasure (S.μ k) := (S.bulk k).1

/-- The law of independent copies of the model at the scale `k`. -/
noncomputable def ScalingSequence.lawN (k : ℕ) : Measure (ι → Spins) := Measure.pi fun _ : ι => S.μ k

instance ScalingSequence.instProbN (k : ℕ) : IsProbabilityMeasure (S.lawN ι k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι => S.μ k))

/-- The square integrable functions of the spins of all copies. -/
abbrev ScalingSequence.L2 (k : ℕ) : Type := Lp ℂ 2 (S.lawN ι k)

end

section
variable {ι : Type}

/-- The sigma-algebra of the spins at the sites `A`. -/
@[reducible] def copyAlg (A : Set (ι × Site)) : MeasurableSpace (ι → Spins) :=
  ⨆ z ∈ A, MeasurableSpace.comap (fun σ : ι → Spins => σ z.1 z.2) ⊤

theorem copyAlg_le (A : Set (ι × Site)) : copyAlg A ≤ (inferInstance : MeasurableSpace (ι → Spins)) :=
  iSup₂_le fun z _ => Measurable.comap_le ((measurable_pi_apply z.2).comp (measurable_pi_apply z.1))

/-- The sites of the row at time zero over the region `B`, at the scale `R`. -/
def onRow (R : ℕ) (B : Set (ι × Plane)) : Set (ι × Site) :=
  {z | z.2.2.2 = 0 ∧ (z.1, ((z.2.1 : ℝ) / R, (z.2.2.1 : ℝ) / R)) ∈ B}

/-- The closed neighborhood of radius `s` in every copy. -/
def nbhd (s : ℝ) (B : Set (ι × Plane)) : Set (ι × Plane) := {z | ∃ y, (z.1, y) ∈ B ∧ dist z.2 y ≤ s}

/-- The region is covered by `p` balls of radius one, each in one copy. -/
def Covered (p : ℕ) (B : Set (ι × Plane)) : Prop := ∃ z : Fin p → ι × Plane, ∀ x ∈ B, ∃ j, (z j).1 = x.1 ∧ dist x.2 (z j).2 ≤ 1

/-- The point `x` of the row moved by the time `s i` in the copy `i`. -/
def shiftTime (s : ι → ℕ) (σ : ι → Spins) : ι → Spins := fun i x => σ i (x.1, x.2.1, x.2.2 + s i)

/-- The configuration seen from the lattice vector `b i` in the copy `i`: composition with this map moves the support of a function by `+ b i`. -/
def shiftSpace (b : ι → ℤ × ℤ) (σ : ι → Spins) : ι → Spins := fun i x => σ i (x.1 + (b i).1, x.2.1 + (b i).2, x.2.2)

end

section
variable (S : ScalingSequence) {ι : Type} [Fintype ι]

/-- `E_B`: the conditional expectation given the spins of the region `B`. -/
noncomputable def ScalingSequence.EB (k : ℕ) (B : Set (ι × Plane)) : S.L2 ι k →L[ℂ] S.L2 ι k :=
  (lpMeas ℂ ℂ (copyAlg (onRow (S.R k) B)) 2 (S.lawN ι k)).subtypeL.comp
    (condExpL2 ℂ ℂ (μ := S.lawN ι k) (copyAlg_le (onRow (S.R k) B)))

/-- Composition with a map that preserves the law; zero if the map does not. -/
noncomputable def ScalingSequence.compL2 (k : ℕ) (g : (ι → Spins) → ι → Spins) : S.L2 ι k →L[ℂ] S.L2 ι k := by
  classical exact if h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k) then Lp.compMeasurePreservingₗᵢ ℂ g h |>.toContinuousLinearMap else 0

/-- `e^{-∑ (s i / R) H_i}`: the operator of the reversible chain of rows over `s i` lattice steps in the copy `i`. It acts on functions of the row at time zero and vanishes on
their orthogonal complement. -/
noncomputable def ScalingSequence.heatN (k : ℕ) (s : ι → ℕ) : S.L2 ι k →L[ℂ] S.L2 ι k :=
  (S.EB k Set.univ).comp ((S.compL2 k (shiftTime s)).comp (S.EB k Set.univ))

/-- `e^{-H}` with the total energy `H = ∑ H_i`. -/
noncomputable def ScalingSequence.step1 (ι : Type) [Fintype ι] (k : ℕ) : S.L2 ι k →L[ℂ] S.L2 ι k := S.heatN k fun _ => S.R k

/-- The translation of the rows by the lattice vectors `b i`. -/
noncomputable def ScalingSequence.moveN (k : ℕ) (b : ι → ℤ × ℤ) : S.L2 ι k →L[ℂ] S.L2 ι k := S.compL2 k (shiftSpace b)

/-- The constant function one. -/
noncomputable def ScalingSequence.oneN (ι : Type) [Fintype ι] (k : ℕ) : S.L2 ι k := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) 1

end

/-- The function of `x = e^{-E}` that belongs to the function `F` of the energy; zero at `x ≤ 0`. -/
noncomputable def ofEnergy (F : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 0 then 0 else F (-Real.log x)

/-- `F(H)` for the operator `A = e^{-H}`; it is zero on the kernel of `A`. -/
noncomputable def funOf {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (F : ℝ → ℝ) (A : X →L[ℂ] X) : X →L[ℂ] X :=
  cfc (ofEnergy F) A

/-- The vector `f` lies in the spectral subspace of the energies in the closed set `s`, for `A = e^{-H}`. -/
def EnergiesIn {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) (s : Set ℝ) (f : X) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → (∀ E ∈ s, g (Real.exp (-E)) = 0) → cfc g A f = 0

/-! ### Reading functions of several copies in fewer copies -/

section
variable (S : ScalingSequence) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Two pieces of the region `B` that `β` puts into the same copy have distance at least `D`. -/
def SeparatedBy (β : ι → κ) (D : ℝ) (B : Set (ι × Plane)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x.1 ≠ y.1 → β x.1 = β y.1 → D ≤ dist x.2 y.2

/-- `J` reads a function of the spins of the region `B` in the copies `ι` as a function in the copies `κ`: the spins of the copy `i` are taken from the copy `β i`. -/
def ScalingSequence.IsReading (k : ℕ) (β : ι → κ) (B : Set (ι × Plane)) (J : S.L2 ι k →L[ℂ] S.L2 κ k) : Prop :=
  J.comp (S.EB k B) = J ∧ ∀ g : (ι → Spins) → ℂ, Measurable[copyAlg (onRow (S.R k) B)] g → (∃ C, ∀ σ, ‖g σ‖ ≤ C) →
    ∀ (f : S.L2 ι k), f =ᵐ[S.lawN ι k] g → J f =ᵐ[S.lawN κ k] fun σ => g fun i => σ (β i)

/-- The product map: the reading, if there is one, and zero otherwise. -/
noncomputable def ScalingSequence.readN (k : ℕ) (β : ι → κ) (B : Set (ι × Plane)) : S.L2 ι k →L[ℂ] S.L2 κ k := by
  classical exact if h : ∃ J, S.IsReading k β B J then h.choose else 0

/-- The points of `ι × plane` over the region `A` of `κ × plane`. -/
def liftReg (β : ι → κ) (A : Set (κ × Plane)) : Set (ι × Plane) := {x | (β x.1, x.2) ∈ A}

end

end IsingCompleteness
