-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Interface
public import IsingCompleteness.Calculus.Group

/-!
# Cutting a state into parts on small cells

A *cutting* is a family of disjoint regions `D c` of the plane, far from each other, each near its base point `z c`: the cores of the tiles of a grid, or the common pieces of the tiles of two grids. For cells `c : Fin n → Z` and factors `o : Fin n → ι` the map
`readH Em o (D ∘ c)` reads a vector of `n` independent copies, the copy `i` in the cell `c i` of the factor `o i`. Its adjoint followed by the projection to occupied vectors gives the part of a vector that sits in exactly these cells. The parts of different sets of cells
are orthogonal up to exponentially small errors, and a state that lives on the cells is the sum of its parts. All sums are over ordered tuples, with the weight `1 / n!`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- A family of cells of the plane with base points. -/
structure Cutting where
  /-- the names of the cells -/
  Z : Type
  [dec : DecidableEq Z]
  /-- the cells -/
  D : Z → Set Plane
  /-- the base points -/
  z : Z → Plane

attribute [instance] Cutting.dec

/-- The cells have radius at most `s` about their base points, and different cells have distance at least `d`. -/
structure Cutting.Fits (𝒯 : Cutting) (s d : ℝ) : Prop where
  small : ∀ c, 𝒯.D c ⊆ {x | dist x (𝒯.z c) ≤ s}
  apart : ∀ c c', c ≠ c' → ∀ x ∈ 𝒯.D c, ∀ y ∈ 𝒯.D c', d ≤ dist x y

/-- The union of the cells, in every copy. -/
def Cutting.all (𝒯 : Cutting) (ι : Type) : Set (ι × Plane) := {x | ∃ c, x.2 ∈ 𝒯.D c}

/-- The grid of side `ℓ` with the offset `a`; the cells are the cores of the tiles, the points at distance at least `ϱ` from the lines. -/
noncomputable def gridCut (ℓ ϱ : ℝ) (a : Plane) : Cutting where
  Z := ℤ × ℤ
  D c := {x | dist x (a.1 + ℓ * (c.1 + 1 / 2), a.2 + ℓ * (c.2 + 1 / 2)) ≤ ℓ / 2 - ϱ}
  z c := (a.1 + ℓ * (c.1 + 1 / 2), a.2 + ℓ * (c.2 + 1 / 2))

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The points over the cells `D i`, each in its own copy. -/
def ownCells {ν : Type} (D : ν → Set Plane) : Set (ν × Plane) := {x | x.2 ∈ D x.1}

/-- The projection of the ultraproduct to the limit theory. -/
noncomputable def ScalingLimit.Embedding.back (ι : Type) [Fintype ι] : S.KK ω ι →L[ℂ] T.HH ι := ContinuousLinearMap.adjoint (Em.emb ι).toContinuousLinearMap

/-- The product map: the copy `i` is read in the cell `D i` of the factor `o i`. -/
noncomputable def ScalingLimit.Embedding.readH {ν ι : Type} [Fintype ν] [Fintype ι] (o : ν → ι) (D : ν → Set Plane) : T.HH ν →L[ℂ] T.HH ι :=
  (Em.back ι).comp ((S.Kread ω o (ownCells D)).comp (Em.emb ν).toContinuousLinearMap)

/-- The part of a vector in the cells `D i` of the factors `o i`: it is occupied in every cell. -/
noncomputable def ScalingLimit.Embedding.part {ν ι : Type} [Fintype ν] [Fintype ι] (o : ν → ι) (D : ν → Set Plane) : T.HH ι →L[ℂ] T.HH ν :=
  T.occ.comp (ContinuousLinearMap.adjoint (Em.readH o D))

/-- A smooth cutoff of the total energy; it does nothing if there are no factors. -/
noncomputable def ScalingLimit.ecut (T : ScalingLimit S) (φ : ℝ → ℝ) (ι : Type) [Fintype ι] : T.HH ι →L[ℂ] T.HH ι := by
  classical exact if IsEmpty ι then ContinuousLinearMap.id ℂ _ else funOf φ (T.stepH ι)

/-- The names of the parts: `n` different pairs of a factor and a cell, from a finite list `𝒩` of such pairs. -/
def Names (𝒯 : Cutting) {ι : Type} (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) : Type := {p : Fin n → ι × 𝒯.Z // Function.Injective p ∧ ∀ i, p i ∈ 𝒩}

noncomputable instance (𝒯 : Cutting) {ι : Type} (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) : Fintype (Names 𝒯 𝒩 n) := by
  have : Finite (Names 𝒯 𝒩 n) := Finite.of_injective (fun (p : Names 𝒯 𝒩 n) (i : Fin n) => (⟨p.1 i, p.2.2 i⟩ : 𝒩)) fun p q h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  exact Fintype.ofFinite _

variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ}

/-- The factors of the name. -/
def Names.fac (p : Names 𝒯 (ι := ι) 𝒩 n) : Fin n → ι := fun i => (p.1 i).1

/-- The cells of the name. -/
def Names.cell (p : Names 𝒯 (ι := ι) 𝒩 n) : Fin n → Set Plane := fun i => 𝒯.D (p.1 i).2

/-- The base points of the name. -/
def Names.base (p : Names 𝒯 (ι := ι) 𝒩 n) : Fin n → Plane := fun i => 𝒯.z (p.1 i).2

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Vectors of the ultraproduct that live on the region `B` up to a part of the norm `ε`. -/
def OnReg {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (ε : ℝ) (v : T.HH ι) : Prop := ‖Em.emb ι v - S.KE ω B (Em.emb ι v)‖ ≤ ε

end

end IsingCompleteness
