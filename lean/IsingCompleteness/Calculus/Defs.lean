-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import IsingCompleteness.Limit.Defs
public import IsingCompleteness.Defs.Graf

/-!
# The calculus of clusters

The paper has one calculus for functions of the generators of the clusters at the scale of the time (Section 5) and one at a fixed resolution (Section 6), and maps between spaces with different numbers of
factors: the splitting maps, their adjoints, and the maps to widely separated discs. Here all of them are values of one map `op`: a symbol is a function of a configuration in which every point carries the name of
the factor from which it comes and of the factor to which it goes. Composition, adjoints, the evolution in time and the change of the scale are properties of this one map.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- A family of spaces with finitely many factors each: the component `w` has the factors `ι w`. The index `w` stands for the positions and the history of the cuts. -/
structure Idx where
  /-- the components -/
  W : Type
  /-- the factors of the component -/
  ι : W → Type
  [fin : ∀ w, Fintype (ι w)]
  [dec : ∀ w, DecidableEq (ι w)]

attribute [instance] Idx.fin Idx.dec

/-- One component with one factor. -/
def Idx.one : Idx := ⟨Unit, fun _ => Unit⟩

/-- One component with the factors `ι`. -/
def Idx.single (ι : Type) [Fintype ι] [DecidableEq ι] : Idx := ⟨Unit, fun _ => ι⟩

/-- A point of a configuration: energy, momentum and position. -/
abbrev Pt := ℝ × Graf.V2 × Graf.V2

/-- The labelled symbols from the family `I` to the family `J`: functions of finitely many points, each with the factor from which it comes and the factor to which it goes. -/
abbrev Sym (I J : Idx) := ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → (Fin n → Pt) → ℂ

/-- The energies and momenta of the points of a configuration, with a little room: `E > (1 - r) m`, `|p| < (1 + r) E`, `∑ E < (1 + r) Y`. -/
def Room (m Y r : ℝ) {n : ℕ} (l : Fin n → Pt) : Prop :=
  (∀ c, (1 - r) * m < (l c).1 ∧ ‖(l c).2.1‖ < (1 + r) * (l c).1) ∧ ∑ c, (l c).1 < (1 + r) * Y

/-- The configuration `l` with energies, momenta and positions changed by `u`, the positions in units of the scale. -/
noncomputable def movePts (L : ℝ) {n : ℕ} (l u : Fin n → Pt) : Fin n → Pt :=
  fun c => ((l c).1 + (u c).1, (l c).2.1 + (u c).2.1, (l c).2.2 + L • (u c).2.2)

/-- The derivatives of order `N` of a function of `n` points at `l`, with positions in units of the scale. -/
noncomputable def symDeriv (L : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : ℝ :=
  ‖iteratedFDeriv ℝ N (fun u => F (movePts L l u)) 0‖

/-- The points with the same image under `π` are replaced by their sum: energies, momenta and `E x` are added. -/
def MergedPts {n n' : ℕ} (π : Fin n → Fin n') (l : Fin n → Pt) (l' : Fin n' → Pt) : Prop :=
  ∀ j, (l' j).1 = ∑ c with π c = j, (l c).1 ∧ (l' j).2.1 = ∑ c with π c = j, (l c).2.1 ∧ (l' j).1 • (l' j).2.2 = ∑ c with π c = j, (l c).1 • (l c).2.2

/-- The numbers that are fixed in the calculus: the gap `m`, the bound `Y` of the energies, the exponent `δ` of the growth of derivatives, the distance `ε₀` up to which points may be merged and the distance
`ε₂ > ε₀` of points that a symbol separates, both in units of the scale. -/
structure CalcParam where
  m : ℝ
  Y : ℝ
  δ : ℝ
  ε₀ : ℝ
  ε₂ : ℝ
  m_pos : 0 < m
  Y_large : m ≤ Y
  δ_pos : 0 < δ
  /-- `δ` is small, depending on the largest number of particles. -/
  δ_small : δ * (1000 * (1 + Y / m) ^ 4) ≤ 1
  ε₀_pos : 0 < ε₀
  ε₀_small : 4 * ε₀ ≤ ε₂

/-- `Ψ` is a symbol at the scale `L` of amplitude `A` with the constants `K`. The sums over the target and over the source are bounded, so the number of components does not matter. -/
structure IsSym (P : CalcParam) (K : ℕ → ℝ) (L A : ℝ) {I J : Idx} (Ψ : Sym I J) : Prop where
  scale_pos : 0 < L
  amp : 0 ≤ A
  perm : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Ψ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Ψ w z n o t l
  smooth : ∀ w z n o t, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ w z n o t) {l | Room P.m P.Y (1 / 6) l}
  row : ∀ N w n o l, Room P.m P.Y (1 / 6) l → ∀ s : Finset J.W, ∑ z ∈ s, ∑ t, symDeriv L N (Ψ w z n o t) l ≤ K N * A * L ^ (P.δ * N)
  col : ∀ N z n t l, Room P.m P.Y (1 / 6) l → ∀ s : Finset I.W, ∑ w ∈ s, ∑ o, symDeriv L N (Ψ w z n o t) l ≤ K N * A * L ^ (P.δ * N)
  /-- Points with the same labels at distance at most `ε₀ L` may be replaced by their sum. -/
  merge : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → J.ι z) l l', Function.Surjective π → MergedPts π l l' →
    Room P.m P.Y (1 / 6) l → (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ P.ε₀ * L) → Ψ w z n (o ∘ π) (t ∘ π) l = Ψ w z n' o t l'
  /-- No factor is empty: all states are orthogonal to the vacuum in every factor. -/
  occupied : ∀ w z n o t l, Ψ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t
  /-- Points that come from one factor and go to different ones, or the reverse, have distance at least `ε₂ L`. -/
  sep : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ c c', ¬(o c = o c' ↔ t c = t c') → P.ε₂ * L ≤ ‖(l c).2.2 - (l c').2.2‖

section
variable {I J J' : Idx}

/-- The product of symbols: the sum over all labels in between. -/
noncomputable def Sym.comp (Φ : Sym J J') (Ψ : Sym I J) : Sym I J' :=
  fun w z n o t l => ∑' y : J.W, ∑ a : Fin n → J.ι y, Φ y z n a t l * Ψ w y n o a l

/-- The adjoint symbol. -/
def Sym.adj (Ψ : Sym I J) : Sym J I := fun z w n t o l => star (Ψ w z n o t l)

/-- The symbol of the identity, times a function `f` of the configuration that may depend on the component and on the factors; no factor is empty. -/
noncomputable def Sym.diag (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) : Sym I I := by
  classical exact fun w z n o t l => if h : w = z then (if h ▸ o = t ∧ Function.Surjective o then f w n o l else 0) else 0

/-- The symbol at the positions that the points have after the time `τ`. -/
noncomputable def Sym.flow (τ : ℝ) (Ψ : Sym I J) : Sym I J :=
  fun w z n o t l => Ψ w z n o t fun c => ((l c).1, (l c).2.1, (l c).2.2 + (τ / (l c).1) • (l c).2.1)

/-- The matrix of the symbol at every configuration has the norm at most `s`. -/
def Sym.SupLE (P : CalcParam) (Ψ : Sym I J) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ n l, Room P.m P.Y (1 / 6) l → ∀ (X : Finset I.W) (X' : Finset J.W) (a : ∀ w : I.W, (Fin n → I.ι w) → ℂ),
    ∑ z ∈ X', ∑ t, ‖∑ w ∈ X, ∑ o, Ψ w z n o t l * a w o‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ∑ o, ‖a w o‖ ^ 2

/-- The matrix of the symbol at every configuration is positive semidefinite. -/
def Sym.Nonneg (P : CalcParam) (Ψ : Sym I I) : Prop :=
  ∀ n l, Room P.m P.Y (1 / 6) l → ∀ (X : Finset I.W) (a : ∀ w : I.W, (Fin n → I.ι w) → ℂ),
    0 ≤ (∑ z ∈ X, ∑ t, ∑ w ∈ X, ∑ o, star (a z t) * Ψ w z n o t l * a w o).re

/-- `Φ` vanishes near every configuration where `Ψ` does not vanish identically: at every configuration one of them is zero in a neighborhood, for all labels in between. -/
def Sym.Disjoint (P : CalcParam) (Φ : Sym J J') (Ψ : Sym I J) : Prop :=
  ∀ w y z n o a t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Φ y z n a t l' = 0) ∨ ∀ᶠ l' in nhds l, Ψ w y n o a l' = 0

end

/-- The symbol between the component `w` and the component `z`. -/
def Sym.component {I J : Idx} (Ψ : Sym I J) (w : I.W) (z : J.W) : Sym (Idx.single (I.ι w)) (Idx.single (J.ι z)) := fun _ _ n o t l => Ψ w z n o t l

/-! ### States on cells -/

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The Hilbert space of a family: square summable families of vectors. -/
abbrev ScalingLimit.Fam (I : Idx) : Type := lp (fun w : I.W => T.HH (I.ι w)) 2

open Classical in
/-- The family with the vector `x` in the component `w` and zero in the other ones. -/
noncomputable def ScalingLimit.famSingle (I : Idx) (w : I.W) : T.HH (I.ι w) →ₗᵢ[ℂ] T.Fam I where
  toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun w : I.W => T.HH (I.ι w)) 2 w
  norm_map' x := lp.norm_single (E := fun w : I.W => T.HH (I.ι w)) (p := 2) (by norm_num) w x

/-- A region for every component. -/
abbrev Reg (I : Idx) := ∀ w : I.W, Set (I.ι w × Plane)

/-- A plane vector with the Euclidean norm as a point of the plane with the maximum norm. -/
def toPlane (x : Graf.V2) : Plane := (x 0, x 1)

/-- An operator that acts in every component, for a bounded family of operators. -/
noncomputable def famMap {I : Idx} (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) : T.Fam I →L[ℂ] T.Fam I := by
  classical exact if h : ∃ B : T.Fam I →L[ℂ] T.Fam I, ∀ v w, B v w = A w (v w) then h.choose else 0

/-- The time evolution on a family. -/
noncomputable def ScalingLimit.evolF (I : Idx) (t : ℝ) : T.Fam I →L[ℂ] T.Fam I := famMap T fun _ => T.evol t

variable {T} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The square of the norm of the part of the family outside of the regions `B`. -/
noncomputable def tailSq {I : Idx} (B : Reg I) (v : T.Fam I) : ℝ := ∑' w, ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2

/-- `v` is a state of size `q` on the regions `B` at the scale `L`, with energies at most `Y'`: it is orthogonal to the vacuum in every factor, its norm is at most `q`, and the part outside of the regions and the part with energies above `Y'` are at most `q e^{-c L^{1/20}}`. -/
structure IsState {I : Idx} (c L Y' q : ℝ) (B : Reg I) (v : T.Fam I) : Prop where
  occupied : ∀ w, T.Occupied (v w)
  energy : ∃ u : T.Fam I, (∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y') (u w)) ∧ ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))
  norm : ‖v‖ ≤ q
  summable : Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2
  tail : tailSq Em B v ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2

/-- The regions are cells for the scale `L`: every factor has a ball of radius at most `e^{2 L^{1/100}}`. -/
def IsCell {I : Idx} (L : ℝ) (B : Reg I) : Prop := ∀ w, ∃ z : I.ι w → Plane, B w ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}

/-- The neighborhood of radius `s` of all regions. -/
def Reg.nbhd {I : Idx} (s : ℝ) (B : Reg I) : Reg I := fun w => IsingCompleteness.nbhd s (B w)

end

end IsingCompleteness
