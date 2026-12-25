-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutInner

/-!
# The chain rule and completeness: definitions

1. `CalcParam.fine`: the parameters of the calculus with smaller distances.
2. `AS`: sequences of vectors that are close to states on balls of radius `3 t^{1 + δ}` at late times.
3. `Cut.glue`: the symbols of the class `InS` that are used in this part. A partition into clusters is chosen with its weight, and every cluster gets a smooth function of its centre that may depend on the labels.
4. `Nice`: finite families of particle states with velocities in disjoint compact sets, distributed over the factors.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-- The parameters with the distances `η / 4` and `η`. -/
noncomputable def _root_.IsingCompleteness.CalcParam.fine (P : CalcParam) (η : ℝ) (hη : 0 < η) : CalcParam :=
  { P with ε₀ := η / 4, ε₂ := η, ε₀_pos := by positivity, ε₀_small := by linarith }

/-- Balls of radius `3 t^{1 + δ}` about the origin in every factor. -/
def mid (δ t : ℝ) (I : Idx) : Reg I := fun _ => {x | dist x.2 0 ≤ 3 * t ^ (1 + δ)}

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-- The vectors `w t` are, up to every `ε > 0`, states with energies at most `y` at all late times. -/
def AS (Em : T.Embedding ω) (δ y : ℝ) {I : Idx} (w : ℝ → T.Fam I) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∃ q : ℝ, ∀ᶠ t : ℝ in atTop, ∃ v : T.Fam I, IsState Em c t y q (mid δ t I) v ∧ ‖w t - v‖ ≤ ε

/-- The operator of the symbol `F` of the velocities at the time `t`. -/
noncomputable def opV {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) {I J : Idx} (F : Sym I J) (t : ℝ) : T.Fam I →L[ℂ] T.Fam J := 𝒞.op t (wide P t I) (F.scaled t)

/-- A vector of the tensor product as a family with one component. -/
noncomputable def sgl (T : ScalingLimit S) {ι : Type} [Fintype ι] [DecidableEq ι] : T.HH ι →ₗᵢ[ℂ] T.Fam (Idx.single ι) := T.famSingle (Idx.single ι) ()

/-- The time evolution of a vector of the tensor product, as a family with one component. -/
noncomputable def ev (T : ScalingLimit S) {ι : Type} [Fintype ι] [DecidableEq ι] (u : T.HH ι) (t : ℝ) : T.Fam (Idx.single ι) := T.evolF (Idx.single ι) t (sgl T u)

end

/-- The points of the symbol have velocities of size at most `R`. -/
def VBdd (P : CalcParam) (R : ℝ) {I J : Idx} (F : Sym I J) : Prop := ∀ w z n o t l, Room P.m P.Y (1 / 6) l → F w z n o t l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ R

/-- The centre of energy of the points of `C`. -/
noncomputable def cen {n : ℕ} (l : Fin n → Pt) (C : Finset (Fin n)) : Graf.V2 := (∑ c ∈ C, (l c).1)⁻¹ • ∑ c ∈ C, (l c).1 • (l c).2.2

section glue
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Classical in
/-- The factor of the cluster `C`: the function `h i j` of the centre if all points of the cluster have the labels `i`, `j`, and zero if the labels differ. -/
noncomputable def lab (h : ι → κ → Graf.V2 → ℝ) {n : ℕ} (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) (C : Finset (Fin n)) : ℝ :=
  ∑ i, ∑ j, if ∀ c ∈ C, o c = i ∧ t c = j then h i j (cen l C) else 0

open Classical in
/-- The symbol `∑_a p_a ∏_{C ∈ a} h(labels of C, centre of C)` at the resolution `ε`; it is zero for configurations without room and if a factor is empty. -/
noncomputable def _root_.IsingCompleteness.Cut.glue (Z : Cut) (m Y ε : ℝ) (h : ι → κ → Graf.V2 → ℝ) : Sym (Idx.single ι) (Idx.single κ) :=
  fun _ _ n (o : Fin n → ι) (t : Fin n → κ) l => if Room m Y (1 / 6) l ∧ Function.Surjective o ∧ Function.Surjective t then ((∑ a : Graf.Part (Fin n), Z.wt ε l a * ∏ C ∈ a.parts, lab h o t l C : ℝ) : ℂ) else 0

/-- Smooth functions with absolute values at most one and bounded supports, and the supports of two different functions have distance at least `s`. -/
structure Bumps (R s : ℝ) (h : ι → κ → Graf.V2 → ℝ) : Prop where
  smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (h i j)
  le_one : ∀ i j x, |h i j x| ≤ 1
  bdd : ∀ i j x, h i j x ≠ 0 → ‖x‖ ≤ R
  sep : ∀ i j i' j' x x', h i j x ≠ 0 → h i' j' x' ≠ 0 → (i, j) ≠ (i', j') → s ≤ ‖x - x'‖

end glue

/-- Smooth functions around disjoint compact sets `K j`: `g j` is one near `K j`, `g' j` is one near the support of `g j`, the support of `g' j` lies in the bounded open set `D j`, and the sets `D j` have disjoint closures. All margins are `μ`. -/
structure Shell {N : ℕ} (K D : Fin N → Set (ℝ × ℝ)) (μ R : ℝ) (g g' : Fin N → Graf.V2 → ℝ) : Prop where
  μ_pos : 0 < μ
  R_nonneg : 0 ≤ R
  smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (g j) ∧ ContDiff ℝ (⊤ : ℕ∞) (g' j)
  mem : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1 ∧ 0 ≤ g' j x ∧ g' j x ≤ 1
  inner : ∀ j y z, toPlane z ∈ K j → ‖y - z‖ ≤ μ → g j y = 1
  outer : ∀ j y z, g j z ≠ 0 → ‖y - z‖ ≤ μ → g' j y = 1
  inside : ∀ j y z, g' j z ≠ 0 → ‖y - z‖ ≤ μ → toPlane y ∈ D j
  bdd : ∀ j z, g' j z ≠ 0 → ‖z‖ ≤ R
  sep : ∀ i j z z', i ≠ j → g' i z ≠ 0 → g' j z' ≠ 0 → μ ≤ ‖z - z'‖
  region : ∀ j, IsOpen (D j) ∧ Bornology.IsBounded (D j) ∧ K j ⊆ D j
  disjoint : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))

section nice
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- `N` particles with bounded energies and with velocities in disjoint compact sets `K j`. The factor `i` gets the `n i` particles `e ⟨i, j⟩`; the velocities of each of them are inside of `A i` or outside of the closure of `A i`. -/
structure Nice {k : ℕ} (A : Fin k → Set (ℝ × ℝ)) (y : ℝ) (N₀ : ℕ) where
  N : ℕ
  n : Fin k → ℕ
  e : (Σ i, Fin (n i)) ≃ Fin N
  x : Fin N → T.particles
  K : Fin N → Set (ℝ × ℝ)
  n_pos : ∀ i, 0 < n i
  n_le : ∀ i, n i ≤ N₀
  vel : ∀ j, T.VelocityIn (x j) (K j)
  energy : ∀ j, T.spec (x j : T.H) {k | y < k.2.2} = 0
  disjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  side : ∀ p : Σ i, Fin (n i), K (e p) ⊆ interior (A p.1) ∨ Disjoint (K (e p)) (closure (A p.1))

variable {T}

/-- The outgoing states of the particles of each factor, as a product vector. -/
noncomputable def Nice.vec {k : ℕ} {A : Fin k → Set (ℝ × ℝ)} {y : ℝ} {N₀ : ℕ} (X : Nice T A y N₀) (F : BosonFock T.particles) (W : F.space →ₗᵢ[ℂ] T.H) : T.HH (Fin k) :=
  HT.tp fun i => W (F.prod (X.n i) fun j => X.x (X.e ⟨i, j⟩))

end nice

end IsingCompleteness.VelMain
