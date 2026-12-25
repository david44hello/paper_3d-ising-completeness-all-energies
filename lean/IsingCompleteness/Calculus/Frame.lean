-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionSumEnd

/-!
# Cutting a state into parts on small cells: the theorems
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The cells of a grid fit. -/
theorem gridCut_fits (ℓ ϱ : ℝ) (a : Plane) (hϱ : 0 ≤ ϱ) (hℓ : 0 < ℓ) : (gridCut ℓ ϱ a).Fits ℓ (2 * ϱ) := Mot.gridCut_fits ℓ ϱ a hϱ hℓ

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **The parts are almost orthogonal**: the synthesis of a family of occupied vectors has at most twice its square norm. `𝒩` has at most `e^{d^{1/10}}` cells. `n₀` bounds the number of the cells of a part and `n₁` the number of the factors. -/
theorem synthesis_le (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ n₁ : ℕ) : ∃ d₀ : ℝ, ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d →
    (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ → ∀ y : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n), (∀ n p, T.Occupied (y n p)) →
      ‖∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p, Em.readH p.fac p.cell (y n p)‖ ^ 2 ≤ 2 * ∑ n : Fin (n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p, ‖y n p‖ ^ 2 := Mot.synthesis_le Em hIn hω n₀ n₁

/-- The dual statement: the square norms of the parts add up to at most twice the square norm. -/
theorem parts_le (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ n₁ : ℕ) : ∃ d₀ : ℝ, ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d →
    (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ → ∀ v : T.HH ι, ∑ n : Fin (n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖Em.part p.fac p.cell v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := Mot.parts_le Em hIn hω n₀ n₁

/-- **A state on the cells is the sum of its parts.** `v` is occupied in every factor, has energies at most `Y`, and lives on the points of the cells of the list `𝒩` at distance at least `d / 8` from the complement of their cell. -/
theorem parts_sum (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₀ n₁ : ℕ) (hn : Y < (n₀ + 1) * T.m) : ∃ c d₀ C : ℝ, 0 < c ∧ ∀ (𝒯 : Cutting) (s d ε : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)) (v : T.HH ι),
    d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d → (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ →
      T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y) v → OnReg Em {x | ∃ c, (x.1, c) ∈ 𝒩 ∧ ∀ y, dist x.2 y ≤ d / 8 → y ∈ 𝒯.D c} ε v →
        ‖v - ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (Em.part p.fac p.cell v)‖ ≤ C * Real.exp (d ^ (1 / 9 : ℝ)) * ε + Real.exp (-(c * d ^ (1 / 3 : ℝ))) * ‖v‖ := Mot.parts_sum Em hIn hω Y n₀ n₁ hn

/-- **The parts of a synthesis** are the vectors from which it was made, averaged over the orders of the cells. `y` lives on slightly smaller cells. -/
theorem part_synthesis (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ n₁ : ℕ) : ∃ c d₀ C : ℝ, 0 < c ∧ ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d →
    (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ → ∀ (ε : ℝ) (y : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n)), (∀ n p, T.Occupied (y n p)) →
      (∀ (n : Fin (n₀ + 1)) (p : Names 𝒯 (ι := ι) 𝒩 n) (π : Equiv.Perm (Fin n)) (q : Names 𝒯 (ι := ι) 𝒩 n), q.1 = p.1 ∘ π → HT.reindex π (y n p) = y n q) →
      (∑ n : Fin (n₀ + 1), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖Em.emb _ (y n p) - S.KE ω (ownCells p.cell) (Em.emb _ (y n p))‖ ^ 2 ≤ ε ^ 2) →
        ∑ m : Fin (n₀ + 1), ∑ q : Names 𝒯 (ι := ι) 𝒩 m, ‖Em.part q.fac q.cell (∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p, Em.readH p.fac p.cell (y n p)) - y m q‖ ^ 2 ≤
          C * (ε ^ 2 + Real.exp (-(c * d)) * ∑ n : Fin (n₀ + 1), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖y n p‖ ^ 2) := Mot.part_synthesis Em hIn hω n₀ n₁

/-- The parts of a localized vector live on the cells near it, and small motions act on every part separately: for the motions `g i` of the cells, which are close to one motion `g` of every factor. This is the form in which translations and boosts are used:
`A` acts in every factor, `A'` in every copy, and the product maps intertwine them up to `ε` on vectors that live on the smaller cells. -/
theorem part_expo (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₀ n₁ : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ c L₀ : ℝ, 0 < c ∧ ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (s : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (𝒩 : Finset (ι × 𝒯.Z))
    (p : Names 𝒯 (ι := ι) 𝒩 n) (z₀ : ι → Plane) (a : ι → Vec3 × (ℝ × ℝ)) (x : T.HH (Fin n)) (ε : ℝ), 𝒯.Fits s (L ^ (1 / 3 : ℝ)) → n ≤ n₀ → Fintype.card ι ≤ n₁ → (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) → (∀ j, 𝒯.D (p.1 j).2 ⊆ {x | dist x (z₀ (p.fac j)) ≤ L ^ (1 + 2 * δ)}) →
      T.Occupied x → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) x → OnReg Em (ownCells p.cell) ε x → Function.Surjective p.fac →
        ‖(HT.map fun i => T.expo (z₀ i) L (a i)) (Em.readH p.fac p.cell x) - Em.readH p.fac (fun j => {x | ∃ y ∈ p.cell j, dist x y ≤ L ^ (1 / 4 : ℝ)}) ((HT.map fun j => T.expo (z₀ (p.fac j)) L (a (p.fac j))) x)‖ ≤
          Real.exp (L ^ (1 / 25 : ℝ)) * ε + Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖x‖ := Mot.part_expo Em hIn hω Y n₀ n₁ δ hδ hδ1

/-- **Small motions keep states localized**, on arbitrary regions `A` near the points `z₀ i`. The energies grow by a factor close to one. -/
theorem expo_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₁ : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ c L₀ : ℝ, 0 < c ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set (ι × Plane)) (z₀ : ι → Plane) (a : ι → Vec3 × (ℝ × ℝ)) (v : T.HH ι) (ε Y' : ℝ),
    Fintype.card ι ≤ n₁ → (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) → A ⊆ balls z₀ (fun _ => L ^ (1 + 2 * δ)) → T.Occupied v → Y' ≤ Y → EnergiesIn (T.stepH ι) (Set.Iic Y') v → OnReg Em A ε v →
      T.Occupied ((HT.map fun i => T.expo (z₀ i) L (a i)) v) ∧ EnergiesIn (T.stepH ι) (Set.Iic ((1 + L ^ (-(1 / 2) : ℝ)) * Y')) ((HT.map fun i => T.expo (z₀ i) L (a i)) v) ∧
        OnReg Em (IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ)) A) (Real.exp (L ^ (1 / 25 : ℝ)) * ε + Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖v‖) ((HT.map fun i => T.expo (z₀ i) L (a i)) v) := Mot.expo_state Em hIn hω Y n₁ δ hδ hδ1

end

end IsingCompleteness
