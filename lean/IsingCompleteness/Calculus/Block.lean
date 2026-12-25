-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMulThm

/-!
# Quantized functions on states that sit in small cells

A *block* is a family of vectors of `n` clusters, the clusters of the member `w` near the base points `z w`. A matrix `F` of functions of the generators, one for every pair of members with the same base points, gives the operator `blkOp z L F`. The theorems of this file are the
calculus for blocks. All constants are uniform in the scale, in the base points, and in the numbers of the members of the families.

-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The operator is given by the integrals over the motions, and it has a norm that grows at most slowly. -/
theorem blk_apply (K : ℕ → ℝ) (n₁ : ℕ) : ∃ C : ℝ, ∀ L ≥ 1, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (A : ℝ), n ≤ n₁ → IsBlk P K L A z z' F →
    ‖blkOp T z L F‖ ≤ C * A * L ^ (5 * n₁ * P.δ) ∧ ∀ (v : T.Fam (Idx.pts W n)) (w' : W'), (Summable fun w => T.quant (z w) L (F w w') (v w)) ∧ (blkOp T z L F v) w' = ∑' w, T.quant (z w) L (F w w') (v w) ∧
      ∀ w (x : T.HH (Fin n)), T.quant (z w) L (F w w') x = ∫ a, hatF (F w w') a • T.expoN (z w) L a x := Blk.blk_apply_proof T P K n₁

/-- **Adjoints are exact.** -/
theorem blk_adj (K : ℕ → ℝ) {L A : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsBlk P K L A z z' F) :
    ContinuousLinearMap.adjoint (blkOp T z L F) = blkOp T z' L fun w' w l => star (F w w' l) := Blk.blk_adj_proof T h.mat

/-- **Products**, on states that sit within the distance `s L` of the base points, `s ≤ P.ε₀`, with energies at most `21 / 20 Y`. -/
theorem blk_mul (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' W'' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (z'' : W'' → Fin n → Plane)
    (F : W → W' → (Fin n → Pt) → ℂ) (G : W' → W'' → (Fin n → Pt) → ℂ) (A A' q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsBlk P K L A' z' z'' G → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v →
      ‖blkOp T z' L G (blkOp T z L F v) - blkOp T z L (blkMul G F) v‖ ≤ C * A * A' * q * L ^ (-(1 / 2) : ℝ) :=
  Blk.blk_mul_proof Em hIn hω hm K n₁

/-- **Positivity**, for matrices of functions that are positive semidefinite at every point. -/
theorem blk_nonneg (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (F : W → W → (Fin n → Pt) → ℂ) (A q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ →
    IsBlk P K L A z z F → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v → (∀ l (X : Finset W) (a : W → ℂ), 0 ≤ (∑ w ∈ X, ∑ w' ∈ X, star (a w') * F w w' l * a w).re) → -(C * A * q ^ 2 * L ^ (-(P.δ / 2))) ≤ (⟪v, blkOp T z L F v⟫_ℂ).re :=
  Blk.blk_nonneg_proof Em hIn hω hm K n₁

/-- **Norms on states.** -/
theorem blk_norm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (A q s : ℝ)
    (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v → 0 ≤ s →
      (∀ l (X : Finset W) (X' : Finset W') (a : W → ℂ), ∑ w' ∈ X', ‖∑ w ∈ X, F w w' l * a w‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ‖a w‖ ^ 2) → ‖blkOp T z L F v‖ ≤ (s + C * A * L ^ (-(P.δ / 4))) * q := fun c hc => by
  obtain ⟨C, L₀, -, -, h⟩ := Blk.blk_norm_proof Em hIn hω hm K n₁ c hc
  exact ⟨C, L₀, h⟩

/-! ### Changes of the variables: exact identities -/

/-- **Change of the base points and of the scale.** `K - z' H` in units of `L'` is `(K - z H) / L' + (z - z') H / L'`. -/
theorem quant_change {ν : Type} [Fintype ν] (z z' : ν → Plane) (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L') (F : (ν → Pt) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) :
    T.quant z' L' F = T.quant z L fun l => F fun i => ((l i).1, (l i).2.1, (L / L') • (l i).2.2 + ((l i).1 / L') • !₂[(z i).1 - (z' i).1, (z i).2 - (z' i).2]) :=
  Blk.quant_change_proof T z z' L L' hL hL' F hF hs

/-- **The evolution in time**: `e^{iτH} K e^{-iτH} = K + τ P`. -/
theorem quant_flow {ν : Type} [Fintype ν] (z : ν → Plane) (L τ : ℝ) (hL : 0 < L) (F : (ν → Pt) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) :
    (T.quant z L F).comp (T.evol τ) = (T.evol τ).comp (T.quant z L fun l => F fun i => ((l i).1, (l i).2.1, (l i).2.2 + (τ / L) • (l i).2.1)) :=
  Blk.quant_flow_proof T z L τ F hF hs

/-- The variables of `n` groups, with the base points `z` at the scale `L'`, as functions of the variables of `n'` clusters with the base points `y` at the scale `L`; `π` gives the group of a cluster. -/
noncomputable def groupVars {n n' : ℕ} (π : Fin n' → Fin n) (z : Fin n → Plane) (y : Fin n' → Plane) (L L' : ℝ) (l : Fin n' → Pt) : Fin n → Pt := fun j =>
  (∑ i with π i = j, (l i).1, ∑ i with π i = j, (l i).2.1, ∑ i with π i = j, ((L / L') • (l i).2.2 + ((l i).1 / L') • (!₂[(y i).1 - (z j).1, (y i).2 - (z j).2] : Graf.V2)))

end

end IsingCompleteness
