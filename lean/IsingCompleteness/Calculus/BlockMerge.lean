-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeEnd

/-!
# Clusters that move together

The proof is in the files `Calculus/BlockMerge*.lean`: `First` and `Cut` (first differences of small boosts and translations), `Rot` (a small rotation as four boosts with very different rapidities), `State` and `Smooth` (a localized vector is an average over small motions, up to a negligible error),
`Van` and `One` (a symbol that vanishes near a localized vector gives a negligible operator; the symbol need not have compact support), `Mom` and `Sum` (sums of the moments of the densities over rows and columns), `End` (the Schur test).
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **Clusters that move together.** `n'` clusters move in groups, given by a surjective map `π`, all clusters of a group with the same motion about the base point of the group, at a scale `L' ≥ L`. On a state whose clusters sit within `s L` of base points `y` of their own this is the operator of the function
`F'` of the `n'` clusters at the scale `L`, if `F'` is `F` of the variables of the groups for `|k_i| ≤ C₁ s` and energies and momenta near the spectrum. The bounds of the derivatives are needed for `F` as a function of the variables of the `n'` clusters, at the scale `L`. -/
theorem blk_merge (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (K : ℕ → ℝ) (n₁ : ℕ) (s R : ℝ), 0 < s → s ≤ P.ε₀ → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (L' : ℝ) (W W' : Type) (n n' : ℕ) (π : Fin n' → Fin n) (z : W → Fin n → Plane)
    (y : W → Fin n' → Plane) (y' : W' → Fin n' → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (F' : W → W' → (Fin n' → Pt) → ℂ) (A q : ℝ) (v : T.Fam (Idx.pts W n')) (u : T.Fam (Idx.pts W' n')), L ≤ L' → L' ≤ 2 * L → n' ≤ n₁ → Function.Surjective π →
      (∀ w w', ContDiff ℝ (⊤ : ℕ∞) (F w w') ∧ HasCompactSupport (F w w')) → (∀ w w' l, F w w' l ≠ 0 → ∀ i, ‖l i‖ ≤ R) →
      (∀ N w l, ∀ s : Finset W', ∑ w' ∈ s, ‖iteratedFDeriv ℝ N (fun l => F w w' (groupVars π (z w) (y w) L L' l)) l‖ ≤ K N * A * L ^ (P.δ * N)) →
      (∀ N w' l, ∀ s : Finset W, ∑ w ∈ s, ‖iteratedFDeriv ℝ N (fun l => F w w' (groupVars π (z w) (y w) L L' l)) l‖ ≤ K N * A * L ^ (P.δ * N)) →
      IsBlk P K L A y y' F' → (∀ w w', F w w' ≠ 0 → y w = y' w') → IsState Em c L (21 / 20 * P.Y) q (ptReg y (s * L)) v →
        (∀ w w' l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → F' w w' l = F w w' (groupVars π (z w) (y w) L L' l)) →
          (∀ w', (Summable fun w => ∫ a, hatF (F w w') a • T.expoN (z w ∘ π) L' (a ∘ π) (v w)) ∧ u w' = ∑' w, ∫ a, hatF (F w w') a • T.expoN (z w ∘ π) L' (a ∘ π) (v w)) → ‖u - blkOp T y L F' v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := Merge.merge_fix Em (P := P) hIn hω hm
  refine ⟨C₁, hC₁, fun K n₁ s R hs hsε c hc N => ?_⟩
  choose C L₀ hC hmain using fun n n' : ℕ => h n n' K s R hs hsε c hc N
  refine ⟨∑ i ∈ Finset.range (n₁ + 1), ∑ j ∈ Finset.range (n₁ + 1), C i j, ∑ i ∈ Finset.range (n₁ + 1), ∑ j ∈ Finset.range (n₁ + 1), |L₀ i j|,
    fun L hL L' W W' n n' π z y y' F F' A q v u h1 h2 hn hπ hF hsupp hrow hcol hblk _ hv hF' hu => ?_⟩
  have hnn : n ≤ n' := by simpa using Fintype.card_le_of_surjective π hπ
  have hin : n ∈ Finset.range (n₁ + 1) := Finset.mem_range.2 (by omega)
  have hin' : n' ∈ Finset.range (n₁ + 1) := Finset.mem_range.2 (by omega)
  have hCle : C n n' ≤ ∑ i ∈ Finset.range (n₁ + 1), ∑ j ∈ Finset.range (n₁ + 1), C i j :=
    (Finset.single_le_sum (f := fun j => C n j) (fun j _ => hC n j) hin').trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (n₁ + 1), C i j) (fun i _ => Finset.sum_nonneg fun j _ => hC i j) hin)
  have hLle : L₀ n n' ≤ L :=
    ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |L₀ n j|) (fun _ _ => abs_nonneg _) hin').trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (n₁ + 1), |L₀ i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hin))).trans hL
  have hA := hblk.amp
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hp : 0 ≤ L ^ (-(N : ℝ)) := Real.rpow_nonneg hblk.scale_pos.le _
  refine (hmain n n' L hLle L' W W' π z y y' F F' A q v u h1 h2 hπ hF hsupp hrow hcol hblk hv hF' hu).trans ?_
  gcongr

end

end IsingCompleteness
