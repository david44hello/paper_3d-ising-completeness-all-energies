-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockVanishEnd

/-!
# A cluster is where its energy is: vanishing, the identity, disjoint supports
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **A cluster is where its energy is.** `C₁` depends on the gap and on `Y` only. If `F` vanishes for `|k_i| ≤ C₁ s` and energies and momenta in the spectrum with a little room, it is negligible on states that sit within `s L` of the base points. In particular cutoffs that are one there
may be inserted. -/
theorem blk_vanish (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (K : ℕ → ℝ) (n₁ : ℕ) (s R : ℝ), 0 < s → s ≤ P.ε₀ → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane)
    (F : W → W' → (Fin n → Pt) → ℂ) (A q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsState Em c L (21 / 20 * P.Y) q (ptReg z (s * L)) v →
      (∀ w w' l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → F w w' l = 0) → ‖blkOp T z L F v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := Van.blk_vanish_proof Em hIn hω hm
  exact ⟨C₁, hC₁, fun K n₁ s _ hs _ => h K n₁ s hs⟩

/-- **The identity**: a function that is one for `|k_i| ≤ C₁ s` and for energies and momenta near the spectrum acts as the identity on such states. -/
theorem blk_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (K : ℕ → ℝ) (n₁ : ℕ) (s R : ℝ), 0 < s → s ≤ P.ε₀ → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (f : W → (Fin n → Pt) → ℂ) (q : ℝ)
    (v : T.Fam (Idx.pts W n)) (F : W → W → (Fin n → Pt) → ℂ), n ≤ n₁ → IsBlk P K L 1 z z F → (∀ w w', w ≠ w' → F w w' = 0) → (∀ w, F w w = f w) → IsState Em c L (21 / 20 * P.Y) q (ptReg z (s * L)) v →
      (∀ w l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → f w l = 1) → ‖blkOp T z L F v - v‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := Van.blk_one_proof Em hIn hω hm
  exact ⟨C₁, hC₁, fun K n₁ s _ hs _ => h K n₁ s hs⟩

/-- **Products of functions with disjoint supports are negligible.** -/
theorem blk_disjoint (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' W'' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (z'' : W'' → Fin n → Plane)
    (F : W → W' → (Fin n → Pt) → ℂ) (G : W' → W'' → (Fin n → Pt) → ℂ) (A A' q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsBlk P K L A' z' z'' G → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v →
      (∀ w w' w'' l, (∀ᶠ l' in nhds l, G w' w'' l' = 0) ∨ ∀ᶠ l' in nhds l, F w w' l' = 0) → ‖blkOp T z' L G (blkOp T z L F v)‖ ≤ C * A * A' * q * L ^ (-(N : ℝ)) :=
  Van.blk_disjoint_proof Em hIn hω K n₁

end

end IsingCompleteness
