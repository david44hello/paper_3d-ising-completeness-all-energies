-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesAsmQuant
public import IsingCompleteness.Calculus.ScalesAsmFam

/-!
# The operators of one cutting depend linearly on the symbol, and only on its values at the names

Also: the finite sets of the new cells that a symbol reaches, for tame symbols and for symbols with values in given regions.
-/

@[expose] public section

namespace IsingCompleteness.ScA
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- Every power of a large number is below the exponential of its root. -/
theorem self_exp : ∀ᶠ L : ℝ in atTop, L ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  filter_upwards [ev_log 1 one_pos (show (0 : ℝ) < 1 / 40 by norm_num), eventually_gt_atTop 0] with L h1 h2
  exact (Real.log_le_iff_le_exp h2).1 (by linarith)

/-! ### The new cells that a symbol reaches -/

section target
variable {P : CalcParam} (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx}

/-- The pairs of a new factor and a cell that occur for the old cells `𝒩`. -/
def reached (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (Ψ : Sym I J) (z : J.W) : Set (J.ι z × 𝒯.Z) :=
  {p | ∃ w n, ∃ (o : Fin n → I.ι w) (c : Fin n → 𝒯.Z) (t : Fin n → J.ι z) (l : Fin n → Pt), (∀ i, (o i, c i) ∈ 𝒩 w) ∧ 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0 ∧ ∃ i, p = (t i, c i)}

variable {𝒟 𝒯 L} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {Ψ : Sym I J}

theorem reach_iff : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ ↔ ∀ z, reached 𝒟 𝒯 L 𝒩 Ψ z ⊆ 𝒩' z := by
  constructor
  · rintro h z _ ⟨w, n, o, c, t, l, ho, hl, i, rfl⟩
    exact h w z n o c t l ho hl i
  · intro h w z n o c t l ho hl i
    exact h z ⟨w, n, o, c, t, l, ho, hl, i, rfl⟩

theorem reachL_eq {z : J.W} (hf : (reached 𝒟 𝒯 L 𝒩 Ψ z).Finite) : reachL 𝒟 𝒯 L 𝒩 Ψ z = hf.toFinset := by
  classical
  unfold reachL
  exact dite_eq_left hf

theorem reach_tgt (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) : Reach 𝒟 𝒯 L 𝒩 (reachL 𝒟 𝒯 L 𝒩 Ψ) Ψ := by
  rw [reach_iff] at h ⊢
  intro z p hp
  have hf : (reached 𝒟 𝒯 L 𝒩 Ψ z).Finite := (Finset.finite_toSet _).subset (h z)
  rw [reachL_eq hf]
  exact Finset.mem_coe.2 ((Set.Finite.mem_toFinset hf).2 hp)

theorem tgt_subset (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) (z : J.W) : reachL 𝒟 𝒯 L 𝒩 Ψ z ⊆ 𝒩' z := by
  rw [reach_iff] at h
  have hf : (reached 𝒟 𝒯 L 𝒩 Ψ z).Finite := (Finset.finite_toSet _).subset (h z)
  rw [reachL_eq hf]
  exact fun p hp => Finset.mem_coe.1 (h z ((Set.Finite.mem_toFinset hf).1 hp))

end target

end IsingCompleteness.ScA
