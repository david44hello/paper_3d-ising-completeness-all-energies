-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.NormsQuant
public import IsingCompleteness.Calculus.NormsFam

/-!
# The operators of one cutting depend linearly on the symbol, and only on its values at the names

Also: the finite sets of the new cells that a symbol reaches, for tame symbols and for symbols with values in given regions.
-/

@[expose] public section

namespace IsingCompleteness.Nrm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section alg
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

variable {𝒯 : Cutting} {L : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The operator between two components only depends on the functions that are quantized at the allowed names. -/
theorem entry_congr {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ 𝒩₂ : Finset (κ × 𝒯.Z)} {Ψ₁ Ψ₂ : ∀ n : ℕ, (Fin n → ι) → (Fin n → κ) → (Fin n → Pt) → ℂ}
    (h : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → κ), (∀ i, (o i, c i) ∈ 𝒩) →
      ((∀ i, (t i, c i) ∈ 𝒩₁) ∧ (∀ i, (t i, c i) ∈ 𝒩₂) ∧ 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₁ n o t) = 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₂ n o t)) ∨
      (((∀ i, (t i, c i) ∈ 𝒩₁) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₁ n o t) = fun _ => 0) ∧ ((∀ i, (t i, c i) ∈ 𝒩₂) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₂ n o t) = fun _ => 0))) :
    entry Em 𝒟 𝒯 L 𝒩 𝒩₁ Ψ₁ = entry Em 𝒟 𝒯 L 𝒩 𝒩₂ Ψ₂ := by
  classical
  unfold entry
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  have ho : ∀ i, (p.fac i, (p.1 i).2) ∈ 𝒩 := fun i => p.2.2 i
  have hz : p.base = fun i => 𝒯.z (p.1 i).2 := rfl
  rcases h n p.fac (fun i => (p.1 i).2) t ho with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_left h2, hz, h3]
  · have k1 : (if ∀ i, (t i, (p.1 i).2) ∈ 𝒩₁ then
        (Em.readH t p.cell).comp ((T.quant p.base L (𝒟.blk L p.base (Ψ₁ n p.fac t))).comp (Em.part p.fac p.cell)) else 0) = 0 := by
      split_ifs with hc
      · rw [hz, h1 hc, quant_zero]; simp
      · rfl
    have k2 : (if ∀ i, (t i, (p.1 i).2) ∈ 𝒩₂ then
        (Em.readH t p.cell).comp ((T.quant p.base L (𝒟.blk L p.base (Ψ₂ n p.fac t))).comp (Em.part p.fac p.cell)) else 0) = 0 := by
      split_ifs with hc
      · rw [hz, h2 hc, quant_zero]; simp
      · rfl
    rw [k1, k2]

end alg

/-- Every power of a large number is below the exponential of its root. -/
theorem self_exp : ∀ᶠ L : ℝ in atTop, L ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  filter_upwards [ev_log 1 one_pos (show (0 : ℝ) < 1 / 40 by norm_num), eventually_gt_atTop 0] with L h1 h2
  exact (Real.log_le_iff_le_exp h2).1 (by linarith)

/-! ### The operators of one cutting -/

section cut
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {L : ℝ} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)}

/-- More new cells than the symbol reaches change nothing. -/
theorem opCut_enlarge {𝒩₁ 𝒩₂ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {Ψ : Sym I J} (h₁ : Reach 𝒟 𝒯 L 𝒩 𝒩₁ Ψ) (h₂ : Reach 𝒟 𝒯 L 𝒩 𝒩₂ Ψ) : opCut Em 𝒟 𝒯 L 𝒩 𝒩₁ Ψ = opCut Em 𝒟 𝒯 L 𝒩 𝒩₂ Ψ := by
  unfold opCut
  congr 1; funext w z
  congr 2
  refine entry_congr Em 𝒟 fun n o c t ho => ?_
  by_cases hb : 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) = fun _ => 0
  · right; exact ⟨fun _ => hb, fun _ => hb⟩
  · left
    obtain ⟨l, hl⟩ : ∃ l, 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0 := by
      by_contra hc; push Not at hc; exact hb (funext hc)
    exact ⟨h₁ w z n o c t l ho hl, h₂ w z n o c t l ho hl, rfl⟩

end cut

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

theorem Reach.mono {𝒩₀ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩'' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) (h₀ : ∀ w, 𝒩₀ w ⊆ 𝒩 w) (h' : ∀ z, 𝒩' z ⊆ 𝒩'' z) : Reach 𝒟 𝒯 L 𝒩₀ 𝒩'' Ψ :=
  fun w z n o c t l ho hl i => h' z (h w z n o c t l (fun i => h₀ w (ho i)) hl i)

end target

end IsingCompleteness.Nrm
