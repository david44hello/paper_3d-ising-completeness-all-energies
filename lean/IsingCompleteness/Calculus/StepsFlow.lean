-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsFlowOne

/-!
# One cutting: the evolution in time
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **The evolution in time** for one cutting. The old and the new positions are compared with the exact covariance of the generators. -/
theorem opCut_flow (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J)
    (A τ q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ → IsSym P K L A (Ψ.flow τ) → |τ| ≤ 1 → Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ → Reach 𝒟 𝒯 L 𝒩 𝒩' (Ψ.flow τ) → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) v →
      ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ (T.evolF I τ v) - T.evolF J τ (opCut Em 𝒟 𝒯 L 𝒩 𝒩' (Ψ.flow τ) v)‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := StepsFlow.cutN_flow Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 hεκ K c hc N => ?_⟩
  obtain ⟨C, -, h⟩ := h 𝒟 hεκ K c hc N
  obtain ⟨L₁, h⟩ := eventually_atTop.1 h
  obtain ⟨L₂, hL₂, hfr⟩ := Steps.exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  refine ⟨(P.n₀ + 1) * C, max L₁ L₂, fun L hL 𝒯 I J 𝒩 𝒩' Ψ A τ q v hfit h𝒩 h𝒩' hΨ hΨ' hτ _ _ hv => ?_⟩
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := hL₂.trans hLL₂
  have hb := (hfr L hLL₂).2 𝒯 I 𝒩 hfit h𝒩
  have hb' := (hfr L hLL₂).2 𝒯 J 𝒩' hfit h𝒩'
  have hreg : (fun w => Steps.inner 𝒯 (𝒩 w) (L ^ (1 / 3 : ℝ) / 6) Set.univ) = cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6) := funext fun w => Set.inter_eq_left.2 fun _ _ => Set.mem_univ _
  rw [← hreg] at hv
  rw [Steps.opCut_eq_sum Em 𝒟 hm hb hb' hL1 hΨ, Steps.opCut_eq_sum Em 𝒟 hm hb hb' hL1 hΨ', _root_.sum_apply, _root_.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun (n : Fin (P.n₀ + 1)) _ => h L hLL₁ 𝒯 I J 𝒩 𝒩' hb hb' Ψ n (Nat.lt_succ_iff.1 n.2) A τ q v hfit h𝒩 h𝒩' hΨ hΨ' hτ hv).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end

end IsingCompleteness
