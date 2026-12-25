-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyFirst

/-!
# The sum over the grids does not depend on the choices

Comparison with one cutting for two different sets of data, comparison of two sums, and the effect of the first step.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

theorem gain_le {L Y' Z : ℝ} (hZ : 0 ≤ Z) (h : Y' ≤ Z) (hL : 100 ≤ Real.log L) : (1 + 1 / (8 * Real.log L)) * Y' ≤ 801 / 800 * Z := by
  have h1 : 1 / (8 * Real.log L) ≤ 1 / 800 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 0 ≤ 1 / (8 * Real.log L) := by positivity
  calc (1 + 1 / (8 * Real.log L)) * Y' ≤ (1 + 1 / (8 * Real.log L)) * Z := mul_le_mul_of_nonneg_left h (by linarith)
    _ ≤ _ := by nlinarith

theorem log_large : ∀ᶠ L : ℝ in atTop, 100 ≤ Real.log L := Real.tendsto_log_atTop.eventually_ge_atTop 100

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-- **The sum over the grids is the operator of every cutting for which the state is good**, for two sets of data. -/
theorem sum_cut {P' : CalcParam} (𝒟' : OpData P') (hmT' : P'.m = T.m) (hEq : CutEq Em 𝒟 𝒟) (hEq' : CutEq Em 𝒟 𝒟') (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ (𝒯 : Cutting) (I J : Idx) (B : Reg I) (𝒩 : Lists 𝒯 I) (ℳ : Lists 𝒯 J) (Ψ : Sym I J) (A q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟'.ε₁ L L → Short L 𝒩 → Short L ℳ → IsSym P K L A Ψ → IsSym P' K L A Ψ →
      (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ → Reach 𝒟' 𝒯 L 𝒩 ℳ Ψ → IsState Em c L (81 / 80 * min P.Y P'.Y) q (B.nbhd (2 * L ^ (1 / 4 : ℝ))) v → IsState Em c L (81 / 80 * min P.Y P'.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) v →
        ‖opSum Em 𝒟 L B Ψ v - opCut Em 𝒟' 𝒯 L 𝒩 ℳ Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  have hY' := P_Y_pos P'
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  obtain ⟨C₁, hC₁, h₁⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc₂ N
  obtain ⟨C₂, L₂, h₂⟩ := hEq' K _ hc₂ N
  obtain ⟨C₃, hC₃, h₃⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  obtain ⟨C₄, L₄, h₄⟩ := opCut_apply Em 𝒟' hIn hω hmT' K
  refine ⟨P.grids * (2 * C₁ + 2 * |C₂|) + (C₃ + |C₄|), by positivity, ?_⟩
  filter_upwards [split_at_room Em 𝒟 hIn hω hmT hc, h₁, eventually_ge_atTop L₂, h₃, eventually_ge_atTop L₄, parts_at Em 𝒟 hIn hω hmT hc, rb_at, step_le, log_large, self_exp, exp_neg_pow N hc₂ (1 / 50)]
    with L hsp h₁ hL₂ h₃ hL₄ hP hRb hst hlog hself hexp 𝒯 I J B 𝒩 ℳ Ψ A q v h𝒯 h𝒩 hℳ hΨ hΨ' hB hT hR hv hv𝒯
  obtain ⟨hL1, hs4, h43, h37, hs0⟩ := hst
  have hL0 : 0 ≤ L := by linarith
  have hP := hP L le_rfl
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have hmin : 0 < min P.Y P'.Y := lt_min hY hY'
  have hB4 : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B w) := fun w => (hB w).mono subset_rfl (by linarith)
  obtain ⟨u, hu, hu'⟩ := hsp I B v _ q _ hB le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hv
  have he : (1 + 1 / (8 * Real.log L)) * (81 / 80 * min P.Y P'.Y) ≤ 41 / 40 * min P.Y P'.Y := (gain_le (by positivity) le_rfl hlog).trans (by linarith)
  have hterm : ∀ j ∈ Finset.range P.grids, ‖opSum Em 𝒟 L B Ψ (u j) - opCut Em 𝒟' 𝒯 L 𝒩 ℳ Ψ (u j)‖ ≤ (2 * C₁ + 2 * |C₂|) * A * q * L ^ (-(N : ℝ)) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    obtain ⟨u1, u2, u3⟩ := hu' j hj
    have u3 := (u3 _ hv𝒯).mono hL0 le_rfl le_rfl le_rfl (cellReg_nbhd 𝒩 (r' := L ^ (1 / 3 : ℝ) / 8) (by linarith))
    have shr : ∀ {r : ℝ}, r ≤ L ^ (1 / 3 : ℝ) → ∀ w, cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (L ^ (1 / 3 : ℝ)) w ⊆ cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) r w := fun hr w =>
      (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (by linarith) w)
    have k1 := h₁ I J B Ψ A (2 * q) _ (u j) j hj hΨ hB hT (he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) (u2.mono hL0 le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl)
      (u1.mono hL0 le_rfl le_rfl le_rfl (shr (by linarith)))
    have k2 := h₂ L hL₂ L (𝒟.grid L j) 𝒯 I J (fun w => 𝒟.near L j (B w)) 𝒩 (tl 𝒟 L j B Ψ) ℳ Ψ A (2 * q) _ (u j) le_rfl (by linarith) (hP.fine j) h𝒯
      (fun w => (hP.short _ _ j (hB4 w)).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith)) (tgt_short 𝒟 hIn hω hmT hT hj) h𝒩 hℳ hΨ hΨ hΨ' (hT j hj).1 hR (Or.inl he) (u1.mono hL0 le_rfl le_rfl le_rfl (shr (by linarith))) u3
    have k3 : C₂ * A * (2 * q) * L ^ (-(N : ℝ)) ≤ |C₂| * A * (2 * q) * L ^ (-(N : ℝ)) := by gcongr; exact le_abs_self C₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) Ψ (u j)) _).trans ((add_le_add k1 (k2.trans k3)).trans_eq ?_)
    ring
  set r := v - ∑ j ∈ Finset.range P.grids, u j with hr
  have e1 : opSum Em 𝒟 L B Ψ v - opCut Em 𝒟' 𝒯 L 𝒩 ℳ Ψ v = ∑ j ∈ Finset.range P.grids, (opSum Em 𝒟 L B Ψ (u j) - opCut Em 𝒟' 𝒯 L 𝒩 ℳ Ψ (u j)) + (opSum Em 𝒟 L B Ψ r - opCut Em 𝒟' 𝒯 L 𝒩 ℳ Ψ r) := by
    rw [hr, Finset.sum_sub_distrib, map_sub, map_sub, map_sum, map_sum]; abel
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  have n1 := h₃ L I J B Ψ A le_rfl hself hΨ hB hT r
  have n2 := (opCut Em 𝒟' 𝒯 L 𝒩 ℳ Ψ).le_of_opNorm_le ((h₄ L hL₄ L 𝒯 I J 𝒩 ℳ Ψ A le_rfl hself h𝒯 h𝒩 hℳ hΨ').1) r
  have n3 : C₄ * A * L ^ (1 / 50 : ℝ) * ‖r‖ ≤ |C₄| * A * L ^ (1 / 50 : ℝ) * ‖r‖ := by gcongr; exact le_abs_self C₄
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) ((norm_sub_le _ _).trans (add_le_add n1 (n2.trans n3)))).trans ?_)
  have n4 : (C₃ + |C₄|) * A * L ^ (1 / 50 : ℝ) * ‖r‖ ≤ (C₃ + |C₄|) * A * q * L ^ (-(N : ℝ)) := by
    calc (C₃ + |C₄|) * A * L ^ (1 / 50 : ℝ) * ‖r‖ ≤ (C₃ + |C₄|) * A * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (C₃ + |C₄|) * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ = (P.grids : ℝ) * ((2 * C₁ + 2 * |C₂|) * A * q * L ^ (-(N : ℝ))) + (C₃ + |C₄|) * A * L ^ (1 / 50 : ℝ) * ‖r‖ := by ring
    _ ≤ (P.grids : ℝ) * ((2 * C₁ + 2 * |C₂|) * A * q * L ^ (-(N : ℝ))) + (C₃ + |C₄|) * A * q * L ^ (-(N : ℝ)) := add_le_add le_rfl n4
    _ = _ := by ring

/-- **The sum over the grids** does not depend on the regions and on the data. -/
theorem sum_sum {P' : CalcParam} (𝒟' : OpData P') (hmT' : P'.m = T.m) (hEq : CutEq Em 𝒟 𝒟) (hEq' : CutEq Em 𝒟 𝒟') (hEq'' : CutEq Em 𝒟' 𝒟') (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ (I J : Idx) (B B' : Reg I) (Ψ : Sym I J) (A q Y' : ℝ) (v : T.Fam I), IsSym P K L A Ψ → IsSym P' K L A Ψ → (∀ w, InBalls (Rb L) (B w)) → (∀ w, InBalls (Rb L) (B' w)) → TgtOK 𝒟 L L B Ψ → TgtOK 𝒟' L L B' Ψ → Y' ≤ P.Y → Y' ≤ P'.Y →
      IsState Em c L Y' q B v → IsState Em c L Y' q B' v → ‖opSum Em 𝒟 L B Ψ v - opSum Em 𝒟' L B' Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  have hY' := P_Y_pos P'
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  obtain ⟨C₁, hC₁, h₁⟩ := sum_cut Em 𝒟 hIn hω hmT 𝒟' hmT' hEq hEq' K hc₂ N
  obtain ⟨C₂, hC₂, h₂⟩ := in_grid Em 𝒟' hIn hω hmT' hEq'' K hc₂ N
  obtain ⟨C₃, hC₃, h₃⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  obtain ⟨C₄, hC₄, h₄⟩ := opSum_norm₀ Em 𝒟' hIn hω hmT' K
  refine ⟨P'.grids * (2 * C₁ + 2 * C₂) + (C₃ + C₄), by positivity, ?_⟩
  filter_upwards [split_at Em 𝒟' hIn hω hmT' hc, h₁, h₂, h₃, h₄, parts_at Em 𝒟' hIn hω hmT' hc, rb_at, step_le, log_large, self_exp, exp_neg_pow N hc₂ (1 / 50)]
    with L hsp h₁ h₂ h₃ h₄ hP hRb hst hlog hself hexp I J B B' Ψ A q Y' v hΨ hΨ' hB hB' hT hT' hYP hYP' hv hv'
  obtain ⟨hL1, hs4, h43, h37, hs0⟩ := hst
  have hL0 : 0 ≤ L := by linarith
  have hP := hP L le_rfl
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have hmin : 0 < min P.Y P'.Y := lt_min hY hY'
  have hB4 : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B' w) := fun w => (hB' w).mono subset_rfl (by linarith)
  obtain ⟨u, hu, hu'⟩ := hsp I B' v _ q hB' (hYP'.trans (by linarith)) (hv'.mono hL0 le_rfl le_rfl le_rfl fun w => Clus.subset_nbhd hs0.le _)
  have he : (1 + 1 / (8 * Real.log L)) * Y' ≤ 81 / 80 * min P.Y P'.Y := (gain_le hmin.le (le_min hYP hYP') hlog).trans (by linarith)
  have he' : 81 / 80 * min P.Y P'.Y ≤ 41 / 40 * P'.Y := by linarith [min_le_right P.Y P'.Y]
  have hterm : ∀ j ∈ Finset.range P'.grids, ‖opSum Em 𝒟 L B Ψ (u j) - opSum Em 𝒟' L B' Ψ (u j)‖ ≤ (2 * C₁ + 2 * C₂) * A * q * L ^ (-(N : ℝ)) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    obtain ⟨u1, u2, u3⟩ := hu' j hj
    have shr : ∀ {r : ℝ}, r ≤ L ^ (1 / 3 : ℝ) → ∀ w, cellReg (𝒟'.grid L j) (fun w => 𝒟'.near L j (B' w)) (L ^ (1 / 3 : ℝ)) w ⊆ cellReg (𝒟'.grid L j) (fun w => 𝒟'.near L j (B' w)) r w := fun hr w =>
      (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟'.grid L j) (fun w => 𝒟'.near L j (B' w)) (by linarith) w)
    have k1 := h₁ (𝒟'.grid L j) I J B (fun w => 𝒟'.near L j (B' w)) (tl 𝒟' L j B' Ψ) Ψ A (2 * q) (u j) (hP.fine j) (fun w => (hP.short _ _ j (hB4 w)).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith))
      (tgt_short 𝒟' hIn hω hmT' hT' hj) hΨ hΨ' hB hT (hT' j hj).1 ((u3 B hv).mono hL0 le_rfl he le_rfl fun w => nbhd_mono (by linarith) subset_rfl) (u1.mono hL0 le_rfl he le_rfl (shr (by linarith)))
    have k2 := h₂ I J B' Ψ A (2 * q) _ (u j) j hj hΨ' hB' hT' (he.trans he') (u2.mono hL0 le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl) (u1.mono hL0 le_rfl le_rfl le_rfl (shr (by linarith)))
    rw [norm_sub_rev] at k2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (opCut Em 𝒟' (𝒟'.grid L j) L (fun w => 𝒟'.near L j (B' w)) (tl 𝒟' L j B' Ψ) Ψ (u j)) _).trans ((add_le_add k1 k2).trans_eq ?_)
    ring
  set r := v - ∑ j ∈ Finset.range P'.grids, u j with hr
  have e1 : opSum Em 𝒟 L B Ψ v - opSum Em 𝒟' L B' Ψ v = ∑ j ∈ Finset.range P'.grids, (opSum Em 𝒟 L B Ψ (u j) - opSum Em 𝒟' L B' Ψ (u j)) + (opSum Em 𝒟 L B Ψ r - opSum Em 𝒟' L B' Ψ r) := by
    rw [hr, Finset.sum_sub_distrib, map_sub, map_sub, map_sum, map_sum]; abel
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  have n1 := h₃ L I J B Ψ A le_rfl hself hΨ hB hT r
  have n2 := h₄ L I J B' Ψ A le_rfl hself hΨ' hB' hT' r
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) ((norm_sub_le _ _).trans (add_le_add n1 n2))).trans ?_)
  have n4 : (C₃ + C₄) * A * L ^ (1 / 50 : ℝ) * ‖r‖ ≤ (C₃ + C₄) * A * q * L ^ (-(N : ℝ)) := by
    calc (C₃ + C₄) * A * L ^ (1 / 50 : ℝ) * ‖r‖ ≤ (C₃ + C₄) * A * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (C₃ + C₄) * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ = (P'.grids : ℝ) * ((2 * C₁ + 2 * C₂) * A * q * L ^ (-(N : ℝ))) + (C₃ + C₄) * A * L ^ (1 / 50 : ℝ) * ‖r‖ := by ring
    _ ≤ (P'.grids : ℝ) * ((2 * C₁ + 2 * C₂) * A * q * L ^ (-(N : ℝ))) + (C₃ + C₄) * A * q * L ^ (-(N : ℝ)) := add_le_add le_rfl n4
    _ = _ := by ring

/-- On states near the regions the first step may be left out. -/
theorem grid_sum (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A q Y' : ℝ) (v : T.Fam I), IsSym P K L A Ψ → (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ →
    Y' ≤ 201 / 200 * P.Y → IsState Em c L Y' q B v → ‖opGrid Em 𝒟 L B Ψ v - opSum Em 𝒟 L B Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, first_sub Em 𝒟 hmT hc, self_exp, eventually_ge_atTop 1, exp_neg_pow N (cc_pos hc) (1 / 50)] with L h hf hself hL1 hexp I J B Ψ A q Y' v hΨ hB hT hY hv
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have h1 := hf I B v Y' q hY hv
  have e : opGrid Em 𝒟 L B Ψ v - opSum Em 𝒟 L B Ψ v = opSum Em 𝒟 L B Ψ (famMap T (fun w => 𝒟.first Em (B w)) v - v) := by rw [map_sub]; rfl
  rw [e]
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  refine (h L I J B Ψ A le_rfl hself hΨ hB hT _).trans ?_
  calc C * A * L ^ (1 / 50 : ℝ) * ‖famMap T (fun w => 𝒟.first Em (B w)) v - v‖ ≤ C * A * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

omit hIn hω in
/-- A vector may be replaced by its first step in the scalar product with a state near the regions. -/
theorem first_inner {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I) (b r : T.Fam I) (Y' q : ℝ), Y' ≤ 201 / 200 * P.Y → IsState Em c L Y' q B r →
    ‖⟪b, r⟫_ℂ - ⟪famMap T (fun w => 𝒟.first Em (B w)) b, r⟫_ℂ‖ ≤ ‖b‖ * q * Real.exp (-(cc c * L ^ (1 / 20 : ℝ))) := by
  have hm := P.m_pos
  filter_upwards [good_φ₁ 𝒟, exp_abs 3 hc] with L hφ habs I B b r Y' q hY hr
  obtain ⟨Λ, hΛ, hψ, hd, hde, he⟩ := hφ
  obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (isState_iff Em).1 hr
  have hq := hv3.1
  -- the adjoint of the first step on `r`
  have hbd : ∀ w (x : T.HH (I.ι w)), ‖((Em.back _).comp ((S.KE ω (B w)).comp ((Em.emb _).toContinuousLinearMap.comp (cutH T 𝒟.φ₁ (I.ι w))))) x‖ ≤ 1 * ‖x‖ := fun w x => by
    rw [one_mul]
    exact (back_norm_le Em _).trans ((KE_apply_le _ _).trans (((Em.emb _).norm_map _).le.trans (cutH_norm_le hψ _)))
  set R : T.Fam I →L[ℂ] T.Fam I := famMap T fun w => (Em.back _).comp ((S.KE ω (B w)).comp ((Em.emb _).toContinuousLinearMap.comp (cutH T 𝒟.φ₁ (I.ι w)))) with hR
  have hRap : ∀ w, R r w = Em.back _ (S.KE ω (B w) (Em.emb _ (cutH T 𝒟.φ₁ (I.ι w) (r w)))) := fun w => famMap_ap _ zero_le_one hbd r w
  have e1 : ⟪famMap T (fun w => 𝒟.first Em (B w)) b, r⟫_ℂ = ⟪b, R r⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun w => ?_
    rw [first_ap Em 𝒟 hψ, hRap, cutH_inner hm hψ, back_inner, KE_inner, ← inner_conj_symm (b w) (Em.back _ _), back_inner, inner_conj_symm]
  rw [e1, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine norm_le_of_sqLe ((hv4.add (hvu.smul zero_le_two)).mono (fun w => ⟨norm_nonneg _, ?_⟩) ?_)
  · rw [lp.coeFn_sub, Pi.sub_apply, hRap]
    have e2 : r w - Em.back _ (S.KE ω (B w) (Em.emb _ (cutH T 𝒟.φ₁ (I.ι w) (r w)))) =
        Em.back _ (Em.emb _ (r w) - S.KE ω (B w) (Em.emb _ (r w))) - Em.back _ (S.KE ω (B w) (Em.emb _ (cutH T 𝒟.φ₁ (I.ι w) (r w) - r w))) := by
      simp only [map_sub, back_emb]; abel
    rw [e2]
    refine (norm_sub_le _ _).trans (add_le_add (back_norm_le Em _) ?_)
    refine (back_norm_le Em _).trans ((KE_apply_le _ _).trans (((Em.emb _).norm_map _).le.trans ?_))
    exact cutH_sub_le hm hmT hψ hd hY (r w) (u w) (hv1 w) (hu w)
  · have h2 := Real.exp_pos (-(L ^ (1 / 12 : ℝ)))
    calc q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) + 2 * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ≤ q * (3 * (Real.exp (-(c * L ^ (1 / 20 : ℝ))) + Real.exp (-(L ^ (1 / 12 : ℝ))))) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left habs hq

end IsingCompleteness.Asm
