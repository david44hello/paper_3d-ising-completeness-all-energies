-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoSide

/-!
# Two cuttings: the operator of a refinement

`refine_eq` (step 1): let every cell of `𝒯₁` lie in a cell of `𝒯`, and let `v` live on the cells of `𝒯₁`. Then the operator of `𝒯` at the scale `L'` is, on `v`, the operator of the finer cutting `𝒯₁` at the scale `L`, with cutoffs of any reach.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

section refine
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P P₁ : CalcParam}

theorem lam_le {δ : ℝ} (hδ : 0 < δ) {n₀ : ℕ} (hn₀ : 5 * (n₀ : ℝ) * δ ≤ 1 / 50) {L L' : ℝ} (hL : 1 ≤ L) (hLL : L ≤ L') (hLL' : L' ≤ 2 * L) {n : ℕ} (hn : n ≤ n₀) : (L' ^ δ) ^ (5 * n) ≤ 2 * L := by
  have hL'0 : 0 < L' := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL'0.le]
  have h3 : δ * ((5 * n : ℕ) : ℝ) ≤ 1 := by
    have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
    push_cast; nlinarith
  calc _ ≤ L' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hL.trans hLL) h3
    _ ≤ _ := by rw [Real.rpow_one]; exact hLL'

theorem delta_le (P : CalcParam) : P.δ ≤ 1 / 1000 := by
  have h := P.δ_small
  have hδ := P.δ_pos
  have hm := P.m_pos
  have hY := Blk.Y_pos P
  have h1 : 1 ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith [div_pos hY hm])
  nlinarith

theorem n₀_bound (P : CalcParam) : 21 / 20 * P.Y < (P.n₀ + 1) * P.m := by
  have hm := P.m_pos
  have hY := Blk.Y_pos P
  have h1 : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _
  rw [div_le_iff₀ hm] at h1
  linarith

set_option maxHeartbeats 1600000 in
/-- **Refinement.** -/
theorem refine_eq (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P) (𝒟₁ : OpData P₁) (_ : P₁.m = P.m) (_ : P₁.Y = P.Y) (_ : P₁.δ = P.δ) (K : ℕ → ℝ) (s e : ℝ), 0 < s → s ≤ P.ε₀ → 0 ≤ e →
    C₁ * s ≤ 𝒟₁.κ / 2 → P.n₀ * (C₁ * s) + 2 * P.Y * e ≤ 𝒟.κ / 2 → 4 * e + 4 * (C₁ * s / P.m) ≤ P.ε₀ → ∀ (A₁ : ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (L' : ℝ) (𝒯 𝒯₁ : Cutting) (θ : 𝒯₁.Z → 𝒯.Z) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩₁ : Lists 𝒯₁ I)
      (ℳ : Lists 𝒯 J) (ℳ₂ : Lists 𝒯₁ J) (Ψ : Sym I J) (A q b' : ℝ) (F : ℝ → ℝ) (v u : T.Fam I) (hb₁ : FrameB Em P.n₀ 𝒩₁) (hb₂ : FrameB Em P.n₀ ℳ₂), L ≤ L' → L' ≤ 2 * L → CutFine 𝒯 𝒟.ε₁ L' L → CutFine 𝒯₁ s L L → Refines 𝒯₁ 𝒯 θ → (∀ d, 2 * dist (𝒯₁.z d) (𝒯.z (θ d)) ≤ e * L') →
        Short L 𝒩 → Short L ℳ → (∀ w, ((𝒩₁ w).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) → (∀ w i d, (i, d) ∈ 𝒩₁ w → (i, θ d) ∈ 𝒩 w) → (∀ w z t d, (t, θ d) ∈ ℳ z → (∃ i, (i, d) ∈ 𝒩₁ w) → (t, d) ∈ ℳ₂ z) →
          IsSym P K L A Ψ → IsSym P K L' A Ψ → Reach 𝒟 𝒯 L' 𝒩 ℳ Ψ → FSt Em c L q 𝒯₁ 𝒩₁ v u → Cl T.m A₁ L b' F → b' ≤ 21 / 20 * P.Y → 0 ≤ b' → (∀ w, Nonempty (I.ι w) → 𝒟.ends T (I.ι w) (u w) = funOf F (T.stepH (I.ι w)) (u w)) →
            ‖opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v - fineOp Em 𝒟 hm hb₁ hb₂ L (fun _ => blkF 𝒟₁ L Ψ) v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  classical
  obtain ⟨Cg, hCg, hgrp⟩ := grp_merge Em (P₁ := P₁) hIn hω hm
  obtain ⟨Cv, hCv, hvan⟩ := blk_vanish Em hIn hω hm
  refine ⟨max Cg Cv, le_max_of_le_left hCg, fun 𝒟 𝒟₁ hm₁ hY₁ hδ₁ K s e hs hsε he hκ₁ hκ hε A₁ c hc N => ?_⟩
  set C₁ := max Cg Cv with hC₁
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le (by linarith) (le_max_left Cg Cv)
  have hm0 := P.m_pos
  have hY0 := Blk.Y_pos P
  have hδ := P.δ_pos
  have hs₁ : 0 ≤ C₁ * s := by positivity
  have hgs : Cg * s ≤ C₁ * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  have hvs : Cv * s ≤ C₁ * s := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
  have hn0 : (0 : ℝ) ≤ P.n₀ := Nat.cast_nonneg _
  have hgrow := growth_le P
  set b := 21 / 20 * P.Y with hb
  have hbm : T.m ≤ b := by rw [← hm, hb]; linarith [P.Y_large]
  have hbN : b < (P.n₀ + 1) * T.m := by rw [← hm]; exact n₀_bound P
  set ε := 2 * 𝒟.ε₁ + s with hεdef
  have hε₁ := 𝒟.ε₁_pos
  obtain ⟨Ka, hKa⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨Kb, hKb⟩ := exists_isBlkB 𝒟₁ K P.n₀
  obtain ⟨c₃, hc₃, hmove⟩ := fine_motion Em 𝒟 hIn hω ε A₁ b P.δ hbm hbN hδ (delta_le P) c hc
  have hstate := fine_state Em 𝒟 hIn hω hm ε A₁ b hbm c hc
  obtain ⟨Cm, L₁, hgrp⟩ := hgrp 𝒟 𝒟₁ hm₁ hY₁ hδ₁ K s e hs hsε he (hgs.trans hκ₁) (le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hgs hn0) _) hκ)
    (le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgs hm0.le) (by norm_num)) _) hε) (c / 2) (by positivity) N
  obtain ⟨Cw, L₂, hvan⟩ := hvan Kb P.n₀ s 1 hs hsε (c / 2) (by positivity) N
  obtain ⟨N', Ct, hCt, htail⟩ := tail_num hδ P.n₀ N hgrow
  obtain ⟨L₃, -, hframe⟩ := exists_frameB Em hIn hω P.n₀ 𝒟.ε₁
  set R := radB P Ka with hR
  set Tc : ℝ := ∑ n ∈ Finset.range (P.n₀ + 1), tailC R Ka n N' with hTc
  set Mc : ℝ := ∑ n ∈ Finset.range (P.n₀ + 1), massC R Ka n with hMc
  have hTc0 : 0 ≤ Tc := Finset.sum_nonneg fun n _ => tailC_nonneg _ _ _ _
  have hMc0 : 0 ≤ Mc := Finset.sum_nonneg fun n _ => massC_nonneg _ _ _
  set f := Real.sqrt (2 * P.n₀.factorial) with hf
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hmove.and (hstate.and ((small_num P.n₀ c₃ hc₃ N).and (ev_dom 2 (1 / 40) 0 le_rfl (by norm_num)))))
  refine ⟨(P.n₀ + 1) * (Mc * 2) + (P.n₀ + 1) * (Real.sqrt 2 * (Tc * Ct * f)) + numG P.n₀ * (Real.sqrt 2 * (Tc * Ct * f)) + numG P.n₀ * (Real.sqrt 2 * (Cm * f)) + (P.n₀ + 1) * (Real.sqrt 2 * (Cw * f)), max (max L₀ L₃) (max L₁ L₂),
    fun L hL L' 𝒯 𝒯₁ θ I J 𝒩 𝒩₁ ℳ ℳ₂ Ψ A q b' F v u hb₁ hb₂ hLL hLL' hfit hfit₁ hθ hbase hc𝒩 hcℳ hc𝒩₁ h𝒩 hsub hΨ hΨ' hreach hv hF hb' hb0 hends => ?_⟩
  obtain ⟨hmove, hstate, ⟨hL1, hsmall⟩, hlog⟩ := hL₀ L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLc : L₃ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hL'0 : 0 < L' := by linarith
  have hA := hΨ.amp
  have hq := hv.size
  have hpow0 : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  -- the scale of the coarse cutting is in the range of the frames
  have hLe : L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
    have h10 := hlog.2
    have h11 := Real.log_nonneg hL1
    rw [Real.rpow_zero] at h10
    have h12 : 1 + Real.log L ≤ L ^ (1 / 40 : ℝ) := (by linarith : 1 + Real.log L ≤ 2 * (1 + Real.log L + 1)).trans h10
    calc L' ≤ 2 * L := hLL'
      _ ≤ Real.exp 1 * L := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) hL0.le
      _ = Real.exp (1 + Real.log L) := by rw [Real.exp_add, Real.exp_log hL0]
      _ ≤ _ := Real.exp_le_exp.2 h12
  have hb𝒩 : FrameB Em P.n₀ 𝒩 := hframe L hLc L' 𝒯 I 𝒩 hL'0.le hLe hfit hc𝒩
  have hbℳ : FrameB Em P.n₀ ℳ := hframe L hLc L' 𝒯 J ℳ hL'0.le hLe hfit hcℳ
  have hfitε : 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) := Fits.mono hfit (by
    rw [hεdef]
    calc 𝒟.ε₁ * L' ≤ 𝒟.ε₁ * (2 * L) := mul_le_mul_of_nonneg_left hLL' hε₁.le
      _ ≤ _ := by nlinarith) le_rfl
  have hfit₁ε : 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)) := Fits.mono hfit₁ (by rw [hεdef]; nlinarith) le_rfl
  -- the coarse functions
  have hM : ∀ n ≤ P.n₀, IsMat R Ka (L' ^ P.δ) A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ) := fun n hn => (hKa L' A 𝒯 I J 𝒩 ℳ Ψ n (hL1.trans hLL) hn hΨ').mat
  -- the finer functions
  have hG : ∀ n' ≤ P.n₀, IsBlk P Kb L A (fun x : NIx 𝒯₁ 𝒩₁ n' => nbase x) (fun y => nbase y) (blkF 𝒟₁ L Ψ : NIx 𝒯₁ 𝒩₁ n' → NIx 𝒯₁ ℳ₂ n' → _) := fun n' hn' =>
    isBlk_congr hm₁ hY₁ hδ₁ (hKb L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n' hL1 hn' (symB_of hm₁ hY₁ hδ₁ hΨ))
  -- the parts are states
  have hst : ∀ (n' : ℕ) (hn' : n' ≤ P.n₀), IsState Em (c / 2) L (21 / 20 * P.Y) (f * q) (ptReg (fun x : NIx 𝒯₁ 𝒩₁ n' => nbase x) (s * L)) (ana Em 𝒟 hm hb₁ hn' v) := fun n' hn' => by
    refine tw_state_mono Em (hstate 𝒯₁ I 𝒩₁ hb₁ n' hn' q b' F v u hfit₁ε hc𝒩₁ hv hF hb' hb0 hends) hL0.le le_rfl hb' le_rfl fun x y hy => ?_
    exact hfit₁.small _ (innN_sub x.2 (by positivity) hy)
  -- the small motions
  obtain ⟨ε', hε'0, hε'E, hε'T⟩ := hmove L' 𝒯 𝒯₁ θ I 𝒩 𝒩₁ q b' F v u hLL hLL' hfitε hfit₁ε hθ hc𝒩₁ hv hF hb' hends
  have hcard : ∀ (I : Idx) (𝒩 : Lists 𝒯 I), Short L 𝒩 → ∀ n ≤ P.n₀, ∀ w, (Fintype.card (Names 𝒯 (𝒩 w) n) : ℝ) ≤ Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) := fun I 𝒩 h n hn w => by
    have := tw_card_le (𝒩 := 𝒩 w) (n := n) (L := L) (a := 1) (by rw [one_mul]; exact h w) hL0.le zero_le_one hn
    rwa [one_mul] at this
  have hmem : ∀ n ≤ P.n₀, n ∈ Finset.range (P.n₀ + 1) := fun n hn => Finset.mem_range.2 (Nat.lt_succ_of_le hn)
  have hEs := split_small Em 𝒟 hm hb𝒩 hbℳ hb₁ hb₂ (ρ := L ^ (2 * P.δ)) (Bm := Mc * A * (2 * L)) hM (by positivity) (fun n hn => by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hA) (lam_le hδ hgrow hL1 hLL hLL' hn) (by positivity) (by positivity)
      exact Finset.single_le_sum (f := fun n => massC R Ka n) (fun n _ => massC_nonneg _ _ _) (hmem n hn)) (Real.exp_pos _).le (hcard I 𝒩 hc𝒩) (hcard J ℳ hcℳ) hsub v ε' hε'0 (by positivity) hε'E
    fun n hn w z p p' hi a ha => hε'T n hn w (J.ι z) p p'.fac a (by rw [cell_of_ids hi]; exact separated_cells p' hfitε) ha
  -- the large motions
  have hρ0 : 0 < L ^ (2 * P.δ) := by positivity
  have htc : ∀ n ≤ P.n₀, tailC R Ka n N' * A * (L' ^ P.δ / L ^ (2 * P.δ)) ^ N' * (L' ^ P.δ) ^ (5 * n) ≤ Tc * A * (Ct * L ^ (-(N : ℝ))) := fun n hn => by
    rw [mul_assoc (tailC R Ka n N' * A)]
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hA) (htail L L' hL1 hLL hLL' n hn) (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun n => tailC R Ka n N') (fun n _ => tailC_nonneg _ _ _ _) (hmem n hn)
  have hmain := side_split Em 𝒟 (θ := θ) (𝒩 := 𝒩) (ℳ := ℳ) (𝒩₁ := 𝒩₁) (ℳ₂ := ℳ₂) hm hb𝒩 hbℳ hb₁ hb₂ (ρ := L ^ (2 * P.δ)) (q := q) (hL1.trans hLL) hΨ' hM hG h𝒩 v hv.norm (Et := Tc * A * (Ct * L ^ (-(N : ℝ)))) (by positivity)
    (fun n hn => ⟨fun w s' => (tail_row (hM n hn) N' hρ0 w s').trans (htc n hn), fun w' s' => (tail_col (hM n hn) N' hρ0 w' s').trans (htc n hn)⟩)
    (fun n n' hn hn' σ => ⟨fun w s' => (tail_row (pF_isMat (𝒩₁ := 𝒩₁) (ℳ₂ := ℳ₂) (θ := θ) 𝒟 (hM n hn) σ) N' hρ0 w s').trans (htc n hn), fun w' s' => (tail_col (pF_isMat (𝒩₁ := 𝒩₁) (ℳ₂ := ℳ₂) (θ := θ) 𝒟 (hM n hn) σ) N' hρ0 w' s').trans (htc n hn)⟩)
    hEs (Eg := Cm * A * (f * q) * L ^ (-(N : ℝ))) (fun n n' hn hn' σ hσ => hgrp L hLa L' 𝒯 𝒯₁ θ I J 𝒩 𝒩₁ ℳ ℳ₂ Ψ A (f * q) n n' σ hσ (smallM n (L ^ (2 * P.δ))) (ana Em 𝒟 hm hb₁ hn' v) hLL hLL' hn hn' (smallM_meas _ _) hΨ hΨ' hbase (hst n' hn'))
    (Ev := Cw * A * (f * q) * L ^ (-(N : ℝ))) fun n' hn' => by
      refine hvan L hLb (NIx 𝒯₁ 𝒩₁ n') (NIx 𝒯₁ ℳ₂ n') n' (fun x => nbase x) (fun y => nbase y) _ A (f * q) (ana Em 𝒟 hm hb₁ hn' v) hn' (sum_groupings (T := T) (θ := θ) (𝒩 := 𝒩) (ℳ := ℳ) (hG n' hn') hn' h𝒩 (ana Em 𝒟 hm hb₁ hn' v)).1 (hst n' hn') fun x y l hl hk => ?_
      by_cases h0 : blkF 𝒟₁ L Ψ x y l = 0
      · rw [h0, mul_zero]
      · have h1 := matched 𝒟 𝒟₁ hΨ hLL hLL' he hs₁ hn' (le_trans (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hs₁) _) hκ) hε hbase h𝒩 hreach x y hl (fun i => (hk i).trans hvs) h0
        rw [h1, sub_self, Complex.ofReal_zero, zero_mul]
  refine hmain.trans ?_
  have hEs' : (P.n₀ + 1) * Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * (Mc * A * (2 * L)) * (q * Real.exp (-(c₃ * L ^ (1 / 20 : ℝ)))) ≤ (P.n₀ + 1) * (Mc * 2) * A * q * L ^ (-(N : ℝ)) := by
    calc _ = (P.n₀ + 1) * (Mc * 2) * A * q * (Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * L * Real.exp (-(c₃ * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left hEs' _) _) _) _).trans (le_of_eq ?_)
  ring

end refine

end Steps
end IsingCompleteness
