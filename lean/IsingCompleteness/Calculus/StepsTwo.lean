-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoEnds

/-!
# Two cuttings give the same operator
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

set_option maxHeartbeats 1600000 in
/-- **Two cuttings give the same operator** on states that live on the cells of both. `L ≤ L'` are the scales of the two operators; the parameters and the cutoffs may differ too. The constant `C₁ P` of every calculus depends on its own parameters only. If the cutoffs of the energy are the same, the energies of
the state may go up to the end of the cutoff. The reason: a small motion of a cell acts on the clusters in it separately, and a symbol does not distinguish points at distance at most `ε₀ L'` with the same labels from their sum. -/
theorem opCut_eq (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C₁ : CalcParam → ℝ, (∀ P, 1 ≤ C₁ P) ∧ ∀ (P P' : CalcParam) (_ : P.m = T.m) (_ : P'.m = T.m) (𝒟 : OpData P) (𝒟' : OpData P'), C₁ P * 𝒟.ε₁ ≤ 𝒟.κ → C₁ P' * 𝒟'.ε₁ ≤ 𝒟'.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀,
    ∀ (L' : ℝ) (𝒯 𝒯' : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯' I) (ℳ : Lists 𝒯 J) (ℳ' : Lists 𝒯' J) (Ψ : Sym I J) (A q E : ℝ) (v : T.Fam I), L ≤ L' → L' ≤ 2 * L →
      CutFine 𝒯 𝒟.ε₁ L' L → CutFine 𝒯' 𝒟'.ε₁ L L → Short L 𝒩 → Short L ℳ → Short L 𝒩' → Short L ℳ' → IsSym P K L A Ψ → IsSym P K L' A Ψ → IsSym P' K L A Ψ → Reach 𝒟 𝒯 L' 𝒩 ℳ Ψ → Reach 𝒟' 𝒯' L 𝒩' ℳ' Ψ →
        (E ≤ 41 / 40 * min P.Y P'.Y ∨ 𝒟.φ = 𝒟'.φ ∧ E ≤ 21 / 20 * min P.Y P'.Y) →
          IsState Em c L E q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v → IsState Em c L E q (cellReg 𝒯' 𝒩' (L ^ (1 / 3 : ℝ) / 8)) v →
            ‖opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v - opCut Em 𝒟' 𝒯' L 𝒩' ℳ' Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  classical
  let C₁ : CalcParam → ℝ := fun Q =>
    if hQ : Q.m = T.m then
      let Cr := (Steps.refine_eq Em (P := Q) (P₁ := Q) hIn hω hQ).choose
      let Cc := (Steps.cutoff_change Em hIn hω Q hQ).choose
      max 1 (max (16 * Cr) (max (8 * Q.n₀ * Cr + 8 * Q.Y) (8 * Cc)))
    else 1
  refine ⟨C₁, fun Q => ?_, fun Q Q' hm hm' 𝒟 𝒟' hκ hκ' K c hc N => ?_⟩
  · dsimp only [C₁]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  -- extract the refinement and cutoff-change constants for `Q` and `Q'` as opaque `ℝ` variables
  obtain ⟨Cr, hCr_eq⟩ : ∃ x : ℝ, x = (Steps.refine_eq Em (P := Q) (P₁ := Q) hIn hω hm).choose := ⟨_, rfl⟩
  have hCr := hCr_eq ▸ (Steps.refine_eq Em (P := Q) (P₁ := Q) hIn hω hm).choose_spec
  obtain ⟨Cc, hCc_eq⟩ : ∃ x : ℝ, x = (Steps.cutoff_change Em hIn hω Q hm).choose := ⟨_, rfl⟩
  have hC₁Q : C₁ Q = max 1 (max (16 * Cr) (max (8 * Q.n₀ * Cr + 8 * Q.Y) (8 * Cc))) := by
    dsimp only [C₁]; rw [dite_eq_left hm, ← hCr_eq, ← hCc_eq]
  obtain ⟨Cr', hCr'_eq⟩ : ∃ x : ℝ, x = (Steps.refine_eq Em (P := Q') (P₁ := Q') hIn hω hm').choose := ⟨_, rfl⟩
  have hCr' := hCr'_eq ▸ (Steps.refine_eq Em (P := Q') (P₁ := Q') hIn hω hm').choose_spec
  obtain ⟨Cc', hCc'_eq⟩ : ∃ x : ℝ, x = (Steps.cutoff_change Em hIn hω Q' hm').choose := ⟨_, rfl⟩
  have hCc'1 : 1 ≤ Cc' := (hCc'_eq ▸ (Steps.cutoff_change Em hIn hω Q' hm').choose_spec).1
  have hC₁Q' : C₁ Q' = max 1 (max (16 * Cr') (max (8 * Q'.n₀ * Cr' + 8 * Q'.Y) (8 * Cc'))) := by
    dsimp only [C₁]; rw [dite_eq_left hm', ← hCr'_eq, ← hCc'_eq]
  rw [hC₁Q] at hκ
  rw [hC₁Q'] at hκ'
  clear hC₁Q hC₁Q' hCr_eq hCr'_eq C₁
  have hCr0 : 0 ≤ Cr := zero_le_one.trans hCr.1
  have hCr'0 : 0 ≤ Cr' := zero_le_one.trans hCr'.1
  have hCc'0 : 0 ≤ Cc' := zero_le_one.trans hCc'1
  have hε₁ := 𝒟.ε₁_pos
  have hε₁' := 𝒟'.ε₁_pos
  have hκ0 := 𝒟.κ_pos
  have hκ0' := 𝒟'.κ_pos
  have hm0 := Q.m_pos
  have hm0' := Q'.m_pos
  set s := min (4 * 𝒟.ε₁) (2 * 𝒟'.ε₁) with hs_def
  set e := 2 * 𝒟.ε₁ with he_def
  set e' := 2 * 𝒟'.ε₁ with he'_def
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hsQ : s ≤ Q.ε₀ := (min_le_left _ _).trans (by
    have : 0 ≤ 𝒟.κ * (1 + 1 / Q.m) := by positivity
    linarith [𝒟.small])
  have hsQ' : s ≤ Q'.ε₀ := (min_le_right _ _).trans (by
    have : 0 ≤ 𝒟'.κ * (1 + 1 / Q'.m) := by positivity
    linarith [𝒟'.small])
  have he0 : 0 ≤ e := by positivity
  have he0' : 0 ≤ e' := by positivity
  -- verify reach and separation inequalities for `Q`
  have kQ1 : 16 * Cr * 𝒟.ε₁ ≤ 𝒟.κ :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε₁.le).trans hκ
  have kQ2 : (8 * Q.n₀ * Cr + 8 * Q.Y) * 𝒟.ε₁ ≤ 𝒟.κ :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hε₁.le).trans hκ
  have kQ3 : 8 * Cc * 𝒟.ε₁ ≤ 𝒟.κ :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hε₁.le).trans hκ
  have rQ1 : Cr * s ≤ 𝒟.κ / 2 := by
    have : Cr * s ≤ Cr * (4 * 𝒟.ε₁) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCr0
    linarith
  have rQ2 : Q.n₀ * (Cr * s) + 2 * Q.Y * e ≤ 𝒟.κ / 2 := by
    have l1 : Q.n₀ * (Cr * s) ≤ Q.n₀ * (Cr * (4 * 𝒟.ε₁)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hCr0) (Nat.cast_nonneg _)
    have l2 : Q.n₀ * (Cr * (4 * 𝒟.ε₁)) + 2 * Q.Y * (2 * 𝒟.ε₁) = ((8 * Q.n₀ * Cr + 8 * Q.Y) * 𝒟.ε₁) / 2 := by ring
    rw [he_def]; linarith
  have rQ3 : 4 * e + 4 * (Cr * s / Q.m) ≤ Q.ε₀ := by
    have l1 : 4 * (Cr * s / Q.m) ≤ 𝒟.κ / Q.m := by
      have : 4 * (Cr * s) ≤ 16 * Cr * 𝒟.ε₁ := by
        have := mul_le_mul_of_nonneg_left (min_le_left (4 * 𝒟.ε₁) (2 * 𝒟'.ε₁)) (show 0 ≤ 4 * Cr by linarith)
        linarith
      calc 4 * (Cr * s / Q.m) = 4 * (Cr * s) / Q.m := by ring
        _ ≤ 𝒟.κ / Q.m := div_le_div_of_nonneg_right (this.trans kQ1) hm0.le
    have l2 := 𝒟.small
    have l3 : 𝒟.κ * (1 + 1 / Q.m) = 𝒟.κ + 𝒟.κ / Q.m := by ring
    rw [l3] at l2
    have l4 : 0 < 𝒟.κ / Q.m := div_pos hκ0 hm0
    rw [he_def]; linarith
  have rQc : Cc * (4 * 𝒟.ε₁) ≤ 𝒟.κ / 2 := by linarith
  -- verify reach and separation inequalities for `Q'`
  have kQ1' : 16 * Cr' * 𝒟'.ε₁ ≤ 𝒟'.κ :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε₁'.le).trans hκ'
  have kQ2' : (8 * Q'.n₀ * Cr' + 8 * Q'.Y) * 𝒟'.ε₁ ≤ 𝒟'.κ :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hε₁'.le).trans hκ'
  have kQ3' : 8 * Cc' * 𝒟'.ε₁ ≤ 𝒟'.κ :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hε₁'.le).trans hκ'
  have rQ1' : Cr' * s ≤ 𝒟'.κ / 2 := by
    have : Cr' * s ≤ Cr' * (2 * 𝒟'.ε₁) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCr'0
    have : 0 ≤ Cr' * 𝒟'.ε₁ := by positivity
    linarith
  have rQ2' : Q'.n₀ * (Cr' * s) + 2 * Q'.Y * e' ≤ 𝒟'.κ / 2 := by
    have l1 : Q'.n₀ * (Cr' * s) ≤ Q'.n₀ * (Cr' * (2 * 𝒟'.ε₁)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hCr'0) (Nat.cast_nonneg _)
    have l2 : 0 ≤ (Q'.n₀ : ℝ) * Cr' * 𝒟'.ε₁ := by positivity
    have l3 : Q'.n₀ * (Cr' * (2 * 𝒟'.ε₁)) + 2 * Q'.Y * (2 * 𝒟'.ε₁) ≤ ((8 * Q'.n₀ * Cr' + 8 * Q'.Y) * 𝒟'.ε₁) / 2 := by linarith
    rw [he'_def]; linarith
  have rQ3' : 4 * e' + 4 * (Cr' * s / Q'.m) ≤ Q'.ε₀ := by
    have l1 : 4 * (Cr' * s / Q'.m) ≤ 𝒟'.κ / Q'.m := by
      have : 4 * (Cr' * s) ≤ 16 * Cr' * 𝒟'.ε₁ := by
        have m1 := mul_le_mul_of_nonneg_left (min_le_right (4 * 𝒟.ε₁) (2 * 𝒟'.ε₁)) (show 0 ≤ 4 * Cr' by linarith)
        have m2 : 0 ≤ Cr' * 𝒟'.ε₁ := by positivity
        linarith
      calc 4 * (Cr' * s / Q'.m) = 4 * (Cr' * s) / Q'.m := by ring
        _ ≤ 𝒟'.κ / Q'.m := div_le_div_of_nonneg_right (this.trans kQ1') hm0'.le
    have l2 := 𝒟'.small
    have l3 : 𝒟'.κ * (1 + 1 / Q'.m) = 𝒟'.κ + 𝒟'.κ / Q'.m := by ring
    rw [l3] at l2
    have l4 : 0 < 𝒟'.κ / Q'.m := div_pos hκ0' hm0'
    rw [he'_def]; linarith
  have rQc' : Cc' * (2 * 𝒟'.ε₁) ≤ 𝒟'.κ / 2 := by
    have : 0 ≤ Cc' * 𝒟'.ε₁ := by positivity
    linarith
  -- instantiate the scale-uniform bounds
  set P₀ := Steps.minParam Q Q' (hm.trans hm'.symm) with hP₀
  obtain ⟨A₁, L_cut, _, _, hcutF⟩ := Steps.exists_ends_cut (T := T) hm hm' 𝒟 𝒟'
  obtain ⟨C_refL, L_refL, hrefL⟩ := hCr.2 𝒟 𝒟 rfl rfl rfl K s e hs0 hsQ he0 rQ1 rQ2 rQ3 A₁ (c / 2) (by positivity) N
  obtain ⟨C_refR, L_refR, hrefR⟩ := hCr'.2 𝒟' 𝒟' rfl rfl rfl K s e' hs0 hsQ' he0' rQ1' rQ2' rQ3' A₁ (c / 2) (by positivity) N
  obtain ⟨C_fine, L_fine, hfine⟩ := Steps.fineOp_eq Em hIn hω hm hm' 𝒟 𝒟' hCc_eq hCc'_eq rQc rQc' K (c := c / 2) (by positivity) N
  obtain ⟨L_ev, hLev⟩ := eventually_atTop.1
    ((Steps.com_fSt Em hIn hω P₀.n₀ 𝒟.ε₁ hε₁.le hc).and
    ((Steps.ev_comTgt 𝒟.ε₁ 𝒟'.ε₁).and
    ((Steps.frame_fine Em hIn hω Q.n₀ s 1).and
    ((Steps.frame_fine Em hIn hω Q'.n₀ s 1).and
    (Steps.frame_fine Em hIn hω (max Q.n₀ Q'.n₀) s 1)))))
  refine ⟨C_refL + C_fine + C_refR, max (max L_cut L_ev) (max L_refL (max L_refR L_fine)),
    fun L hL L' 𝒯 𝒯' I J 𝒩 𝒩' ℳ ℳ' Ψ A q E v hLL hLL' hfit hfit' hc𝒩 hcℳ hc𝒩' hcℳ' hΨL hΨL' hΨ'L hreach hreach' hE hv hv' => ?_⟩
  have hL_cut : L_cut ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL_ev : L_ev ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL_refL : L_refL ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_refR : L_refR ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL_fine : L_fine ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  obtain ⟨hfst_ev, ⟨hL1, hcov_tgt⟩, hfrQ, hfrQ', hfrM⟩ := hLev L hL_ev
  have hL0 : 0 < L := by linarith
  -- lift `E` to the canonical energy bound `E₁`
  obtain ⟨E₁, hEE₁, hE₁_case, hE₁_le⟩ : ∃ E₁ : ℝ, E ≤ E₁ ∧
      (E₁ = 41 / 40 * P₀.Y ∨ 𝒟.φ = 𝒟'.φ ∧ E₁ = 21 / 20 * P₀.Y) ∧ E₁ ≤ 21 / 20 * P₀.Y := by
    have hY0 : 0 < P₀.Y := lt_min (Steps.Y_pos Q) (Steps.Y_pos Q')
    rcases hE with h1 | ⟨hφ, h2⟩
    · exact ⟨41 / 40 * P₀.Y, h1, Or.inl rfl, by linarith⟩
    · exact ⟨21 / 20 * P₀.Y, h2, Or.inr ⟨hφ, rfl⟩, le_rfl⟩
  have hE₁_n₀ : E₁ < (P₀.n₀ + 1) * T.m := by
    have := Steps.n₀_bound P₀
    have h₀m : P₀.m = T.m := hm
    rw [h₀m] at this
    exact hE₁_le.trans_lt this
  have hv₁ : IsState Em c L E₁ q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v :=
    Steps.tw_state_mono Em hv hL0.le le_rfl hEE₁ le_rfl fun _ => subset_rfl
  have hv₁' : IsState Em c L E₁ q (cellReg 𝒯' 𝒩' (L ^ (1 / 3 : ℝ) / 8)) v :=
    Steps.tw_state_mono Em hv' hL0.le le_rfl hEE₁ le_rfl fun _ => subset_rfl
  -- common pieces cutting, lists, frames, and `FSt`
  set 𝒯₁ := Steps.comCut 𝒯 𝒯'
  set 𝒩₁ := Steps.comSrc 𝒯 𝒯' 𝒩 𝒩'
  set ℳ₂ := Steps.comTgt 𝒯 𝒯' ℳ ℳ'
  have hfit₁ : CutFine 𝒯₁ s L L := Steps.comCut_fits hL0.le hLL' hε₁.le hfit hfit'
  have hc𝒩₁ : ∀ w, ((𝒩₁ w).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)) := Steps.card_comSrc hc𝒩 hc𝒩'
  obtain ⟨htgtL, htgtR, htgt_card⟩ := Steps.exists_comTgt hL1 hLL hLL' hε₁.le hε₁'.le hfit hfit' ℳ ℳ' hcℳ hcℳ'
  have hcℳ₂ : ∀ z, ((ℳ₂ z).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)) := fun z => by
    calc ((ℳ₂ z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) * Real.exp (L ^ (1 / 40 : ℝ)) :=
          (htgt_card z).trans (mul_le_mul_of_nonneg_right hcov_tgt (Real.exp_pos _).le)
      _ = Real.exp (2 * L ^ (1 / 40 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hc𝒩₁' : ∀ w, ((𝒩₁ w).card : ℝ) ≤ 1 * Real.exp (2 * L ^ (1 / 40 : ℝ)) := fun w => by rw [one_mul]; exact hc𝒩₁ w
  have hcℳ₂' : ∀ z, ((ℳ₂ z).card : ℝ) ≤ 1 * Real.exp (2 * L ^ (1 / 40 : ℝ)) := fun z => by rw [one_mul]; exact hcℳ₂ z
  have hb₁ : Steps.FrameB Em Q.n₀ 𝒩₁ := hfrQ 𝒯₁ I 𝒩₁ hfit₁ hc𝒩₁'
  have hb₂ : Steps.FrameB Em Q.n₀ ℳ₂ := hfrQ 𝒯₁ J ℳ₂ hfit₁ hcℳ₂'
  have hb₁' : Steps.FrameB Em Q'.n₀ 𝒩₁ := hfrQ' 𝒯₁ I 𝒩₁ hfit₁ hc𝒩₁'
  have hb₂' : Steps.FrameB Em Q'.n₀ ℳ₂ := hfrQ' 𝒯₁ J ℳ₂ hfit₁ hcℳ₂'
  have hb₂m : Steps.FrameB Em (max Q.n₀ Q'.n₀) ℳ₂ := hfrM 𝒯₁ J ℳ₂ hfit₁ hcℳ₂'
  obtain ⟨u, hu, hfst⟩ := hfst_ev L' 𝒯 𝒯' I 𝒩 𝒩' E₁ q v hLL hLL' hfit hc𝒩 hE₁_n₀ hv₁ hv₁'
  obtain ⟨F, b', hClF, hb'0, hb'₀, _, hendsF⟩ := hcutF L hL_cut E₁ hE₁_case
  -- apply `refine_eq` on `𝒯`, `fineOp_eq` on `𝒯₁`, and `refine_eq` on `𝒯'`
  have bL := hrefL L hL_refL L' 𝒯 𝒯₁ Steps.comL I J 𝒩 𝒩₁ ℳ ℳ₂ Ψ A q b' F v u hb₁ hb₂ hLL hLL' hfit hfit₁
    (Steps.comL_refines 𝒯 𝒯') (fun d => (Steps.comL_dist hfit d).trans (le_of_eq (by rw [he_def]; ring)))
    hc𝒩 hcℳ hc𝒩₁ (fun w i d hid => (Steps.mem_comSrc.1 hid).1) (fun _ z t d htd _ => htgtL z t d htd)
    hΨL hΨL' hreach hfst hClF (hb'₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) hb'0
    fun w hw => (hendsF (I.ι w) hw (u w) (hu w).1 (hu w).2).1
  have bM := hfine L hL_fine 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A q E₁ v u hb₁ hb₂ hb₁' hb₂' hb₂m hfit₁ hc𝒩₁ hcℳ₂ hΨL hΨ'L hE₁_case hu hfst
  have bR := hrefR L hL_refR L 𝒯' 𝒯₁ Steps.comR I J 𝒩' 𝒩₁ ℳ' ℳ₂ Ψ A q b' F v u hb₁' hb₂' le_rfl (by linarith) hfit' hfit₁
    (Steps.comR_refines 𝒯 𝒯') (fun d => (Steps.comR_dist hfit' d).trans (le_of_eq (by rw [he'_def]; ring)))
    hc𝒩' hcℳ' hc𝒩₁ (fun w i d hid => (Steps.mem_comSrc.1 hid).2) (fun _ z t d htd _ => htgtR z t d htd)
    hΨ'L hΨ'L hreach' hfst hClF (hb'₀.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) hb'0
    fun w hw => (hendsF (I.ι w) hw (u w) (hu w).1 (hu w).2).2
  have edec : opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v - opCut Em 𝒟' 𝒯' L 𝒩' ℳ' Ψ v =
      (opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v - Steps.fineOp Em 𝒟 hm hb₁ hb₂ L (fun _ => Steps.blkF 𝒟 L Ψ) v) +
      (Steps.fineOp Em 𝒟 hm hb₁ hb₂ L (fun _ => Steps.blkF 𝒟 L Ψ) v - Steps.fineOp Em 𝒟' hm' hb₁' hb₂' L (fun _ => Steps.blkF 𝒟' L Ψ) v) -
      (opCut Em 𝒟' 𝒯' L 𝒩' ℳ' Ψ v - Steps.fineOp Em 𝒟' hm' hb₁' hb₂' L (fun _ => Steps.blkF 𝒟' L Ψ) v) := by abel
  rw [edec]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add bL bM)) bR).trans (le_of_eq ?_))
  ring

end

end IsingCompleteness
