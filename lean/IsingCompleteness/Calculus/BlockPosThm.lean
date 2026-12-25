-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockStates

/-!
# Positivity and norms of blocks on states
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The constants for all numbers of clusters. -/
noncomputable def sumC (f : ℕ → ℝ) (n₁ : ℕ) : ℝ := ∑ n ∈ Finset.range (n₁ + 1), f n

theorem le_sumC {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {n n₁ : ℕ} (hn : n ≤ n₁) : f n ≤ sumC f n₁ :=
  Finset.single_le_sum (f := f) (fun n _ => hf n) (Finset.mem_range.2 (by omega))

theorem sumC_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (n₁ : ℕ) : 0 ≤ sumC f n₁ := Finset.sum_nonneg fun n _ => hf n

/-- The common part of `blk_nonneg` and `blk_norm`: the error of the box is at most `C A q L^{-δ/2}`, or the state is exponentially small. -/
theorem box_err (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (A q : ℝ) (v : T.Fam (Idx.pts W n)),
    0 ≤ A → n ≤ n₁ → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v → 0 ≤ q ∧
      ((∃ r ε : ℝ, 0 < r ∧ 0 ≤ ε ∧ (∀ a a' : Fin n → Par, ‖a‖ ≤ r → ‖a'‖ ≤ r → ‖motS (fun w => motT T n L (z w)) (-a') (motS (fun w => motT T n L (z w)) a v) - motS (fun w => motT T n L (z w)) (a - a') v‖ ≤ ε) ∧
        boxE (radB P K) K n A (L ^ P.δ) r ε q ≤ C * A * q * L ^ (-(P.δ / 2))) ∨ massC (radB P K) K n * A * (L ^ P.δ) ^ (5 * n) * ‖v‖ ≤ C * A * q * L ^ (-(P.δ / 2))) := by
  have hY := Y_pos P
  have hδ := P.δ_pos
  have hY₀ : T.m ≤ 21 / 20 * P.Y := by rw [← hm]; linarith [P.Y_large, P.m_pos]
  intro c hc
  obtain ⟨C, L₁, hC, hdef⟩ := defect_state Em hIn hω (21 / 20 * P.Y) hY₀ P.ε₀ P.ε₀_pos n₁ c hc
  obtain ⟨C₂, hC₂, hexp⟩ := exp_exp_bdd (5 * n₁ + 1) 0 c hc
  set Cb := sumC (fun n => boxC (radB P K) K n) n₁ with hCb
  set Cm := sumC (fun n => massC (radB P K) K n) n₁ with hCm
  have hCb0 : 0 ≤ Cb := sumC_nonneg (fun n => boxC_nonneg _ K n) _
  have hCm0 : 0 ≤ Cm := sumC_nonneg (fun n => massC_nonneg _ K n) _
  refine ⟨Cb * (2 * C + 1) + Cm * C₂, max L₁ 1, by positivity, le_max_right _ _, fun L hL W n z A q v hA hn hv => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  refine ⟨hq, ?_⟩
  have hlam : ∀ k : ℕ, (L ^ P.δ) ^ k = L ^ (P.δ * k) := fun k => (Real.rpow_mul_natCast hL0.le _ _).symm
  by_cases hnm : (n : ℝ) * P.m ≤ 21 / 20 * P.Y
  · left
    have hdn := delta_n P hnm
    set r := L ^ ((5 * n + 2) * P.δ) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos hL0 _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hrb : r ≤ L ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
    set ε := C * q * (L ^ (-(3 / 2000) : ℝ) * r ^ 2 + L ^ (-1 : ℝ)) with hε
    have hε0 : 0 ≤ ε := by positivity
    refine ⟨r, ε, hr0, hε0, fun a a' ha ha' => ?_, ?_⟩
    · have h1 := hdef L ((le_max_left _ _).trans hL) W n z q v hn hv (-a') a (by rw [norm_neg]; exact ha'.trans hrb) (ha.trans hrb)
      rw [show -a' + a = a - a' by abel, norm_neg] at h1
      refine h1.trans ?_
      rw [hε]
      have h2 : max ‖a'‖ ‖a‖ ≤ r := max_le ha' ha
      have h3 : 0 ≤ max ‖a'‖ ‖a‖ := (norm_nonneg _).trans (le_max_left _ _)
      gcongr
    · unfold boxE
      have hb : boxC (radB P K) K n ≤ Cb := le_sumC (fun n => boxC_nonneg _ K n) hn
      have e1 : (L ^ P.δ) ^ (5 * n) * (L ^ (-(3 / 2000) : ℝ) * r ^ 2) ≤ L ^ (-(P.δ / 2)) := by
        rw [hlam, hr, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
        push_cast; nlinarith
      have e2 : (L ^ P.δ) ^ (5 * n) * L ^ (-1 : ℝ) ≤ L ^ (-(P.δ / 2)) := by
        rw [hlam, ← Real.rpow_add hL0]
        refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
        push_cast; nlinarith [delta_le P]
      have e3 : (L ^ P.δ) ^ (5 * n) * (L ^ P.δ / r) ≤ L ^ (-(P.δ / 2)) := by
        rw [hlam, hr, ← Real.rpow_sub hL0, ← Real.rpow_add hL0]
        refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
        push_cast; nlinarith
      set lp := (L ^ P.δ) ^ (5 * n) with hlp
      have hlp0 : 0 ≤ lp := by positivity
      set D := L ^ (-(P.δ / 2)) with hD
      have hD0 : 0 ≤ D := Real.rpow_nonneg hL0.le _
      calc boxC (radB P K) K n * A * lp * (ε + L ^ P.δ / r * q) ≤ Cb * A * lp * (ε + L ^ P.δ / r * q) := by gcongr
        _ = Cb * A * q * (C * (lp * (L ^ (-(3 / 2000) : ℝ) * r ^ 2)) + C * (lp * L ^ (-1 : ℝ)) + lp * (L ^ P.δ / r)) := by rw [hε]; ring
        _ ≤ Cb * A * q * (C * D + C * D + D) := by gcongr
        _ = Cb * (2 * C + 1) * (A * q * D) := by ring
        _ ≤ (Cb * (2 * C + 1) + Cm * C₂) * (A * q * D) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
        _ = _ := by ring
  · right
    have h1 := degenerate Em hc.le hL0.le hv (by rw [← hm]; exact not_le.1 hnm)
    have h2 := hexp L hL1
    rw [zero_mul, Real.exp_zero, one_mul] at h2
    have hmn : massC (radB P K) K n ≤ Cm := le_sumC (fun n => massC_nonneg _ K n) hn
    have e1 : (L ^ P.δ) ^ (5 * n) * L ^ (-((5 * n₁ + 1 : ℕ) : ℝ)) ≤ L ^ (-(P.δ / 2)) := by
      rw [hlam, ← Real.rpow_add hL0]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have h3 : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
      have h4 := delta_le P
      have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith
    set lp := (L ^ P.δ) ^ (5 * n) with hlp
    have hlp0 : 0 ≤ lp := by positivity
    set D := L ^ (-(P.δ / 2)) with hD
    have hD0 : 0 ≤ D := Real.rpow_nonneg hL0.le _
    calc massC (radB P K) K n * A * lp * ‖v‖ ≤ Cm * A * lp * (q * (C₂ * L ^ (-((5 * n₁ + 1 : ℕ) : ℝ)))) := by
          have h6 : ‖v‖ ≤ q * (C₂ * L ^ (-((5 * n₁ + 1 : ℕ) : ℝ))) := h1.trans (mul_le_mul_of_nonneg_left h2 hq)
          gcongr
      _ = Cm * A * q * C₂ * (lp * L ^ (-((5 * n₁ + 1 : ℕ) : ℝ))) := by ring
      _ ≤ Cm * A * q * C₂ * D := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = Cm * C₂ * (A * q * D) := by ring
      _ ≤ (Cb * (2 * C + 1) + Cm * C₂) * (A * q * D) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      _ = _ := by ring

theorem motT_eq {W W' : Type} {n : ℕ} (L : ℝ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (w : W) (w' : W') (h : z w = z' w') : motT T n L (z w) = motT T n L (z' w') := by rw [h]

/-- **Positivity.** -/
theorem blk_nonneg_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (F : W → W → (Fin n → Pt) → ℂ) (A q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ →
    IsBlk P K L A z z F → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v → (∀ l (X : Finset W) (a : W → ℂ), 0 ≤ (∑ w ∈ X, ∑ w' ∈ X, star (a w') * F w w' l * a w).re) → -(C * A * q ^ 2 * L ^ (-(P.δ / 2))) ≤ (⟪v, blkOp T z L F v⟫_ℂ).re := by
  intro c hc
  obtain ⟨C, L₀, hC, hL₀, h⟩ := box_err Em hIn hω hm K n₁ c hc
  refine ⟨C, L₀, fun L hL W n z F A q v hn hF hv hpos => ?_⟩
  obtain ⟨hq, h1⟩ := h L hL W n z A q v hF.amp hn hv
  have hM := hF.mat
  have hvn : ‖toSq v‖ ≤ q := hv.norm
  rw [hM.blkOp_eq T L v]
  change _ ≤ (⟪toSq v, opS (fun w => motT T n L (z w)) F (toSq v)⟫_ℂ).re
  have hL0 : 0 < L := by linarith
  rcases h1 with ⟨r, ε, hr, hε, hd, hb⟩ | h1
  · have h2 := hM.opS_nonneg (U := fun w => motT T n L (z w)) (motT_eq L z z) hr (toSq v) hε hd hpos
    refine le_trans (neg_le_neg ?_) h2
    have h3 : boxE (radB P K) K n A (L ^ P.δ) r ε ‖toSq v‖ ≤ boxE (radB P K) K n A (L ^ P.δ) r ε q := by
      have g1 := boxC_nonneg (radB P K) K n
      have g2 := hF.amp
      have g3 := hM.lam_pos
      unfold boxE; gcongr
    calc ‖toSq v‖ * boxE (radB P K) K n A (L ^ P.δ) r ε ‖toSq v‖ ≤ q * (C * A * q * L ^ (-(P.δ / 2))) := mul_le_mul hvn (h3.trans hb) (hM.boxE_nonneg hr hε (norm_nonneg _)) hq
      _ = _ := by ring
  · have h2 := hM.opS_norm (fun w => motT T n L (z w)) (toSq v)
    have h3 : |(⟪toSq v, opS (fun w => motT T n L (z w)) F (toSq v)⟫_ℂ).re| ≤ q * (C * A * q * L ^ (-(P.δ / 2))) :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul hvn (h2.trans h1) (norm_nonneg _) hq))
    have h4 := (abs_le.1 h3).1
    refine le_trans (le_of_eq ?_) h4
    ring

/-- **Norms on states.** -/
theorem blk_norm_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (A q s : ℝ)
    (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v → 0 ≤ s →
      (∀ l (X : Finset W) (X' : Finset W') (a : W → ℂ), ∑ w' ∈ X', ‖∑ w ∈ X, F w w' l * a w‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ‖a w‖ ^ 2) → ‖blkOp T z L F v‖ ≤ (s + C * A * L ^ (-(P.δ / 4))) * q := by
  intro c hc
  obtain ⟨C, L₀, hC, hL₀, h⟩ := box_err Em hIn hω hm K n₁ c hc
  refine ⟨C, L₀, hC, hL₀, fun L hL W W' n z z' F A q s v hn hF hv hs hF2 => ?_⟩
  obtain ⟨hq, h1⟩ := h L hL W n z A q v hF.amp hn hv
  have hM := hF.mat
  have hvn : ‖toSq v‖ ≤ q := hv.norm
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hL0 : 0 < L := by linarith
  have hδ := P.δ_pos
  have hA := hF.amp
  have h0 : L ^ (-(P.δ / 2)) ≤ L ^ (-(P.δ / 4)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h0' : C * A * q * L ^ (-(P.δ / 2)) ≤ C * A * q * L ^ (-(P.δ / 4)) := by gcongr
  rw [hM.blkOp_eq T L v]
  change ‖opS (fun w => motT T n L (z w)) F (toSq v)‖ ≤ _
  rcases h1 with ⟨r, ε, hr, hε, hd, hb⟩ | h1
  · have h2 := hM.opS_le (U := fun w => motT T n L (z w)) (U' := fun w => motT T n L (z' w)) (motT_eq L z z') hr (toSq v) hε hd hs hF2
    have h3 : boxE (radB P K) K n A (L ^ P.δ) r ε ‖toSq v‖ ≤ boxE (radB P K) K n A (L ^ P.δ) r ε q := by
      have g1 := boxC_nonneg (radB P K) K n
      have g3 := hM.lam_pos
      unfold boxE; gcongr
    have h4 := mul_le_mul_of_nonneg_left hvn hs
    calc _ ≤ s * q + C * A * q * L ^ (-(P.δ / 4)) := h2.trans (add_le_add h4 ((h3.trans hb).trans h0'))
      _ = _ := by ring
  · have h2 := hM.opS_norm (fun w => motT T n L (z w)) (toSq v)
    have h3 : 0 ≤ s * q := mul_nonneg hs hq
    calc _ ≤ C * A * q * L ^ (-(P.δ / 4)) := h2.trans (h1.trans h0')
      _ ≤ s * q + C * A * q * L ^ (-(P.δ / 4)) := by linarith
      _ = _ := by ring

end

end Blk

end IsingCompleteness
