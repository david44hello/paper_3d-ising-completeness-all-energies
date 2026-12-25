-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneSyn

/-!
# The image of a state under the operator of a cutting
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

section states
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {I : Idx}

theorem state_mono {c c' L Y Y' q q' : ℝ} {B B' : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (hL : 0 ≤ L) (hc : c' ≤ c) (hY : Y ≤ Y') (hq : q ≤ q') (hB : ∀ w, B w ⊆ B' w) : IsState Em c' L Y' q' B' v := by
  have hq0 := state_nonneg Em h
  have hX : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
  have he : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) :=
    mul_le_mul hq (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc hX))) (Real.exp_pos _).le (hq0.trans hq)
  obtain ⟨u, hu, hvu⟩ := h.energy
  have ht : ∀ w, tl Em (B' w) (v w) ^ 2 ≤ tl Em (B w) (v w) ^ 2 := fun w => pow_le_pow_left₀ (tl_nonneg Em _ _) (tl_mono Em (hB w) _) 2
  have hs : Summable fun w => tl Em (B' w) (v w) ^ 2 := Summable.of_nonneg_of_le (fun w => sq_nonneg _) ht h.summable
  refine ⟨h.occupied, ⟨u, fun w => energiesIn_mono (Set.Iic_subset_Iic.2 hY) (hu w), hvu.trans he⟩, h.norm.trans hq, hs, ?_⟩
  exact (hs.tsum_le_tsum ht h.summable).trans (h.tail.trans (pow_le_pow_left₀ (by positivity) he 2))

end states

section numbers

/-- The margins of the cells. -/
theorem ev_margin : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 1 ≤ Real.log L ∧ 0 ≤ stp L ∧ L ^ (1 / 4 : ℝ) = 16 * stp L ∧ 1600 * stp L ≤ L ^ (1 / 3 : ℝ) := by
  filter_upwards [ev_dom 100 (1 / 3) (1 / 4) (by norm_num) (by norm_num), eventually_ge_atTop (Real.exp 1)] with L h h1
  have hL := h.1
  have hlog := Real.log_nonneg hL
  have e : L ^ (1 / 4 : ℝ) = 16 * stp L := by unfold stp; ring
  have h2 := h.2
  refine ⟨hL, (Real.le_log_iff_exp_le (by linarith)).2 h1, by unfold stp; positivity, e, ?_⟩
  rw [e] at h2
  linarith

/-- A small enlargement of the energies stays below the end of the cutoff. -/
theorem ev_gain (Y a : ℝ) (hY : 0 < Y) (ha : 41 / 40 < a) : ∀ᶠ L : ℝ in atTop, ∀ Y' : ℝ, Y' ≤ 41 / 40 * Y → (1 + 1 / (8 * Real.log L)) * (gain L * Y') ≤ a * Y ∧ gain L * Y' ≤ a * Y := by
  have h1 : Tendsto (fun L : ℝ => Real.log L) atTop atTop := Real.tendsto_log_atTop
  filter_upwards [h1.eventually_ge_atTop (max 1 (1 / (a - 41 / 40)))] with L h Y' hY'
  have hl : 1 ≤ Real.log L := (le_max_left _ _).trans h
  have hd : 0 < a - 41 / 40 := by linarith
  have h2 : 1 / Real.log L ≤ a - 41 / 40 := by
    rw [div_le_iff₀ (by linarith)]
    have h3 := (le_max_right _ _).trans h
    rw [div_le_iff₀ hd] at h3; linarith
  set t := 1 / Real.log L with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht]; exact (div_le_one (by linarith)).2 hl
  have e1 : 1 / (8 * Real.log L) = t / 8 := by rw [ht]; field_simp
  have e2 : gain L = 1 + t / 16 := by unfold gain; rw [ht]; field_simp
  rw [e1, e2]
  rcases le_total Y' 0 with h0 | h0
  · have h4 : (1 + t / 16) * Y' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
    have h5 : (1 + t / 8) * ((1 + t / 16) * Y') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h4
    have h6 : 0 ≤ a * Y := by nlinarith
    exact ⟨h5.trans h6, h4.trans h6⟩
  · have h4 : (1 + t / 8) * (1 + t / 16) ≤ 1 + t / 4 := by nlinarith
    have h5 : (1 + t / 4) * (41 / 40 * Y) ≤ a * Y := by nlinarith
    have h6 : (1 + t / 8) * ((1 + t / 16) * Y') ≤ a * Y := by
      calc _ = (1 + t / 8) * (1 + t / 16) * Y' := by ring
        _ ≤ (1 + t / 4) * (41 / 40 * Y) := mul_le_mul h4 hY' h0 (by linarith)
        _ ≤ _ := h5
    refine ⟨h6, le_trans ?_ h6⟩
    exact le_mul_of_one_le_left (by positivity) (by linarith)

end numbers

section image
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The operator of a symbol on the parts, for plain families. -/
noncomputable def blkP (L : ℝ) {𝒯 : Cutting} {I J : Idx} (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ : Sym I J) (n : ℕ) : Pl T (NIx 𝒯 𝒩 n) n →L[ℂ] Pl T (NIx 𝒯 𝒩' n) n :=
  blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ)

theorem cutN_apply {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') (hn : n ≤ P.n₀) (L : ℝ) (Ψ : Sym I J) (v : T.Fam I) :
    cutN Em 𝒟 hm h h' hn L Ψ v = synP Em 𝒟 hm h' hn (blkP 𝒟 L 𝒩 𝒩' Ψ n (anaP Em 𝒟 hm h hn v)) := rfl

/-- The images under blocks of symbols vanish for names that do not use every factor. -/
theorem full_blk {K : ℕ → ℝ} {L A : ℝ} {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {Ψ : Sym I J} {n : ℕ} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ)
    (x : Pl T (NIx 𝒯 𝒩 n) n) : full 𝒩' n (blkP 𝒟 L 𝒩 𝒩' Ψ n x) = blkP 𝒟 L 𝒩 𝒩' Ψ n x := by
  classical
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K n
  have hF := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL le_rfl hΨ
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' n
  have hv := (hC L hL _ _ n _ _ _ A le_rfl hF).2 x
  refine lp.ext (funext fun y => ?_)
  rw [full_apply]
  split_ifs with hs
  · rfl
  · obtain ⟨-, h1, -⟩ := hv y
    have h1' : (blkP 𝒟 L 𝒩 𝒩' Ψ n x) y = ∑' w : NIx 𝒯 𝒩 n, T.quant (nbase w) L (blkF 𝒟 L Ψ w y) (x w) := h1
    rw [h1']
    symm
    have h2 : ∀ w : NIx 𝒯 𝒩 n, blkF 𝒟 L Ψ w y = fun _ => 0 := fun w => by
      funext l
      by_cases hi : ids w.2 = ids y.2
      · rw [blkF_eq_blk 𝒟 hi, blk_eq]
        have h3 : Ψ w.1 y.1 n w.2.fac y.2.fac (cfg L (nbase w) l) = 0 := by
          by_contra h0
          exact hs (hΨ.occupied _ _ _ _ _ _ h0).2
        rw [h3, mul_zero]
      · rw [blkF_eq_zero 𝒟 hi]
    simp only [h2, quant_zero]
    simp

theorem reg_eq {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {Ψ : Sym I J} {n : ℕ} {L r : ℝ} {X : Set Plane} (w : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (h : blkF 𝒟 L Ψ w y ≠ 0) :
    pReg w.2 r X = pReg y.2 r X := by
  have hi : ids w.2 = ids y.2 := by
    by_contra hc; exact h (blkF_eq_zero 𝒟 hc)
  unfold pReg
  rw [cell_of_ids hi]

theorem reg_pt {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} {L r d : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (X : Set Plane) (hfit : 𝒯.Fits (𝒟.ε₁ * L) d) (w : NIx 𝒯 𝒩 n) : pReg w.2 r X ⊆ ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (P.ε₀ * L) w := fun x hx => by
  have h1 : dist x.2 (nbase w x.1) ≤ 𝒟.ε₁ * L := hfit.small (w.2.1 x.1).2 (pReg_sub w.2 hr X hx)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hL)
  have h2 := 𝒟.small
  have h3 := 𝒟.κ_pos
  have h4 := 𝒟.ε₁_pos
  have h5 : 0 < 𝒟.κ * (1 + 1 / P.m) := by have := P.m_pos; positivity
  linarith

/-- Exponentially small numbers are negligible, also with a power as a factor. -/
theorem ev_negl (c : ℝ) (hc : 0 < c) (N : ℕ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (1 / 50 : ℝ) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(N : ℝ)) := by
  filter_upwards [ev_dom ((N + 1) / c) (1 / 20) 0 le_rfl (by norm_num)] with L h
  have hL := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  refine ⟨hL, ?_⟩
  have h1 : (N + 1) * Real.log L ≤ c * L ^ (1 / 20 : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left h.2 hc.le
    rw [Real.rpow_zero] at h2
    have e : c * ((N + 1) / c * (1 + Real.log L + 1)) = (N + 1) * (1 + Real.log L + 1) := by field_simp
    rw [e] at h2
    refine le_trans ?_ h2
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : L ^ (1 / 50 : ℝ) = Real.exp (Real.log L * (1 / 50)) := Real.rpow_def_of_pos hL0 _
  have e2 : L ^ (-(N : ℝ)) = Real.exp (Real.log L * -(N : ℝ)) := Real.rpow_def_of_pos hL0 _
  rw [e1, e2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith

end image

end StepsOne
end IsingCompleteness
