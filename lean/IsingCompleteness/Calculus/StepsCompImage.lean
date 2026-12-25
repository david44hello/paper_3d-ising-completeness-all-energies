-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsCompFrame
public import IsingCompleteness.Calculus.StepsCompMat

/-!
# The images of the parts under the block of a symbol

They are occupied, they vanish for names that do not use every factor, and blocks of symbols with disjoint supports have disjoint supports.
-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps LimB

section image
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {I J J' : Idx} {n : ℕ}
  {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {𝒩'' : ∀ z : J'.W, Finset (J'.ι z × 𝒯.Z)}

/-- Weaker bounds for a state. -/
theorem stateC_mono {I : Idx} {c c' L Y Y' q q' : ℝ} {B B' : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (hL : 0 ≤ L) (hc : c' ≤ c) (hY : Y ≤ Y') (hq : q ≤ q') (hB : ∀ w, B w ⊆ B' w) : IsState Em c' L Y' q' B' v := by
  have hq0 := state_nonneg Em h
  have hX : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
  have he : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) :=
    mul_le_mul hq (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc hX))) (Real.exp_pos _).le (hq0.trans hq)
  obtain ⟨u, hu, hvu⟩ := h.energy
  have ht : ∀ w, tl Em (B' w) (v w) ^ 2 ≤ tl Em (B w) (v w) ^ 2 := fun w => pow_le_pow_left₀ (tl_nonneg Em _ _) (tl_mono Em (hB w) _) 2
  have hs : Summable fun w => tl Em (B' w) (v w) ^ 2 := Summable.of_nonneg_of_le (fun w => sq_nonneg _) ht h.summable
  refine ⟨h.occupied, ⟨u, fun w => energiesIn_mono (Set.Iic_subset_Iic.2 hY) (hu w), hvu.trans he⟩, h.norm.trans hq, hs, ?_⟩
  exact (hs.tsum_le_tsum ht h.summable).trans (h.tail.trans (pow_le_pow_left₀ (by positivity) he 2))

/-- The image of occupied vectors is occupied. -/
theorem blk_occ {K : ℕ → ℝ} {L A : ℝ} {W W' : Type} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (hL : 1 ≤ L) (hF : IsBlk P K L A z z' F) (x : lp (fun _ : W => T.HH (Fin n)) 2) (hx : ∀ w, T.Occupied (x w))
    (y : lp (fun _ : W' => T.HH (Fin n)) 2) (hy : y = blkOp T z L F x) (w' : W') : T.Occupied (y w') := by
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K n
  obtain ⟨h1, h2, -⟩ := (hC L hL W W' n z z' F A le_rfl hF).2 x w'
  have h3 : HasSum (fun w => T.quant (z w) L (F w w') (x w)) (y w') := by
    have h4 := h1.hasSum
    rw [← h2] at h4
    rw [hy]; exact h4
  refine (T.occ.hasSum h3).unique (HasSum.congr_fun h3 fun w => ?_)
  change T.occ (T.quant (z w) L (F w w') (x w)) = _
  rw [quant_comm T (hF.smooth w w') (hF.mat.compact w w') (z w) L T.occ (fun a y => occ_expoN (z w) L a y), show T.occ (x w) = x w from hx w]

/-- The images under blocks of symbols vanish for names that do not use every factor. -/
theorem blk_full {K K' : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) (hF : IsBlk P K' L A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (blkF 𝒟 L Ψ)) (x : lp (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2)
    (y : lp (fun _ : NIx 𝒯 𝒩' n => T.HH (Fin n)) 2) (hy : y = blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) x) (w' : NIx 𝒯 𝒩' n) (hs : ¬ Function.Surjective w'.2.fac) : y w' = 0 := by
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' n
  obtain ⟨-, h1, -⟩ := (hC L hL _ _ n _ _ _ A le_rfl hF).2 x w'
  have h2 : ∀ w : NIx 𝒯 𝒩 n, blkF 𝒟 L Ψ w w' = fun _ => 0 := fun w => by
    funext l
    by_cases hi : ids w.2 = ids w'.2
    · rw [blkF_eq_blk 𝒟 hi, Steps.blk_eq]
      have h3 : Ψ w.1 w'.1 n w.2.fac w'.2.fac (cfg L (nbase w) l) = 0 := by
        by_contra h0
        exact hs (hΨ.occupied _ _ _ _ _ _ h0).2
      rw [h3, mul_zero]
    · rw [blkF_eq_zero 𝒟 hi]
  rw [hy]
  refine h1.trans ((tsum_congr fun w => ?_).trans tsum_zero)
  rw [h2 w, quant_zero]; rfl

theorem regC_eq {Ψ : Sym I J} {L r : ℝ} {X : Set Plane} (w : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (h : blkF 𝒟 L Ψ w y ≠ 0) : pReg w.2 r X = pReg y.2 r X := by
  have hi : ids w.2 = ids y.2 := by
    by_contra hc; exact h (blkF_eq_zero 𝒟 hc)
  unfold pReg
  rw [cell_of_ids hi]

theorem eps_le : 𝒟.ε₁ ≤ P.ε₀ := by
  have h1 := 𝒟.small
  have h2 := 𝒟.ε₁_pos
  have h3 : 0 < 𝒟.κ * (1 + 1 / P.m) := by have := P.m_pos; have := 𝒟.κ_pos; positivity
  linarith

theorem regC_pt {L r d s : ℝ} (hr : 0 ≤ r) (X : Set Plane) (hfit : 𝒯.Fits (𝒟.ε₁ * L) d) (hs : 𝒟.ε₁ * L ≤ s) (w : NIx 𝒯 𝒩 n) : pReg w.2 r X ⊆ ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) s w := fun x hx => by
  have h1 : dist x.2 (nbase w x.1) ≤ 𝒟.ε₁ * L := hfit.small (w.2.1 x.1).2 (pReg_sub w.2 hr X hx)
  exact h1.trans hs

/-- The position depends continuously on the values of the generators. -/
theorem cfg_continuousAt (L : ℝ) (z : Fin n → Plane) {l : Fin n → Pt} (h : ∀ i, (l i).1 ≠ 0) : ContinuousAt (cfg L z) l := by
  refine continuousAt_pi.2 fun i => ?_
  have h1 : ContinuousAt (fun l : Fin n → Pt => (l i).1) l := (show Continuous fun l : Fin n → Pt => (l i).1 by fun_prop).continuousAt
  have h2 : ContinuousAt (fun l : Fin n → Pt => (l i).2.1) l := (show Continuous fun l : Fin n → Pt => (l i).2.1 by fun_prop).continuousAt
  have h3 : ContinuousAt (fun l : Fin n → Pt => (l i).2.2) l := (show Continuous fun l : Fin n → Pt => (l i).2.2 by fun_prop).continuousAt
  exact h1.prodMk (h2.prodMk (continuousAt_const.add ((continuousAt_const.div h1 (h i)).smul h3)))

/-- **Symbols with disjoint supports have blocks with disjoint supports.** -/
theorem blkF_disjoint {L : ℝ} {Ψ : Sym I J} {Φ : Sym J J'} (h : Sym.Disjoint P Φ Ψ) (w : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (x : NIx 𝒯 𝒩'' n) (l : Fin n → Pt) :
    (∀ᶠ l' in nhds l, blkF 𝒟 L Φ y x l' = 0) ∨ ∀ᶠ l' in nhds l, blkF 𝒟 L Ψ w y l' = 0 := by
  by_cases h1 : ids w.2 = ids y.2
  swap
  · exact Or.inr (Eventually.of_forall fun l' => by rw [blkF_eq_zero 𝒟 h1])
  by_cases h2 : ids y.2 = ids x.2
  swap
  · exact Or.inl (Eventually.of_forall fun l' => by rw [blkF_eq_zero 𝒟 h2])
  rw [blkF_eq_blk 𝒟 h1, blkF_eq_blk 𝒟 h2]
  have hb : nbase y = nbase w := (base_of_ids h1).symm
  rw [hb]
  by_cases hr : Room P.m P.Y (1 / 6) l
  swap
  · exact Or.inr (blk_eventually_zero 𝒟 n L _ _ hr)
  have hcont : Tendsto (cfg L (nbase w)) (nhds l) (nhds (cfg L (nbase w) l)) := cfg_continuousAt L _ fun i => ((half_pos P.m_pos).trans (Room.pos P.m_pos (by norm_num) hr i)).ne'
  rcases h w.1 y.1 x.1 n w.2.fac y.2.fac x.2.fac (cfg L (nbase w) l) ((room_cfg n).2 hr) with h3 | h3
  · refine Or.inl ((hcont.eventually h3).mono fun l' hl' => ?_)
    rw [Steps.blk_eq, hl', mul_zero]
  · refine Or.inr ((hcont.eventually h3).mono fun l' hl' => ?_)
    rw [Steps.blk_eq, hl', mul_zero]

end image

end IsingCompleteness.StepsComp
