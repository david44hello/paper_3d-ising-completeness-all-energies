-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoSym
public import IsingCompleteness.Calculus.BlockMerge

/-!
# Two cuttings: groups of clusters that move together

`grp_merge`: the operator in which the clusters of every group of `σ` move together, for the functions of the coarse cutting, is the operator of the functions of the finer cutting. This is `blk_merge`; the functions agree by the condition `merge` for symbols.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

section func
variable {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)} {ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)} {n n' : ℕ}

theorem cutf_one {P : CalcParam} (𝒟 : OpData P) {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ 𝒟.κ / 2) : cutf 𝒟 n l = 1 := by
  have hm := P.m_pos
  have hY := Blk.Y_pos P
  have hE : ∀ i, 7 / 8 * P.m < (l i).1 := fun i => by have := (hl.1 i).1; linarith
  have hle : ∀ i, (l i).1 ≤ 9 / 8 * P.Y := fun i => by
    have h1 : (l i).1 ≤ ∑ i, (l i).1 := Finset.single_le_sum (f := fun i => (l i).1) (fun i _ => (lt_trans (by positivity) (hE i)).le) (Finset.mem_univ i)
    have := hl.2
    linarith
  unfold cutf
  rw [𝒟.χ_one n l hl, one_mul]
  exact Finset.prod_eq_one fun i _ => 𝒟.ρ_one _ (by linarith [hE i]) (by linarith [hle i]) (by linarith [hle i, (hl.1 i).2]) (hk i)

/-- The base points of the pieces are near the base points of the groups. -/
theorem pair_gap {e L' : ℝ} (hbase : ∀ d, 2 * dist (𝒯₁.z d) (𝒯.z (θ d)) ≤ e * L') {σ : Fin n' → Fin n} (x : PIx θ 𝒩 𝒩₁ σ) (i : Fin n') : ‖gap (gbase x) (nbase (pmap x)) i (σ i)‖ ≤ e * L' := by
  refine (gap_norm _ _ _ _).trans ?_
  have h1 : gbase x (σ i) = 𝒯.z (θ (ids x.2.1.2 i)) := congrArg 𝒯.z (x.2.2.ids i)
  rw [h1]
  exact hbase _

/-- **The functions agree** where the cutoffs are one. -/
theorem grp_eq {P P₁ : CalcParam} (𝒟 : OpData P) (𝒟₁ : OpData P₁) (hm₁ : P₁.m = P.m) (hY₁ : P₁.Y = P.Y) {K : ℕ → ℝ} {L L' A e s₁ : ℝ} {Ψ : Sym I J} (hΨ : IsSym P K L A Ψ) (hLL : L ≤ L') (hLL' : L' ≤ 2 * L) (he : 0 ≤ e) (hs₁ : 0 ≤ s₁)
    (hκ₁ : s₁ ≤ 𝒟₁.κ / 2) (hκ : n' * s₁ + 2 * P.Y * e ≤ 𝒟.κ / 2) (hε : 4 * e + 4 * (s₁ / P.m) ≤ P.ε₀) (hbase : ∀ d, 2 * dist (𝒯₁.z d) (𝒯.z (θ d)) ≤ e * L') {σ : Fin n' → Fin n} (hσ : Function.Surjective σ)
    (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) {l : Fin n' → Pt} (hl : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ s₁) :
    blkF 𝒟₁ L Ψ (pmap x) (pmap y) l = pF 𝒟 L' Ψ x y (groupVars σ (gbase x) (nbase (pmap x)) L L' l) := by
  have hL := hΨ.scale_pos
  have hm := P.m_pos
  have hE : ∀ i, 7 / 8 * P.m < (l i).1 := fun i => by have := (hl.1 i).1; linarith
  have hE0 : ∀ i, 0 < (l i).1 := fun i => lt_trans (by positivity) (hE i)
  have hgap := pair_gap (𝒩 := 𝒩) (𝒩₁ := 𝒩₁) hbase x
  by_cases hi : ids x.2.1.2 = ids y.2.1.2
  swap
  · have e1 : blkF 𝒟₁ L Ψ (pmap x) (pmap y) = fun _ => 0 := blkF_eq_zero 𝒟₁ (x := pmap x) (y := pmap y) hi
    have e2 : pF 𝒟 L' Ψ x y = fun _ => 0 := by unfold pF pairF; exact ite_eq_right hi
    rw [e1, e2]
  have hip : ids x.2.1.1 = ids y.2.1.1 := by
    funext j; obtain ⟨i, rfl⟩ := hσ j
    rw [x.2.2.ids i, y.2.2.ids i, hi]
  have e1 : blkF 𝒟₁ L Ψ (pmap x) (pmap y) = 𝒟₁.blk L (nbase (pmap x)) (Ψ x.1 y.1 n' x.2.1.2.fac y.2.1.2.fac) := blkF_eq_blk 𝒟₁ (x := pmap x) (y := pmap y) hi
  have e2 : pF 𝒟 L' Ψ x y = 𝒟.blk L' (gbase x) (Ψ x.1 y.1 n x.2.1.1.fac y.2.1.1.fac) := by
    have : pF 𝒟 L' Ψ x y = blkF 𝒟 L' Ψ (⟨x.1, x.2.1.1⟩ : NIx 𝒯 𝒩 n) (⟨y.1, y.2.1.1⟩ : NIx 𝒯 ℳ n) := by unfold pF pairF; exact ite_eq_left hi
    rw [this]; exact blkF_eq_blk 𝒟 (x := (⟨x.1, x.2.1.1⟩ : NIx 𝒯 𝒩 n)) (y := (⟨y.1, y.2.1.1⟩ : NIx 𝒯 ℳ n)) hip
  obtain ⟨hR, hc⟩ := group_room 𝒟 he hs₁ hL hLL hσ hgap hκ hl hk
  have hc₁ : cutf 𝒟₁ n' l = 1 := cutf_one 𝒟₁ (by rw [hm₁, hY₁]; exact hl) fun i => (hk i).trans hκ₁
  rw [e1, e2, blk_eq, blk_eq, hc, hc₁, ← x.2.2.fac, ← y.2.2.fac]
  congr 1
  exact hΨ.merge x.1 y.1 n' n σ x.2.1.1.fac y.2.1.1.fac _ _ hσ (group_merged (hL.trans_le hLL) hσ hE0) ((room_cfg n').2 (Room.mono hm (Blk.Y_pos P) (by norm_num) (by norm_num) hl))
    fun c c' hc => group_close hm hL hLL' he hgap hε hE hk c c' hc

theorem isBlk_mono {P : CalcParam} {K K' : ℕ → ℝ} (hK : ∀ N, K N ≤ K' N) {L A : ℝ} {W W' : Type} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsBlk P K L A z z' F) : IsBlk P K' L A z z' F := by
  have hL := h.scale_pos
  have hA := h.amp
  exact ⟨h.scale_pos, h.amp, h.base, h.smooth, fun w w' l hl => ⟨(h.supp w w' l hl).1, fun i => ((h.supp w w' l hl).2 i).trans (hK 0)⟩,
    fun N w l s => (h.row N w l s).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK N) hA) (by positivity)),
    fun N w l s => (h.col N w l s).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK N) hA) (by positivity))⟩

end func

section merge
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P P₁ : CalcParam}

/-- **Groups of clusters that move together.** -/
theorem grp_merge (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P) (𝒟₁ : OpData P₁) (_ : P₁.m = P.m) (_ : P₁.Y = P.Y) (_ : P₁.δ = P.δ) (K : ℕ → ℝ) (s e : ℝ), 0 < s → s ≤ P.ε₀ → 0 ≤ e →
    C₁ * s ≤ 𝒟₁.κ / 2 → P.n₀ * (C₁ * s) + 2 * P.Y * e ≤ 𝒟.κ / 2 → 4 * e + 4 * (C₁ * s / P.m) ≤ P.ε₀ → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (L' : ℝ) (𝒯 𝒯₁ : Cutting) (θ : 𝒯₁.Z → 𝒯.Z) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z))
      (𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)) (ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)) (Ψ : Sym I J) (A q : ℝ) (n n' : ℕ) (σ : Fin n' → Fin n) (hσ : Function.Surjective σ) (Sm : Set (Fin n → Par)) (v : T.Fam (Idx.pts (NIx 𝒯₁ 𝒩₁ n') n')),
        L ≤ L' → L' ≤ 2 * L → n ≤ P.n₀ → n' ≤ P.n₀ → MeasurableSet Sm → IsSym P K L A Ψ → IsSym P K L' A Ψ → (∀ d, 2 * dist (𝒯₁.z d) (𝒯.z (θ d)) ≤ e * L') → IsState Em c L (21 / 20 * P.Y) q (ptReg (fun x : NIx 𝒯₁ 𝒩₁ n' => nbase x) (s * L)) v →
          ‖(intOp T σ Sm (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ → PIx θ ℳ ℳ₂ σ → _) (pullF T (pmap_inj hσ) n' v) + intOp T σ Smᶜ (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ → PIx θ ℳ ℳ₂ σ → _) (pullF T (pmap_inj hσ) n' v)) -
            blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) => blkF 𝒟₁ L Ψ (pmap x) (pmap y)) (pullF T (pmap_inj hσ) n' v)‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, hmerge⟩ := blk_merge Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 𝒟₁ hm₁ hY₁ hδ₁ K s e hs hsε he hκ₁ hκ hε c hc N => ?_⟩
  have hm0 := P.m_pos
  have hY0 := Blk.Y_pos P
  have hδ := P.δ_pos
  have hs₁ : 0 ≤ C₁ * s := by positivity
  obtain ⟨Ka, hKa⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨Kb, hKb⟩ := exists_isBlkB 𝒟₁ K P.n₀
  set cG : ℝ := P.n₀ * (1 + e) with hcG
  have hcG0 : 0 ≤ cG := by rw [hcG]; positivity
  set K' : ℕ → ℝ := fun N => |Ka N| * (cG ^ N * ((2 : ℝ) ^ P.δ) ^ N) + |Kb N| with hK'
  obtain ⟨C, L₀, h⟩ := hmerge K' P.n₀ s (radB P Ka) hs hsε c hc N
  refine ⟨C, max L₀ 1, fun L hL L' 𝒯 𝒯₁ θ I J 𝒩 𝒩₁ ℳ ℳ₂ Ψ A q n n' σ hσ Sm v hLL hLL' hn hn' hSm hΨ hΨ' hbase hv => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hL'0 : 0 < L' := by linarith
  have hA := hΨ.amp
  -- the coarse functions
  have hB := hKa L' A 𝒯 I J 𝒩 ℳ Ψ n (hL1.trans hLL) hn hΨ'
  have hM := pF_isMat (𝒩₁ := 𝒩₁) (ℳ₂ := ℳ₂) (θ := θ) 𝒟 hB.mat σ
  -- the finer functions
  have hB₁ : IsBlk P K' L A (fun x : PIx θ 𝒩 𝒩₁ σ => nbase (pmap x)) (fun y : PIx θ ℳ ℳ₂ σ => nbase (pmap y)) (fun (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) => blkF 𝒟₁ L Ψ (pmap x) (pmap y)) :=
    isBlk_mono (fun N => (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))) (isBlk_comp (isBlk_congr hm₁ hY₁ hδ₁ (hKb L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n' hL1 hn' (symB_of hm₁ hY₁ hδ₁ hΨ))) (pmap_inj hσ) (pmap_inj hσ))
  have hgap := fun x : PIx θ 𝒩 𝒩₁ σ => pair_gap (𝒩 := 𝒩) (𝒩₁ := 𝒩₁) hbase x
  have hGn : ∀ x : PIx θ 𝒩 𝒩₁ σ, ‖gvL σ (gbase x) (nbase (pmap x)) L L'‖ ≤ cG := fun x => by
    refine (gvL_norm he hL0 hLL (hgap x)).trans ?_
    rw [hcG]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn') (by linarith)
  have hids : ∀ (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ), pF 𝒟 L' Ψ x y ≠ 0 → ids x.2.1.2 = ids y.2.1.2 := fun x y h0 => by
    by_contra hi
    exact h0 (by unfold pF pairF; exact ite_eq_right hi)
  -- the powers of the scale
  have hpow : ∀ N : ℕ, Ka N * A * (L' ^ P.δ) ^ N * cG ^ N ≤ K' N * A * L ^ (P.δ * N) := fun N => by
    have h1 : (L' ^ P.δ) ^ N ≤ ((2 : ℝ) ^ P.δ) ^ N * L ^ (P.δ * N) := by
      rw [Real.rpow_mul hL0.le, Real.rpow_natCast, ← mul_pow, ← Real.mul_rpow (by norm_num) hL0.le]
      exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hL'0.le hLL' hδ.le) N
    have h2 : 0 ≤ L ^ (P.δ * N) := by positivity
    calc _ ≤ |Ka N| * A * (((2 : ℝ) ^ P.δ) ^ N * L ^ (P.δ * N)) * cG ^ N := by
          gcongr
          exact le_abs_self _
      _ = |Ka N| * (cG ^ N * ((2 : ℝ) ^ P.δ) ^ N) * A * L ^ (P.δ * N) := by ring
      _ ≤ _ := by rw [hK']; gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  have hmass : 0 ≤ massC (radB P Ka) Ka n * A * (L' ^ P.δ) ^ (5 * n) := by have := massC_nonneg (radB P Ka) Ka n; positivity
  refine h L ((le_max_left _ _).trans hL) L' (PIx θ 𝒩 𝒩₁ σ) (PIx θ ℳ ℳ₂ σ) n n' σ (fun x => gbase x) (fun x => nbase (pmap x)) (fun y => nbase (pmap y)) (pF 𝒟 L' Ψ) _ A q (pullF T (pmap_inj hσ) n' v) _ hLL hLL' hn' hσ
    (fun x y => ⟨hM.smooth x y, hM.compact x y⟩) (fun x y l hl i => (norm_le_pi_norm l i).trans (hM.supp x y l hl)) (fun N x l s => ?_) (fun N y l s => ?_) hB₁ (fun x y h0 => ?_) (state_pull (pmap_inj hσ) Em hv) (fun x y l hl hk => ?_) fun y => ?_
  · -- rows
    refine (Finset.sum_le_sum fun y _ => deriv_comp_le (hM.smooth x y) (gvL σ (gbase x) (nbase (pmap x)) L L') (hGn x) N l).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hM.row N x _ s) (by positivity)).trans (hpow N)
  · -- columns
    refine (Finset.sum_le_sum fun x _ => (?_ : _ ≤ ‖iteratedFDeriv ℝ N (pF 𝒟 L' Ψ x y) (gvL σ (gbase y) (nbase (pmap y)) L L' l)‖ * cG ^ N)).trans ?_
    · by_cases h0 : pF 𝒟 L' Ψ x y = 0
      · rw [h0]
        have e1 : (fun l : Fin n' → Pt => (0 : (Fin n → Pt) → ℂ) (groupVars σ (gbase x) (nbase (pmap x)) L L' l)) = fun _ => 0 := rfl
        have e2 : iteratedFDeriv ℝ N (fun _ : Fin n' → Pt => (0 : ℂ)) l = 0 := by simp
        rw [e1, e2, norm_zero]
        positivity
      · have hi := hids x y h0
        have e1 : gbase x = gbase y := hM.base x y h0
        have e2 : nbase (pmap x) = nbase (pmap y) := base_of_ids hi
        rw [← e1, ← e2]
        exact deriv_comp_le (hM.smooth x y) (gvL σ (gbase x) (nbase (pmap x)) L L') (hGn x) N l
    · rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hM.col N y _ s) (by positivity)).trans (hpow N)
  · exact base_of_ids (hids x y h0)
  · exact grp_eq 𝒟 𝒟₁ hm₁ hY₁ hΨ hLL hLL' he hs₁ hκ₁ (le_trans (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hs₁) _) hκ) hε hbase hσ x y hl hk
  · have h1 := (intOp_spec T hM σ Sm L' hmass (set_row hM _) (set_col hM _)).2 (pullF T (pmap_inj hσ) n' v) y
    have h2 := (intOp_spec T hM σ Smᶜ L' hmass (set_row hM _) (set_col hM _)).2 (pullF T (pmap_inj hσ) n' v) y
    have h3 : HasSum (fun x : PIx θ 𝒩 𝒩₁ σ => ∫ a, hatF (pF 𝒟 L' Ψ x y) a • T.expoN (gbase x ∘ σ) L' (a ∘ σ) ((pullF T (pmap_inj hσ) n' v) x : T.HH (Fin n')))
        ((intOp T σ Sm (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ → PIx θ ℳ ℳ₂ σ → _) (pullF T (pmap_inj hσ) n' v) + intOp T σ Smᶜ (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ → PIx θ ℳ ℳ₂ σ → _) (pullF T (pmap_inj hσ) n' v)) y) := by
      have h4 : HasSum (fun x : PIx θ 𝒩 𝒩₁ σ => ∫ a, hatF (pF 𝒟 L' Ψ x y) a • T.expoN (gbase x ∘ σ) L' (a ∘ σ) ((pullF T (pmap_inj hσ) n' v) x : T.HH (Fin n'))) _ := HasSum.congr_fun (h1.add h2) fun x => by
        have hD := hM.hat_integrable x y
        have k1 := integral_add_compl hSm (integrable_group T hD σ (gbase x) L' ((pullF T (pmap_inj hσ) n' v) x : T.HH (Fin n')))
        rw [← k1]
        exact congrArg₂ (· + ·) (mInt_spec T hD σ Sm (gbase x) L' _).symm (mInt_spec T hD σ Smᶜ (gbase x) L' _).symm
      exact h4
    exact ⟨h3.summable, h3.tsum_eq.symm⟩

end merge

end Steps
end IsingCompleteness
