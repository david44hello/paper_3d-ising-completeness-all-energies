-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblySum
public import IsingCompleteness.Calculus.AssemblyPair

/-!
# Matrix elements of the operators

The adjoint symbol, the choice of the lists of cells in a matrix element, and the image of a state that is good for a grid.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The adjoint symbol -/

section adj
variable {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J}

theorem symDeriv_star (L : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv L N (fun l => star (F l)) l = symDeriv L N F l := by
  unfold symDeriv
  exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (fun u => F (movePts L l u)) 0 N

theorem isSym_adj (h : IsSym P K L A Ψ) : IsSym P K L A Ψ.adj where
  scale_pos := h.scale_pos
  amp := h.amp
  perm z w n π t o l := congrArg star (h.perm w z n π o t l)
  smooth z w n t o := Complex.conjCLE.contDiff.comp_contDiffOn (h.smooth w z n o t)
  row N z n t l hl s := by
    refine le_trans (le_of_eq ?_) (h.col N z n t l hl s)
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => symDeriv_star L N _ l
  col N w n o l hl s := by
    refine le_trans (le_of_eq ?_) (h.row N w n o l hl s)
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => symDeriv_star L N _ l
  merge z w n n' π t o l l' h1 h2 h3 h4 := congrArg star (h.merge w z n n' π o t l l' h1 h2 h3 h4)
  occupied z w n t o l hne := (h.occupied w z n o t l fun h0 => hne (by change star (Ψ w z n o t l) = 0; rw [h0, star_zero])).symm
  sep z w n t o l hl hne c c' hcc := h.sep w z n o t l hl (fun h0 => hne (by change star (Ψ w z n o t l) = 0; rw [h0, star_zero])) c c' fun hc => hcc hc.symm

theorem adj_adj (Ψ : Sym I J) : Ψ.adj.adj = Ψ := by
  funext w z n o t l; exact star_star _

end adj

/-! ### Lists in matrix elements -/

section lists
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)

/-- Lists with room for the union of two of them. -/
def Half {𝒯 : Cutting} (L : ℝ) {I : Idx} (𝒩 : Lists 𝒯 I) : Prop := ∀ w, ((𝒩 w).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ))

theorem Half.short {𝒯 : Cutting} {L : ℝ} {I : Idx} {𝒩 : Lists 𝒯 I} (h : Half L 𝒩) : Short L 𝒩 := fun w => (h w).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith)

theorem Half.union {𝒯 : Cutting} {L : ℝ} {I : Idx} {𝒩 𝒩' : Lists 𝒯 I} (h : Half L 𝒩) (h' : Half L 𝒩') : Short L (fun w => 𝒩 w ∪ 𝒩' w) := fun w => by
  have h1 : ((𝒩 w ∪ 𝒩' w).card : ℝ) ≤ (𝒩 w).card + (𝒩' w).card := by exact_mod_cast Finset.card_union_le _ _
  have h2 := h w
  have h3 := h' w
  linarith

include hIn hω hmT

/-- New cells on which the other vector does not live may be left out or added. -/
theorem cut_tgt (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' ℳ₁ ℳ₂ : Lists 𝒯 J) (Ψ : Sym I J) (A q : ℝ) (y : T.Fam J) (x : T.Fam I),
    CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → Short L ℳ₁ → Short L ℳ₂ → (∀ z, 𝒩' z ⊆ ℳ₁ z) → (∀ z, 𝒩' z ⊆ ℳ₂ z) → IsSym P K L A Ψ → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩' (L ^ (1 / 3 : ℝ) / 8)) y →
      ‖⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ₁ Ψ x⟫_ℂ - ⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ₂ Ψ x⟫_ℂ‖ ≤ C * A * q * ‖x‖ * L ^ (-(N : ℝ)) := by
  obtain ⟨L₁, h₁⟩ := opCut_adj Em 𝒟 hIn hω hmT K
  obtain ⟨C, L₂, h₂⟩ := opCut_src Em 𝒟 hIn hω hmT K c hc N
  refine ⟨2 * |C|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₁, eventually_ge_atTop L₂, eventually_ge_atTop 1] with L hL₁ hL₂ hL1 𝒯 I J 𝒩 𝒩' ℳ₁ ℳ₂ Ψ A q y x h𝒯 h𝒩 h𝒩' hℳ₁ hℳ₂ hs₁ hs₂ hΨ hy
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hy).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have key : ∀ ℳ : Lists 𝒯 J, Short L ℳ → (∀ z, 𝒩' z ⊆ ℳ z) → ‖⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj y, x⟫_ℂ‖ ≤ |C| * A * q * L ^ (-(N : ℝ)) * ‖x‖ := by
    intro ℳ hℳ hs
    have e1 : ⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ x⟫_ℂ = ⟪opCut Em 𝒟 𝒯 L ℳ 𝒩 Ψ.adj y, x⟫_ℂ := by
      rw [← h₁ L hL₁ 𝒯 I J 𝒩 ℳ Ψ A h𝒯 h𝒩 hℳ hΨ, ContinuousLinearMap.adjoint_inner_left]
    rw [e1, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (h₂ L hL₂ 𝒯 J I 𝒩' ℳ 𝒩 Ψ.adj A q y h𝒯 h𝒩' hℳ h𝒩 hs (isSym_adj hΨ) hy).trans ?_
    gcongr; exact le_abs_self C
  have k1 := key ℳ₁ hℳ₁ hs₁
  have k2 := key ℳ₂ hℳ₂ hs₂
  have e2 : ⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ₁ Ψ x⟫_ℂ - ⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ₂ Ψ x⟫_ℂ =
      (⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ₁ Ψ x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj y, x⟫_ℂ) - (⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ₂ Ψ x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj y, x⟫_ℂ) := by abel
  rw [e2]
  refine (norm_sub_le _ _).trans ((add_le_add k1 k2).trans_eq ?_)
  ring

/-- **The adjoint in one cutting**, with the lists of the cells on which the two vectors live. -/
theorem cut_mat (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 ℳ' : Lists 𝒯 I) (𝒩' ℳ : Lists 𝒯 J) (Ψ : Sym I J) (A q q' : ℝ) (y : T.Fam J) (x : T.Fam I),
    CutFine 𝒯 𝒟.ε₁ L L → Half L 𝒩 → Half L 𝒩' → Half L ℳ → Half L ℳ' → Reach 𝒟 𝒯 L 𝒩 ℳ Ψ → Reach 𝒟 𝒯 L 𝒩' ℳ' Ψ.adj → IsSym P K L A Ψ →
      IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) x → IsState Em c L (41 / 40 * P.Y) q' (cellReg 𝒯 𝒩' (L ^ (1 / 3 : ℝ) / 8)) y →
        ‖⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' ℳ' Ψ.adj y, x⟫_ℂ‖ ≤ C * A * q * q' * L ^ (-(N : ℝ)) := by
  obtain ⟨L₁, h₁⟩ := opCut_adj Em 𝒟 hIn hω hmT K
  obtain ⟨C, hC, h₂⟩ := cut_tgt Em 𝒟 hIn hω hmT K hc N
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₁, h₂, eventually_ge_atTop 1] with L hL₁ h₂ hL1 𝒯 I J 𝒩 ℳ' 𝒩' ℳ Ψ A q q' y x h𝒯 h𝒩 h𝒩' hℳ hℳ' hR hR' hΨ hx hy
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hx).2.2.1.1
  have hq' := ((isState_iff Em).1 hy).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have e1 : opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ = opCut Em 𝒟 𝒯 L 𝒩 (fun z => ℳ z ∪ 𝒩' z) Ψ := opCut_enlarge Em 𝒟 hR (Reach.mono hR (fun _ => subset_rfl) fun _ => Finset.subset_union_left)
  have e2 : opCut Em 𝒟 𝒯 L 𝒩' ℳ' Ψ.adj = opCut Em 𝒟 𝒯 L 𝒩' (fun w => ℳ' w ∪ 𝒩 w) Ψ.adj := opCut_enlarge Em 𝒟 hR' (Reach.mono hR' (fun _ => subset_rfl) fun _ => Finset.subset_union_left)
  have k1 := h₂ 𝒯 I J 𝒩 𝒩' (fun z => ℳ z ∪ 𝒩' z) 𝒩' Ψ A q' y x h𝒯 h𝒩.short h𝒩'.short (hℳ.union h𝒩') h𝒩'.short (fun _ => Finset.subset_union_right) (fun _ => subset_rfl) hΨ hy
  have k2 := h₂ 𝒯 J I 𝒩' 𝒩 (fun w => ℳ' w ∪ 𝒩 w) 𝒩 Ψ.adj A q x y h𝒯 h𝒩'.short h𝒩.short (hℳ'.union h𝒩) h𝒩.short (fun _ => Finset.subset_union_right) (fun _ => subset_rfl) (isSym_adj hΨ) hx
  rw [← e1] at k1
  rw [← e2] at k2
  have e3 : ⟪y, opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ x⟫_ℂ = ⟪opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj y, x⟫_ℂ := by
    rw [← h₁ L hL₁ 𝒯 I J 𝒩 𝒩' Ψ A h𝒯 h𝒩.short h𝒩'.short hΨ, ContinuousLinearMap.adjoint_inner_left]
  rw [e3] at k1
  have k3 : ‖⟪opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj y, x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' ℳ' Ψ.adj y, x⟫_ℂ‖ ≤ C * A * q * ‖y‖ * L ^ (-(N : ℝ)) := by
    refine le_trans (le_of_eq ?_) k2
    rw [← RCLike.norm_conj, map_sub, inner_conj_symm, inner_conj_symm, norm_sub_rev]
  have e4 : ⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' ℳ' Ψ.adj y, x⟫_ℂ =
      (⟪y, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj y, x⟫_ℂ) + (⟪opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj y, x⟫_ℂ - ⟪opCut Em 𝒟 𝒯 L 𝒩' ℳ' Ψ.adj y, x⟫_ℂ) := by abel
  rw [e4]
  refine (norm_add_le _ _).trans ((add_le_add k1 k3).trans ?_)
  have h5 := hx.norm
  have h6 := hy.norm
  have h7 : C * A * q' * ‖x‖ * L ^ (-(N : ℝ)) ≤ C * A * q' * q * L ^ (-(N : ℝ)) := by gcongr
  have h8 : C * A * q * ‖y‖ * L ^ (-(N : ℝ)) ≤ C * A * q * q' * L ^ (-(N : ℝ)) := by gcongr
  calc _ ≤ C * A * q' * q * L ^ (-(N : ℝ)) + C * A * q * q' * L ^ (-(N : ℝ)) := add_le_add h7 h8
    _ = _ := by ring

end lists

/-! ### The images of tame symbols -/

/-- The regions of the images of a tame symbol lie in balls. -/
theorem tgt_balls {P : CalcParam} (𝒟 : OpData P) : ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J), Tame₂ P 𝒟.reach L L B Ψ → ∀ j z, InBalls (Rb L) (cellReg (𝒟.grid L j) (tl 𝒟 L j B Ψ) 0 z) := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  set C := 1 + 7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁ with hC
  have hC0 : 0 < C := by positivity
  filter_upwards [eventually_ge_atTop 1, ev_log 1 (show (0 : ℝ) < 1 / 8 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), ev_const (Real.log C) (show (0 : ℝ) < 1 / 8 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num)] with L hL1 h1 h2 I J B Ψ hT j z
  have hL0 : 0 < L := by linarith
  obtain ⟨ζ, hζ⟩ := hT
  refine ⟨ζ z, ?_⟩
  rintro x ⟨c, hc, hx⟩
  have hxc := hx x.2 (by rw [dist_self])
  obtain ⟨w, n, o, c', t, l, ho, hl, i, hi⟩ := mem_reachL hc
  obtain ⟨l', h3, h4, h5, h6⟩ := blk_near hL0 ho hl
  have e1 : x.1 = t i := congrArg Prod.fst hi
  have e2 : c = c' i := congrArg Prod.snd hi
  have h7 := hζ w z n o t l' h3 h4 h5 i
  have h8 := h6 i
  have h9 : dist x.2 ((𝒟.grid L j).z (c' i)) ≤ 𝒟.ε₁ * L / 2 - 1 * L ^ (7 / 20 : ℝ) := by rw [← e2]; exact hxc
  have h10 : 0 ≤ L ^ (7 / 20 : ℝ) := by positivity
  have h11 := dist_triangle4 x.2 ((𝒟.grid L j).z (c' i)) (toPlane (l' i).2.2) (ζ z (t i))
  rw [dist_comm ((𝒟.grid L j).z (c' i))] at h11
  change dist x.2 (ζ z x.1) ≤ Rb L
  rw [e1]
  have h12 : 1 ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := Real.one_le_exp (by positivity)
  have h13 : L ≤ Real.exp (1 / 8 * L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp hL0).1 (by linarith)
  have h14 : C ≤ Real.exp (1 / 8 * L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp hC0).1 h2
  calc dist x.2 (ζ z (t i)) ≤ L * (Real.exp (3 * L ^ (1 / 100 : ℝ)) * C) := by
        have h15 : 0 ≤ (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L := by positivity
        have h16 : (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L ≤ (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L * Real.exp (3 * L ^ (1 / 100 : ℝ)) := le_mul_of_one_le_right h15 h12
        have h17 : 0 ≤ 𝒟.ε₁ * L := by positivity
        calc dist x.2 (ζ z (t i)) ≤ L * Real.exp (3 * L ^ (1 / 100 : ℝ)) + (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L := by linarith
          _ ≤ L * Real.exp (3 * L ^ (1 / 100 : ℝ)) + (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L * Real.exp (3 * L ^ (1 / 100 : ℝ)) := by linarith
          _ = _ := by rw [hC]; ring
    _ ≤ Real.exp (1 / 8 * L ^ (1 / 100 : ℝ)) * (Real.exp (3 * L ^ (1 / 100 : ℝ)) * Real.exp (1 / 8 * L ^ (1 / 100 : ℝ))) := by gcongr
    _ = Rb L := by unfold Rb; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end IsingCompleteness.Asm
