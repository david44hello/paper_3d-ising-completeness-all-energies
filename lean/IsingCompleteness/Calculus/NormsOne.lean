-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.NormsCells
public import IsingCompleteness.Calculus.Grids
public import IsingCompleteness.Calculus.OneGrid

/-!
# Reduction of the operator of the grids to one cutting

For every vector `v` the state `first v` is, up to a power of the scale, a state `u` on the cells of ONE cutting, and on `u` the operator of the grids is the operator of this cutting.
-/

@[expose] public section

namespace IsingCompleteness.Nrm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section states
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {I : Idx}

/-- A multiple of a state. -/
theorem state_smul {c L Y' q a : ℝ} {B : Reg I} {v : T.Fam I} (ha : 0 ≤ a) (h : IsState Em c L Y' q B v) : IsState Em c L Y' (a * q) B ((a : ℂ) • v) := by
  rw [isState_iff] at h ⊢
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := h
  have e1 : ∀ (x : T.Fam I) w, ((a : ℂ) • x) w = (a : ℂ) • x w := fun x w => rfl
  have e2 : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [mul_assoc]
  refine ⟨fun w => ?_, ⟨(a : ℂ) • u, fun w g hg h0 => ?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; change T.occ _ = _; rw [map_smul, show T.occ (v w) = v w from h1 w]
  · rw [e1, map_smul, hu w g hg h0, smul_zero]
  · exact (hvu.smul ha).mono (fun w => ⟨norm_nonneg _, by rw [e1, e1, ← smul_sub, norm_smul, e2]⟩) le_rfl
  · exact (h3.smul ha).mono (fun w => ⟨norm_nonneg _, by rw [e1, norm_smul, e2]⟩) le_rfl
  · exact (h4.smul ha).mono (fun w => ⟨out_nonneg _ _, by rw [e1, map_smul]; unfold out; rw [map_smul, ← smul_sub, norm_smul, e2]⟩) le_rfl

/-- A state of size `q` has the size of its norm, for a smaller rate. -/
theorem state_shrink {c c' L Y' q q' : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y' q B v) (hv : ‖v‖ ≤ q') (hq : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) :
    IsState Em c' L Y' q' B v := by
  have h' := h
  rw [isState_iff] at h ⊢
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := h
  exact ⟨h1, ⟨u, hu, hvu.mono (fun w => ⟨norm_nonneg _, le_rfl⟩) hq⟩, (sqLe_norm v).mono (fun w => ⟨norm_nonneg _, le_rfl⟩) hv, h4.mono (fun w => ⟨out_nonneg _ _, le_rfl⟩) hq⟩

end states

/-! ### The adjoint symbol, and powers of the scale -/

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

theorem δ_le (P : CalcParam) : P.δ ≤ 1 / 1000 := by
  have h1 : 0 ≤ P.Y / P.m := div_nonneg (P_Y_pos P).le P.m_pos.le
  have h2 : 1 ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
  have h3 := P.δ_small
  have h4 := P.δ_pos
  nlinarith

/-- The powers of the scale that occur in the errors. -/
theorem pow_err (P : CalcParam) {L : ℝ} (hL : 1 ≤ L) : L ^ (1 / 50 : ℝ) * L ^ (-(1 / 10) : ℝ) ≤ L ^ (-(P.δ / 2)) ∧ L ^ (-(1 : ℝ)) ≤ L ^ (-(P.δ / 2)) ∧ L ^ (-(P.δ / 2)) ≤ L ^ (-(P.δ / 4)) := by
  have h1 := δ_le P
  have h2 := P.δ_pos
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_le hL (by linarith), Real.rpow_le_rpow_of_exponent_le hL (by linarith)⟩
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

end adj

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- What one cutting gives for the vector `v`: `u` is a state on the cells `𝒩` of the cutting `𝒯`, close to the first step of `v`, and the symbol `Ψ` reaches the cells `ℳ`. -/
structure OneCut (c C L A : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) (v : T.Fam I) (𝒯 : Cutting) (𝒩 : Lists 𝒯 I) (ℳ : Lists 𝒯 J) (u : T.Fam I) : Prop where
  fine : CutFine 𝒯 𝒟.ε₁ L L
  src : Short L 𝒩
  src_half : ∀ w, Fintype.card (I.ι w) ≤ P.n₀ → ((𝒩 w).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ))
  tgt : ∀ z, ((ℳ z).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ))
  tgt_empty : ∀ z, ¬Fintype.card (J.ι z) ≤ P.n₀ → ℳ z = ∅
  reach : Reach 𝒟 𝒯 L 𝒩 ℳ Ψ
  state : IsState Em c L (41 / 40 * P.Y) ‖v‖ (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) u
  first_le : ‖famMap T (fun w => 𝒟.first Em (B w)) v‖ ≤ ‖v‖
  close : ‖famMap T (fun w => 𝒟.first Em (B w)) v - u‖ ≤ C * ‖v‖ * L ^ (-(1 / 10) : ℝ)
  op : ‖opSum Em 𝒟 L B Ψ u - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u‖ ≤ C * A * ‖v‖ * L ^ (-(1 : ℝ))

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-- **The norm of the sum over the grids** grows at most slowly, for tame symbols on cells. -/
theorem opSum_bd (K : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ →
    ∀ x, ‖opSum Em 𝒟 L B Ψ x‖ ≤ C * A * L ^ (1 / 50 : ℝ) * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, tgt_ok 𝒟, self_exp, eventually_ge_atTop 1] with L h htgt hself hL1 I J B Ψ A hΨ hB hT x
  refine h L I J B Ψ A le_rfl hself hΨ (fun w => ?_) (htgt L le_rfl I J B Ψ hΨ.occupied (hT.nrm_two le_rfl hL1)) x
  have h1 : InBalls (Real.exp (2 * L ^ (1 / 100 : ℝ))) (B w) := hB w
  refine h1.mono subset_rfl (Real.exp_le_exp.2 ?_)
  have : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  linarith

/-- **One cutting for every vector.** -/
theorem one_cut (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) : ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A : ℝ) (v : T.Fam I), IsSym P K L A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ →
    ∃ (𝒯 : Cutting) (𝒩 : Lists 𝒯 I) (ℳ : Lists 𝒯 J) (u : T.Fam I), OneCut Em 𝒟 c C L A B Ψ v 𝒯 𝒩 ℳ u := by
  have hYp := P_Y_pos P
  have hε := 𝒟.ε₁_pos
  obtain ⟨c₀, hc₀, L₀, hfirst, -⟩ := first_state Em 𝒟 hIn hω hmT
  obtain ⟨c₁, hc₁, C₁, L₁, hone⟩ := one_grid Em 𝒟 hIn hω hmT c₀ hc₀
  set c₂ := cc c₁ with hc₂d
  have hc₂ : 0 < c₂ := cc_pos hc₁
  have hc₃ : 0 < c₂ / 2 := by linarith
  obtain ⟨C₂, hC₂, hsum⟩ := sum_eq Em 𝒟 hIn hω hmT hEq K hc₃ 1
  refine ⟨c₂ / 2, hc₃, 2 * |C₁| + C₂, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop L₁, hsum, lists_at 𝒟, parts_at Em 𝒟 hIn hω hmT hc₁, good_φ 𝒟, rb_at, tgt_ok 𝒟, num_at 0 𝒟.ε₁_pos P.n₀, eventually_ge_atTop (Real.exp 12),
    ev_const (Real.log 2) hc₃ (show (0 : ℝ) < 1 / 20 by norm_num)] with L hL₀ hL₁ hsum hlists hP hφ hRb htgt hnum hlog hexp2 I J B Ψ A v hΨ hB hT
  have hP := hP L le_rfl
  have hL1 := hP.one_le
  have hL0 : 0 < L := by linarith
  obtain ⟨-, -, -, -, -, n6, -, -⟩ := hnum
  have n6 := n6 L le_rfl
  have hq4 : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have hq3 : 0 < L ^ (1 / 3 : ℝ) := by positivity
  have h54 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hu100 : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  have hBb : ∀ w, InBalls (Rb L) (B w) := fun w => (show InBalls (Real.exp (2 * L ^ (1 / 100 : ℝ))) (B w) from hB w).mono subset_rfl (Real.exp_le_exp.2 (by linarith))
  -- the first step
  have hv₁ := hfirst L hL₀ I B v hB
  set v₁ := famMap T (fun w => 𝒟.first Em (B w)) v with hv₁d
  obtain ⟨𝒯, 𝒩', u, h𝒯, h𝒩', hu1, hu2, huv⟩ := hone L hL₁ I B v₁ _ _ hB le_rfl hv₁
  -- the energies
  have hlogL : 12 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hlog
  have hE : (1 + 1 / (8 * Real.log L)) * (81 / 80 * P.Y) ≤ 41 / 40 * P.Y := by
    have h1 : 1 / (8 * Real.log L) ≤ 1 / 96 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  -- the cells near the region
  classical
  let 𝒩 : Lists 𝒯 I := fun w => (𝒩' w).filter fun p => ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) (B w)
  have h𝒩s : Short L 𝒩 := fun w => le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (h𝒩' w)
  obtain ⟨hhalf, hℳ⟩ := hlists 𝒯 I B 𝒩 h𝒯 hBb fun w p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨ℳ, hR, hℳ⟩ := hℳ J Ψ hΨ.occupied (hT.nrm_two le_rfl hL1)
  have hu3 : IsState Em c₂ L (41 / 40 * P.Y) (2 * ‖v‖) (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 7)) u := by
    have h1 := hP.inter I _ _ 𝒟.φ _ _ u _ (2 * ‖v‖) hφ hE (fun w => ((hBb w).nbhd (s := 2 * L ^ (1 / 4 : ℝ))).mono subset_rfl (by linarith)) hu1 hu2
    refine h1.nrm_mono hL0.le le_rfl hE le_rfl fun w => ?_
    rintro x ⟨⟨c, hc, hx⟩, hxB⟩
    refine ⟨c, Finset.mem_filter.2 ⟨hc, x.2, hx x.2 (by rw [dist_self]; exact hq3.le), ?_⟩, fun y hy => hx y (hy.trans (by linarith))⟩
    exact nbhd_mono (by linarith) subset_rfl (nbhd_nbhd _ _ _ hxB)
  have hu4 : IsState Em c₂ L (41 / 40 * P.Y) (2 * ‖v‖) (B.nbhd (3 * L ^ (1 / 4 : ℝ))) u := hu2.nrm_mono hL0.le (cc_le hc₁) hE le_rfl fun w => nbhd_mono (by linarith) subset_rfl
  -- the norm of `u` is brought below the norm of `v`
  set y := L ^ (-(1 / 10) : ℝ) with hy
  have hy0 : 0 < y := by positivity
  have huv' : ‖v₁ - u‖ ≤ |C₁| * ‖v‖ * y := huv.trans (by gcongr; exact le_abs_self C₁)
  set b := 1 + |C₁| * y with hb
  have hb1 : 1 ≤ b := by rw [hb]; have : 0 ≤ |C₁| * y := by positivity
                         linarith
  have hb0 : 0 < b := by linarith
  have hun : ‖u‖ ≤ b * ‖v‖ := by
    have h1 : ‖u‖ ≤ ‖v₁‖ + ‖v₁ - u‖ := by
      have := norm_sub_norm_le u v₁
      rw [norm_sub_rev] at this
      linarith
    have h2 := hv₁.norm
    calc ‖u‖ ≤ ‖v‖ + |C₁| * ‖v‖ * y := by linarith
      _ = _ := by rw [hb]; ring
  set a := b⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hab : a * b = 1 := inv_mul_cancel₀ hb0.ne'
  have hau : ‖(a : ℂ) • u‖ = a * ‖u‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  have hun' : ‖(a : ℂ) • u‖ ≤ ‖v‖ := by
    rw [hau]
    calc a * ‖u‖ ≤ a * (b * ‖v‖) := by gcongr
      _ = _ := by rw [← mul_assoc, hab, one_mul]
  have hrate : a * (2 * ‖v‖) * Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ ‖v‖ * Real.exp (-(c₂ / 2 * L ^ (1 / 20 : ℝ))) := by
    have h1 : 2 ≤ Real.exp (c₂ / 2 * L ^ (1 / 20 : ℝ)) := (Real.log_le_iff_le_exp (by norm_num)).1 hexp2
    have h2 : Real.exp (-(c₂ / 2 * L ^ (1 / 20 : ℝ))) = Real.exp (c₂ / 2 * L ^ (1 / 20 : ℝ)) * Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    calc a * (2 * ‖v‖) * Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ 1 * (2 * ‖v‖) * Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) := by gcongr
      _ = ‖v‖ * (2 * Real.exp (-(c₂ * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := by gcongr
  have hs3 := state_shrink (state_smul ha0 hu3) hun' hrate
  have hs4 := state_shrink (state_smul ha0 hu4) hun' hrate
  refine ⟨𝒯, 𝒩, ℳ, (a : ℂ) • u, h𝒯, h𝒩s, hhalf, fun z => (hℳ z).1, fun z => (hℳ z).2, hR, ?_, hv₁.norm, ?_, ?_⟩
  · refine hs3.nrm_mono hL0.le le_rfl le_rfl le_rfl fun w x hx => ?_
    obtain ⟨c, hc, hx⟩ := hx
    exact ⟨c, hc, fun z hz => hx z (hz.trans (by linarith))⟩
  · have h1 : v₁ - (a : ℂ) • u = (v₁ - u) + ((1 - a : ℝ) : ℂ) • u := by push_cast; rw [sub_smul, one_smul]; abel
    have h2 : ‖((1 - a : ℝ) : ℂ) • u‖ ≤ |C₁| * ‖v‖ * y := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      calc (1 - a) * ‖u‖ ≤ (1 - a) * (b * ‖v‖) := mul_le_mul_of_nonneg_left hun (by linarith)
        _ = (b - a * b) * ‖v‖ := by ring
        _ = |C₁| * ‖v‖ * y := by rw [hab, hb]; ring
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add huv' h2).trans ?_)
    have h3 : 0 ≤ C₂ * ‖v‖ * y := by positivity
    calc |C₁| * ‖v‖ * y + |C₁| * ‖v‖ * y ≤ |C₁| * ‖v‖ * y + |C₁| * ‖v‖ * y + C₂ * ‖v‖ * y := by linarith
      _ = _ := by ring
  · have h1 := hsum L 𝒯 I J B 𝒩 ℳ Ψ A ‖v‖ _ _ le_rfl (by linarith) h𝒯 h𝒩s (fun z => (hℳ z).1.trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith)) hΨ hΨ hBb (htgt L le_rfl I J B Ψ hΨ.occupied (hT.nrm_two le_rfl hL1)) hR le_rfl hs4 hs3
    refine h1.trans ?_
    have hA := hΨ.amp
    rw [Nat.cast_one]
    gcongr
    have := abs_nonneg C₁
    linarith

end IsingCompleteness.Nrm
