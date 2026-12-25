-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostNear

/-!
# One cutting and the motions

`cut_core`: the commutator of the operator of a symbol with a motion, applied to the image of a symbol, is the synthesis of the commutators of the blocks up to negligible errors. The parts of the image and of the moved image are known from `nr_ana`.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Steps StepsComp LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section core
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The blocks of a symbol for all numbers of clusters. -/
noncomputable def bl {𝒯 : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} (L : ℝ) (Ψ : Sym I I) (w : Prt T P 𝒩) : Prt T P 𝒩 := fun n => Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (w n)

/-- The operator for one cutting is the synthesis of the blocks of the parts. -/
theorem opCut_parts (hm : P.m = T.m) {𝒯 : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} (hb : FrameB Em P.n₀ 𝒩) {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I I} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) (v : T.Fam I) :
    opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ v = ∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (bl 𝒟 L Ψ (fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) v) n) := by
  rw [Steps.opCut_eq_sum Em 𝒟 hm hb hb hL hΨ, _root_.sum_apply]; rfl

/-- The energies stay below fixed bounds. -/
theorem ev_en (P : CalcParam) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 0 < Real.log L ∧ gainS L * (401 / 400 * P.Y) ≤ 201 / 200 * P.Y / (1 + 1 / (8 * Real.log L)) ∧ (1 + 1 / (8 * Real.log L)) * (201 / 200 * P.Y) ≤ 81 / 80 * P.Y ∧
    (1 + L ^ (-(1 / 2) : ℝ)) * (201 / 200 * P.Y) ≤ 41 / 40 * P.Y ∧ 1600 * stp L ≤ L ^ (1 / 3 : ℝ) ∧ 0 ≤ stp L ∧ L ^ (1 / 4 : ℝ) = 16 * stp L := by
  have hY := Steps.Y_pos P
  have h1 : Tendsto (fun L : ℝ => L ^ (-(1 / 100) : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun L : ℝ => L ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
  filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 2000 by norm_num), h2.eventually_le_const (show (0 : ℝ) < 1 / 200 by norm_num), Real.tendsto_log_atTop.eventually_ge_atTop 1000, eventually_ge_atTop 1,
    rpow_small 100 (ε := 1) (r := 1 / 4) (s := 1 / 3) one_pos (by norm_num)] with L g1 g2 g3 g4 g5
  have hL0 : 0 < L := by linarith
  have hl : 0 < Real.log L := by linarith
  have hd : 1 / (8 * Real.log L) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd0 : 0 < 1 / (8 * Real.log L) := by positivity
  have hs : L ^ (1 / 4 : ℝ) = 16 * stp L := by unfold stp; ring
  refine ⟨g4, hl, ?_, ?_, ?_, by rw [hs] at g5; linarith, by unfold stp; positivity, hs⟩
  · rw [le_div_iff₀ (by positivity)]
    unfold gainS
    have h3 : (1 + L ^ (-(1 / 100) : ℝ)) * (1 + 1 / (8 * Real.log L)) ≤ (1 + 1 / 2000) * (1 + 1 / 8000) := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    calc _ = ((1 + L ^ (-(1 / 100) : ℝ)) * (1 + 1 / (8 * Real.log L))) * (401 / 400 * P.Y) := by ring
      _ ≤ ((1 + 1 / 2000) * (1 + 1 / 8000)) * (401 / 400 * P.Y) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ _ := by nlinarith
  · calc _ ≤ (1 + 1 / 8000) * (201 / 200 * P.Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by nlinarith
  · calc _ ≤ (1 + 1 / 200) * (201 / 200 * P.Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by nlinarith

set_option maxHeartbeats 1600000 in
/-- **Blocks map parts near states to parts near states.** -/
theorem nr_blk (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (c : ℝ) (hc : 0 < c) : ∃ c' > 0, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (Ψ : Sym I I) (r q δ Y : ℝ) (w y : Prt T P 𝒩),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → 0 ≤ r → Y ≤ 21 / 20 * P.Y → IsSym P K L 1 Ψ → Nr Em c L Y q δ r w y →
      (∀ (n : Fin (P.n₀ + 1)) (x : lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2), ‖Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) x‖ ≤ C * L ^ (1 / 50 : ℝ) * ‖x‖) ∧ ∃ y' : Prt T P 𝒩, Nr Em c' L ((1 + 1 / (8 * Real.log L)) * Y) (C * q) (C * L ^ (1 / 50 : ℝ) * δ + C * q * L ^ (-(N : ℝ))) (r - 4 * stp L) (bl 𝒟 L Ψ w) y' := by
  classical
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨Cb, hCb⟩ := blk_apply (T := T) (P := P) K' P.n₀
  obtain ⟨c', hc', hst⟩ := blk_state Em hIn hω hm K' P.n₀ c hc
  refine ⟨c', hc', fun N => ?_⟩
  obtain ⟨Cs, Ls, hst⟩ := hst N
  refine ⟨|Cb| + |Cs|, by positivity, ?_⟩
  filter_upwards [ev_en P, eventually_ge_atTop Ls] with L hen hLs
  obtain ⟨hL1, -, -, -, -, -, hs0, hstp⟩ := hen
  intro 𝒯 I 𝒩 Ψ r q δ Y w y hfit hr hY hΨ hw
  have hL0 : 0 < L := by linarith
  have hq := hw.q_nonneg
  have hδ := hw.δ_nonneg
  have hX : 0 < L ^ (-(N : ℝ)) := by positivity
  have hFb : ∀ n : Fin (P.n₀ + 1), IsBlk P K' L 1 (fun x : NIx 𝒯 𝒩 (n : ℕ) => nbase x) (fun x : NIx 𝒯 𝒩 (n : ℕ) => nbase x) (blkF 𝒟 L Ψ) := fun n => hK' L 1 𝒯 I I 𝒩 𝒩 Ψ n hL1 (fin_le n) hΨ
  have hOn : ∀ (n : Fin (P.n₀ + 1)) (x : lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2), ‖Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) x‖ ≤ |Cb| * L ^ (1 / 50 : ℝ) * ‖x‖ := fun n x => by
    refine (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) : lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2 →L[ℂ] lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2).le_of_opNorm_le ?_ x
    refine (hCb L hL1 _ _ n _ _ _ 1 (fin_le n) (hFb n)).1.trans ?_
    rw [mul_one]
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hL1 (Steps.growth_le P)) (by positivity) (abs_nonneg _)
  have h50 : 0 < L ^ (1 / 50 : ℝ) := by positivity
  refine ⟨fun n x => (hOn n x).trans ?_, ?_⟩
  · have := abs_nonneg Cs
    have := norm_nonneg x
    gcongr; linarith
  have hε0L : 𝒟.ε₁ * L ≤ P.ε₀ * L := mul_le_mul_of_nonneg_right (StepsComp.eps_le 𝒟) hL0.le
  have hex : ∀ n : Fin (P.n₀ + 1), ∃ y' : lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2, IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y) (|Cs| * q) (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => pReg x.2 (r - 4 * stp L) Set.univ) y' ∧
      ‖Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (y n) - y'‖ ≤ |Cs| * q * L ^ (-(N : ℝ)) := fun n => by
    obtain ⟨y', h1, h2⟩ := hst L hLs _ _ n _ _ (blkF 𝒟 L Ψ) 1 q Y (fun x : NIx 𝒯 𝒩 (n : ℕ) => pReg x.2 r Set.univ) (fun x : NIx 𝒯 𝒩 (n : ℕ) => pReg x.2 r Set.univ) (y n) (fin_le n) (hFb n)
      (fun w w' h => StepsComp.regC_eq 𝒟 w w' h) hY (fun w => StepsComp.regC_pt 𝒟 hr Set.univ hfit hε0L w) (hw.st n)
    refine ⟨y', stateC_mono Em h1 hL0.le le_rfl le_rfl (by rw [mul_one]; gcongr; exact le_abs_self _) fun x => ?_, h2.trans ?_⟩
    · have h3 := StepsOne.pReg_nb (r := r) (s := 4 * stp L) (x : NIx 𝒯 𝒩 (n : ℕ)).2
      have h4 : L ^ (1 / 4 : ℝ) / 4 = 4 * stp L := by rw [hstp]; ring
      change IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ) / 4) _ ⊆ _
      rw [h4]; exact h3
    · rw [mul_one]; gcongr; exact le_abs_self _
  choose y' hy1 hy2 using hex
  refine ⟨y', ⟨fun n x => StepsComp.blk_occ hL1 (hFb n) (w n) (fun x => hw.occ n x) _ rfl x, fun n x hx => StepsComp.blk_full 𝒟 hL1 hΨ (hFb n) (w n) _ rfl x hx,
    fun n => stateC_mono Em (hy1 n) hL0.le le_rfl le_rfl (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cb]) hq) fun _ => subset_rfl, fun n => ?_⟩⟩
  have e1 : bl 𝒟 L Ψ w n - y' n = Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (w n - y n) + (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (y n) - y' n) := by rw [map_sub]; change Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (w n) - y' n = _; abel
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ((hOn n _).trans ?_) ((hy2 n).trans ?_))
  · have h1 := hw.near n
    have := abs_nonneg Cs
    have h2 : 0 ≤ ‖w n - y n‖ := norm_nonneg _
    gcongr
    linarith
  · have := abs_nonneg Cb
    gcongr; linarith

set_option maxHeartbeats 1600000 in
/-- **The parts of the image of a state under a symbol are near states**, and symmetric. -/
theorem nr_img (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (c : ℝ) (hc : 0 < c) : ∃ c' > 0, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (hb : FrameB Em P.n₀ 𝒩) (Θ : Sym I I) (q Y : ℝ) (u : T.Fam I),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → Short L 𝒩 → Y ≤ 401 / 400 * P.Y → IsSym P K L 1 Θ → IsState Em c L Y q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) u →
      Pm (bl 𝒟 L Θ fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) u) ∧ (∀ n : Fin (P.n₀ + 1), IsState Em c' L (201 / 200 * P.Y) (C * q) (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => pReg x.2 (L ^ (1 / 3 : ℝ) / 6 - 3 * stp L) Set.univ) (Steps.anaP Em 𝒟 hm hb (fin_le n) u)) ∧
        ∃ y : Prt T P 𝒩, Nr Em c' L (201 / 200 * P.Y) (C * q) (C * q * L ^ (-(N : ℝ))) (L ^ (1 / 3 : ℝ) / 6 - 7 * stp L) (bl 𝒟 L Θ fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) u) y := by
  classical
  have hY0 := Steps.Y_pos P
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨c₂, hc₂, hst⟩ := blk_state Em hIn hω hm K' P.n₀ (c / 2) (half_pos hc)
  refine ⟨min c₂ (c / 2), by positivity, fun N => ?_⟩
  obtain ⟨Cs, Ls, hst⟩ := hst N
  set D : ℝ := Real.sqrt (2 * P.n₀.factorial) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨(|Cs| + 1) * D, by positivity, ?_⟩
  filter_upwards [ev_en P, eventually_ge_atTop Ls, StepsComp.ana_stateS Em 𝒟 hIn hω hm c hc, StepsComp.names_bdd (S := S) (ω := ω) hIn hω P.n₀ 𝒟.ε₁] with L hen hLs hanas hbdd
  obtain ⟨hL1, hlog, hf1, -, -, hmar, hs0, hstp⟩ := hen
  intro 𝒯 I 𝒩 hb Θ q Y u hfit h𝒩 hY hΘ hu
  have hL0 : 0 < L := by linarith
  have hq := Steps.state_nonneg Em hu
  have hX : 0 < L ^ (-(N : ℝ)) := by positivity
  have hl1 : 1 ≤ 1 + 1 / (8 * Real.log L) := le_add_of_nonneg_right (by positivity)
  have hY₁ : gainS L * Y ≤ 201 / 200 * P.Y / (1 + 1 / (8 * Real.log L)) := (mul_le_mul_of_nonneg_left hY (by linarith [gainS_ge hL1])).trans hf1
  have hY₂ : 201 / 200 * P.Y / (1 + 1 / (8 * Real.log L)) ≤ 201 / 200 * P.Y := div_le_self (by positivity) hl1
  have hFb : ∀ n : Fin (P.n₀ + 1), IsBlk P K' L 1 (fun x : NIx 𝒯 𝒩 (n : ℕ) => nbase x) (fun x : NIx 𝒯 𝒩 (n : ℕ) => nbase x) (blkF 𝒟 L Θ) := fun n => hK' L 1 𝒯 I I 𝒩 𝒩 Θ n hL1 (fin_le n) hΘ
  set r := L ^ (1 / 3 : ℝ) / 6 with hr
  have hu' : IsState Em c L Y q (fun w => Steps.inner 𝒯 (𝒩 w) r Set.univ) u := stateC_mono Em hu hL0.le le_rfl le_rfl le_rfl fun w x hx => ⟨hx, trivial⟩
  let v : Prt T P 𝒩 := fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) u
  have hvs : ∀ n : Fin (P.n₀ + 1), IsState Em (c / 2) L (gainS L * Y) (D * q) (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => pReg x.2 (r - 3 * stp L) Set.univ) (v n) := fun n =>
    stateC_mono Em (hanas 𝒯 I 𝒩 hb n (fin_le n) r Y q Set.univ u hfit h𝒩 (by rw [hr]; linarith) (by linarith) hu') hL0.le le_rfl le_rfl le_rfl fun x z hz => ⟨hz.1, trivial⟩
  have hr1 : 0 ≤ r - 3 * stp L := by rw [hr]; linarith
  have hε0L : 𝒟.ε₁ * L ≤ P.ε₀ * L := mul_le_mul_of_nonneg_right (StepsComp.eps_le 𝒟) hL0.le
  have hex : ∀ n : Fin (P.n₀ + 1), ∃ y : lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2, IsState Em c₂ L (201 / 200 * P.Y) (|Cs| * (D * q)) (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => pReg x.2 (r - 7 * stp L) Set.univ) y ∧
      ‖Steps.blkP 𝒟 L 𝒩 𝒩 Θ (n : ℕ) (v n) - y‖ ≤ |Cs| * (D * q) * L ^ (-(N : ℝ)) := fun n => by
    obtain ⟨y, h1, h2⟩ := hst L hLs _ _ n _ _ (blkF 𝒟 L Θ) 1 (D * q) (gainS L * Y) (fun x : NIx 𝒯 𝒩 (n : ℕ) => pReg x.2 (r - 3 * stp L) Set.univ) (fun x : NIx 𝒯 𝒩 (n : ℕ) => pReg x.2 (r - 3 * stp L) Set.univ) (v n) (fin_le n) (hFb n)
      (fun w w' h => StepsComp.regC_eq 𝒟 w w' h) (by linarith) (fun w => StepsComp.regC_pt 𝒟 hr1 Set.univ hfit hε0L w) (hvs n)
    refine ⟨y, stateC_mono Em h1 hL0.le le_rfl ?_ (by rw [mul_one]; gcongr; exact le_abs_self _) fun x => ?_, h2.trans ?_⟩
    · have h3 := mul_le_mul_of_nonneg_left hY₁ (show 0 ≤ 1 + 1 / (8 * Real.log L) by linarith)
      rwa [mul_div_cancel₀ _ (by linarith : 1 + 1 / (8 * Real.log L) ≠ 0)] at h3
    · have h3 := StepsOne.pReg_nb (r := r - 3 * stp L) (s := 4 * stp L) (x : NIx 𝒯 𝒩 (n : ℕ)).2
      have h4 : L ^ (1 / 4 : ℝ) / 4 = 4 * stp L := by rw [hstp]; ring
      change IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ) / 4) _ ⊆ _
      rw [h4]
      rwa [show r - 3 * stp L - 4 * stp L = r - 7 * stp L by ring] at h3
    · rw [mul_one]; gcongr; exact le_abs_self _
  choose y hy1 hy2 using hex
  have hCq : |Cs| * (D * q) ≤ (|Cs| + 1) * D * q := by nlinarith [mul_nonneg hD0 hq]
  refine ⟨fun n z p π => StepsComp.image_perm Em 𝒟 hm hb (fin_le n) hL1 hΘ (fun w p => hbdd 𝒯 (I.ι w) (𝒩 w) n p hfit (fin_le n)) u z p π _ rfl,
    fun n => stateC_mono Em (hvs n) hL0.le (min_le_right _ _) (by linarith) (by nlinarith [mul_nonneg (abs_nonneg Cs) (mul_nonneg hD0 hq)]) fun _ => subset_rfl, y,
    ⟨fun n x => StepsComp.blk_occ hL1 (hFb n) (v n) (fun x => (hvs n).occupied x) _ rfl x, fun n x hx => StepsComp.blk_full 𝒟 hL1 hΘ (hFb n) (v n) _ rfl x hx,
      fun n => stateC_mono Em (hy1 n) hL0.le (min_le_left _ _) le_rfl hCq fun _ => subset_rfl, fun n => (hy2 n).trans (mul_le_mul_of_nonneg_right hCq hX.le)⟩⟩

end core

end IsingCompleteness.Bst
