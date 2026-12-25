-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsSyn
public import IsingCompleteness.Calculus.BlockState

/-!
# The image of a state under the operator of a cutting
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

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

theorem state_zero {c L Y q : ℝ} {B : Reg I} (hq : 0 ≤ q) : IsState Em c L Y q B (0 : T.Fam I) := by
  have h0 : ∀ w, tl Em (B w) ((0 : T.Fam I) w) ^ 2 = 0 := fun w => by unfold tl; simp
  refine ⟨fun w => map_zero _, ⟨0, fun w g _ _ => map_zero _, by simp; positivity⟩, by simpa using hq, ?_, ?_⟩
  · exact summable_zero.congr fun w => (h0 w).symm
  · unfold tailSq
    have : (fun w => ‖Em.emb _ ((0 : T.Fam I) w) - S.KE ω (B w) (Em.emb _ ((0 : T.Fam I) w))‖ ^ 2) = fun _ => 0 := funext h0
    rw [this, tsum_zero]; positivity

/-- Finite sums of states are states. -/
theorem state_sum {k : ℕ} {c L Y q : ℝ} {B : Reg I} {v : Fin k → T.Fam I} (h : ∀ i, IsState Em c L Y q B (v i)) (hq : 0 ≤ q) : IsState Em c L Y (k * q) B (∑ i, v i) := by
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  choose u hu hvu using fun i => (h i).energy
  have hsw : ∀ (f : Fin k → T.Fam I) (w : I.W), (∑ i, f i) w = ∑ i, f i w := fun f w => by rw [lp.coeFn_sum, Finset.sum_apply]
  have hsum : ∀ s : Finset I.W, ∑ w ∈ s, tl Em (B w) ((∑ i, v i) w) ^ 2 ≤ (k * q * e) ^ 2 := fun s => by
    have h1 : ∀ w ∈ s, tl Em (B w) ((∑ i, v i) w) ^ 2 ≤ k * ∑ i, tl Em (B w) (v i w) ^ 2 := fun w _ => by
      rw [hsw]
      refine (pow_le_pow_left₀ (tl_nonneg Em _ _) (tl_sum Em _ _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_))
      rw [Finset.card_univ, Fintype.card_fin]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc (k : ℝ) * ∑ i, ∑ w ∈ s, tl Em (B w) (v i w) ^ 2 ≤ k * ∑ _i : Fin k, (q * e) ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => state_tail Em (h i) s) (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hs : Summable fun w => tl Em (B w) ((∑ i, v i) w) ^ 2 := summable_of_sum_le (fun w => sq_nonneg _) hsum
  refine ⟨fun w => ?_, ⟨∑ i, u i, fun w => ?_, ?_⟩, ?_, hs, hs.tsum_le_of_sum_le hsum⟩
  · change T.occ _ = _
    rw [hsw, map_sum]; exact Finset.sum_congr rfl fun i _ => (h i).occupied w
  · rw [hsw]; exact energies_sum _ _ fun i _ => hu i w
  · rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ _i : Fin k, q * e := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hvu i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · calc _ ≤ ∑ _i : Fin k, q := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).norm)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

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

theorem gain_three {L Y : ℝ} (hl : 1 ≤ Real.log L) (hY : 0 ≤ Y) : gain L * ((1 + 1 / (8 * Real.log L)) * (gain L * Y)) ≤ (1 + 1 / (2 * Real.log L)) * Y := by
  set a := 1 / (16 * Real.log L) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 16 := by rw [ha]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e1 : 1 / (8 * Real.log L) = 2 * a := by rw [ha]; field_simp; norm_num
  have e2 : 1 / (2 * Real.log L) = 8 * a := by rw [ha]; field_simp; norm_num
  have e3 : gain L = 1 + a := rfl
  rw [e1, e2, e3]
  have h0 : a * a ≤ a * (1 / 16) := mul_le_mul_of_nonneg_left ha1 ha0.le
  have h0' : a * (a * a) ≤ a * (1 / 16) := mul_le_mul_of_nonneg_left (by nlinarith) ha0.le
  have h1 : (1 + a) * ((1 + 2 * a) * (1 + a)) ≤ 1 + 8 * a := by
    calc _ = 1 + 4 * a + 5 * (a * a) + 2 * (a * (a * a)) := by ring
      _ ≤ _ := by linarith
  calc _ = (1 + a) * ((1 + 2 * a) * (1 + a)) * Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hY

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

/-- If the energies are negative, a state is exponentially small. -/
theorem state_neg {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (hY : Y < 0) : ‖v‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  obtain ⟨u, hu, hvu⟩ := state_low Em h
  have h0 : u = 0 := lp.ext (funext fun w => eq_zero_of_energies (hu w).1 (hu w).2 (hY.trans_le (by have := T.m_pos; positivity)))
  rwa [h0, sub_zero] at hvu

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

set_option maxHeartbeats 1600000 in
/-- **The image** of a state on the cells is, up to a negligible vector, a state on the new cells. -/
theorem image_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∀ c > 0, ∃ c' > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z))
    (Ψ : Sym I J) (A r q Y' : ℝ) (v : T.Fam I) (X : Set Plane), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → (∀ z, ((𝒩' z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → IsSym P K L A Ψ →
      L ^ (1 / 3 : ℝ) / 8 ≤ r → Y' ≤ 41 / 40 * P.Y → IsState Em c L Y' q (fun w => inner 𝒯 (𝒩 w) r X) v →
        ∃ y : T.Fam J, IsState Em c' L ((1 + 1 / (2 * Real.log L)) * Y') (C * A * q) (fun z => inner 𝒯 (𝒩' z) (r - 2 * L ^ (1 / 4 : ℝ)) (Metric.cthickening (L ^ (1 / 4 : ℝ)) X)) y ∧ ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v - y‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  intro c hc
  have hY0 := Y_pos P
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨c₁, hc₁, hst⟩ := blk_state Em hIn hω hm K' P.n₀ (c / 2) (half_pos hc)
  obtain ⟨C₂, hC₂, hsyn⟩ := syn_state Em 𝒟 hIn hω hm c₁ hc₁
  obtain ⟨C₀, L₀, hL₀, hC₀, hbd⟩ := opCut_bound Em 𝒟 hIn hω hm K
  obtain ⟨L₃, -, hfr⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  refine ⟨c₁ / 2, half_pos hc₁, fun N => ?_⟩
  obtain ⟨C₁, L₁, hst⟩ := hst N
  set D : ℝ := Real.sqrt (2 * P.n₀.factorial) with hD
  set C : ℝ := C₀ + (P.n₀ + 1) * (C₂ * (|C₁| * D) + 2 * (|C₁| * D)) with hC
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, (eventually_atTop.1 (((((ana_state Em 𝒟 hIn hω hm c hc).and hsyn).and (ev_margin.and (ev_gain P.Y (21 / 20) hY0 (by norm_num)))).and ((eventually_ge_atTop (max L₀ (max L₁ L₃))).and (ev_negl c hc N))))).choose, ?_⟩
  intro L hL 𝒯 I J 𝒩 𝒩' Ψ A r q Y' v X hfit h𝒩 h𝒩' hΨ hr hY hv
  obtain ⟨⟨⟨hana, hsyn⟩, ⟨hL1, hlog, hs0, hs, hs3⟩, hgain⟩, hLm, -, hneg⟩ := (eventually_atTop.1 (((((ana_state Em 𝒟 hIn hω hm c hc).and hsyn).and (ev_margin.and (ev_gain P.Y (21 / 20) hY0 (by norm_num)))).and
    ((eventually_ge_atTop (max L₀ (max L₁ L₃))).and (ev_negl c hc N))))).choose_spec L hL
  have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans hLm
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLm)
  have hLL₃ : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLm)
  have hLp : 0 ≤ L := by linarith
  have hA := hΨ.amp
  have hq := state_nonneg Em hv
  have hLN : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  obtain ⟨hLe, hfr⟩ := hfr L hLL₃
  have hb := hfr 𝒯 I 𝒩 hfit h𝒩
  have hb' := hfr 𝒯 J 𝒩' hfit h𝒩'
  have hCC₀ : C₀ ≤ C := le_add_of_nonneg_right (by positivity)
  rcases lt_or_ge Y' 0 with hYn | hYn
  · -- no energy
    refine ⟨0, state_zero Em (by positivity), ?_⟩
    rw [sub_zero]
    have h1 := (hbd L hLL₀ L 𝒯 I J 𝒩 𝒩' Ψ A le_rfl hLe hfit h𝒩 h𝒩' hΨ).1
    have h2 := state_neg Em hv hYn
    calc _ ≤ (C₀ * A * L ^ (1 / 50 : ℝ)) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := (ContinuousLinearMap.le_of_opNorm_le _ h1 v).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C₀ * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ C * A * q * L ^ (-(N : ℝ)) := by gcongr
  -- the blocks
  obtain ⟨hg1, hg2⟩ := hgain Y' hY
  have hstep : ∀ n : Fin (P.n₀ + 1), ∃ y : T.Fam J, IsState Em (c₁ / 2) L ((1 + 1 / (2 * Real.log L)) * Y') (C₂ * (|C₁| * D) * A * q) (fun z => inner 𝒯 (𝒩' z) (r - 2 * L ^ (1 / 4 : ℝ)) (Metric.cthickening (L ^ (1 / 4 : ℝ)) X)) y ∧
      ‖cutN Em 𝒟 hm hb hb' (Nat.lt_succ_iff.1 n.2) L Ψ v - y‖ ≤ 2 * (|C₁| * D) * A * q * L ^ (-(N : ℝ)) := fun n => by
    have hn := Nat.lt_succ_iff.1 n.2
    set x : Pl T (NIx 𝒯 𝒩 n) n := anaP Em 𝒟 hm hb hn v with hx
    have hxs := hana 𝒯 I 𝒩 hb n hn r Y' q X v hfit h𝒩 (by linarith) hY hv
    have hF := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL1 hn hΨ
    obtain ⟨(y : Pl T (NIx 𝒯 𝒩' n) n), hy, hyd⟩ := hst L hLL₁ _ _ n _ _ _ A (D * q) (gain L * Y') (fun x : NIx 𝒯 𝒩 n => pReg x.2 (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (fun y : NIx 𝒯 𝒩' n => pReg y.2 (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) x hn hF
      (fun w w' h => reg_eq 𝒟 w w' h) hg2 (fun w => reg_pt 𝒟 hLp (by linarith) _ hfit w) hxs
    have hq1 : 0 ≤ A * (D * q) := by positivity
    have hy' : IsState Em c₁ L ((1 + 1 / (8 * Real.log L)) * (gain L * Y')) (|C₁| * A * (D * q)) (I := Idx.pts (NIx 𝒯 𝒩' n) n) (fun y => pReg y.2 (r - 7 * stp L) (Metric.cthickening (7 * stp L) X)) y := by
      refine state_mono Em hy hLp le_rfl le_rfl (by gcongr; exact le_abs_self _) fun w => ?_
      have h1 := pReg_nbhd (w : NIx 𝒯 𝒩' n).2 (r := r - 3 * stp L) (s := 4 * stp L) (t := 3 * stp L) (by positivity) (by positivity) X
      have h2 : L ^ (1 / 4 : ℝ) / 4 = 4 * stp L := by rw [hs]; ring
      rw [show r - 3 * stp L - 4 * stp L = r - 7 * stp L by ring, show 4 * stp L + 3 * stp L = 7 * stp L by ring] at h1
      change nbhd (L ^ (1 / 4 : ℝ) / 4) _ ⊆ _
      rw [h2]; exact h1
    have hz := hsyn 𝒯 J 𝒩' hb' n hn (r - 7 * stp L) _ _ (Metric.cthickening (7 * stp L) X) y hfit h𝒩' (by linarith) hg1 hy'
    refine ⟨synP Em 𝒟 hm hb' hn (full 𝒩' n y), state_mono Em hz hLp le_rfl (gain_three hlog hYn) (le_of_eq (by ring)) fun w => ?_, ?_⟩
    · rintro p ⟨⟨c', hc', hp⟩, hpX⟩
      refine ⟨⟨c', hc', fun u hu => hp u (by linarith)⟩, ?_⟩
      have h1 := Metric.cthickening_cthickening_subset (show 0 ≤ 3 * stp L by positivity) (show 0 ≤ 7 * stp L by positivity) X hpX
      exact Metric.cthickening_mono (by linarith) X h1
    · have h1 : cutN Em 𝒟 hm hb hb' hn L Ψ v - synP Em 𝒟 hm hb' hn (full 𝒩' n y) = synP Em 𝒟 hm hb' hn (full 𝒩' n (blkP 𝒟 L 𝒩 𝒩' Ψ n x - y)) := by
        rw [map_sub, map_sub, full_blk 𝒟 hL1 hΨ, cutN_apply]
      rw [h1]
      have h2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      have h3 : ‖full 𝒩' n (blkP 𝒟 L 𝒩 𝒩' Ψ n x - y)‖ ≤ C₁ * A * (D * q) * L ^ (-(N : ℝ)) := (full_norm 𝒩' n _).trans hyd
      calc _ ≤ 2 * (C₁ * A * (D * q) * L ^ (-(N : ℝ))) := (synP_norm Em 𝒟 hm hb' hn _).trans (mul_le_mul h2 h3 (norm_nonneg _) (by norm_num))
        _ ≤ 2 * (|C₁| * A * (D * q) * L ^ (-(N : ℝ))) := by gcongr; exact le_abs_self _
        _ = _ := by ring
  choose y hy hyd using hstep
  have hCq : 0 ≤ C₂ * (|C₁| * D) * A * q := by positivity
  refine ⟨∑ n, y n, state_mono Em (state_sum Em hy hCq) hLp le_rfl le_rfl ?_ fun _ => subset_rfl, ?_⟩
  · push_cast
    have h1 : (P.n₀ + 1 : ℝ) * (C₂ * (|C₁| * D)) ≤ C := by
      have h0 : 0 ≤ (P.n₀ + 1 : ℝ) * (2 * (|C₁| * D)) := by positivity
      rw [hC]; linarith
    calc (P.n₀ + 1 : ℝ) * (C₂ * (|C₁| * D) * A * q) = (P.n₀ + 1 : ℝ) * (C₂ * (|C₁| * D)) * A * q := by ring
      _ ≤ _ := by gcongr
  · rw [opCut_eq_sum Em 𝒟 hm hb hb' hL1 hΨ, _root_.sum_apply, ← Finset.sum_sub_distrib]
    have h1 : (P.n₀ + 1 : ℝ) * (2 * (|C₁| * D)) ≤ C := by
      have h0 : 0 ≤ (P.n₀ + 1 : ℝ) * (C₂ * (|C₁| * D)) := by positivity
      rw [hC]; linarith
    calc _ ≤ ∑ _n : Fin (P.n₀ + 1), 2 * (|C₁| * D) * A * q * L ^ (-(N : ℝ)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hyd n)
      _ = (P.n₀ + 1 : ℝ) * (2 * (|C₁| * D)) * A * q * L ^ (-(N : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by gcongr

end image

end Steps
end IsingCompleteness
