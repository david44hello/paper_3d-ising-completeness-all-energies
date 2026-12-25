-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoCount
public import IsingCompleteness.Calculus.StepsTwoMove
public import IsingCompleteness.Calculus.Steps

/-!
# Two cuttings: names with different groupings, frames, and numbers

Where the cutoffs are one, a symbol does not vanish only for names with the same groupings (`matched`), by the conditions `sep` and `Reach`. The remaining lemmas of this file are the frames of the finer cutting and numbers for large scales.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

section matched
variable {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)} {ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)} {n' : ℕ}

/-- **Names between which the symbol does not vanish have the same groupings.** -/
theorem matched {P P₁ : CalcParam} (𝒟 : OpData P) (𝒟₁ : OpData P₁) {K : ℕ → ℝ} {L L' A e s₁ : ℝ} {Ψ : Sym I J} (hΨ : IsSym P K L A Ψ) (hLL : L ≤ L') (hLL' : L' ≤ 2 * L) (he : 0 ≤ e) (hs₁ : 0 ≤ s₁) (hn' : n' ≤ P.n₀)
    (hκ : n' * s₁ + 2 * P.Y * e ≤ 𝒟.κ / 2) (hε : 4 * e + 4 * (s₁ / P.m) ≤ P.ε₀) (hbase : ∀ d, 2 * dist (𝒯₁.z d) (𝒯.z (θ d)) ≤ e * L') (h𝒩 : ∀ w i d, (i, d) ∈ 𝒩₁ w → (i, θ d) ∈ 𝒩 w) (hR : Reach 𝒟 𝒯 L' 𝒩 ℳ Ψ)
    (x : NIx 𝒯₁ 𝒩₁ n') (y : NIx 𝒯₁ ℳ₂ n') {l : Fin n' → Pt} (hl : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ s₁) (h0 : blkF 𝒟₁ L Ψ x y l ≠ 0) : common θ 𝒩 ℳ P.n₀ x y = 1 := by
  classical
  have hL := hΨ.scale_pos
  have hm := P.m_pos
  have hE : ∀ i, 7 / 8 * P.m < (l i).1 := fun i => by have := (hl.1 i).1; linarith
  have hE0 : ∀ i, 0 < (l i).1 := fun i => lt_trans (by positivity) (hE i)
  have hi : ids x.2 = ids y.2 := by
    by_contra hc
    rw [blkF_eq_zero 𝒟₁ hc] at h0; exact h0 rfl
  have h1 : Ψ x.1 y.1 n' x.2.fac y.2.fac (cfg L (nbase x) l) ≠ 0 := by
    rw [blkF_eq_blk 𝒟₁ hi] at h0; exact (blk_ne 𝒟₁ n' h0).2
  have hroom : Room P.m P.Y (1 / 6) (cfg L (nbase x) l) := (room_cfg n').2 (Room.mono hm (Blk.Y_pos P) (by norm_num) (by norm_num) hl)
  refine common_one hn' h𝒩 x y (fun i j => ?_) fun i => ?_
  · -- the coincidences
    by_cases hij : θ (ids x.2 i) = θ (ids x.2 j)
    swap
    · refine ⟨fun h => absurd (congrArg Prod.snd h) hij, fun h => absurd ?_ hij⟩
      have h2 : θ (ids y.2 i) = θ (ids y.2 j) := congrArg Prod.snd h
      rwa [← hi] at h2
    have hiff : x.2.fac i = x.2.fac j ↔ y.2.fac i = y.2.fac j := by
      by_contra hc
      have h2 := hΨ.sep x.1 y.1 n' x.2.fac y.2.fac _ hroom h1 i j hc
      let σ : Fin n' → Fin n' := fun c => if θ (ids x.2 c) = θ (ids x.2 i) then i else c
      have hσ : ∀ c, θ (ids x.2 (σ c)) = θ (ids x.2 c) := fun c => by
        simp only [σ]; split_ifs with h
        · exact h.symm
        · rfl
      have h3 := group_close (σ := σ) (z := fun j => 𝒯.z (θ (ids x.2 j))) (y := nbase x) hm hL hLL' he (fun c => (gap_norm _ _ _ _).trans (by rw [hσ c]; exact hbase _)) hε hE hk i j
        (by simp only [σ, hij, ite_eq_left])
      have h4 := h2.trans h3
      have h5 := le_of_mul_le_mul_right h4 hL
      linarith [P.ε₀_small, P.ε₀_pos]
    constructor
    · intro h
      have h3 : x.2.fac i = x.2.fac j := (Prod.ext_iff.1 h).1
      exact Prod.ext (hiff.1 h3) (by change θ (ids y.2 i) = θ (ids y.2 j); rw [← hi]; exact hij)
    · intro h
      have h3 : y.2.fac i = y.2.fac j := (Prod.ext_iff.1 h).1
      exact Prod.ext (hiff.2 h3) hij
  · -- the new cells
    have hsurj : Function.Surjective (id : Fin n' → Fin n') := Function.surjective_id
    have hgap : ∀ c, ‖gap (fun j => 𝒯.z (θ (ids x.2 j))) (nbase x) c (id c)‖ ≤ e * L' := fun c => (gap_norm _ _ _ _).trans (hbase _)
    obtain ⟨-, hc⟩ := group_room (σ := id) 𝒟 he hs₁ hL hLL hsurj hgap hκ hl hk
    have hmer := hΨ.merge x.1 y.1 n' n' id x.2.fac y.2.fac _ _ hsurj (group_merged (z := fun j => 𝒯.z (θ (ids x.2 j))) (y := nbase x) (L := L) (hL.trans_le hLL) hsurj hE0) hroom fun c c' hcc => by
      have : c = c' := hcc
      rw [this, sub_self, norm_zero]; have := P.ε₀_pos; positivity
    have h2 := hR x.1 y.1 n' x.2.fac (fun j => θ (ids x.2 j)) y.2.fac (groupVars id (fun j => 𝒯.z (θ (ids x.2 j))) (nbase x) L L' l) (fun j => h𝒩 _ _ _ (x.2.2.2 j)) (by
      rw [blk_eq, hc, ← hmer, Complex.ofReal_one, one_mul]
      exact h1) i
    have h3 : crs θ y.2 i = (y.2.fac i, θ (ids x.2 i)) := by unfold crs; rw [hi]
    rw [h3]; exact h2

end matched

section state
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- States are states with weaker bounds. -/
theorem tw_state_mono {I : Idx} {c c' L Y Y' q q' : ℝ} {B B' : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (hL : 0 ≤ L) (hc : c' ≤ c) (hY : Y ≤ Y') (hq : q ≤ q') (hB : ∀ w, B w ⊆ B' w) : IsState Em c' L Y' q' B' v := by
  have hq0 := tw_state_nonneg Em h
  have he : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) :=
    mul_le_mul hq (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity)))) (Real.exp_pos _).le (hq0.trans hq)
  have hsum : ∀ s : Finset I.W, ∑ w ∈ s, tw_tl Em (B' w) (v w) ^ 2 ≤ (q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) ^ 2 := fun s =>
    (Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (tw_tl_nonneg Em _ _) (tw_tl_mono Em (hB w) (v w)) 2).trans ((tw_state_tail Em h s).trans (pow_le_pow_left₀ (by positivity) he 2))
  have hs : Summable fun w => tw_tl Em (B' w) (v w) ^ 2 := summable_of_sum_le (fun w => sq_nonneg _) hsum
  obtain ⟨u, hu, hvu⟩ := h.energy
  exact ⟨h.occupied, ⟨u, fun w => energiesIn_mono (Set.Iic_subset_Iic.2 hY) (hu w), hvu.trans he⟩, h.norm.trans hq, hs, hs.tsum_le_of_sum_le hsum⟩

/-- **The frames of the finer cutting**, whose lists have at most `K₀ e^{2 L^{1/40}}` members. -/
theorem frame_fine (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε K₀ : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)), 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ K₀ * Real.exp (2 * L ^ (1 / 40 : ℝ))) → FrameB Em N₀ 𝒩 := by
  classical
  obtain ⟨d₁, h₁⟩ := synthesis_le Em hIn hω N₀ N₀
  obtain ⟨d₂, h₂⟩ := parts_le Em hIn hω N₀ N₀
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop (max d₁ d₂), tw_ev_exp (|ε| + |K₀|) 2 1 (1 / 30) (1 / 40) one_pos (by norm_num) (by norm_num), ev_dom 1 (1 / 40) 0 le_rfl (by norm_num)] with L hd hnum hlog
  intro 𝒯 I 𝒩 hfit hcard
  have hL : 1 ≤ L := hnum.1
  have hL0 : 0 < L := by linarith
  have hX : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
  have e1 : (L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ) = L ^ (1 / 30 : ℝ) := by rw [← Real.rpow_mul hL0.le]; norm_num
  have h9 : (|ε| + |K₀|) * Real.exp (2 * L ^ (1 / 40 : ℝ)) ≤ Real.exp ((L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := by
    rw [e1]
    have := hnum.2
    rw [one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at this
    exact this
  have hLe : L ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)) := by
    have h10 := hlog.2
    have h11 := Real.log_nonneg hL
    rw [Real.rpow_zero] at h10
    calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
      _ ≤ _ := Real.exp_le_exp.2 (((by linarith : Real.log L ≤ 1 * (1 + Real.log L + 1)).trans h10).trans (le_mul_of_one_le_left hX one_le_two))
  have hs' : ε * L ≤ Real.exp ((L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := by
    refine le_trans ?_ h9
    calc ε * L ≤ |ε| * Real.exp (2 * L ^ (1 / 40 : ℝ)) := mul_le_mul (le_abs_self _) hLe hL0.le (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K₀]) (Real.exp_pos _).le
  have hc' : ∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp ((L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := fun w => by
    refine (hcard w).trans (le_trans ?_ h9)
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₀, abs_nonneg ε]) (Real.exp_pos _).le
  constructor
  · intro n hn w hw v
    have h3 := h₂ 𝒯 _ _ (I.ι w) (𝒩 w) ((le_max_right _ _).trans hd) hs' hfit (hc' w) hw v
    have h4 := (Finset.single_le_sum (f := fun n : Fin (N₀ + 1) => ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (𝒩 w) n, ‖Em.part p.fac p.cell v‖ ^ 2)
      (fun n _ => by positivity) (Finset.mem_univ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (N₀ + 1)))).trans h3
    have hf : (0 : ℝ) < n.factorial := by positivity
    change ((n.factorial : ℝ))⁻¹ * _ ≤ _ at h4
    rw [inv_mul_le_iff₀ hf] at h4
    linarith
  · intro n hn w hw y hy
    set n' : Fin (N₀ + 1) := ⟨n, Nat.lt_succ_of_le hn⟩ with hn'
    set Y : ∀ n : Fin (N₀ + 1), Names 𝒯 (𝒩 w) n → T.HH (Fin n) := Function.update (fun _ _ => 0) n' y with hY
    have hYn : Y n' = y := Function.update_self _ _ _
    have hY0 : ∀ m, m ≠ n' → Y m = fun _ => 0 := fun m hm => Function.update_of_ne hm _ _
    have h3 := h₁ 𝒯 _ _ (I.ι w) (𝒩 w) ((le_max_left _ _).trans hd) hs' hfit (hc' w) hw Y fun m p => by
      by_cases hm : m = n'
      · subst hm; rw [hYn]; exact hy p
      · rw [hY0 m hm]; exact map_zero _
    rw [Finset.sum_eq_single n' (fun m _ hm => by rw [hY0 m hm]; simp) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single n' (fun m _ hm => by rw [hY0 m hm]; simp) (fun h => absurd (Finset.mem_univ _) h), hYn] at h3
    have hf : (0 : ℝ) < n.factorial := by positivity
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow] at h3
    change ((n.factorial : ℝ))⁻¹ ^ 2 * _ ≤ 2 * (((n.factorial : ℝ))⁻¹ * _) at h3
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h3
    calc _ ≤ _ := h3
      _ = _ := by field_simp; rfl

end state

/-! ### Numbers -/

/-- The large motions are negligible. -/
theorem tail_num {δ : ℝ} (hδ : 0 < δ) (n₀ N : ℕ) (hn₀ : 5 * (n₀ : ℝ) * δ ≤ 1 / 50) : ∃ (N' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ L L' : ℝ, 1 ≤ L → L ≤ L' → L' ≤ 2 * L → ∀ n ≤ n₀, (L' ^ δ / L ^ (2 * δ)) ^ N' * (L' ^ δ) ^ (5 * n) ≤ C * L ^ (-(N : ℝ)) := by
  obtain ⟨N', hN'⟩ := exists_nat_ge ((N + 1) / δ)
  rw [div_le_iff₀ hδ] at hN'
  refine ⟨N', ((2 : ℝ) ^ δ) ^ N' * 2, by positivity, fun L L' hL hLL hLL' n hn => ?_⟩
  have hL0 : 0 < L := by linarith
  have hL'0 : 0 < L' := by linarith
  have h1 : L' ^ δ / L ^ (2 * δ) ≤ (2 : ℝ) ^ δ * L ^ (-δ) := by
    rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hL0, show -δ + 2 * δ = δ by ring, ← Real.mul_rpow (by norm_num) hL0.le]
    exact Real.rpow_le_rpow hL'0.le hLL' hδ.le
  have h2 : (L' ^ δ) ^ (5 * n) ≤ 2 * L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL'0.le]
    have h3 : δ * ((5 * n : ℕ) : ℝ) ≤ 1 := by
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
      push_cast; nlinarith
    calc _ ≤ L' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hL.trans hLL) h3
      _ ≤ _ := by rw [Real.rpow_one]; exact hLL'
  have h4 : (L ^ (-δ)) ^ N' * L ≤ L ^ (-(N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    nth_rw 2 [← Real.rpow_one L]
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc _ ≤ ((2 : ℝ) ^ δ * L ^ (-δ)) ^ N' * (2 * L) := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2 (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ δ) ^ N' * 2 * ((L ^ (-δ)) ^ N' * L) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Exponentially small errors are negligible, with the number of the names and a power of the scale as factors. -/
theorem small_num (a c : ℝ) (hc : 0 < c) (N : ℕ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Real.exp (a * L ^ (1 / 40 : ℝ)) * L * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(N : ℝ)) := by
  filter_upwards [tw_ev_exp 1 (a + (N + 1)) c (1 / 20) (1 / 40) hc (by norm_num) (by norm_num), ev_dom 1 (1 / 40) 0 le_rfl (by norm_num)] with L h1 h2
  have hL : 1 ≤ L := h1.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  refine ⟨hL, ?_⟩
  have h3 : Real.log L ≤ L ^ (1 / 40 : ℝ) := by
    have h10 := h2.2
    rw [Real.rpow_zero] at h10
    exact (by linarith : Real.log L ≤ 1 * (1 + Real.log L + 1)).trans h10
  have h4 : L ^ ((N : ℝ) + 1) ≤ Real.exp ((N + 1) * L ^ (1 / 40 : ℝ)) := by
    rw [Real.rpow_def_of_pos hL0]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 := h1.2
  rw [one_mul, add_mul, Real.exp_add] at h5
  have h6 : Real.exp (a * L ^ (1 / 40 : ℝ)) * L ^ ((N : ℝ) + 1) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) (Real.exp_pos _).le).trans h5
  have h7 : L = L ^ (-(N : ℝ)) * L ^ ((N : ℝ) + 1) := by rw [← Real.rpow_add hL0, neg_add_cancel_left, Real.rpow_one]
  have h8 : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  calc _ = L ^ (-(N : ℝ)) * (Real.exp (a * L ^ (1 / 40 : ℝ)) * L ^ ((N : ℝ) + 1) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by
        nth_rw 2 [h7]; ring
    _ ≤ L ^ (-(N : ℝ)) * 1 := mul_le_mul_of_nonneg_left h6 h8
    _ = _ := mul_one _

end Steps
end IsingCompleteness
