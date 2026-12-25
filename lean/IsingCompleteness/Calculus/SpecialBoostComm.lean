-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostFlat
public import IsingCompleteness.Calculus.StepsFlowBlk

/-!
# The commutator of the block of a flat symbol with a motion

`comm_n`: for a cutting with small cells the commutator of the block of a flat symbol with a motion of bounded parameter is of the order `1/L` on parts near states, and negligible on the image of a diagonal symbol that vanishes where the symbol is not constant. The cutoff of the block is replaced by a
wider one, which changes nothing on states.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Steps Blk
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section lin

theorem isMat_mono {R R' : ℝ} {K K' : ℕ → ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsMat R K 1 1 z z' F) (hR : R ≤ R') (hK : ∀ N, K N ≤ K' N) : IsMat R' K' 1 1 z z' F := by
  have hb : ∀ N : ℕ, K N * 1 * 1 ^ N ≤ K' N * 1 * 1 ^ N := fun N => by rw [one_pow, mul_one, mul_one, mul_one, mul_one]; exact hK N
  exact ⟨h.lam_pos, h.amp, h.base, h.smooth, fun w w' l hl => (h.supp w w' l hl).trans hR, fun N w l s => (h.row N w l s).trans (hb N), fun N w' l s => (h.col N w' l s).trans (hb N)⟩

theorem gF_sub {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (g₁ g₂ : (Fin n → Pt) → ℝ) (L : ℝ) (Ψ : Sym I J) (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) :
    gF (fun l => g₁ l - g₂ l) L Ψ x y = fun l => gF g₁ L Ψ x y l - gF g₂ L Ψ x y l := by
  funext l
  unfold gF gB
  split_ifs
  · push_cast; ring
  · rw [sub_zero]

variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The operator depends linearly on the cutoff. -/
theorem bO_gF_sub {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} {g₁ g₂ : (Fin n → Pt) → ℝ} {L : ℝ} {Ψ : Sym I J} {R₁ R₂ R₃ : ℝ} {K₁ K₂ K₃ : ℕ → ℝ}
    (h₁ : IsMat R₁ K₁ 1 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (gF g₁ L Ψ)) (h₂ : IsMat R₂ K₂ 1 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (gF g₂ L Ψ))
    (h₃ : IsMat R₃ K₃ 1 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (gF (fun l => g₁ l - g₂ l) L Ψ)) (v : PlB T (NIx 𝒯 𝒩 n) n) :
    bO T (fun x : NIx 𝒯 𝒩 n => nbase x) L (gF (fun l => g₁ l - g₂ l) L Ψ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩' n → (Fin n → Pt) → ℂ) v =
      bO T (fun x : NIx 𝒯 𝒩 n => nbase x) L (gF g₁ L Ψ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩' n → (Fin n → Pt) → ℂ) v - bO T (fun x : NIx 𝒯 𝒩 n => nbase x) L (gF g₂ L Ψ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩' n → (Fin n → Pt) → ℂ) v := by
  refine lp.ext (funext fun y => ?_)
  rw [lp.coeFn_sub, Pi.sub_apply]
  have h := bO_hasSum (T := T) (L := L) h₃ v y
  have e : ∀ x : NIx 𝒯 𝒩 n, T.quant (nbase x) L (gF (fun l => g₁ l - g₂ l) L Ψ x y) (v x) = T.quant (nbase x) L (gF g₁ L Ψ x y) (v x) - T.quant (nbase x) L (gF g₂ L Ψ x y) (v x) := fun x => by
    rw [gF_sub]
    exact StepsFlow.quant_sub (T := T) (h₁.smooth x y) (h₁.compact x y) (h₂.smooth x y) (h₂.compact x y) (nbase x) L (v x)
  simp only [e] at h
  exact h.unique ((bO_hasSum (T := T) (L := L) h₁ v y).sub (bO_hasSum (T := T) (L := L) h₂ v y))

/-- Without clusters there is nothing to move. -/
theorem VL_zero (W : Type) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) (v : PlB T W 0) : VL T W 0 L a v = v := by
  refine lp.ext (funext fun w => ?_)
  rw [VL_apply]
  have e : V₁c T 0 L a = ContinuousLinearMap.id ℂ (T.HH (Fin 0)) := by
    unfold V₁c ScalingLimit.expoN
    have h : (fun i : Fin 0 => T.expo ((0 : Fin 0 → Plane) i) L a) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun i => i.elim0
    rw [h]; exact HT.map_id
  rw [e]; rfl

end lin

section comm
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

set_option maxHeartbeats 3200000 in
/-- **The commutator of the block of a flat symbol with a motion.** -/
theorem comm_n (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (Ψ : Sym I I) (q δ : ℝ) (a : Vec3 × (ℝ × ℝ))
    (n : ℕ) (w y : PlB T (NIx 𝒯 𝒩 n) n), n ≤ P.n₀ → IsSym P K L 1 Ψ → Flat P K L 1 Ψ → (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K 0 * L) → ‖a‖ ≤ 1 →
      IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (cel L)) y → IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (cel L)) (VL T (NIx 𝒯 𝒩 n) n L a y) → ‖w - y‖ ≤ δ →
        ‖(Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n (VL T (NIx 𝒯 𝒩 n) n L a w) : PlB T (NIx 𝒯 𝒩 n) n) - VL T (NIx 𝒯 𝒩 n) n L a (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n w)‖ ≤ C * (L⁻¹ * q + L ^ (1 / 50 : ℝ) * δ + q * L ^ (-(N : ℝ))) ∧
        ∀ (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ), IsSym P K L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) → Flat P K L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) →
          (∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in nhds l, ξ w n o l' = 1) → ∀ v : PlB T (NIx 𝒯 𝒩 n) n, IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (cel L)) v →
            w = Steps.blkP 𝒟 L 𝒩 𝒩 (Sym.diag fun w n o l => 1 - ξ w n o l) n v →
              ‖(Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n (VL T (NIx 𝒯 𝒩 n) n L a w) : PlB T (NIx 𝒯 𝒩 n) n) - VL T (NIx 𝒯 𝒩 n) n L a (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n w)‖ ≤ C * (L ^ (1 / 50 : ℝ) * δ + q * L ^ (-(N : ℝ))) := by
  classical
  have hm0 := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε₀ := P.ε₀_pos
  choose gw hgw hgw1 using fun n => wide_exists 𝒟 n
  have hgd : ∀ n, Cf P (fun l => gw n l - cutf 𝒟 n l) := fun n => (hgw n).sub_cf (cutf_cf 𝒟 n)
  obtain ⟨R₁, K₁, hR₁, hK₁, hm₁⟩ := flat_mat gw hgw K P.n₀
  obtain ⟨R₂, K₂, hR₂, hK₂, hm₂⟩ := flat_mat (fun n => cutf 𝒟 n) (fun n => cutf_cf 𝒟 n) K P.n₀
  obtain ⟨R₃, K₃, hR₃, hK₃, hm₃⟩ := flat_mat (fun n l => gw n l - cutf 𝒟 n l) hgd K P.n₀
  obtain ⟨Rw, hRw0, hRw⟩ := cf_radius gw hgw P.n₀
  obtain ⟨C₁, hC₁, hvan⟩ := blk_vanish Em hIn hω hm
  set s := min P.ε₀ (𝒟.κ / (2 * C₁)) with hs
  have hC₁0 : 0 < C₁ := by linarith
  have hs0 : 0 < s := lt_min hε₀ (by positivity)
  have hsκ : C₁ * s ≤ 𝒟.κ / 2 := by
    calc C₁ * s ≤ C₁ * (𝒟.κ / (2 * C₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁0.le
      _ = _ := by field_simp
  obtain ⟨Cv, Lv, hvan⟩ := hvan (fun N => R₃ + K₃ N) P.n₀ s 1 hs0 (min_le_left _ _) c hc N
  obtain ⟨Cb₁, hCb₁⟩ := blk_apply (T := T) (P := P) (fun N => R₁ + K₁ N) P.n₀
  obtain ⟨Cb₃, hCb₃⟩ := blk_apply (T := T) (P := P) (fun N => R₃ + K₃ N) P.n₀
  obtain ⟨Cc, hCc, Lc, hLc1, hcom⟩ := blk_comm Em hIn hω (|K 0| + 2 * Rw / P.m) (by positivity) P.n₀ 1 (21 / 20 * P.Y) c le_rfl hc (R₁ + R₂) (fun N => K₁ N + K₂ N) N
  refine ⟨Cc + 2 * |Cb₁| + 2 * |Cb₃| + 2 * |Cv|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop Lv, eventually_ge_atTop Lc, rpow_small 1 (ε := s) (r := 2 / 5) (s := 1) hs0 (by norm_num)] with L hLv hLc hcel
  intro 𝒯 I 𝒩 Ψ q δ a n w y hn hΨ hf hnear ha hy hVy hwy
  have hL1 : 1 ≤ L := hLc1.trans hLc
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hy.norm
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hwy
  have hp1 : 0 ≤ L⁻¹ * q := by positivity
  have hp2 : 0 ≤ L ^ (1 / 50 : ℝ) * δ := by positivity
  have hp3 : 0 ≤ q * L ^ (-(N : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨?_, fun _ _ _ _ _ _ _ => ?_⟩
    · rw [VL_zero, VL_zero, sub_self, norm_zero]; positivity
    · rw [VL_zero, VL_zero, sub_self, norm_zero]; positivity
  have hcel' : cel L ≤ s * L := by
    rw [one_mul, Real.rpow_one] at hcel
    exact hcel
  set z : NIx 𝒯 𝒩 n → Fin n → Plane := fun x => nbase x
  set V := VL T (NIx 𝒯 𝒩 n) n L a
  set F₁ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩 n → (Fin n → Pt) → ℂ := gF (gw n) L Ψ
  set F₂ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩 n → (Fin n → Pt) → ℂ := gF (cutf 𝒟 n) L Ψ
  set F₃ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩 n → (Fin n → Pt) → ℂ := gF (fun l => gw n l - cutf 𝒟 n l) L Ψ
  have m₁ : IsMat R₁ K₁ 1 1 z z F₁ := hm₁ L 𝒯 I I 𝒩 𝒩 Ψ n hn hΨ hf
  have m₂ : IsMat R₂ K₂ 1 1 z z F₂ := hm₂ L 𝒯 I I 𝒩 𝒩 Ψ n hn hΨ hf
  have m₃ : IsMat R₃ K₃ 1 1 z z F₃ := hm₃ L 𝒯 I I 𝒩 𝒩 Ψ n hn hΨ hf
  have b₁ : IsBlk P (fun M => R₁ + K₁ M) L 1 z z F₁ := mat_blk hR₁ hK₁ hgw hL1 m₁
  have b₃ : IsBlk P (fun M => R₃ + K₃ M) L 1 z z F₃ := mat_blk hR₃ hK₃ hgd hL1 m₃
  have hB : ∀ u : PlB T (NIx 𝒯 𝒩 n) n, (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n u : PlB T (NIx 𝒯 𝒩 n) n) = bO T z L F₁ u - bO T z L F₃ u := fun u => by
    have e2 : (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n u : PlB T (NIx 𝒯 𝒩 n) n) = bO T z L F₂ u := rfl
    have e : bO T z L F₃ u = bO T z L F₁ u - bO T z L F₂ u := bO_gF_sub m₁ m₂ m₃ u
    rw [e2, e]; abel
  have hB₁_bd : ∀ u : PlB T (NIx 𝒯 𝒩 n) n, ‖u‖ ≤ δ → ‖bO T z L F₁ u‖ ≤ |Cb₁| * (L ^ (1 / 50 : ℝ) * δ) := fun u hu => by
    have hop : ‖bO T z L F₁‖ ≤ |Cb₁| * L ^ (1 / 50 : ℝ) := (hCb₁ L hL1 _ _ n z z F₁ 1 hn b₁).1.trans (by
      rw [mul_one]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hL1 (Steps.growth_le P)) (by positivity) (abs_nonneg _))
    refine ((bO T z L F₁).le_of_opNorm_le hop u).trans ?_
    calc |Cb₁| * L ^ (1 / 50 : ℝ) * ‖u‖ ≤ |Cb₁| * L ^ (1 / 50 : ℝ) * δ := by gcongr
      _ = _ := by ring
  have hB₃_bd : ∀ u : PlB T (NIx 𝒯 𝒩 n) n, ‖u‖ ≤ δ → ‖bO T z L F₃ u‖ ≤ |Cb₃| * (L ^ (1 / 50 : ℝ) * δ) := fun u hu => by
    have hop : ‖bO T z L F₃‖ ≤ |Cb₃| * L ^ (1 / 50 : ℝ) := (hCb₃ L hL1 _ _ n z z F₃ 1 hn b₃).1.trans (by
      rw [mul_one]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hL1 (Steps.growth_le P)) (by positivity) (abs_nonneg _))
    refine ((bO T z L F₃).le_of_opNorm_le hop u).trans ?_
    calc |Cb₃| * L ^ (1 / 50 : ℝ) * ‖u‖ ≤ |Cb₃| * L ^ (1 / 50 : ℝ) * δ := by gcongr
      _ = _ := by ring
  have hF₃_zero : ∀ (x x' : NIx 𝒯 𝒩 n) (l : Fin n → Pt), Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → F₃ x x' l = 0 := fun x x' l hr hk => by
    have hc1 : cutf 𝒟 n l = 1 := StepsFlow.cutf_one 𝒟 hr fun i => (hk i).trans hsκ
    have hl : l ∈ tsupport (cutf 𝒟 n) := subset_tsupport _ (by rw [Function.mem_support, hc1]; exact one_ne_zero)
    have hgw_one : gw n l = 1 := (hgw1 n l hl).self_of_nhds
    change gF (fun l => gw n l - cutf 𝒟 n l) L Ψ x x' l = 0
    unfold gF gB
    split_ifs
    · dsimp only
      rw [hgw_one, hc1, sub_self, Complex.ofReal_zero, zero_mul]
    · rfl
  have hB₃_st : ∀ u : PlB T (NIx 𝒯 𝒩 n) n, IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg z (cel L)) u → ‖bO T z L F₃ u‖ ≤ |Cv| * (q * L ^ (-(N : ℝ))) := fun u hu => by
    have hu' : IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg z (s * L)) u :=
      Spc.isState_mono Em hu le_rfl hL0.le le_rfl le_rfl fun x p hp => le_trans hp hcel'
    refine (hvan L hLv _ _ n z z F₃ 1 q u hn b₃ hu' hF₃_zero).trans ?_
    calc Cv * 1 * q * L ^ (-(N : ℝ)) = Cv * (q * L ^ (-(N : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hp3
  have hVw_sub : ‖V (w - y)‖ ≤ δ := by rw [VL_norm]; exact hwy
  have hB₃_w : ‖V (bO T z L F₃ w)‖ ≤ |Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + |Cv| * (q * L ^ (-(N : ℝ))) := by
    rw [VL_norm]
    have e : bO T z L F₃ w = bO T z L F₃ (w - y) + bO T z L F₃ y := by rw [← map_add, sub_add_cancel]
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hB₃_bd _ hwy) (hB₃_st y hy))
  have hB₃_Vw : ‖bO T z L F₃ (V w)‖ ≤ |Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + |Cv| * (q * L ^ (-(N : ℝ))) := by
    have e : bO T z L F₃ (V w) = bO T z L F₃ (V (w - y)) + bO T z L F₃ (V y) := by rw [← map_add, ← map_add, sub_add_cancel]
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hB₃_bd _ hVw_sub) (hB₃_st (V y) hVy))
  have hdecomp : (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n (V w) : PlB T (NIx 𝒯 𝒩 n) n) - V (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ n w) =
      (bO T z L F₁ (V w) - V (bO T z L F₁ w)) - bO T z L F₃ (V w) + V (bO T z L F₃ w) := by
    rw [hB (V w), hB w, map_sub]; abel
  have m₁' : IsMat (R₁ + R₂) (fun M => K₁ M + K₂ M) 1 1 z z F₁ :=
    isMat_mono m₁ (by linarith) fun M => by linarith [hK₂ M]
  have hnr₁ : ∀ x x', F₁ x x' ≠ 0 → ∀ i, ‖z x i‖ ≤ (|K 0| + 2 * Rw / P.m) * L :=
    gF_near hgw hRw0 hL0 (hRw n hn) hnear
  have hreg1 : ptReg z (1 * cel L) = ptReg z (cel L) := by rw [one_mul]
  constructor
  · have hy1 : IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg z (1 * cel L)) y := by rwa [hreg1]
    have hc1 := (hcom L hLc _ _ n z z F₁ hn0 hn m₁' hnr₁ y q hy1 a ha).1
    have e1 : bO T z L F₁ (V w) - V (bO T z L F₁ w) = (bO T z L F₁ (V y) - V (bO T z L F₁ y)) + bO T z L F₁ (V (w - y)) - V (bO T z L F₁ (w - y)) := by
      have ew : w = (w - y) + y := (sub_add_cancel w y).symm
      conv_lhs => rw [ew]
      simp only [map_add]; abel
    have hB₁_comm : ‖bO T z L F₁ (V w) - V (bO T z L F₁ w)‖ ≤ Cc * (L⁻¹ * q) + 2 * |Cb₁| * (L ^ (1 / 50 : ℝ) * δ) := by
      rw [e1]
      have h1 : ‖V (bO T z L F₁ (w - y))‖ ≤ |Cb₁| * (L ^ (1 / 50 : ℝ) * δ) := by rw [VL_norm]; exact hB₁_bd _ hwy
      calc _ ≤ (Cc * L⁻¹ * q + |Cb₁| * (L ^ (1 / 50 : ℝ) * δ)) + |Cb₁| * (L ^ (1 / 50 : ℝ) * δ) :=
            (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hc1 (hB₁_bd _ hVw_sub))) h1)
        _ = _ := by ring
    set S := L⁻¹ * q + L ^ (1 / 50 : ℝ) * δ + q * L ^ (-(N : ℝ))
    have hS1 : Cc * (L⁻¹ * q) ≤ Cc * S := mul_le_mul_of_nonneg_left (by linarith) hCc
    have hS2 : 2 * |Cb₁| * (L ^ (1 / 50 : ℝ) * δ) ≤ 2 * |Cb₁| * S := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hS3 : 2 * |Cb₃| * (L ^ (1 / 50 : ℝ) * δ) ≤ 2 * |Cb₃| * S := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hS4 : 2 * |Cv| * (q * L ^ (-(N : ℝ))) ≤ 2 * |Cv| * S := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hdecomp]
    calc _ ≤ (Cc * (L⁻¹ * q) + 2 * |Cb₁| * (L ^ (1 / 50 : ℝ) * δ) + (|Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + |Cv| * (q * L ^ (-(N : ℝ))))) +
          (|Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + |Cv| * (q * L ^ (-(N : ℝ)))) :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hB₁_comm hB₃_Vw)) hB₃_w)
      _ = Cc * (L⁻¹ * q) + 2 * |Cb₁| * (L ^ (1 / 50 : ℝ) * δ) + 2 * |Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + 2 * |Cv| * (q * L ^ (-(N : ℝ))) := by ring
      _ ≤ Cc * S + 2 * |Cb₁| * S + 2 * |Cb₃| * S + 2 * |Cv| * S := by linarith
      _ = (Cc + 2 * |Cb₁| + 2 * |Cb₃| + 2 * |Cv|) * S := by ring
  · intro ξ hξ hfξ hdis v hv hw
    have hv1 : IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg z (1 * cel L)) v := by rwa [hreg1]
    set H : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩 n → (Fin n → Pt) → ℂ := gF (cutf 𝒟 n) L (Sym.diag fun w n o l => 1 - ξ w n o l)
    have mH : IsMat (R₁ + R₂) (fun M => K₁ M + K₂ M) 1 1 z z H :=
      isMat_mono (hm₂ L 𝒯 I I 𝒩 𝒩 _ n hn hξ hfξ) (by linarith) fun M => by linarith [hK₁ M]
    have hc2 := (hcom L hLc _ _ n z z F₁ hn0 hn m₁' hnr₁ v q hv1 a ha).2 H mH (fun x x' hxx' => gF_diag (g := fun m => cutf 𝒟 m) x x' hxx') (gF_row 𝒟 hgw1 hdis)
    have hw' : w = bO T z L H v := hw
    rw [← hw'] at hc2
    set S' := L ^ (1 / 50 : ℝ) * δ + q * L ^ (-(N : ℝ))
    have hS'0 : 0 ≤ 2 * |Cb₁| * S' := by positivity
    have hS'1 : Cc * (q * L ^ (-(N : ℝ))) ≤ Cc * S' := mul_le_mul_of_nonneg_left (by linarith) hCc
    have hS'3 : 2 * |Cb₃| * (L ^ (1 / 50 : ℝ) * δ) ≤ 2 * |Cb₃| * S' := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hS'4 : 2 * |Cv| * (q * L ^ (-(N : ℝ))) ≤ 2 * |Cv| * S' := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hdecomp]
    calc _ ≤ (Cc * L ^ (-(N : ℝ)) * q + (|Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + |Cv| * (q * L ^ (-(N : ℝ))))) +
          (|Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + |Cv| * (q * L ^ (-(N : ℝ)))) :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hc2 hB₃_Vw)) hB₃_w)
      _ = Cc * (q * L ^ (-(N : ℝ))) + 2 * |Cb₃| * (L ^ (1 / 50 : ℝ) * δ) + 2 * |Cv| * (q * L ^ (-(N : ℝ))) := by ring
      _ ≤ Cc * S' + 2 * |Cb₁| * S' + 2 * |Cb₃| * S' + 2 * |Cv| * S' := by linarith
      _ = (Cc + 2 * |Cb₁| + 2 * |Cb₃| + 2 * |Cv|) * S' := by ring

end comm

end IsingCompleteness.Bst
