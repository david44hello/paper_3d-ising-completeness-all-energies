-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsFlowEv
public import IsingCompleteness.Calculus.StepsOneImage

/-!
# The blocks and the evolution in time

`quant_flow` is exact. The cutoffs of a symbol at the new positions and of the symbol at the old ones differ only where a cluster is far from the base point of its cell, so the difference of the two blocks is negligible by `blk_vanish`.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsFlow
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB StepsOne
open Steps (NIx nbase ids cfg cutf cutf_ne blkF blkF_eq_blk blkF_eq_zero blk_eq room_congr exists_isBlk evol_norm evolF_apply)

/-! ### The shift of the variables -/

section shift
variable {n : ℕ}

/-- The change of the variables `(E, p, k)` in the time `r L`: `k` goes to `k + r p`. -/
noncomputable def shf (n : ℕ) (r : ℝ) : (Fin n → Pt) →L[ℝ] (Fin n → Pt) := LinearMap.toContinuousLinearMap (Blk.flowPt (Fin n) r)

theorem shf_apply (r : ℝ) (l : Fin n → Pt) (i : Fin n) : shf n r l i = ((l i).1, (l i).2.1, (l i).2.2 + r • (l i).2.1) := rfl

theorem shf_norm {r : ℝ} (hr : |r| ≤ 1) : ‖shf n r‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun l => ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h0 := norm_nonneg l
  have h1 := norm_prod_le_iff.1 (norm_le_pi_norm l i)
  have h2 := norm_prod_le_iff.1 h1.2
  rw [shf_apply]
  refine norm_prod_le_iff.2 ⟨by linarith [h1.1], norm_prod_le_iff.2 ⟨by linarith [h2.1], ?_⟩⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h3 : |r| * ‖(l i).2.1‖ ≤ 1 * ‖l‖ := mul_le_mul hr h2.1 (norm_nonneg _) zero_le_one
  linarith [h2.2]

theorem shf_deriv {F : (Fin n → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {r : ℝ} (hr : |r| ≤ 1) (N : ℕ) (l : Fin n → Pt) :
    ‖iteratedFDeriv ℝ N (fun l => F (shf n r l)) l‖ ≤ 2 ^ N * ‖iteratedFDeriv ℝ N F (shf n r l)‖ := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_right (shf n r) hF l (i := N) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ N (F ∘ shf n r) l‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (shf_norm hr) N) (norm_nonneg _)

/-- The positions of the shifted variables are the positions after the time `τ`. -/
theorem cfg_shf {L : ℝ} (hL : 0 < L) (τ : ℝ) (z : Fin n → Plane) (l : Fin n → Pt) :
    (fun c => ((cfg L z l c).1, (cfg L z l c).2.1, (cfg L z l c).2.2 + (τ / (cfg L z l c).1) • (cfg L z l c).2.1)) = cfg L z (shf n (τ / L) l) := by
  funext c
  refine Prod.ext rfl (Prod.ext rfl ?_)
  unfold cfg ptAt
  rw [shf_apply]
  simp only
  have h : L / (l c).1 * (τ / L) = τ / (l c).1 := by rw [div_mul_div_comm, mul_comm (l c).1 L, mul_div_mul_left _ _ hL.ne']
  rw [smul_add, smul_smul, h, add_assoc]

theorem flow_cfg {I J : Idx} (Ψ : Sym I J) {L : ℝ} (hL : 0 < L) (τ : ℝ) (w : I.W) (y : J.W) (o : Fin n → I.ι w) (t : Fin n → J.ι y) (z : Fin n → Plane) (l : Fin n → Pt) :
    Ψ.flow τ w y n o t (cfg L z l) = Ψ w y n o t (cfg L z (shf n (τ / L) l)) := congrArg (Ψ w y n o t) (cfg_shf hL τ z l)

end shift

/-! ### Blocks of shifted functions and of differences -/

section blocks
variable {P : CalcParam} {K K' : ℕ → ℝ} {L A : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F G : W → W' → (Fin n → Pt) → ℂ}

theorem isBlk_shf (h : IsBlk P K L A z z' F) {r : ℝ} (hr : |r| ≤ 1) : IsBlk P (fun N => 2 ^ N * |K N| + 2 * P.Y) L A z z' fun w w' l => F w w' (shf n r l) := by
  have hL := h.scale_pos
  have hA := h.amp
  have hY := Blk.Y_pos P
  have hle : ∀ (N : ℕ) (x : ℝ), x ≤ K N * A * L ^ (P.δ * N) → 2 ^ N * x ≤ (2 ^ N * |K N| + 2 * P.Y) * A * L ^ (P.δ * N) := fun N x hx => by
    have h1 : 0 ≤ A * L ^ (P.δ * N) := by positivity
    calc 2 ^ N * x ≤ 2 ^ N * (K N * A * L ^ (P.δ * N)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (2 ^ N * K N) * (A * L ^ (P.δ * N)) := by ring
      _ ≤ (2 ^ N * |K N| + 2 * P.Y) * (A * L ^ (P.δ * N)) := mul_le_mul_of_nonneg_right (by
          have := mul_le_mul_of_nonneg_left (le_abs_self (K N)) (show (0 : ℝ) ≤ 2 ^ N by positivity)
          linarith) h1
      _ = _ := by ring
  refine ⟨hL, hA, fun w w' h0 => h.base w w' fun h1 => h0 (by funext l; rw [h1]; rfl), fun w w' => (h.smooth w w').comp (shf n r).contDiff, fun w w' l h0 => ?_, fun N w l s => ?_, fun N w' l s => ?_⟩
  · obtain ⟨h1, h2⟩ := h.supp w w' _ h0
    have h3 : Room P.m P.Y (1 / 6) l := room_congr (l := shf n r l) (fun _ => rfl) (fun _ => rfl) h1
    refine ⟨h3, fun i => ?_⟩
    have h4 := (Blk.room_bound h3 i).2
    have h5 := h2 i
    rw [shf_apply] at h5
    have h6 : (l i).2.2 = ((l i).2.2 + r • (l i).2.1) - r • (l i).2.1 := (add_sub_cancel_right _ _).symm
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, pow_zero, one_mul]
    have h7 : |r| * ‖(l i).2.1‖ ≤ 1 * (2 * P.Y) := mul_le_mul hr h4 (norm_nonneg _) zero_le_one
    have h8 := le_abs_self (K 0)
    simp only at h5
    linarith
  · refine (Finset.sum_le_sum fun w' _ => shf_deriv (h.smooth w w') hr N l).trans ?_
    rw [← Finset.mul_sum]
    exact hle N _ (h.row N w _ s)
  · refine (Finset.sum_le_sum fun w _ => shf_deriv (h.smooth w w') hr N l).trans ?_
    rw [← Finset.mul_sum]
    exact hle N _ (h.col N w' _ s)

theorem isBlk_sub (hF : IsBlk P K L A z z' F) (hG : IsBlk P K' L A z z' G) : IsBlk P (fun N => |K N| + |K' N|) L A z z' fun w w' l => F w w' l - G w w' l := by
  have hL := hF.scale_pos
  have hA := hF.amp
  have hder : ∀ w w' (N : ℕ) l, ‖iteratedFDeriv ℝ N (fun l => F w w' l - G w w' l) l‖ ≤ ‖iteratedFDeriv ℝ N (F w w') l‖ + ‖iteratedFDeriv ℝ N (G w w') l‖ := fun w w' N l => by
    have hN : ((N : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := N) (x := l) ((hF.smooth w w').contDiffAt.of_le hN) ((hG.smooth w w').contDiffAt.of_le hN)
    change ‖iteratedFDeriv ℝ N (F w w' - G w w') l‖ ≤ _
    rw [h]; exact norm_sub_le _ _
  have hle : ∀ (N : ℕ) (x y : ℝ), x ≤ K N * A * L ^ (P.δ * N) → y ≤ K' N * A * L ^ (P.δ * N) → x + y ≤ (|K N| + |K' N|) * A * L ^ (P.δ * N) := fun N x y hx hy => by
    have h1 : 0 ≤ A * L ^ (P.δ * N) := by positivity
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (K N)) h1
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self (K' N)) h1
    calc x + y ≤ K N * (A * L ^ (P.δ * N)) + K' N * (A * L ^ (P.δ * N)) := by rw [← mul_assoc, ← mul_assoc]; exact add_le_add hx hy
      _ ≤ |K N| * (A * L ^ (P.δ * N)) + |K' N| * (A * L ^ (P.δ * N)) := add_le_add h2 h3
      _ = _ := by ring
  refine ⟨hL, hA, fun w w' h0 => ?_, fun w w' => (hF.smooth w w').sub (hG.smooth w w'), fun w w' l h0 => ?_, fun N w l s => ?_, fun N w' l s => ?_⟩
  · by_cases h1 : F w w' = 0
    · refine hG.base w w' fun h2 => h0 ?_
      funext l; rw [h1, h2]; exact sub_zero _
    · exact hF.base w w' h1
  · by_cases h1 : F w w' l = 0
    · obtain ⟨h2, h3⟩ := hG.supp w w' l fun h2 => h0 (by simp only [h1, h2, sub_zero])
      exact ⟨h2, fun i => (h3 i).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    · obtain ⟨h2, h3⟩ := hF.supp w w' l h1
      exact ⟨h2, fun i => (h3 i).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
  · refine (Finset.sum_le_sum fun w' _ => hder w w' N l).trans ?_
    rw [Finset.sum_add_distrib]
    exact hle N _ _ (hF.row N w l s) (hG.row N w l s)
  · refine (Finset.sum_le_sum fun w _ => hder w w' N l).trans ?_
    rw [Finset.sum_add_distrib]
    exact hle N _ _ (hF.col N w' l s) (hG.col N w' l s)

end blocks

/-! ### Differences of quantized functions -/

section quant
variable {S : ScalingSequence} (T : ScalingLimit S) {n : ℕ}

theorem hatF_sub {F F' : (Fin n → Pt) → ℂ} (hF : Integrable F) (hF' : Integrable F') (a : Fin n → Vec3 × (ℝ × ℝ)) : hatF (fun l => F l - F' l) a = hatF F a - hatF F' a := by
  have h : ∀ G : (Fin n → Pt) → ℂ, Integrable G → Integrable fun l => G l * Complex.exp (-(Complex.I * (phase l a : ℂ))) := fun G hG => by
    have hp : Continuous fun l : Fin n → Pt => phase l a := Blk.continuous_phase.comp (continuous_id.prodMk continuous_const)
    have hc : Continuous fun l : Fin n → Pt => Complex.exp (-(Complex.I * (phase l a : ℂ))) := by fun_prop
    refine hG.norm.mono' (hG.1.mul hc.aestronglyMeasurable) (Eventually.of_forall fun l => ?_)
    have h1 : -(Complex.I * (phase l a : ℂ)) = ((-phase l a : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold hatF
  rw [← mul_sub, ← integral_sub (h F hF) (h F' hF')]
  simp only [sub_mul]

theorem quant_sub {F F' : (Fin n → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hF' : ContDiff ℝ (⊤ : ℕ∞) F') (hs' : HasCompactSupport F') (z : Fin n → Plane) (L : ℝ) (x : T.HH (Fin n)) :
    T.quant z L (fun l => F l - F' l) x = T.quant z L F x - T.quant z L F' x := by
  rw [Steps.quant_apply T (hF.sub hF') (hs.sub hs'), Steps.quant_apply T hF hs, Steps.quant_apply T hF' hs', ← integral_sub (Steps.expoN_integrable T hF hs z L x) (Steps.expoN_integrable T hF' hs' z L x)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [← sub_smul]
  rw [← hatF_sub (hF.continuous.integrable_of_hasCompactSupport hs) (hF'.continuous.integrable_of_hasCompactSupport hs')]

end quant

/-! ### The estimate for the blocks -/

section main
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

theorem cutf_one (𝒟 : OpData P) {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ 𝒟.κ / 2) : cutf 𝒟 n l = 1 := by
  have hm := P.m_pos
  have hY := Blk.Y_pos P
  unfold cutf
  rw [𝒟.χ_one n l h, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  have hE : ∀ j, 0 < (l j).1 := fun j => lt_trans (by linarith) (h.1 j).1
  have h1 : (l i).1 ≤ ∑ j, (l j).1 := Finset.single_le_sum (f := fun j => (l j).1) (fun j _ => (hE j).le) (Finset.mem_univ i)
  have h2 := h.2
  have h3 := (h.1 i).1
  have h4 := (h.1 i).2
  have h5 : (l i).1 ≤ 9 / 8 * P.Y := by linarith
  exact 𝒟.ρ_one _ (by linarith) (by linarith) (by nlinarith) (hk i)

/-- The difference of the functions of the two blocks vanishes near the clusters. -/
theorem diff_zero (𝒟 : OpData P) {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (Ψ : Sym I J) {L τ : ℝ} (hL : 0 < L) (hLY : 8 * P.Y ≤ 𝒟.κ * L) (hτ : |τ| ≤ 1)
    (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) {l : Fin n → Pt} (h : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ 𝒟.κ / 4) : blkF 𝒟 L Ψ x y (shf n (τ / L) l) - blkF 𝒟 L (Ψ.flow τ) x y l = 0 := by
  by_cases hi : ids x.2 = ids y.2
  swap
  · rw [blkF_eq_zero 𝒟 hi, blkF_eq_zero 𝒟 hi, sub_zero]
  have hκ := 𝒟.κ_pos
  have c1 : cutf 𝒟 n l = 1 := cutf_one 𝒟 h fun i => (hk i).trans (by linarith)
  have c2 : cutf 𝒟 n (shf n (τ / L) l) = 1 := cutf_one 𝒟 (room_congr (l := l) (fun _ => rfl) (fun _ => rfl) h) fun i => by
    rw [shf_apply]
    have h1 := (Blk.room_bound (Steps.Room.mono P.m_pos (Blk.Y_pos P) (by norm_num) (by norm_num) h : Room P.m P.Y (1 / 6) l) i).2
    have h2 : |τ / L| * ‖(l i).2.1‖ ≤ 𝒟.κ / 4 := by
      rw [abs_div, abs_of_pos hL, div_mul_eq_mul_div, div_le_iff₀ hL]
      have h3 : |τ| * ‖(l i).2.1‖ ≤ 1 * (2 * P.Y) := mul_le_mul hτ h1 (norm_nonneg _) zero_le_one
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [hk i]
  rw [blkF_eq_blk 𝒟 hi, blkF_eq_blk 𝒟 hi, blk_eq, blk_eq, c1, c2, flow_cfg Ψ hL, sub_self]

/-- The difference of the two blocks is a block. -/
theorem blk_diff (𝒟 : OpData P) {K K₁ K₂ : ℕ → ℝ} {L A τ : ℝ} (hL : 1 ≤ L) {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} {Ψ : Sym I J}
    (h₁ : IsBlk P K L A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (blkF 𝒟 L Ψ)) (h₂ : IsBlk P K₁ L A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) fun x y l => blkF 𝒟 L Ψ x y (shf n (τ / L) l))
    (h₃ : IsBlk P K L A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (blkF 𝒟 L (Ψ.flow τ)))
    (h₄ : IsBlk P K₂ L A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) fun x y l => blkF 𝒟 L Ψ x y (shf n (τ / L) l) - blkF 𝒟 L (Ψ.flow τ) x y l) (x : Pl T (NIx 𝒯 𝒩 n) n) :
    blkP 𝒟 L 𝒩 𝒩' Ψ n (evP T _ n τ x) - evP T _ n τ (blkP 𝒟 L 𝒩 𝒩' (Ψ.flow τ) n x) =
      evP T (NIx 𝒯 𝒩' n) n τ (blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (fun (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) l => blkF 𝒟 L Ψ x y (shf n (τ / L) l) - blkF 𝒟 L (Ψ.flow τ) x y l) x) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K n
  obtain ⟨C', hC'⟩ := blk_apply (T := T) (P := P) K₂ n
  have s₁ : ∀ y, HasSum (fun w : NIx 𝒯 𝒩 n => T.quant (nbase w) L (blkF 𝒟 L Ψ w y) (T.evol τ (x w))) ((blkP 𝒟 L 𝒩 𝒩' Ψ n (evP T _ n τ x)) y) := fun y => by
    obtain ⟨h2, h3, -⟩ := (hC L hL _ _ n _ _ _ A le_rfl h₁).2 (evP T _ n τ x) y
    have h4 := h2.hasSum
    rw [← h3] at h4
    refine HasSum.congr_fun h4 fun w => ?_
    rw [← evP_apply]; rfl
  have s₃ : ∀ y, HasSum (fun w : NIx 𝒯 𝒩 n => T.quant (nbase w) L (blkF 𝒟 L (Ψ.flow τ) w y) (x w)) ((blkP 𝒟 L 𝒩 𝒩' (Ψ.flow τ) n x) y) := fun y => by
    obtain ⟨h2, h3, -⟩ := (hC L hL _ _ n _ _ _ A le_rfl h₃).2 x y
    have h4 := h2.hasSum
    rw [← h3] at h4
    exact h4
  let D : Pl T (NIx 𝒯 𝒩' n) n := blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (fun (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) l => blkF 𝒟 L Ψ x y (shf n (τ / L) l) - blkF 𝒟 L (Ψ.flow τ) x y l) x
  have s₄ : ∀ y, HasSum (fun w : NIx 𝒯 𝒩 n => T.quant (nbase w) L (fun l => blkF 𝒟 L Ψ w y (shf n (τ / L) l) - blkF 𝒟 L (Ψ.flow τ) w y l) (x w)) (D y) := fun y => by
    obtain ⟨h2, h3, -⟩ := (hC' L hL _ _ n _ _ _ A le_rfl h₄).2 x y
    have h4 := h2.hasSum
    rw [← h3] at h4
    exact h4
  change _ = evP T (NIx 𝒯 𝒩' n) n τ D
  refine lp.ext (funext fun y => ?_)
  rw [lp.coeFn_sub, Pi.sub_apply, evP_apply, evP_apply]
  have h1 := (s₁ y).sub ((T.evol τ).hasSum (s₃ y))
  refine h1.unique (HasSum.congr_fun ((T.evol τ).hasSum (s₄ y)) fun w => ?_)
  have h2 : T.quant (nbase w) L (blkF 𝒟 L Ψ w y) (T.evol τ (x w)) = T.evol τ (T.quant (nbase w) L (fun l => blkF 𝒟 L Ψ w y (shf n (τ / L) l)) (x w)) :=
    congrArg (fun A : T.HH (Fin n) →L[ℂ] T.HH (Fin n) => A (x w)) (quant_flow (T := T) (nbase w) L τ hL0 (blkF 𝒟 L Ψ w y) (h₁.smooth w y) (h₁.mat.compact w y))
  have h3 := quant_sub T (h₂.smooth w y) (h₂.mat.compact w y) (h₃.smooth w y) (h₃.mat.compact w y) (nbase w) L (x w)
  simp only [Function.comp_apply]
  rw [h2, h3, map_sub]

/-- **The blocks and the evolution in time.** -/
theorem blk_flow (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ 𝒟 : OpData P, C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z))
    (Ψ : Sym I J) (n : ℕ) (A q τ : ℝ) (x : Pl T (NIx 𝒯 𝒩 n) n), n ≤ P.n₀ → IsSym P K L A Ψ → IsSym P K L A (Ψ.flow τ) → |τ| ≤ 1 → IsState Em c L (21 / 20 * P.Y) q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (𝒟.ε₁ * L)) x →
      ‖blkP 𝒟 L 𝒩 𝒩' Ψ n (evP T _ n τ x) - evP T _ n τ (blkP 𝒟 L 𝒩 𝒩' (Ψ.flow τ) n x)‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨Cv, hCv, hvan⟩ := blk_vanish Em hIn hω hm
  refine ⟨4 * Cv, by linarith, fun 𝒟 hεκ K c hc N => ?_⟩
  have hε := 𝒟.ε₁_pos
  have hκ := 𝒟.κ_pos
  have hm0 := P.m_pos
  have hY := Blk.Y_pos P
  have hεε : 𝒟.ε₁ ≤ P.ε₀ := by
    have h1 := 𝒟.small
    have h2 : 0 < 𝒟.κ * (1 + 1 / P.m) := by positivity
    linarith
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨C, L₀, h⟩ := hvan (fun N => |2 ^ N * |K' N| + 2 * P.Y| + |K' N|) P.n₀ 𝒟.ε₁ 1 hε hεε c hc N
  refine ⟨|C|, max (max L₀ 1) (8 * P.Y / 𝒟.κ), abs_nonneg _, fun L hL 𝒯 I J 𝒩 𝒩' Ψ n A q τ x hn hΨ hΨ' hτ hx => ?_⟩
  have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLY : 8 * P.Y ≤ 𝒟.κ * L := by
    have h1 : 8 * P.Y / 𝒟.κ ≤ L := (le_max_right _ _).trans hL
    rw [div_le_iff₀ hκ] at h1; linarith
  have hL0 : 0 < L := by linarith
  have hr : |τ / L| ≤ 1 := by rw [abs_div, abs_of_pos hL0, div_le_one hL0]; exact hτ.trans hL1
  have h₁ := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL1 hn hΨ
  have h₃ := hK' L A 𝒯 I J 𝒩 𝒩' (Ψ.flow τ) n hL1 hn hΨ'
  have h₂ := isBlk_shf h₁ hr
  have h₄ := isBlk_sub h₂ h₃
  rw [blk_diff 𝒟 hL1 h₁ h₂ h₃ h₄]
  have h5 := h L hLL₀ _ _ n _ _ _ A q x hn h₄ hx fun w w' l hl hk => diff_zero 𝒟 Ψ hL0 hLY hτ w w' hl fun i => (hk i).trans (by linarith)
  have hq : 0 ≤ q := state_nonneg Em hx
  have hA := hΨ.amp
  refine (le_of_eq (evP_norm (n := n) τ _)).trans (h5.trans ?_)
  gcongr
  exact le_abs_self _

end main

end StepsFlow
end IsingCompleteness
