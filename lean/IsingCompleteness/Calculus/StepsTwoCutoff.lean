-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoRefine

/-!
# Two cuttings: different cutoffs

`cutoff_change` (step 3): on states of low energy the operators of a symbol with two different sets of parameters and cutoffs agree, if both cutoffs are one where the clusters are. First both functions are cut at the smaller bound of the total energy (`cut_energy`), then they differ only where the clusters are not.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

/-! ### Blocks times functions -/

section mul
variable {P : CalcParam} {K K' : ℕ → ℝ} {L A : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F F' : W → W' → (Fin n → Pt) → ℂ}

theorem exists_deriv_bound {g : (Fin n → Pt) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) : ∃ G : ℕ → ℝ, (∀ i, 0 ≤ G i) ∧ ∀ i l, ‖iteratedFDeriv ℝ i g l‖ ≤ G i := by
  have hG : ∀ i : ℕ, ∃ G : ℝ, 0 ≤ G ∧ ∀ l, ‖iteratedFDeriv ℝ i g l‖ ≤ G := fun i => by
    obtain ⟨G, hG⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨G, (norm_nonneg _).trans (hG 0), hG⟩
  choose G hG0 hG using hG
  exact ⟨G, hG0, hG⟩

/-- The constants for a product with a function whose derivatives are bounded by `G`. -/
noncomputable def mulK (K G : ℕ → ℝ) (N : ℕ) : ℝ := |K 0| + ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * G i * |K (N - i)|

theorem isBlk_mulfun (h : IsBlk P K L A z z' F) (hL : 1 ≤ L) {g : (Fin n → Pt) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {G : ℕ → ℝ} (hG0 : ∀ i, 0 ≤ G i) (hG : ∀ i l, ‖iteratedFDeriv ℝ i g l‖ ≤ G i) : IsBlk P (mulK K G) L A z z' (fun w w' l => g l * F w w' l) := by
  have hL0 := h.scale_pos
  have hA := h.amp
  have hδ := P.δ_pos
  have hd : ∀ N w w' l, ‖iteratedFDeriv ℝ N (fun l => g l * F w w' l) l‖ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * G i * ‖iteratedFDeriv ℝ (N - i) (F w w') l‖ := fun N w w' l => by
    refine (norm_iteratedFDeriv_mul_le hg (h.smooth w w') l (n := N) (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG i l) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hsum : ∀ {X : Type} (N : ℕ) (s : Finset X) (b : X → ℕ → ℝ), (∀ i ≤ N, ∑ x ∈ s, b x i ≤ K i * A * L ^ (P.δ * i)) → ∑ x ∈ s, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * G i * b x (N - i) ≤ mulK K G N * A * L ^ (P.δ * N) := fun {X} N s b hb => by
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ Finset.range (N + 1), ∑ x ∈ s, (N.choose i : ℝ) * G i * b x (N - i) ≤ (N.choose i : ℝ) * G i * |K (N - i)| * (A * L ^ (P.δ * N)) := fun i hi => by
      rw [← Finset.mul_sum, mul_assoc _ |K (N - i)|]
      refine mul_le_mul_of_nonneg_left ((hb (N - i) (Nat.sub_le _ _)).trans ?_) (mul_nonneg (Nat.cast_nonneg _) (hG0 i))
      rw [mul_assoc]
      refine mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_left ?_ hδ.le)) hA) (by positivity) (abs_nonneg _)
      exact_mod_cast Nat.sub_le N i
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold mulK
    exact le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨hL0, hA, fun w w' h0 => h.base w w' fun e => h0 (by funext l; simp [e]), fun w w' => hg.mul (h.smooth w w'), fun w w' l h0 => ?_, fun N w l s => ?_, fun N w' l s => ?_⟩
  · obtain ⟨h1, h2⟩ := h.supp w w' l fun e => h0 (by simp [e])
    refine ⟨h1, fun i => (h2 i).trans ((le_abs_self _).trans ?_)⟩
    unfold mulK
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG0 i)) (abs_nonneg _))
  · exact (Finset.sum_le_sum fun w' _ => hd N w w' l).trans (hsum N s (fun w' i => ‖iteratedFDeriv ℝ i (F w w') l‖) fun i _ => h.row i w l s)
  · exact (Finset.sum_le_sum fun w _ => hd N w w' l).trans (hsum N s (fun w i => ‖iteratedFDeriv ℝ i (F w w') l‖) fun i _ => h.col i w' l s)

theorem isBlk_sub (h : IsBlk P K L A z z' F) (h' : IsBlk P K' L A z z' F') : IsBlk P (fun N => |K N| + |K' N|) L A z z' (fun w w' l => F w w' l - F' w w' l) := by
  have hL0 := h.scale_pos
  have hA := h.amp
  have hd : ∀ N w w' l, ‖iteratedFDeriv ℝ N (fun l => F w w' l - F' w w' l) l‖ ≤ ‖iteratedFDeriv ℝ N (F w w') l‖ + ‖iteratedFDeriv ℝ N (F' w w') l‖ := fun N w w' l => by
    have e : (fun l => F w w' l - F' w w' l) = F w w' - F' w w' := rfl
    rw [e, iteratedFDeriv_sub_apply ((h.smooth w w').contDiffAt.of_le (by exact_mod_cast le_top)) ((h'.smooth w w').contDiffAt.of_le (by exact_mod_cast le_top))]
    exact norm_sub_le _ _
  have hb : ∀ {x y : ℝ} (N : ℕ), x ≤ K N * A * L ^ (P.δ * N) → y ≤ K' N * A * L ^ (P.δ * N) → x + y ≤ (|K N| + |K' N|) * A * L ^ (P.δ * N) := fun {x y} N hx hy => by
    have h1 : K N * A * L ^ (P.δ * N) ≤ |K N| * A * L ^ (P.δ * N) := by gcongr; exact le_abs_self _
    have h2 : K' N * A * L ^ (P.δ * N) ≤ |K' N| * A * L ^ (P.δ * N) := by gcongr; exact le_abs_self _
    calc x + y ≤ |K N| * A * L ^ (P.δ * N) + |K' N| * A * L ^ (P.δ * N) := add_le_add (hx.trans h1) (hy.trans h2)
      _ = _ := by ring
  refine ⟨hL0, hA, fun w w' h0 => ?_, fun w w' => (h.smooth w w').sub (h'.smooth w w'), fun w w' l h0 => ?_, fun N w l s => ?_, fun N w' l s => ?_⟩
  · by_cases h1 : F w w' = 0
    · refine h'.base w w' fun e => h0 (by funext l; simp [h1, e])
    · exact h.base w w' h1
  · by_cases h1 : F w w' l = 0
    · obtain ⟨h2, h3⟩ := h'.supp w w' l fun e => h0 (by simp [h1, e])
      exact ⟨h2, fun i => (h3 i).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    · obtain ⟨h2, h3⟩ := h.supp w w' l h1
      exact ⟨h2, fun i => (h3 i).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
  · refine (Finset.sum_le_sum fun w' _ => hd N w w' l).trans ?_
    rw [Finset.sum_add_distrib]; exact hb N (h.row N w l s) (h'.row N w l s)
  · refine (Finset.sum_le_sum fun w _ => hd N w w' l).trans ?_
    rw [Finset.sum_add_distrib]; exact hb N (h.col N w' l s) (h'.col N w' l s)

theorem quant_sub {S : ScalingSequence} (T : ScalingLimit S) {ν : Type} [Fintype ν] {f g : (ν → Pt) → ℂ} (hf : Integrable f) (hg : Integrable g) (hD : Integrable (hatF f)) (hD' : Integrable (hatF g)) (hD₂ : Integrable (hatF fun l => f l - g l)) (z : ν → Plane) (L : ℝ) (x : T.HH ν) :
    T.quant z L (fun l => f l - g l) x = T.quant z L f x - T.quant z L g x := by
  have hce : ∀ a : ν → Par, Continuous fun l : ν → Pt => Complex.exp (-(Complex.I * (phase l a : ℂ))) := fun a => by
    have h1 : Continuous fun l : ν → Pt => phase l a := continuous_phase.comp (continuous_id.prodMk continuous_const)
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp h1)).neg)
  have hb : ∀ (a : ν → Par) (l : ν → Pt), ‖Complex.exp (-(Complex.I * (phase l a : ℂ)))‖ ≤ 1 := fun a l => by rw [Complex.norm_exp]; simp
  have e : ∀ a, hatF (fun l => f l - g l) a = hatF f a - hatF g a := fun a => by
    unfold hatF
    have i1 := hf.mul_bdd (c := 1) (hce a).aestronglyMeasurable (Eventually.of_forall (hb a))
    have i2 := hg.mul_bdd (c := 1) (hce a).aestronglyMeasurable (Eventually.of_forall (hb a))
    simp only [sub_mul]
    rw [integral_sub i1 i2, mul_sub]
  rw [quant_spec T hD₂, quant_spec T hD, quant_spec T hD', ← integral_sub (integrable_expoN T hD z L x) (integrable_expoN T hD' z L x)]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [e, sub_smul])

/-- Differences of blocks. -/
theorem blkOp_sub {S : ScalingSequence} (T : ScalingLimit S) (h : IsBlk P K L A z z' F) {P' : CalcParam} {A' : ℝ} (h' : IsBlk P' K' L A' z z' F') (v : T.Fam (Idx.pts W n)) {P₂ : CalcParam} {K₂ : ℕ → ℝ} {A₂ : ℝ} (h₂ : IsBlk P₂ K₂ L A₂ z z' (fun w w' l => F w w' l - F' w w' l)) :
    blkOp T z L F v - blkOp T z L F' v = blkOp T z L (fun w w' l => F w w' l - F' w w' l) v := by
  refine lp.ext (funext fun w' => ?_)
  have a1 := (blk_apply_aux T h.mat (L := L)).2 v w'
  have a2 := (blk_apply_aux T h'.mat (L := L)).2 v w'
  have a3 := (blk_apply_aux T h₂.mat (L := L)).2 v w'
  have b1 := a1.1.of_norm.hasSum
  have b2 := a2.1.of_norm.hasSum
  rw [← a1.2] at b1
  rw [← a2.2] at b2
  rw [lp.coeFn_sub, Pi.sub_apply, a3.2]
  refine (((b1.sub b2).tsum_eq).symm.trans (tsum_congr fun w => ?_))
  exact (quant_sub T (h.mat.integrable w w') (h'.mat.integrable w w') (h.mat.hat_integrable w w') (h'.mat.hat_integrable w w') (h₂.mat.hat_integrable w w') (z w) L (v w : T.HH (Fin n))).symm

end mul

end Steps
end IsingCompleteness
