-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockFine
public import IsingCompleteness.Calculus.BlockProd
public import IsingCompleteness.Calculus.BlockPosThm

/-!
# Products of blocks on states

The motions `G(a) G(b)` and `G(a + b)` differ on a state by `L^{-502/1000}` times the squares of the parameters (`defect_fine`). With the double integrals of `BlockProd.lean` this is the product theorem.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

/-- The change by an ordered product is at most the sum of the changes by the factors. -/
theorem prodV_sum {X J : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (V : J → UGroup X) (r : J → ℝ) (l : List J) (x : X) : ‖prodV V r l x - x‖ ≤ (l.map fun j => ‖(V j).op (r j) x - x‖).sum := by
  induction l with
  | nil => simp [prodV]
  | cons j l ih =>
    have e : prodV V r (j :: l) x - x = (V j).op (r j) (prodV V r l x - x) + ((V j).op (r j) x - x) := by
      rw [prodV, ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [e, List.map_cons, List.sum_cons, add_comm (‖(V j).op (r j) x - x‖)]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [(V j).norm]; exact ih

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **Small motions almost commute on states**, with a power of the scale that is larger than one half. -/
theorem defect_fine (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : T.m ≤ Y₀) (s₀ : ℝ) (hs₀ : 0 < s₀) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (q : ℝ) (v : T.Fam (Idx.pts W n)),
    n ≤ n₁ → IsState Em c L Y₀ q (ptReg z (s₀ * L)) v → ∀ a b : Fin n → Par, ‖a‖ ≤ L ^ (1 / 1000 : ℝ) → ‖b‖ ≤ L ^ (1 / 1000 : ℝ) →
      ‖motS (fun w => motT T n L (z w)) a (motS (fun w => motT T n L (z w)) b v) - motS (fun w => motT T n L (z w)) (a + b) v‖ ≤ C * q * (L ^ (-(502 / 1000) : ℝ) * (max ‖a‖ ‖b‖) ^ 2 + L ^ (-1 : ℝ)) := by
  obtain ⟨C₁, B, L₁, hC₁, hB, hL₁, helem⟩ := elem_diff Em hIn hω Y₀ hY₀ s₀ hs₀ n₁
  obtain ⟨ρ, hρ, hfac⟩ := expoN_factor
  obtain ⟨C₂, ρ', hC₂, hρ', hsec⟩ := rr_second
  intro c hc
  obtain ⟨C₃, hC₃, hexp⟩ := pow_exp_bdd (B + 1) (1 / 20) c (by norm_num) hc
  obtain ⟨C₄, hC₄, hexp0⟩ := pow_exp_bdd 1 (1 / 20) c (by norm_num) hc
  have ev : ∀ᶠ L : ℝ in atTop, L⁻¹ * L ^ (1 / 1000 : ℝ) ≤ min ρ ρ' ∧ C₂ * L ^ (-(3 / 2) : ℝ) ≤ 1 / 4 := by
    have h1 : Tendsto (fun L : ℝ => L ^ (-(999 / 1000) : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun L : ℝ => C₂ * L ^ (-(3 / 2) : ℝ)) atTop (nhds (C₂ * 0)) := (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
    rw [mul_zero] at h2
    filter_upwards [h1.eventually_le_const (lt_min hρ hρ'), eventually_gt_atTop 0, h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with L h3 hL h4
    have e : L⁻¹ * L ^ (1 / 1000 : ℝ) = L ^ (-(999 / 1000) : ℝ) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; norm_num
    rw [e]; exact ⟨h3, h4⟩
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 ev
  set Q := 6 * (n₁ : ℝ) * C₁ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨4 * Q * (1 + C₂ + C₃) + 2 * C₄, max L₁ L₂, by positivity, fun L hL W n z q v hn hv a b ha hb => ?_⟩
  have hLL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := hL₁.trans hLL1
  have hL0 : 0 < L := by linarith
  obtain ⟨h1, h1'⟩ := hL₂ L ((le_max_right _ _).trans hL)
  obtain ⟨hq, u, e, hcomp, hvu, hu⟩ := state_comps Em hc.le hL0.le hv
  set η := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hη
  set U : W → Mots (Fin n) (T.HH (Fin n)) := fun w => motT T n L (z w) with hU
  set M := max ‖a‖ ‖b‖ with hM
  have hM0 : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  have hM1 : M ≤ L ^ (1 / 1000 : ℝ) := max_le ha hb
  set D := L ^ (-(502 / 1000) : ℝ) * M ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hLi : 0 < L ^ (-1 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hadd : ∀ r s : ℝ, L ^ r * L ^ s = L ^ (r + s) := fun r s => (Real.rpow_add hL0 r s).symm
  -- the parameters of the elementary motions
  have hsm : ∀ a : Fin n → Par, ‖a‖ ≤ L ^ (1 / 1000 : ℝ) → ‖L⁻¹ • a‖ ≤ min ρ ρ' := fun a ha => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le]
    exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.2 hL0.le)).trans h1
  set r : Fin n × Fin 6 → ℝ := fun j => if j.2.1 < 3 then L * rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2 else rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2 with hr
  have hrr : ∀ j : Fin n × Fin 6, |rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2| ≤ C₂ * (L ^ (-2 : ℝ) * M ^ 2) := fun j => by
    obtain ⟨i, κ⟩ := j
    have h2 : ‖(L⁻¹ • a i, L⁻¹ • b i)‖ ≤ L⁻¹ * M := by
      rw [Prod.norm_def, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le]
      exact max_le (mul_le_mul_of_nonneg_left ((norm_le_pi_norm a i).trans (le_max_left _ _)) (inv_nonneg.2 hL0.le))
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm b i).trans (le_max_right _ _)) (inv_nonneg.2 hL0.le))
    have h3 : ‖(L⁻¹ • a i, L⁻¹ • b i)‖ ≤ ρ' := by
      rw [Prod.norm_def]
      exact max_le ((norm_le_pi_norm (L⁻¹ • a) i).trans ((hsm a ha).trans (min_le_right _ _))) ((norm_le_pi_norm (L⁻¹ • b) i).trans ((hsm b hb).trans (min_le_right _ _)))
    refine (hsec _ h3 κ).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)) hC₂)
    rw [mul_pow, Real.rpow_neg hL0.le, inv_pow]; norm_num
  have hpar : ∀ j : Fin n × Fin 6, |r j| * (if j.2.1 < 3 then 1 else if j.2.1 < 5 then L else L ^ (1498 / 1000 : ℝ)) ≤ C₂ * D := fun j => by
    have h2 := hrr j
    have h6 : L * L ^ (-2 : ℝ) = L ^ (-1 : ℝ) := by nth_rewrite 1 [← Real.rpow_one L]; rw [hadd]; norm_num
    have h7 : L ^ (-1 : ℝ) ≤ L ^ (-(502 / 1000) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h8 : C₂ * (L ^ (-1 : ℝ) * M ^ 2) ≤ C₂ * D := by rw [hD]; gcongr
    simp only [hr]
    by_cases h3 : j.2.1 < 3
    · rw [ite_eq_left h3, ite_eq_left h3, mul_one, abs_mul, abs_of_pos hL0]
      calc _ ≤ L * (C₂ * (L ^ (-2 : ℝ) * M ^ 2)) := mul_le_mul_of_nonneg_left h2 hL0.le
        _ = C₂ * (L * L ^ (-2 : ℝ) * M ^ 2) := by ring
        _ ≤ _ := by rw [h6]; exact h8
    · rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h5 : j.2.1 < 5
      · rw [ite_eq_left h5]
        calc _ ≤ C₂ * (L ^ (-2 : ℝ) * M ^ 2) * L := mul_le_mul_of_nonneg_right h2 hL0.le
          _ = C₂ * (L * L ^ (-2 : ℝ) * M ^ 2) := by ring
          _ ≤ _ := by rw [h6]; exact h8
      · rw [ite_eq_right h5]
        have h9 : L ^ (-2 : ℝ) * L ^ (1498 / 1000 : ℝ) = L ^ (-(502 / 1000) : ℝ) := by rw [hadd]; norm_num
        calc _ ≤ C₂ * (L ^ (-2 : ℝ) * M ^ 2) * L ^ (1498 / 1000 : ℝ) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL0.le _)
          _ = C₂ * (L ^ (-2 : ℝ) * L ^ (1498 / 1000 : ℝ) * M ^ 2) := by ring
          _ = _ := by rw [h9]
  have hrot : ∀ j : Fin n × Fin 6, j.2 = 5 → |r j| ≤ L ^ (-(498 / 1000) : ℝ) / 4 := fun j hj => by
    have h2 := hrr j
    have h3 : ¬ j.2.1 < 3 := by rw [hj]; decide
    have h4 : r j = rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2 := by simp only [hr]; rw [ite_eq_right h3]
    rw [h4]
    have h5 : M ^ 2 ≤ L ^ (2 / 1000 : ℝ) := by
      refine (pow_le_pow_left₀ hM0 hM1 2).trans (le_of_eq ?_)
      rw [← Real.rpow_mul_natCast hL0.le]; norm_num
    have h6 : L ^ (-2 : ℝ) * L ^ (2 / 1000 : ℝ) = L ^ (-(3 / 2) : ℝ) * L ^ (-(498 / 1000) : ℝ) := by rw [hadd, hadd]; norm_num
    calc _ ≤ C₂ * (L ^ (-2 : ℝ) * L ^ (2 / 1000 : ℝ)) := h2.trans (by gcongr)
      _ = C₂ * L ^ (-(3 / 2) : ℝ) * L ^ (-(498 / 1000) : ℝ) := by rw [h6]; ring
      _ ≤ 1 / 4 * L ^ (-(498 / 1000) : ℝ) := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hL0.le _)
      _ = _ := by ring
  -- one component
  have hone : ∀ w, ‖(motS U a (motS U b u) - motS U (a + b) u) w‖ ≤ Q * (L ^ (-1 : ℝ) + C₂ * D) * ‖u w‖ + Q * L ^ B * e w := fun w => by
    have h2 := hfac S T n (z w) L a b hL0 ((hsm a ha).trans (min_le_left _ _)) ((hsm b hb).trans (min_le_left _ _)) (u w)
    have h3 : (motS U a (motS U b u) - motS U (a + b) u) w = T.expoN (z w) L (a + b) (prodV (elF T (z w)) r ((List.finRange n).flatMap six) (u w) - u w) := by
      rw [lp.coeFn_sub, Pi.sub_apply, motS_apply, motS_apply, motS_apply, map_sub, ← h2]; rfl
    rw [h3, expoN_norm]
    refine (prodV_sum (elF T (z w)) r _ (u w)).trans ?_
    have hen := hcomp.nonneg w
    set b₀ := C₁ * (‖u w‖ * (L ^ (-1 : ℝ) + C₂ * D) + L ^ B * e w) with hb₀
    have hb₀0 : 0 ≤ b₀ := by positivity
    have h4 : ∀ j : Fin n × Fin 6, ‖(elF T (z w) j).op (r j) (u w) - u w‖ ≤ b₀ := fun j => by
      obtain ⟨i, κ⟩ := j
      refine (helem L hLL1 (Fin n) i κ (z w) (e w) (u w) (by rw [Fintype.card_fin]; exact hn) hen (hcomp.occ w) (hcomp.energy w) (hcomp.reg w) (r (i, κ)) fun hκ => hrot (i, κ) hκ).trans ?_
      have h5 := hpar (i, κ)
      rw [hb₀]
      gcongr
    refine (List.sum_le_sum (f := fun j => ‖(elF T (z w) j).op (r j) (u w) - u w‖) (g := fun _ => b₀) fun j _ => h4 j).trans ?_
    have h7 : ((List.finRange n).flatMap six).length = n * 6 := by rw [List.length_flatMap]; simp [six]
    rw [List.map_const', List.sum_replicate, h7, nsmul_eq_mul]
    have h8 : ((n * 6 : ℕ) : ℝ) ≤ 6 * n₁ := by
      push_cast
      have : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
      linarith
    refine (mul_le_mul_of_nonneg_right h8 hb₀0).trans (le_of_eq ?_)
    rw [hQ, hb₀]; ring
  have h9 := comp_bound (motS U a (motS U b u) - motS U (a + b) u) u e (by positivity) (by positivity) (by positivity) hone hcomp.sq
  -- from the good components to the state
  have h10 : ‖motS U a (motS U b v) - motS U (a + b) v‖ ≤ ‖motS U a (motS U b u) - motS U (a + b) u‖ + 2 * (q * η) := by
    set v' : Sq W (T.HH (Fin n)) := toSq v with hv'
    have e1 : motS U a (motS U b v') - motS U (a + b) v' = (motS U a (motS U b u) - motS U (a + b) u) + (motS U a (motS U b (v' - u)) - motS U (a + b) (v' - u)) := by simp only [map_sub]; abel
    change ‖motS U a (motS U b v') - motS U (a + b) v'‖ ≤ _
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
    rw [motS_norm, motS_norm, motS_norm]
    linarith [hvu]
  have h11 : L ^ B * η ≤ C₃ * L ^ (-1 : ℝ) := by
    have h2 := hexp L hL1
    rw [← hadd, Real.rpow_one] at h2
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hL0]
    linarith
  have h12 : η ≤ C₄ * L ^ (-1 : ℝ) := by
    have h2 := hexp0 L hL1
    rw [Real.rpow_one] at h2
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hL0]
    linarith
  refine h10.trans ((add_le_add h9 le_rfl).trans ?_)
  have h13 : Q * L ^ B * (2 * (q * η)) ≤ Q * (2 * q) * (C₃ * L ^ (-1 : ℝ)) := by
    calc _ = Q * (2 * q) * (L ^ B * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h11 (by positivity)
  have h14 : Q * (L ^ (-1 : ℝ) + C₂ * D) * ‖u‖ ≤ Q * (L ^ (-1 : ℝ) + C₂ * D) * (2 * q) := mul_le_mul_of_nonneg_left hu (by positivity)
  have h15 : q * η ≤ q * (C₄ * L ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left h12 hq
  have g1 : 0 ≤ Q * q * D := by positivity
  have g2 : 0 ≤ Q * q * (C₂ * L ^ (-1 : ℝ)) := by positivity
  have g3 : 0 ≤ Q * q * (C₃ * D) := by positivity
  have g4 : 0 ≤ q * (C₄ * D) := by positivity
  calc 2 * (Q * (L ^ (-1 : ℝ) + C₂ * D) * ‖u‖ + Q * L ^ B * (2 * (q * η))) + 2 * (q * η)
      ≤ 2 * (Q * (L ^ (-1 : ℝ) + C₂ * D) * (2 * q) + Q * (2 * q) * (C₃ * L ^ (-1 : ℝ))) + 2 * (q * (C₄ * L ^ (-1 : ℝ))) := by linarith
    _ ≤ (4 * Q * (1 + C₂ + C₃) + 2 * C₄) * q * (D + L ^ (-1 : ℝ)) := by linarith

/-- **Products** of blocks on states. -/
theorem blk_mul_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' W'' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (z'' : W'' → Fin n → Plane)
    (F : W → W' → (Fin n → Pt) → ℂ) (G : W' → W'' → (Fin n → Pt) → ℂ) (A A' q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsBlk P K L A' z' z'' G → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v →
      ‖blkOp T z' L G (blkOp T z L F v) - blkOp T z L (blkMul G F) v‖ ≤ C * A * A' * q * L ^ (-(1 / 2) : ℝ) := by
  have hY₀ : T.m ≤ 21 / 20 * P.Y := by rw [← hm]; linarith [P.Y_large, P.m_pos]
  have hδ := P.δ_pos
  have hδ1 := delta_le P
  intro c hc
  obtain ⟨C, L₁, hC, hdef⟩ := defect_fine Em hIn hω (21 / 20 * P.Y) hY₀ P.ε₀ P.ε₀_pos n₁ c hc
  obtain ⟨C₂, hC₂, hexp⟩ := exp_exp_bdd (10 * n₁ + 1) 0 c hc
  set Cn : ℕ → ℝ := fun n => (hatC (radB P K) K n (5 * n + 1 + 1000) * profC (Fin n) (5 * n + 1)) ^ 2 with hCn
  have hCn0 : ∀ n, 0 ≤ Cn n := fun n => sq_nonneg _
  set Cs := sumC Cn n₁ with hCs
  have hCs0 : 0 ≤ Cs := sumC_nonneg hCn0 _
  refine ⟨Cs * (3 * C + 4 + 2 * C₂), max L₁ 1, fun L hL W W' W'' n z z' z'' F G A A' q v hn hF hG hv => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  have hvn : ‖toSq v‖ ≤ q := hv.norm
  have hA := hF.amp
  have hA' := hG.amp
  have hMF := hF.mat
  have hMG := hG.mat
  set U : W → Mots (Fin n) (T.HH (Fin n)) := fun w => motT T n L (z w) with hU
  set U' : W' → Mots (Fin n) (T.HH (Fin n)) := fun w => motT T n L (z' w) with hU'
  set lam := L ^ P.δ with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hL0 _
  have hpow : ∀ k : ℕ, lam ^ k = L ^ (P.δ * k) := fun k => (Real.rpow_mul_natCast hL0.le _ _).symm
  have hadd : ∀ r s : ℝ, L ^ r * L ^ s = L ^ (r + s) := fun r s => (Real.rpow_add hL0 r s).symm
  set H := L ^ (-(1 / 2) : ℝ) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg hL0.le _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCnn : Cn n ≤ Cs := le_sumC hCn0 hn
  -- the difference as one integral
  set D : (Fin n → Par) × (Fin n → Par) → Sq W (T.HH (Fin n)) := fun p => motS U p.1 (motS U p.2 (toSq v)) - motS U (p.1 + p.2) (toSq v) with hD
  have hdiff : blkOp T z' L G (blkOp T z L F v) - blkOp T z L (blkMul G F) v = ∫ p, hatS (T.HH (Fin n)) G p.1 (hatS (T.HH (Fin n)) F p.2 (D p)) ∂((volume : Measure (Fin n → Par)).prod volume) := by
    have e1 : blkOp T z' L G (blkOp T z L F v) = opS U' G (opS U F (toSq v)) := by
      rw [hMG.blkOp_eq T L, hMF.blkOp_eq T L v]
    have e2 := opS_comp hMF hMG (U := U) (U' := U') (motT_eq L z z') (toSq v)
    have e3 := blkOp_mul T hMF hMG L v
    have i1 := pair_int hMF hMG (motS_continuous₂ U continuous_fst ((motS_continuous U (toSq v)).comp continuous_snd)) (C := ‖toSq v‖) fun p => by rw [motS_norm, Function.comp_apply, motS_norm]
    have i2 := pair_int hMF hMG (g := fun p : (Fin n → Par) × (Fin n → Par) => motS U (p.1 + p.2) (toSq v)) ((motS_continuous U _).comp (continuous_fst.add continuous_snd)) (C := ‖toSq v‖) fun p => (motS_norm U _ _).le
    rw [e1, e2, e3]
    refine (integral_sub i1 i2).symm.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
    simp only [hD, map_sub, Function.comp_apply]
  rw [hdiff]
  have hDn : ∀ p, ‖D p‖ ≤ 2 * ‖toSq v‖ := fun p => by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [motS_norm, motS_norm, motS_norm]; ring
  by_cases hnm : (n : ℝ) * P.m ≤ 21 / 20 * P.Y
  · have hdn := delta_n P hnm
    have hnδ : 0 ≤ (n : ℝ) * P.δ := by positivity
    set e₀ := C * q * L ^ (-1 : ℝ) with he₀
    set e₂ := C * q * L ^ (-(502 / 1000) : ℝ) with he₂
    set e₃ := 2 * q * L ^ (-1 : ℝ) with he₃
    have h0 : 0 ≤ e₀ := by positivity
    have h2 : 0 ≤ e₂ := by positivity
    have h3 : 0 ≤ e₃ := by positivity
    have hlarge : ∀ a : Fin n → Par, ¬ ‖a‖ ≤ L ^ (1 / 1000 : ℝ) → 1 ≤ L ^ (-1 : ℝ) * ‖a‖ ^ 1000 := fun a ha => by
      have h4 : (L ^ (1 / 1000 : ℝ)) ^ 1000 ≤ ‖a‖ ^ 1000 := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) (not_le.1 ha).le _
      have h5 : (L ^ (1 / 1000 : ℝ)) ^ 1000 = L := by rw [← Real.rpow_mul_natCast hL0.le]; norm_num
      rw [h5] at h4
      rw [Real.rpow_neg_one, ← div_eq_inv_mul, one_le_div hL0]
      exact h4
    have hbd : ∀ p, ‖D p‖ ≤ e₀ + e₂ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) + e₃ * (‖p.1‖ ^ 1000 + ‖p.2‖ ^ 1000) := fun p => by
      have g2 : 0 ≤ e₂ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by positivity
      have g3 : 0 ≤ e₃ * ‖p.1‖ ^ 1000 := by positivity
      have g4 : 0 ≤ e₃ * ‖p.2‖ ^ 1000 := by positivity
      by_cases h4 : ‖p.1‖ ≤ L ^ (1 / 1000 : ℝ)
      · by_cases h5 : ‖p.2‖ ≤ L ^ (1 / 1000 : ℝ)
        · have h6 := hdef L ((le_max_left _ _).trans hL) W n z q v hn hv p.1 p.2 h4 h5
          have h7 : (max ‖p.1‖ ‖p.2‖) ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
            rcases le_total ‖p.1‖ ‖p.2‖ with h | h
            · rw [max_eq_right h]; linarith [sq_nonneg ‖p.1‖]
            · rw [max_eq_left h]; linarith [sq_nonneg ‖p.2‖]
          have h8 : C * q * (L ^ (-(502 / 1000) : ℝ) * (max ‖p.1‖ ‖p.2‖) ^ 2 + L ^ (-1 : ℝ)) ≤ e₂ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) + e₀ := by
            calc _ = e₂ * (max ‖p.1‖ ‖p.2‖) ^ 2 + e₀ := by rw [he₂, he₀]; ring
              _ ≤ _ := by gcongr
          have h9 : ‖D p‖ ≤ C * q * (L ^ (-(502 / 1000) : ℝ) * (max ‖p.1‖ ‖p.2‖) ^ 2 + L ^ (-1 : ℝ)) := h6
          linarith
        · have h6 := mul_le_mul_of_nonneg_left (hlarge p.2 h5) (by positivity : 0 ≤ 2 * q)
          have h7 : 2 * q * (L ^ (-1 : ℝ) * ‖p.2‖ ^ 1000) = e₃ * ‖p.2‖ ^ 1000 := by rw [he₃]; ring
          have h8 := hDn p
          rw [mul_add]; linarith
      · have h6 := mul_le_mul_of_nonneg_left (hlarge p.1 h4) (by positivity : 0 ≤ 2 * q)
        have h7 : 2 * q * (L ^ (-1 : ℝ) * ‖p.1‖ ^ 1000) = e₃ * ‖p.1‖ ^ 1000 := by rw [he₃]; ring
        have h8 := hDn p
        rw [mul_add]; linarith
    refine (pair_bound hMF hMG D h0 h2 h3 1000 (by norm_num) hbd).trans ?_
    have x0 : (lam ^ (5 * n)) ^ 2 * L ^ (-1 : ℝ) ≤ H := by
      rw [← pow_mul, hpow, hadd]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast; linarith
    have x2 : (lam ^ (5 * n)) ^ 2 * (L ^ (-(502 / 1000) : ℝ) * lam ^ 2) ≤ H := by
      rw [← pow_mul, hpow, hpow, hadd, hadd]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast; linarith
    have x3 : (lam ^ (5 * n)) ^ 2 * (L ^ (-1 : ℝ) * lam ^ 1000) ≤ H := by
      rw [← pow_mul, hpow, hpow, hadd, hadd]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast; linarith
    set X := (lam ^ (5 * n)) ^ 2 with hX
    have hX0 : 0 ≤ X := sq_nonneg _
    calc Cn n * (A * A') * X * (e₀ + 2 * e₂ * lam ^ 2 + 2 * e₃ * lam ^ 1000)
        = Cn n * (A * A') * q * (C * (X * L ^ (-1 : ℝ)) + 2 * C * (X * (L ^ (-(502 / 1000) : ℝ) * lam ^ 2)) + 4 * (X * (L ^ (-1 : ℝ) * lam ^ 1000))) := by rw [he₀, he₂, he₃]; ring
      _ ≤ Cs * (A * A') * q * (C * H + 2 * C * H + 4 * H) := by gcongr
      _ = Cs * (3 * C + 4) * (A * A' * q * H) := by ring
      _ ≤ Cs * (3 * C + 4 + 2 * C₂) * (A * A' * q * H) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCs0) (by positivity)
      _ = _ := by ring
  · have h1 := degenerate Em hc.le hL0.le hv (by rw [← hm]; exact not_le.1 hnm)
    have h2 := hexp L hL1
    rw [zero_mul, Real.exp_zero, one_mul] at h2
    have hv2 : ‖toSq v‖ ≤ q * (C₂ * L ^ (-((10 * n₁ + 1 : ℕ) : ℝ))) := h1.trans (mul_le_mul_of_nonneg_left h2 hq)
    have h3 := pair_bound hMF hMG D (e₀ := 2 * ‖toSq v‖) (e₂ := 0) (e₃ := 0) (by positivity) le_rfl le_rfl 1000 (by norm_num) fun p => by
      rw [zero_mul, zero_mul, add_zero, add_zero]; exact hDn p
    rw [mul_zero, zero_mul, zero_mul, add_zero, add_zero] at h3
    refine h3.trans ?_
    have x0 : (lam ^ (5 * n)) ^ 2 * L ^ (-((10 * n₁ + 1 : ℕ) : ℝ)) ≤ H := by
      rw [← pow_mul, hpow, hadd]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have h4 : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
      push_cast
      nlinarith
    set X := (lam ^ (5 * n)) ^ 2 with hX
    have hX0 : 0 ≤ X := sq_nonneg _
    calc Cn n * (A * A') * X * (2 * ‖toSq v‖) ≤ Cs * (A * A') * X * (2 * (q * (C₂ * L ^ (-((10 * n₁ + 1 : ℕ) : ℝ))))) := by gcongr
      _ = Cs * (A * A') * q * (2 * C₂) * (X * L ^ (-((10 * n₁ + 1 : ℕ) : ℝ))) := by ring
      _ ≤ Cs * (A * A') * q * (2 * C₂) * H := mul_le_mul_of_nonneg_left x0 (by positivity)
      _ = Cs * (2 * C₂) * (A * A' * q * H) := by ring
      _ ≤ Cs * (3 * C + 4 + 2 * C₂) * (A * A' * q * H) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCs0) (by positivity)
      _ = _ := by ring

end

end Blk

end IsingCompleteness
