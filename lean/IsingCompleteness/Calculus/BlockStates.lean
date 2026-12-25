-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockDefect
public import IsingCompleteness.Calculus.BlockNorm

/-!
# States and their components; positivity and norms for blocks
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

/-- Bounds for the components give a bound for the family. -/
theorem comp_bound {W H H' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H'] [NormedSpace ℂ H'] (y : Sq W H) (u : Sq W H') (e : W → ℝ) {α γ E : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hE : 0 ≤ E) (h : ∀ w, ‖y w‖ ≤ α * ‖u w‖ + γ * e w)
    (he : ∀ s : Finset W, ∑ w ∈ s, e w ^ 2 ≤ E ^ 2) : ‖y‖ ≤ 2 * (α * ‖u‖ + γ * E) := by
  have h1 : ‖y‖ ^ 2 ≤ (2 * (α * ‖u‖ + γ * E)) ^ 2 := by
    rw [lp_norm_sq]
    refine (lp_summable_sq y).tsum_le_of_sum_le fun s => ?_
    have h2 : ∑ w ∈ s, ‖u w‖ ^ 2 ≤ ‖u‖ ^ 2 := by rw [lp_norm_sq]; exact (lp_summable_sq u).sum_le_tsum s fun _ _ => sq_nonneg _
    calc ∑ w ∈ s, ‖y w‖ ^ 2 ≤ ∑ w ∈ s, (2 * α ^ 2 * ‖u w‖ ^ 2 + 2 * γ ^ 2 * e w ^ 2) := Finset.sum_le_sum fun w _ => by
          refine (pow_le_pow_left₀ (norm_nonneg _) (h w) 2).trans ?_
          nlinarith [sq_nonneg (α * ‖u w‖ - γ * e w)]
      _ = 2 * α ^ 2 * ∑ w ∈ s, ‖u w‖ ^ 2 + 2 * γ ^ 2 * ∑ w ∈ s, e w ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * α ^ 2 * ‖u‖ ^ 2 + 2 * γ ^ 2 * E ^ 2 := add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) (mul_le_mul_of_nonneg_left (he s) (by positivity))
      _ ≤ _ := by
        have := mul_nonneg (mul_nonneg hα (norm_nonneg u)) (mul_nonneg hγ hE)
        nlinarith [sq_nonneg (α * ‖u‖), sq_nonneg (γ * E)]
  exact le_of_sq_le_sq h1 (by positivity)

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- A family of vectors of `n` clusters as an element of the Hilbert sum. -/
abbrev toSq {W : Type} {n : ℕ} (v : T.Fam (Idx.pts W n)) : Sq W (T.HH (Fin n)) := v

/-- The components of a state: occupied, with bounded energies, localized up to errors with a small square sum. -/
structure Comps {W : Type} {n : ℕ} (Y₀ ρ E : ℝ) (z : W → Fin n → Plane) (u : Sq W (T.HH (Fin n))) (e : W → ℝ) : Prop where
  occ : ∀ w, T.Occupied (u w)
  energy : ∀ w, EnergiesIn (T.stepH (Fin n)) (Set.Iic Y₀) (u w)
  reg : ∀ w, OnReg Em (balls (z w) fun _ => ρ) (e w) (u w)
  nonneg : ∀ w, 0 ≤ e w
  sq : ∀ s : Finset W, ∑ w ∈ s, e w ^ 2 ≤ E ^ 2

theorem state_comps {W : Type} {n : ℕ} {z : W → Fin n → Plane} {c L Y₀ q ρ : ℝ} {v : T.Fam (Idx.pts W n)} (hc : 0 ≤ c) (hL : 0 ≤ L) (h : IsState Em c L Y₀ q (ptReg z ρ) v) :
    0 ≤ q ∧ ∃ (u : Sq W (T.HH (Fin n))) (e : W → ℝ), Comps Em Y₀ ρ (2 * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) z u e ∧ ‖toSq v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ ‖u‖ ≤ 2 * q := by
  have hq : 0 ≤ q := (norm_nonneg _).trans h.norm
  set η := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hη
  refine ⟨hq, ?_⟩
  obtain ⟨u₀, hu₀, hd⟩ := h.energy
  let v' : Sq W (T.HH (Fin n)) := v
  let u₀' : Sq W (T.HH (Fin n)) := u₀
  obtain ⟨B, hB⟩ := exists_diag (W := W) (fun _ => T.occ (ι := Fin n)) fun w x => occ_norm T x
  set u : Sq W (T.HH (Fin n)) := B u₀' with hu
  have huw : ∀ w, u w = T.occ (u₀' w) := fun w => hB u₀' w
  have hvw : ∀ w, v' w = T.occ (v' w) := fun w => (h.occupied w).symm
  have hdw : ∀ w, ‖v' w - u w‖ ≤ ‖(v' - u₀') w‖ := fun w => by
    rw [huw, lp.coeFn_sub, Pi.sub_apply]
    conv_lhs => rw [hvw w, ← map_sub]
    exact occ_norm T _
  have hdiff : ‖v' - u‖ ≤ q * η := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hd
    rw [lp_norm_sq]
    change _ ≤ ‖v' - u₀'‖ ^ 2
    rw [lp_norm_sq]
    exact Summable.tsum_le_tsum (fun w => pow_le_pow_left₀ (norm_nonneg _) (by rw [lp.coeFn_sub, Pi.sub_apply]; exact hdw w) 2) (lp_summable_sq _) (lp_summable_sq _)
  set f : W → ℝ := fun w => ‖Em.emb _ (v' w) - S.KE ω (balls (z w) fun _ => ρ) (Em.emb _ (v' w))‖ with hf
  refine ⟨u, fun w => f w + ‖v' w - u w‖, ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => by positivity, fun s => ?_⟩, hdiff, ?_⟩
  · rw [ScalingLimit.Occupied, huw, occ_idem]
  · rw [huw]
    intro g hg h0
    rw [cfc_occ T g hg]
    have h1 : cfc g (T.stepH (Fin n)) (u₀' w) = 0 := hu₀ w g hg h0
    rw [h1, map_zero]
  · unfold OnReg
    have e1 : u w = v' w - (v' w - u w) := by abel
    have e2 : Em.emb (Fin n) (u w) - S.KE ω (balls (z w) fun _ => ρ) (Em.emb (Fin n) (u w)) =
        (Em.emb (Fin n) (v' w) - S.KE ω (balls (z w) fun _ => ρ) (Em.emb (Fin n) (v' w))) - (Em.emb (Fin n) (v' w - u w) - S.KE ω (balls (z w) fun _ => ρ) (Em.emb (Fin n) (v' w - u w))) := by
      conv_lhs => rw [e1]
      simp only [map_sub]; abel
    rw [e2]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sub_KE_le S _ _).trans (le_of_eq ((Em.emb (Fin n)).norm_map _))
  · have h1 : ∑ w ∈ s, f w ^ 2 ≤ (q * η) ^ 2 := by
      have hs1 : Summable fun w : W => f w ^ 2 := h.summable
      have hs2 : ∑' w : W, f w ^ 2 ≤ (q * η) ^ 2 := h.tail
      exact (hs1.sum_le_tsum s fun _ _ => sq_nonneg _).trans hs2
    have h2 : ∑ w ∈ s, ‖v' w - u w‖ ^ 2 ≤ (q * η) ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
      rw [lp_norm_sq]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) ((lp_summable_sq (v' - u)).sum_le_tsum s fun _ _ => sq_nonneg _)
      rw [lp.coeFn_sub, Pi.sub_apply]
    calc ∑ w ∈ s, (f w + ‖v' w - u w‖) ^ 2 ≤ ∑ w ∈ s, (2 * f w ^ 2 + 2 * ‖v' w - u w‖ ^ 2) := Finset.sum_le_sum fun w _ => by nlinarith [sq_nonneg (f w - ‖v' w - u w‖)]
      _ = 2 * ∑ w ∈ s, f w ^ 2 + 2 * ∑ w ∈ s, ‖v' w - u w‖ ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (2 * (q * η)) ^ 2 := by nlinarith
  · have h1 : ‖u‖ ≤ ‖u₀'‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [lp_norm_sq, lp_norm_sq]
      exact Summable.tsum_le_tsum (fun w => pow_le_pow_left₀ (norm_nonneg _) (by rw [huw]; exact occ_norm T _) 2) (lp_summable_sq _) (lp_summable_sq _)
    have h2 : ‖u‖ ≤ ‖v'‖ + ‖v' - u‖ := by
      have e1 : u = v' - (v' - u) := by abel
      conv_lhs => rw [e1]
      exact norm_sub_le _ _
    have h3 : ‖v'‖ ≤ q := h.norm
    have h4 : η ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hc (Real.rpow_nonneg hL (1 / 20 : ℝ)); linarith)
    have := mul_le_of_le_one_right hq h4
    linarith

/-- With more clusters than the energy allows there are no states. -/
theorem no_state {n : ℕ} {Y₀ : ℝ} (hn : Y₀ < n * T.m) {x : T.HH (Fin n)} (hx : T.Occupied x) (hE : EnergiesIn (T.stepH (Fin n)) (Set.Iic Y₀) x) : x = 0 := by
  have hm := T.m_pos
  have h1 : ‖stepO T (Fin n)‖ ≤ Real.exp (-(n * T.m)) := by
    have h1 : ‖(T.heat 1).comp (prV T)‖ ≤ Real.exp (-T.m) := ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ψ => by
      have h2 := heat_gap T zero_le_one (prV T ψ) (prV_vac T ψ)
      rw [mul_one] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (prV_norm T ψ) (Real.exp_nonneg _))
    rw [stepO, occ_eq, ScalingLimit.stepH, HT.map_comp]
    refine (HT.norm_map_le _).trans ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h1).trans (le_of_eq ?_))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; ring
  have hcomm : ∀ (k : ℕ) (y : T.HH (Fin n)), T.occ ((T.stepH (Fin n) ^ k) y) = (T.stepH (Fin n) ^ k) (T.occ y) := fun k => by
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      have h2 : T.occ (T.stepH (Fin n) ((T.stepH (Fin n) ^ k) y)) = T.stepH (Fin n) (T.occ ((T.stepH (Fin n) ^ k) y)) := (congrArg (fun A => A ((T.stepH (Fin n) ^ k) y)) (occ_step T (ι := Fin n))).symm
      rw [pow_succ']
      exact h2.trans (congrArg (T.stepH (Fin n)) (ih y))
  have hpow : ∀ (k : ℕ) (y : T.HH (Fin n)), ‖(T.stepH (Fin n) ^ k) (T.occ y)‖ ≤ Real.exp (-(n * T.m)) ^ k * ‖y‖ := fun k => by
    induction k with
    | zero => intro y; simpa using occ_norm T y
    | succ k ih =>
      intro y
      have h2 : (T.stepH (Fin n) ^ (k + 1)) (T.occ y) = stepO T (Fin n) ((T.stepH (Fin n) ^ k) (T.occ y)) := by
        rw [pow_succ']
        change T.stepH (Fin n) _ = T.stepH (Fin n) (T.occ _)
        rw [hcomm, occ_idem]
        rfl
      rw [h2, pow_succ', mul_assoc]
      exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans (mul_le_mul_of_nonneg_left (ih y) (Real.exp_nonneg _))
  have hb : ∀ k : ℕ, ‖x‖ ≤ ‖x‖ * Real.exp (Y₀ - n * T.m) ^ k := fun k => by
    obtain ⟨y, hy1, hy2⟩ := Clus.energy_inv (stepH_positive T) hE k
    have h3 : x = (T.stepH (Fin n) ^ k) (T.occ y) := by
      have hx' : T.occ x = x := hx
      rw [← hcomm, hy1, hx']
    calc ‖x‖ = ‖(T.stepH (Fin n) ^ k) (T.occ y)‖ := by rw [← h3]
      _ ≤ Real.exp (-(n * T.m)) ^ k * (Real.exp (Y₀ * k) * ‖x‖) := (hpow k y).trans (mul_le_mul_of_nonneg_left hy2 (by positivity))
      _ = _ := by
        have h4 : Real.exp (Y₀ * k) = Real.exp Y₀ ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h4, sub_eq_add_neg, Real.exp_add, mul_pow]; ring
  have h5 : Real.exp (Y₀ - n * T.m) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) h5).const_mul ‖x‖
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim (Eventually.of_forall hb))

/-- **Small motions almost commute on states.** -/
theorem defect_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : T.m ≤ Y₀) (s₀ : ℝ) (hs₀ : 0 < s₀) (n₁ : ℕ) : ∀ c > 0, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (q : ℝ) (v : T.Fam (Idx.pts W n)),
    n ≤ n₁ → IsState Em c L Y₀ q (ptReg z (s₀ * L)) v → ∀ a b : Fin n → Par, ‖a‖ ≤ L ^ (1 / 1000 : ℝ) → ‖b‖ ≤ L ^ (1 / 1000 : ℝ) →
      ‖motS (fun w => motT T n L (z w)) a (motS (fun w => motT T n L (z w)) b v) - motS (fun w => motT T n L (z w)) (a + b) v‖ ≤ C * q * (L ^ (-(3 / 2000) : ℝ) * (max ‖a‖ ‖b‖) ^ 2 + L ^ (-1 : ℝ)) := by
  have hm := T.m_pos
  have hY0 : 0 < Y₀ := by linarith
  obtain ⟨C₁, hC₁, htail⟩ := orb_tail Em hIn hω Y₀ hY₀
  obtain ⟨C, B, L₁, hC, hB, htail'⟩ := htail s₀ hs₀ n₁ 1 0
  obtain ⟨C₂, L₂, hC₂, htwo⟩ := expoN_two Y₀ (C₁ * s₀) hY0 (by positivity)
  intro c hc
  obtain ⟨C₃, hC₃, hexp⟩ := exp_exp_bdd 1 B c hc
  obtain ⟨C₄, hC₄, hexp0⟩ := exp_exp_bdd 1 0 c hc
  have hcG := cG_nonneg 1
  set K := 6 * n₁ * (2 * C + cG 1 * C₂) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 * K * (1 + C₃) + 2 * C₄, max (max L₁ L₂) 1, by positivity, fun L hL W n z q v hn hv a b ha hb => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  obtain ⟨hbig, ht⟩ := htail' L (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
  obtain ⟨hfac, hpar⟩ := htwo L (((le_max_right _ _).trans (le_max_left _ _)).trans hL) S T n (fun _ => 0) a b ha hb
  obtain ⟨hq, u, e, hcomp, hvu, hu⟩ := state_comps Em hc.le hL0.le hv
  set η := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hη
  set U : W → Mots (Fin n) (T.HH (Fin n)) := fun w => motT T n L (z w) with hU
  set D := L ^ (-(3 / 2000) : ℝ) * (max ‖a‖ ‖b‖) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set E := Real.exp (B * L ^ (1 / 25 : ℝ)) with hE
  have hLi : 0 < L ^ (-1 : ℝ) := Real.rpow_pos_of_pos hL0 _
  -- one component
  have hone : ∀ w, ‖(motS U a (motS U b u) - motS U (a + b) u) w‖ ≤ K * (L ^ (-1 : ℝ) + D) * ‖u w‖ + K * E * e w := fun w => by
    have h1 := (htwo L (((le_max_right _ _).trans (le_max_left _ _)).trans hL) S T n (z w) a b ha hb).1 (u w)
    have h2 : (motS U a (motS U b u) - motS U (a + b) u) w = T.expoN (z w) L (a + b) (prodV (VV T Y₀ (C₁ * s₀) L (z w)) (parR Y₀ (C₁ * s₀) L a b) ((List.finRange n).flatMap six) (u w) - u w) := by
      rw [lp.coeFn_sub, Pi.sub_apply, motS_apply, motS_apply, motS_apply, map_sub, ← h1]; rfl
    rw [h2, expoN_norm]
    refine (prodV_diff (V := VV T Y₀ (C₁ * s₀) L (z w)) _ _ (u w)).trans ?_
    set b₀ := 2 * (C * (L ^ (-1 : ℝ) * ‖u w‖ + E * e w)) + cG 1 * ‖u w‖ * (C₂ * D) with hb₀
    have hen := hcomp.nonneg w
    have hb₀0 : 0 ≤ b₀ := by positivity
    have h3 : ∀ j : Fin n × Fin 6, 2 * ‖u w - smo (VV T Y₀ (C₁ * s₀) L (z w) j) 0 (u w)‖ + cG 1 * ‖u w‖ * |parR Y₀ (C₁ * s₀) L a b j| ≤ b₀ := fun j => by
      have h4 := ht (Fin n) (z w) (e w) (u w) (by rw [Fintype.card_fin]; exact hn) hen (hcomp.occ w) (hcomp.energy w) (hcomp.reg w) 0 le_rfl (u w) Orb.zero j
      rw [Nat.cast_one] at h4
      have h5 := mul_le_mul_of_nonneg_left (hpar j) (mul_nonneg hcG (norm_nonneg (u w)))
      rw [hb₀]; linarith
    have h6 : (((List.finRange n).flatMap six).map fun j => 2 * ‖u w - smo (VV T Y₀ (C₁ * s₀) L (z w) j) 0 (u w)‖ + cG 1 * ‖u w‖ * |parR Y₀ (C₁ * s₀) L a b j|).sum ≤ (((List.finRange n).flatMap six).map fun _ => b₀).sum :=
      List.sum_le_sum fun j _ => h3 j
    refine h6.trans ?_
    have h7 : ((List.finRange n).flatMap six).length = n * 6 := by
      rw [List.length_flatMap]; simp [six]
    rw [List.map_const', List.sum_replicate, h7, nsmul_eq_mul]
    have h8 : ((n * 6 : ℕ) : ℝ) ≤ 6 * n₁ := by push_cast; have : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
                                               linarith
    refine (mul_le_mul_of_nonneg_right h8 hb₀0).trans ?_
    rw [hK, hb₀]
    have p1 : 0 ≤ (n₁ : ℝ) * (cG 1 * C₂ * (L ^ (-1 : ℝ) * ‖u w‖)) := by positivity
    have p2 : 0 ≤ (n₁ : ℝ) * (C * (D * ‖u w‖)) := by positivity
    have p3 : 0 ≤ (n₁ : ℝ) * (cG 1 * C₂ * (E * e w)) := by positivity
    nlinarith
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
  have h11 := hexp L hL1
  have h12 := hexp0 L hL1
  rw [zero_mul, Real.exp_zero, one_mul] at h12
  rw [Nat.cast_one] at h11 h12
  refine h10.trans ((add_le_add h9 le_rfl).trans ?_)
  have h13 : K * E * (2 * (q * η)) ≤ K * (2 * q) * (C₃ * L ^ (-1 : ℝ)) := by
    calc _ = K * (2 * q) * (E * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h11 (by positivity)
  have h14 : K * (L ^ (-1 : ℝ) + D) * ‖u‖ ≤ K * (L ^ (-1 : ℝ) + D) * (2 * q) := mul_le_mul_of_nonneg_left hu (by positivity)
  have h15 : q * η ≤ q * (C₄ * L ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left h12 hq
  have h16 : 0 ≤ K * q * (C₃ * D) := by positivity
  have h17 : 0 ≤ q * (C₄ * D) := by positivity
  nlinarith

/-! ### The exponents -/

theorem delta_le (P : CalcParam) : P.δ ≤ 1 / 16000 := by
  have h1 := P.δ_small
  have h2 : 1 ≤ P.Y / P.m := (one_le_div P.m_pos).2 P.Y_large
  have h3 : (16 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h4 := P.δ_pos
  nlinarith

/-- The exponent `δ` is small in comparison with the largest number of clusters. -/
theorem delta_n (P : CalcParam) {n : ℕ} (hn : n * P.m ≤ 21 / 20 * P.Y) : (15 * n + 9 / 2) * P.δ ≤ 3 / 2000 := by
  have h1 := P.δ_small
  set x := P.Y / P.m with hx
  have hx1 : 1 ≤ x := (one_le_div P.m_pos).2 P.Y_large
  have hnx : (n : ℝ) ≤ 21 / 20 * x := by rw [hx, ← mul_div_assoc, le_div_iff₀ P.m_pos]; exact hn
  have h2 : 2 * (15 * (n : ℝ) + 9 / 2) ≤ 3 * (1 + x) ^ 4 := by nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2 - 1), mul_nonneg (by linarith : 0 ≤ x) (sq_nonneg (x - 1))]
  have h4 := P.δ_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]

/-- An exponentially small vector stays small under all operators. -/
theorem degenerate {W : Type} {n : ℕ} {z : W → Fin n → Plane} {c L Y₀ q ρ : ℝ} {v : T.Fam (Idx.pts W n)} (hc : 0 ≤ c) (hL : 0 ≤ L) (hv : IsState Em c L Y₀ q (ptReg z ρ) v) (hn : Y₀ < n * T.m) :
    ‖v‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  obtain ⟨-, u, e, hcomp, hvu, -⟩ := state_comps Em hc hL hv
  have h1 : u = 0 := lp.ext (funext fun w => no_state hn (hcomp.occ w) (hcomp.energy w))
  rw [h1, sub_zero] at hvu
  exact hvu

end

end Blk

end IsingCompleteness
