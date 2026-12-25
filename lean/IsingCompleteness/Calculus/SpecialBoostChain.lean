-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostMove
public import IsingCompleteness.Calculus.SpecialBoostNum

/-!
# The chain of the states in small cells

`St` are the families of localized states of `n` clusters, every cluster in a cell of radius `m L^{2/5}`, for cells at distance at most `R₀ L` from the origin. They have the properties `Chain` of the abstract calculus, for the motions about the origin at the scale `L`
and with the exponent `0` in the bound for small motions.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant

/-- The size of the cells. -/
noncomputable def cel (L : ℝ) : ℝ := L ^ (2 / 5 : ℝ)

/-- The error of the localization. -/
noncomputable def sm (c L : ℝ) : ℝ := Real.exp (-(c * L ^ (1 / 50 : ℝ)))

theorem sm_pos (c L : ℝ) : 0 < sm c L := Real.exp_pos _

theorem cel_pow {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : cel L ^ x = L ^ (2 / 5 * x) := by rw [cel, ← Real.rpow_mul hL]

/-- The numbers that one step of the chain needs. -/
structure ChainNum (R₀ m c c' cl cb d₀ M₀ L : ℝ) : Prop where
  one : 1 ≤ L
  a1 : (1 + 2 * R₀) * L ^ (1 / 5000 : ℝ) ≤ cel L ^ (1 / 500 : ℝ)
  a2 : cel L * (2 * √(L ^ (1 / 5000 : ℝ) / L)) ≤ 1
  a3 : L ^ (1 / 5000 : ℝ) / L ≤ 1 / 4
  a4 : m * cel L + 10 * cel L ^ (1 / 4 : ℝ) ≤ cel L ^ (1 + 1 / 500 : ℝ)
  a5 : 10 * cel L ^ (1 / 4 : ℝ) ≤ m * cel L
  a6 : M₀ ≤ cel L
  a7 : Real.exp (10 * cel L ^ (1 / 25 : ℝ)) * (sm c L + 20 * Real.exp (-(cl * cel L ^ (1 / 20 : ℝ)))) ≤ sm c' L / 2
  a8 : L * sm c L ≤ sm c' L
  a9 : sm c L ≤ L ^ (-2 : ℝ)
  a10 : (1 + m * cel L) ^ 2 * Real.exp (-(cb * √(m * cel L))) ≤ L ^ (-2 : ℝ)
  a11 : d₀ ≤ m * cel L
  a12 : sm c L ≤ 1

set_option maxHeartbeats 1600000 in
theorem chain_num (R₀ m c c' cl cb d₀ M₀ : ℝ) (hm : 1 ≤ m) (hc' : 0 < c') (h1 : 4 * c' ≤ c) (h2 : 4 * c' ≤ cl) (hcb : 0 < cb) : ∀ᶠ L : ℝ in atTop, ChainNum R₀ m c c' cl cb d₀ M₀ L := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 * m ^ 2), rpow_small (1 + 2 * R₀) one_pos (by norm_num : (1 / 5000 : ℝ) < 1 / 1250), rpow_small 2 one_pos (by norm_num : (-(999 / 10000) : ℝ) < 0),
    rpow_small 4 one_pos (by norm_num : (1 / 5000 - 1 : ℝ) < 0), rpow_small 10 one_pos (by norm_num : (1 / 10 : ℝ) < 2 / 5), rpow_small (2 * m) one_pos (by norm_num : (2 / 5 : ℝ) < 501 / 1250),
    rpow_small M₀ one_pos (by norm_num : (0 : ℝ) < 2 / 5), rpow_small d₀ one_pos (by norm_num : (0 : ℝ) < 2 / 5), rpow_small 10 hc' (by norm_num : (2 / 125 : ℝ) < 1 / 50), rpow_small 5 hc' (by norm_num : (0 : ℝ) < 1 / 50),
    asy' 1 hc' (by norm_num : (0 : ℝ) < 1 / 50), asy_neg 0 2 hc' (by norm_num : (0 : ℝ) < 1 / 50), asy' 7 hcb (by norm_num : (0 : ℝ) < 1 / 5)] with L k1 k0 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13
  have hL : 0 < L := by linarith
  have hx0 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  simp only [one_mul, Real.rpow_zero, mul_one] at k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  have hcel0 : 0 < cel L := by unfold cel; positivity
  have hcel : cel L ≤ L := by
    calc cel L ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le k1 (by norm_num)
      _ = L := Real.rpow_one L
  have p1 : cel L ^ (1 / 500 : ℝ) = L ^ (1 / 1250 : ℝ) := by rw [cel_pow hL.le]; norm_num
  have p2 : cel L ^ (1 / 4 : ℝ) = L ^ (1 / 10 : ℝ) := by rw [cel_pow hL.le]; norm_num
  have p3 : cel L ^ (1 + 1 / 500 : ℝ) = L ^ (501 / 1250 : ℝ) := by rw [cel_pow hL.le]; norm_num
  have p4 : cel L ^ (1 / 25 : ℝ) = L ^ (2 / 125 : ℝ) := by rw [cel_pow hL.le]; norm_num
  have p5 : cel L ^ (1 / 20 : ℝ) = L ^ (1 / 50 : ℝ) := by rw [cel_pow hL.le]; norm_num
  have hle : cel L ≤ m * cel L := le_mul_of_one_le_left hcel0.le hm
  have q1 : L ^ (1 / 5000 : ℝ) / L = L ^ (1 / 5000 - 1 : ℝ) := by rw [Real.rpow_sub hL, Real.rpow_one]
  have hexp : ∀ a : ℝ, 4 * c' ≤ a → Real.exp (-(a * L ^ (1 / 50 : ℝ))) ≤ Real.exp (-(c' * L ^ (1 / 50 : ℝ))) * Real.exp (-(3 * (c' * L ^ (1 / 50 : ℝ)))) := fun a ha => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right ha hx0]
  have hsm1 : ∀ a : ℝ, 0 ≤ a → Real.exp (-(a * (c' * L ^ (1 / 50 : ℝ)))) ≤ 1 := fun a ha => Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  refine ⟨k1, by rw [p1]; exact k2, ?_, by rw [q1]; linarith, ?_, ?_, k7.trans le_rfl, ?_, ?_, ?_, ?_, (k8.trans le_rfl).trans hle, ?_⟩
  · have e : cel L * (2 * √(L ^ (1 / 5000 : ℝ) / L)) = 2 * L ^ (-(999 / 10000) : ℝ) := by
      rw [q1, Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le, cel]
      calc _ = 2 * (L ^ (2 / 5 : ℝ) * L ^ ((1 / 5000 - 1) * (1 / 2) : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hL]; norm_num
    rw [e]; exact k3
  · rw [p2, p3]
    have : 10 * L ^ (1 / 10 : ℝ) ≤ m * cel L := k5.trans hle
    calc _ ≤ 2 * m * cel L := by linarith
      _ ≤ _ := k6
  · rw [p2]; exact k5.trans hle
  · rw [p4, p5]
    have h5 : Real.exp (-(3 * (c' * L ^ (1 / 50 : ℝ)))) * Real.exp (10 * L ^ (2 / 125 : ℝ)) ≤ Real.exp (-10) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith
    have h6 : Real.exp (-10) ≤ 1 / 42 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have h7 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)
      have h8 : Real.exp 10 = Real.exp 5 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
      rw [h8]; nlinarith
    have h9 := hexp c h1
    have h10 := hexp cl h2
    set X := Real.exp (-(c' * L ^ (1 / 50 : ℝ))) with hX
    have hX0 : 0 < X := Real.exp_pos _
    set F := Real.exp (10 * L ^ (2 / 125 : ℝ)) with hF
    have hF0 : 0 < F := Real.exp_pos _
    set G := Real.exp (-(3 * (c' * L ^ (1 / 50 : ℝ)))) with hG
    calc F * (sm c L + 20 * Real.exp (-(cl * L ^ (1 / 50 : ℝ)))) ≤ F * (X * G + 20 * (X * G)) := by unfold sm; gcongr
      _ = 21 * X * (G * F) := by ring
      _ ≤ 21 * X * (1 / 42) := by gcongr; exact h5.trans h6
      _ = sm c' L / 2 := by rw [hX]; unfold sm; ring
  · have h9 := hexp c h1
    have h11 : Real.exp (-(3 * (c' * L ^ (1 / 50 : ℝ)))) ≤ Real.exp (-(c' * L ^ (1 / 50 : ℝ))) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc'.le hx0])
    rw [Real.rpow_one] at k11
    unfold sm
    calc L * Real.exp (-(c * L ^ (1 / 50 : ℝ))) ≤ L * (Real.exp (-(c' * L ^ (1 / 50 : ℝ))) * Real.exp (-(c' * L ^ (1 / 50 : ℝ)))) := by gcongr; exact h9.trans (by gcongr)
      _ = (L * Real.exp (-(c' * L ^ (1 / 50 : ℝ)))) * Real.exp (-(c' * L ^ (1 / 50 : ℝ))) := by ring
      _ ≤ 1 * Real.exp (-(c' * L ^ (1 / 50 : ℝ))) := by gcongr
      _ = _ := one_mul _
  · refine le_trans ?_ k12
    unfold sm
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc'.le hx0, mul_le_mul_of_nonneg_right h1 hx0])
  · have h3 : L ^ (1 / 5 : ℝ) ≤ √(m * cel L) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      refine le_trans (le_of_eq ?_) hle
      unfold cel; norm_num
    have h4 : (1 + m * cel L) ^ 2 ≤ L ^ 3 := by
      have : 1 + m * cel L ≤ 2 * m * L := by
        have g1 : m * cel L ≤ m * L := mul_le_mul_of_nonneg_left hcel (by linarith)
        have g2 : 1 ≤ m * L := one_le_mul_of_one_le_of_one_le hm k1
        linarith
      calc (1 + m * cel L) ^ 2 ≤ (2 * m * L) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 4 * m ^ 2 * L ^ 2 := by ring
        _ ≤ L * L ^ 2 := by gcongr
        _ = L ^ 3 := by ring
    have h5 : Real.exp (-(cb * √(m * cel L))) ≤ Real.exp (-(cb * L ^ (1 / 5 : ℝ))) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 hcb.le))
    have e7 : L ^ (7 : ℝ) = L ^ 3 * L ^ 2 * L ^ 2 := by rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have e2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by rw [Real.rpow_neg hL.le]; norm_num
    rw [e7] at k13
    rw [e2, ← one_div, le_div_iff₀ (by positivity)]
    have h6 : 1 ≤ L ^ 2 := one_le_pow₀ k1
    calc (1 + m * cel L) ^ 2 * Real.exp (-(cb * √(m * cel L))) * L ^ 2 ≤ L ^ 3 * Real.exp (-(cb * L ^ (1 / 5 : ℝ))) * L ^ 2 := by gcongr
      _ ≤ L ^ 3 * Real.exp (-(cb * L ^ (1 / 5 : ℝ))) * L ^ 2 * L ^ 2 := le_mul_of_one_le_right (by positivity) h6
      _ = L ^ 3 * L ^ 2 * L ^ 2 * Real.exp (-(cb * L ^ (1 / 5 : ℝ))) := by ring
      _ ≤ 1 := k13
  · unfold sm; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by have : 0 < c := by linarith
                                                             positivity))

/-! ### Square sums -/

section sq
variable {W X : Type} [Fintype W] [NormedAddCommGroup X]

theorem fml_le {x : Fml W X} {a b : W → ℝ} {A B : ℝ} (h : ∀ w, ‖x w‖ ≤ a w + b w) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ w, a w ^ 2 ≤ A ^ 2) (hb : ∑ w, b w ^ 2 ≤ B ^ 2) : ‖x‖ ≤ 2 * (A + B) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ w, ‖x w‖ ^ 2 ≤ ∑ w, (2 * a w ^ 2 + 2 * b w ^ 2) := Finset.sum_le_sum fun w _ => (pow_le_pow_left₀ (norm_nonneg _) (h w) 2).trans (by nlinarith [sq_nonneg (a w - b w)])
    _ = 2 * ∑ w, a w ^ 2 + 2 * ∑ w, b w ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 * (A + B)) ^ 2 := by nlinarith [mul_nonneg hA hB]

theorem sum_sq_le {W : Type} [Fintype W] {d a b : W → ℝ} {A B : ℝ} (hd : ∀ w, 0 ≤ d w) (h : ∀ w, d w ≤ a w + b w) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ w, a w ^ 2 ≤ A ^ 2) (hb : ∑ w, b w ^ 2 ≤ B ^ 2) : ∑ w, d w ^ 2 ≤ (2 * (A + B)) ^ 2 := by
  calc ∑ w, d w ^ 2 ≤ ∑ w, (2 * a w ^ 2 + 2 * b w ^ 2) := Finset.sum_le_sum fun w _ => (pow_le_pow_left₀ (hd w) (h w) 2).trans (by nlinarith [sq_nonneg (a w - b w)])
    _ = 2 * ∑ w, a w ^ 2 + 2 * ∑ w, b w ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 * (A + B)) ^ 2 := by nlinarith [mul_nonneg hA hB]

theorem sum_sq_mul {W : Type} [Fintype W] {a : W → ℝ} {A : ℝ} (k : ℝ) (ha : ∑ w, a w ^ 2 ≤ A ^ 2) : ∑ w, (k * a w) ^ 2 ≤ (k * A) ^ 2 := by
  simp only [mul_pow]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg k)

theorem fml_sq (x : Fml W X) : ∑ w, ‖x w‖ ^ 2 = ‖x‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ x).symm

end sq

/-! ### The states -/

section st
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem tlB_nonneg {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : 0 ≤ tlB Em B x := norm_nonneg _

theorem tlB_mono {ι : Type} [Fintype ι] {A B : Set (ι × Plane)} (h : A ⊆ B) (x : T.HH ι) : tlB Em B x ≤ tlB Em A x := LimB.norm_sub_KE_mono S h _

theorem tlB_sub {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x y : T.HH ι) : tlB Em B (x - y) ≤ tlB Em B x + tlB Em B y := by
  have e : Em.emb ι (x - y) - S.KE ω B (Em.emb ι (x - y)) = (Em.emb ι x - S.KE ω B (Em.emb ι x)) - (Em.emb ι y - S.KE ω B (Em.emb ι y)) := by simp only [map_sub]; abel
  unfold tlB; rw [e]; exact norm_sub_le _ _

/-- The part outside of a region, as an operator. -/
noncomputable def tlO {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω B).comp (Em.emb ι).toContinuousLinearMap

/-- **Families of localized states** in cells of radius `m L^{2/5}` about the points `z`, of size `q`. -/
def St (L m Y c : ℝ) {n : ℕ} {W : Type} [Fintype W] (z : W → Fin n → Plane) (v : Fml W (T.HH (Fin n))) (q : ℝ) : Prop :=
  ‖v‖ ≤ q ∧ ∃ u : Fml W (T.HH (Fin n)), (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (u w)) ∧ ‖v - u‖ ≤ sm c L * q ∧
    ∑ w, tlB Em (balls (z w) fun _ => m * cel L) (u w) ^ 2 ≤ (sm c L * q) ^ 2

variable {Em}

theorem St.nonneg {L m Y c : ℝ} {n : ℕ} {W : Type} [Fintype W] {z : W → Fin n → Plane} {v : Fml W (T.HH (Fin n))} {q : ℝ} (h : St Em L m Y c z v q) : 0 ≤ q := (norm_nonneg v).trans h.1

theorem St.mono {L m Y c : ℝ} {n : ℕ} {W : Type} [Fintype W] {z : W → Fin n → Plane} {v : Fml W (T.HH (Fin n))} {q q' : ℝ} (h : St Em L m Y c z v q) (hq : q ≤ q') : St Em L m Y c z v q' := by
  have h0 := h.nonneg
  obtain ⟨h1, u, h2, h3, h4⟩ := h
  have he := sm_pos c L
  exact ⟨h1.trans hq, u, h2, h3.trans (by gcongr), h4.trans (pow_le_pow_left₀ (by positivity) (by gcongr) 2)⟩

end st

end IsingCompleteness.Bst
