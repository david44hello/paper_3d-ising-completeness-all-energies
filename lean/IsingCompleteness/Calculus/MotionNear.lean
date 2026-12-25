-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionFull

/-!
# Product maps of localized states are near the limit theory

And the numbers for `expo_state`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- The errors of the product maps with the distance `u^24` are small. -/
theorem rd_small (C K₁ : ℝ) (hC : 0 ≤ C) (hK₁ : 0 ≤ K₁) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u ≥ u₀, ∀ P : ℝ, P ≤ Real.exp (K₁ * u) * Real.exp (u ^ 2) → rd T C P (u ^ 24) ≤ 1 / 2 := by
  have hm := T.m_pos
  refine ⟨max 1 (6 * (C + K₁ + 2) / T.m), le_max_left _ _, fun u hu P hP => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 6 * (C + K₁ + 2) ≤ u * T.m := (div_le_iff₀ hm).1 ((le_max_right _ _).trans hu)
  have h1 : C ≤ Real.exp (C * u) := const_le_exp C hC u hu1
  have h2 : C * u + (K₁ * u + u ^ 2) - T.m / 6 * u ^ 24 ≤ -1 := by
    have e1 : u ≤ u ^ 2 := le_self_pow₀ hu1 (by norm_num)
    have e2 : u ^ 3 ≤ u ^ 24 := pow_le_pow_right₀ hu1 (by norm_num)
    have e3 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have e4 : (C + K₁ + 2) * u ^ 2 ≤ T.m / 6 * u ^ 3 := by
      calc (C + K₁ + 2) * u ^ 2 ≤ (u * T.m / 6) * u ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have e5 : T.m / 6 * u ^ 3 ≤ T.m / 6 * u ^ 24 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left e1 hC, mul_le_mul_of_nonneg_left e1 hK₁]
  have h3 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  unfold rd
  calc C * P * Real.exp (-(T.m / 6 * u ^ 24)) ≤ C * (Real.exp (K₁ * u) * Real.exp (u ^ 2)) * Real.exp (-(T.m / 6 * u ^ 24)) := by gcongr
    _ ≤ Real.exp (C * u) * (Real.exp (K₁ * u) * Real.exp (u ^ 2)) * Real.exp (-(T.m / 6 * u ^ 24)) := by gcongr
    _ = Real.exp (C * u + (K₁ * u + u ^ 2) - T.m / 6 * u ^ 24) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := (Real.exp_le_exp.2 h2).trans h3

set_option maxHeartbeats 800000 in
-- many constants
/-- **The product of a localized state is near the limit theory.** -/
theorem read_near (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ e₀ : ℝ} (hC₀ : 0 < C₀) (hread : Reads T ω C₀ e₀) (Y : ℝ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P ε q P' D' : ℝ) (B : Set (ν × Plane)) (x : T.HH ν), Cov P B → P ≤ Real.exp (u ^ 2) → 0 ≤ ε → SeparatedBy β (3 * u ^ 24) B → KRead T ω C₀ β P' D' B → St Em ε Y q B x →
      ∃ z : T.HH κ, ‖S.Kread ω β B (Em.emb ν x) - Em.emb κ z‖ ≤ err c u P ε K * q := by
  have hm := T.m_pos
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, H1⟩ := smooth_back (Em := Em) hIn.lattice hω 1 Y
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * 2 ^ 2) (by positivity) 40
  obtain ⟨K₂, hK₂, h2⟩ := poly_le_exp (49 * 2 ^ 2) (by positivity) 48
  obtain ⟨u₁, hu₁, hrd⟩ := rd_small (T := T) C₀ (K₂ + K₁) hC₀.le (by positivity)
  set c₂ := min c₁ (T.m / 6) with hc₂
  have hc₂0 : 0 < c₂ := lt_min hc₁ (by positivity)
  refine ⟨(2 + 2 * C₁ + C₁ * C₀) + K₁, c₂, max (max u₁ d₁) (max e₀ 2), by positivity, hc₂0, hu₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun u hu ν κ _ _ β P ε q P' D' B x hB hPu hε hsep hKB hx => ?_⟩
  have hu1' : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hud : d₁ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hue : e₀ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hue2 : 2 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := hu₁.trans hu1'
  have hP0 : 0 ≤ P := zero_le_one.trans hB.1
  have hq := hx.q_nonneg
  have h20 : 1 ≤ u ^ 20 := one_le_pow₀ hu1
  have h24 : 1 ≤ u ^ 24 := one_le_pow₀ hu1
  have h2024 : u ^ 20 ≤ u ^ 24 := pow_le_pow_right₀ hu1 (by norm_num)
  obtain ⟨w, g, hw, hg, hgn, hwg⟩ := H1 ν P (u ^ 20) ε q B x (hud.trans (le_self_pow₀ hu1 (by norm_num))) hB hε hx
  rw [pow_one] at hw
  rw [sqrt_u hu1] at hwg
  set B₂ := nbhd (u ^ 20) B with hB₂
  set P₂ := 49 * (1 + u ^ 20) ^ 2 * P with hP₂
  have hcov2 : Cov P₂ B₂ := hB.nbhd _ (by positivity)
  have hP₂le : P₂ ≤ Real.exp (K₁ * u) * P := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 u hu1)) hP0
    calc 49 * (1 + u ^ 20) ^ 2 ≤ 49 * (2 * u ^ 20) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  set B₃ := nbhd (u ^ 24 / 3) B₂ with hB₃
  set P₃ := 49 * (1 + u ^ 24 / 3) ^ 2 * P₂ with hP₃
  have hcov3 : Cov P₃ B₃ := hcov2.nbhd _ (by positivity)
  have hP₂0 : 0 ≤ P₂ := by positivity
  have hP₃le : P₃ ≤ Real.exp ((K₂ + K₁) * u) * P := by
    rw [add_mul, Real.exp_add, mul_assoc]
    refine mul_le_mul (le_trans ?_ (h2 u hu1)) hP₂le hP₂0 (Real.exp_pos _).le
    calc 49 * (1 + u ^ 24 / 3) ^ 2 ≤ 49 * (2 * u ^ 24) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hP23 : P₂ ≤ P₃ := le_mul_of_one_le_left hP₂0 (by nlinarith [sq_nonneg (u ^ 24 / 3)])
  have hP₃e : P₃ ≤ Real.exp ((K₂ + K₁) * u) * Real.exp (u ^ 2) := hP₃le.trans (by gcongr)
  have he24 : e₀ ≤ u ^ 24 := hue.trans (le_self_pow₀ hu1 (by norm_num))
  have h2020 : 2 * u ^ 20 ≤ u ^ 24 := by
    calc 2 * u ^ 20 ≤ u * u ^ 20 := by gcongr
      _ = u ^ 21 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
  have hsep2 : SeparatedBy β (5 / 3 * u ^ 24) B₂ := sep_nbhd hsep (by linarith)
  obtain ⟨-, p₂, -, hcp⟩ := hcov2.img β
  · have hK2: KRead T ω C₀ β P₂ (u ^ 24) B₂ := hread ν κ β P₂ (u ^ 24) B₂ he24 hcov2 (fun a ha b hb h h' => le_trans (by linarith) (hsep2 a ha b hb h h')) (hrd u hu1' P₂ (hP23.trans hP₃e))
    have hK3 : KRead T ω C₀ β P₃ (u ^ 24) B₃ := hread ν κ β P₃ (u ^ 24) B₃ he24 hcov3 (sep_nbhd hsep2 (by linarith)) (hrd u hu1' P₃ hP₃e)
    obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := κ) 1 one_pos (Clus.imgReg β B₂) (Covered.bounded hcp)
    refine ⟨Q (S.Kread ω β B₂ g), ?_⟩
    rw [hQ, hK2.img _ subset_rfl]
    have t1 := hK2.heat (fun _ => 1) g
    rw [hg] at t1
    have t2 : ‖S.Kread ω β B₃ (Em.emb ν x) - S.Kread ω β B₃ (S.Kheat ω ((fun _ => 1) ∘ β) g)‖ ≤ 2 * ‖Em.emb ν w - g‖ := by
      rw [← map_sub]
      refine (hK3.norm _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← hw, emb_step, show ((fun _ => 1) ∘ β : ν → ℝ) = fun _ => 1 from rfl, ← map_sub]
      exact norm_Kheat_le _ _
    have hBB : B ⊆ B₃ := (subset_nbhd (by positivity) B).trans (subset_nbhd (by positivity) _)
    have t3 := hKB.agree_tail hω hK3 hBB (Em.emb ν x)
    have t4 := hx.tail
    set X := Real.exp (K₁ * u) * (ε + P * Real.exp (-(c₂ * u ^ 10))) with hX
    have hE0 : 0 ≤ P * Real.exp (-(c₂ * u ^ 10)) := by positivity
    have hone : 1 ≤ Real.exp (K₁ * u) := Real.one_le_exp (by positivity)
    have hX0 : 0 ≤ X := by positivity
    have hX1 : ε + P * Real.exp (-(c₂ * u ^ 10)) ≤ X := le_mul_of_one_le_left (by positivity) hone
    have a1 : ε ≤ X := by linarith
    have a2 : C₁ * (ε + P * Real.exp (-(c₁ * u ^ 10))) ≤ C₁ * X := by
      refine mul_le_mul_of_nonneg_left (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))) hP0)) hX1) (by linarith)
    have a3 : rd T C₀ P₂ (u ^ 24) ≤ C₀ * X := by
      unfold rd
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₀.le
      calc P₂ * Real.exp (-(T.m / 6 * u ^ 24)) ≤ (Real.exp (K₁ * u) * P) * Real.exp (-(c₂ * u ^ 10)) := by
            refine mul_le_mul hP₂le (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
            exact mul_le_mul (min_le_right _ _) (pow_le_pow_right₀ hu1 (by norm_num)) (by positivity) (by positivity)
        _ = Real.exp (K₁ * u) * (0 + P * Real.exp (-(c₂ * u ^ 10))) := by ring
        _ ≤ X := by rw [hX]; gcongr
    have hrd0 : 0 ≤ rd T C₀ P₂ (u ^ 24) := by unfold rd; positivity
    have b1 : ‖S.Kread ω β B (Em.emb ν x) - S.Kheat ω (fun _ => 1) (S.Kread ω β B₂ g)‖ ≤ 2 * (ε * q) + 2 * (C₁ * (ε + P * Real.exp (-(c₁ * u ^ 10))) * q) + rd T C₀ P₂ (u ^ 24) * (C₁ * q) := by
      have e1 : S.Kread ω β B (Em.emb ν x) - S.Kheat ω (fun _ => 1) (S.Kread ω β B₂ g) = (S.Kread ω β B (Em.emb ν x) - S.Kread ω β B₃ (Em.emb ν x)) +
          (S.Kread ω β B₃ (Em.emb ν x) - S.Kread ω β B₃ (S.Kheat ω ((fun _ => 1) ∘ β) g)) + (S.Kread ω β B₃ (S.Kheat ω ((fun _ => 1) ∘ β) g) - S.Kheat ω (fun _ => 1) (S.Kread ω β B₂ g)) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_sub_rev]
        exact t3.trans (mul_le_mul_of_nonneg_left t4 (by norm_num))
      · exact t2.trans (mul_le_mul_of_nonneg_left hwg (by norm_num))
      · rw [norm_sub_rev]
        exact t1.trans (mul_le_mul_of_nonneg_left hgn hrd0)
    refine b1.trans ?_
    have hM : (2 + 2 * C₁ + C₁ * C₀) * X ≤ err c₂ u P ε ((2 + 2 * C₁ + C₁ * C₀) + K₁) := by
      unfold err
      rw [add_mul _ K₁ u, Real.exp_add, mul_assoc (Real.exp _) (Real.exp (K₁ * u))]
      exact mul_le_mul_of_nonneg_right (const_le_exp _ (by positivity) u hu1) hX0
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hq)
    have b2 := mul_le_mul_of_nonneg_right a1 hq
    have b3 := mul_le_mul_of_nonneg_right a2 hq
    have b4 := mul_le_mul_of_nonneg_right a3 (show 0 ≤ C₁ * q by positivity)
    generalize C₁ * (ε + P * Real.exp (-(c₁ * u ^ 10))) = y₁ at b3 ⊢
    generalize rd T C₀ P₂ (u ^ 24) = y₂ at b4 ⊢
    generalize X = y₃ at b2 b3 b4 ⊢
    calc 2 * (ε * q) + 2 * (y₁ * q) + y₂ * (C₁ * q) ≤ 2 * (y₃ * q) + 2 * (C₁ * y₃ * q) + C₀ * y₃ * (C₁ * q) := by linarith
      _ = _ := by ring

/-- The scales of `expo_state`. -/
theorem expo_scales (C c δ u₀ : ℝ) (n₁ : ℕ) (hC : 1 ≤ C) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ u w : ℝ, u₀ ≤ u ∧ 1 ≤ u ∧ 1 ≤ w ∧ L ^ (2 * δ) = w ∧ L ^ (1 + 2 * δ) = L * w ∧ L = u ^ 100 ∧
    L ^ (1 / 20 : ℝ) = u ^ 5 ∧ L ^ (1 / 4 : ℝ) = u ^ 25 ∧ L ^ (1 / 25 : ℝ) = u ^ 4 ∧ u ^ 33 ≤ L ^ (1 / 3 : ℝ) ∧ L ^ (-(1 / 2) : ℝ) = (u ^ 50)⁻¹ ∧ w ≤ c * L ∧ 2 * C * w * w ≤ u ∧ 12 * C * w ≤ u ^ 50 ∧ 49 * (1 + 2 * (L * w)) ^ 2 * (n₁ + 1) ≤ Real.exp (u ^ 2) := by
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * 3 ^ 2 * (n₁ + 1)) (by positivity) 202
  obtain ⟨L₀, hL₀, hL⟩ := scale_ge (max u₀ (max ((2 * C) ^ 2) (max (1 / c) (max K₁ 12))))
  refine ⟨L₀, hL₀, fun L hLL => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hLL
  have hL0 : 0 < L := by linarith
  have hu := hL L hLL
  obtain ⟨u, hu1, hu', h20, h4, -, h100⟩ := exists_u L hL1
  rw [← hu'] at hu
  have hu0 : u₀ ≤ u := (le_max_left _ _).trans hu
  have hu2 : (2 * C) ^ 2 ≤ u :=(le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu3 : 1 / c ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hu4 : K₁ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu)))
  have hu5 : 12 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu)))
  have hp : ∀ e : ℝ, L ^ e = u ^ (100 * e) := fun e => by
    rw [hu', ← Real.rpow_mul hL0.le]
    congr 1; ring
  have hw5 : (L ^ (2 * δ)) ^ 5 ≤ u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, hu']
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hw1 : 1 ≤ L ^ (2 * δ) := Real.one_le_rpow hL1 (by linarith)
  set w := L ^ (2 * δ) with hw
  have hwu : w ≤ u := (le_self_pow₀ hw1 (by norm_num)).trans hw5
  have hu0' : 0 ≤ u := by linarith
  have h25 : L ^ (1 / 25 : ℝ) = u ^ 4 := by rw [hp, ← Real.rpow_natCast]; congr 1; norm_num
  have h33 : u ^ 33 ≤ L ^ (1 / 3 : ℝ) := by rw [hp, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have h50 : L ^ (-(1 / 2) : ℝ) = (u ^ 50)⁻¹ := by rw [hp, ← Real.rpow_natCast, ← Real.rpow_neg hu0']; congr 1; norm_num
  have hww : 2 * C * w * w ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hu0' ?_
    calc (2 * C * w * w) ^ 5 = (2 * C) ^ 5 * (w ^ 5 * w ^ 5) := by ring
      _ ≤ (2 * C) ^ 5 * (u * u) := by gcongr
      _ ≤ ((2 * C) ^ 2) ^ 3 * (u * u) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ u ^ 3 * (u * u) := by gcongr
      _ = _ := by ring
  refine ⟨u, w, hu0, hu1, hw1, rfl, by rw [Real.rpow_add hL0, Real.rpow_one], h100, h20, h4, h25, h33, h50, ?_, hww, ?_, ?_⟩
  · have h5 : 1 ≤ c * u := by rw [div_le_iff₀ hc] at hu3; linarith
    calc w ≤ u := hwu
      _ ≤ c * u * u := le_mul_of_one_le_left hu0' h5
      _ = c * u ^ 2 := by ring
      _ ≤ c * L := by rw [h100]; gcongr <;> norm_num
  · calc 12 * C * w ≤ 12 * (2 * C * w * w) := by nlinarith [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ w by linarith)]
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
  · have h6 : 1 + 2 * (L * w) ≤ 3 * u ^ 101 := by
      have h7 : L * w ≤ u ^ 101 := by
        calc L * w ≤ u ^ 100 * u := by rw [← h100]; gcongr
          _ = _ := by ring
      linarith [one_le_pow₀ hu1 (n := 101)]
    calc 49 * (1 + 2 * (L * w)) ^ 2 * (n₁ + 1) ≤ 49 * (3 * u ^ 101) ^ 2 * (n₁ + 1) := by gcongr
      _ = 49 * 3 ^ 2 * (n₁ + 1) * u ^ 202 := by ring
      _ ≤ Real.exp (K₁ * u) := h1 u hu1
      _ ≤ _ := Real.exp_le_exp.2 (by rw [pow_two]; gcongr)

/-- The final form of the errors. -/
theorem err_split (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u ≥ u₀, ∀ P ε q : ℝ, 0 ≤ P → P ≤ Real.exp (u ^ 2) → 0 ≤ ε → 0 < q → err c u P (ε / q) K * q ≤ Real.exp (u ^ 4) * ε + Real.exp (-(1 * u ^ 5)) * q := by
  refine ⟨max 1 (max K ((K + 2) / c)), le_max_left _ _, fun u hu P ε q hP0 hP hε hq => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huK : K ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huc : K + 2 ≤ u * c := (div_le_iff₀ hc).1 ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have e1 : err c u P (ε / q) K * q = Real.exp (K * u) * ε + Real.exp (K * u) * P * Real.exp (-(c * u ^ 10)) * q := by
    unfold err
    field_simp
  rw [e1]
  refine add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hε) (mul_le_mul_of_nonneg_right ?_ hq.le)
  · calc K * u ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
  · calc Real.exp (K * u) * P * Real.exp (-(c * u ^ 10)) ≤ Real.exp (K * u) * Real.exp (u ^ 2) * Real.exp (-(c * u ^ 10)) := by gcongr
      _ = Real.exp (K * u + u ^ 2 - c * u ^ 10) := by rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := Real.exp_le_exp.2 ?_
    have e2 : u ≤ u ^ 5 := le_self_pow₀ hu1 (by norm_num)
    have e3 : u ^ 2 ≤ u ^ 5 := pow_le_pow_right₀ hu1 (by norm_num)
    have e4 : (K + 2) * u ^ 5 ≤ c * u ^ 10 := by
      calc (K + 2) * u ^ 5 ≤ (u * c) * u ^ 5 := by gcongr
        _ = c * u ^ 6 := by ring
        _ ≤ _ := by gcongr <;> norm_num
    nlinarith [mul_le_mul_of_nonneg_left e2 hK]

end

end IsingCompleteness.Mot
