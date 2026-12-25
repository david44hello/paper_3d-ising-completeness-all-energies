-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsLoc
public import IsingCompleteness.Velocity.LimitsConv

/-!
# States at late times

Lemma 5.10 of the paper: vectors `φ(H) E_B f` are states at all late times (`late_core`), with constants that do not depend on the time at which they are localized (`seedOK`).
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-! ### Numbers -/

theorem ev_small (a C : ℝ) {b g g' : ℝ} (hb : 0 < b) (hg' : 0 < g') (h : g' < g) : ∀ᶠ t : ℝ in atTop, C * t ^ a * Real.exp (-(b * t ^ g)) ≤ Real.exp (-(t ^ g')) := by
  filter_upwards [ev_exp a C (half_pos hb) (hg'.trans h), ev_pow (sub_pos.2 h) (2 / b), eventually_gt_atTop 0] with t h1 h2 h3
  have h4 : t ^ g = t ^ (g - g') * t ^ g' := by rw [← Real.rpow_add h3]; congr 1; ring
  have h5 : 0 < t ^ g' := Real.rpow_pos_of_pos h3 _
  have h6 : t ^ g' ≤ b / 2 * t ^ g := by
    rw [h4]
    rw [div_le_iff₀ hb] at h2
    nlinarith
  calc C * t ^ a * Real.exp (-(b * t ^ g)) ≤ Real.exp (b / 2 * t ^ g) * Real.exp (-(b * t ^ g)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(b / 2 * t ^ g)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg h6)

/-- The error in the localization, for `N` about `t^{δ/2}`. -/
theorem ev_num (δ : ℝ) (hδ : 0 < δ) {C₁ c₁ c₂ : ℝ} (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : ∀ᶠ t : ℝ in atTop, ∀ s d : ℝ, |s| ≤ t + 1 → 1 / 4 * t ^ (1 + δ) ≤ d →
    C₁ ^ (1 + ⌈t ^ (δ / 2)⌉₊) * Real.exp (-(c₂ * d / (1 + |s|))) + C₁ * Real.exp (-(c₁ * Real.sqrt (⌈t ^ (δ / 2)⌉₊ : ℕ))) ≤ 2 * C₁ * Real.exp (-(c₁ * t ^ (δ / 4))) := by
  have hL : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  set L := Real.log C₁ with hLdef
  filter_upwards [eventually_ge_atTop 1, ev_pow (by positivity : 0 < δ / 4) (max 1 ((3 * L + c₁) * 12 / c₂))] with t ht hu s d hs hd
  have ht0 : 0 < t := by linarith
  set u := t ^ (δ / 4) with hudef
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : (3 * L + c₁) * 12 / c₂ ≤ u := (le_max_right _ _).trans hu
  have e2 : t ^ (δ / 2) = u ^ 2 := by rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
  have e4 : t ^ δ = u ^ 4 := by rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
  rw [e2]
  set N := ⌈u ^ 2⌉₊ with hN
  have hN1 : u ^ 2 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < u ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsq : u ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hN1
  have a1 : C₁ * Real.exp (-(c₁ * Real.sqrt N)) ≤ C₁ * Real.exp (-(c₁ * u)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hsq hc₁.le))) (by linarith)
  have a2 : C₁ ^ (1 + N) * Real.exp (-(c₂ * d / (1 + |s|))) ≤ 1 * Real.exp (-(c₁ * u)) := by
    have b1 : C₁ ^ (1 + N) = Real.exp ((1 + N) * L) := by
      rw [hLdef, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
      push_cast
      rfl
    have b2 : c₂ / 12 * u ^ 4 ≤ c₂ * d / (1 + |s|) := by
      have hs0 := abs_nonneg s
      rw [le_div_iff₀ (by linarith)]
      have b3 : t ^ (1 + δ) = t * u ^ 4 := by rw [Real.rpow_add ht0, Real.rpow_one, e4]
      rw [b3] at hd
      have b4 : 1 + |s| ≤ 3 * t := by linarith
      calc c₂ / 12 * u ^ 4 * (1 + |s|) ≤ c₂ / 12 * u ^ 4 * (3 * t) := mul_le_mul_of_nonneg_left b4 (by positivity)
        _ = c₂ * (1 / 4 * (t * u ^ 4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd hc₂.le
    have b5 : (1 + N) * L + c₁ * u ≤ c₂ / 12 * u ^ 4 := by
      have b6 : (3 * L + c₁) ≤ c₂ / 12 * u := by
        rw [div_le_iff₀ hc₂] at hu2
        linarith
      have b7 : u ≤ u ^ 2 := by nlinarith
      have b8 : 1 ≤ u ^ 2 := by nlinarith
      have b9 : (1 + (N : ℝ)) * L ≤ 3 * L * u ^ 2 := by nlinarith
      have b10 : c₁ * u ≤ c₁ * u ^ 2 := mul_le_mul_of_nonneg_left b7 hc₁.le
      have b11 : (3 * L + c₁) * u ^ 3 ≤ c₂ / 12 * u * u ^ 3 := mul_le_mul_of_nonneg_right b6 (by positivity)
      have b12 : (3 * L + c₁) * u ^ 2 ≤ (3 * L + c₁) * u ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (by positivity)
      calc _ ≤ (3 * L + c₁) * u ^ 2 := by linarith
        _ ≤ c₂ / 12 * u * u ^ 3 := b12.trans b11
        _ = _ := by ring
    rw [b1, ← Real.exp_add, one_mul]
    refine Real.exp_le_exp.2 ?_
    linarith
  have a3 : 1 * Real.exp (-(c₁ * u)) ≤ C₁ * Real.exp (-(c₁ * u)) := mul_le_mul_of_nonneg_right hC₁ (Real.exp_pos _).le
  linarith

/-- The logarithm in the localization at all times is small. -/
theorem ev_log (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (C₂ : ℝ) (hC₂ : 0 < C₂) (n : ℕ) : ∀ᶠ t : ℝ in atTop, ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ 4 * t ^ (1 + δ) → C₂ * Real.log ((1 + ρ) * (n + 1)) + C₂ ≤ 1 / 4 * t ^ (1 + δ) := by
  have h1 : ∀ᶠ t : ℝ in atTop, 4 * (C₂ * (5 * (n + 1)) + C₂) * 2 * 2 ≤ t ^ (1 / 2 : ℝ) := ev_pow (by norm_num) _
  filter_upwards [eventually_ge_atTop 1, h1] with t ht h2 ρ hρ1 hρ
  have ht0 : 0 < t := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set z := t ^ (1 + δ) with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow ht (by linarith)
  -- the square root of `z`
  have h3 : t ^ (1 / 2 : ℝ) ≤ Real.sqrt z := by
    rw [Real.sqrt_eq_rpow, hz, ← Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hsz : 1 ≤ Real.sqrt z := Real.one_le_sqrt.2 hz1
  have hss : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt (by linarith)
  have h4 : Real.log ((1 + ρ) * (n + 1)) ≤ 2 * (5 * (n + 1)) * Real.sqrt z := by
    have h5 : (1 + ρ) * (n + 1) ≤ 5 * (n + 1) * z := by nlinarith
    have h6 : 0 < (1 + ρ) * (n + 1) := by positivity
    have h7 : Real.log ((1 + ρ) * (n + 1)) ≤ Real.log (5 * (n + 1) * z) := Real.log_le_log h6 h5
    have h8 : Real.log (5 * (n + 1) * z) = Real.log (5 * (n + 1)) + 2 * Real.log (Real.sqrt z) := by
      rw [Real.log_mul (by positivity) (by linarith), Real.log_sqrt (by linarith)]
      ring
    have h9 : Real.log (5 * (n + 1)) ≤ 5 * (n + 1) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h10 : Real.log (Real.sqrt z) ≤ Real.sqrt z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [h8] at h7
    nlinarith
  have h11 : C₂ * Real.log ((1 + ρ) * (n + 1)) + C₂ ≤ (C₂ * (2 * (5 * (n + 1))) + C₂) * Real.sqrt z := by
    have := mul_le_mul_of_nonneg_left h4 hC₂.le
    nlinarith
  have h12 : 4 * (C₂ * (2 * (5 * (n + 1))) + C₂) ≤ Real.sqrt z := by
    have : 4 * (C₂ * (2 * (5 * (n + 1))) + C₂) ≤ 4 * (C₂ * (5 * (n + 1)) + C₂) * 2 * 2 := by nlinarith [mul_nonneg hC₂.le hn]
    linarith
  have h13 := mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg z)
  rw [hss] at h13
  linarith

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

theorem fun_energies' {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) {φ : ℝ → ℝ} {Λ a b : ℝ} (h : IsCut φ Λ a b) (x : X) : EnergiesIn A (Iic b) (funOf φ A x) := fun g hg h0 => by
  have h1 : cfc g A (funOf φ A x) = cfc (fun y => g y * ofEnergy φ y) A x := by
    rw [cfc_mul g (ofEnergy φ) A hg.continuousOn h.cont.continuousOn]
    rfl
  have h2 : (fun y => g y * ofEnergy φ y) = fun _ => 0 := by
    funext y
    by_cases hy : y ≤ 0
    · rw [ofEnergy, if_pos hy, mul_zero]
    · rw [ofEnergy, if_neg hy]
      by_cases h3 : φ (-Real.log y) = 0
      · rw [h3, mul_zero]
      · have h4 := h0 _ (mem_Iic.2 (h.support h3).2)
        rw [neg_neg, Real.exp_log (not_le.1 hy)] at h4
        rw [h4, zero_mul]
  rw [h1, h2, cfc_const_zero]
  rfl

theorem ball0_mono {ι : Type} {r r' : ℝ} (h : r ≤ r') : ball0 ι r ⊆ ball0 ι r' := fun x hx => by
  have : dist x.2 0 ≤ r := hx
  change dist x.2 0 ≤ r'
  linarith

variable (Em : T.Embedding ω)

theorem cut_arith {D x1 C' n p4 e1 e2 e3 E y : ℝ} (hy : 0 ≤ y) (n1 : 3 * (D * x1) * p4 * e1 ≤ E) (n2 : 3 * (D * (C' * (n * (n + 7) ^ 2))) * p4 * e2 ≤ E) (n3 : 3 * D * e3 ≤ E) :
    D * (x1 * p4 * e1 * y + (C' * (n * ((n + 7) ^ 2 * p4)) * e2 + e3) * y) ≤ y * E := by
  have c1 := mul_le_mul_of_nonneg_right n1 hy
  have c2 := mul_le_mul_of_nonneg_right n2 hy
  have c3 := mul_le_mul_of_nonneg_right n3 hy
  have c4 : D * (x1 * p4 * e1 * y + (C' * (n * ((n + 7) ^ 2 * p4)) * e2 + e3) * y) = 1 / 3 * (3 * (D * x1) * p4 * e1 * y) + 1 / 3 * (3 * (D * (C' * (n * (n + 7) ^ 2))) * p4 * e2 * y) + 1 / 3 * (3 * D * e3 * y) := by ring
  rw [c4]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Cutting a vector** to an occupied vector with an exponentially small tail. -/
theorem cut_vec (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (P : CalcParam) (ι : Type) [Fintype ι] {ψ : ℝ → ℝ} {Λ' a' b' : ℝ} (hψ : IsCut ψ Λ' a' b') : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ r : ℝ, 1 ≤ r → r ≤ 4 * t ^ (1 + P.δ) →
    ∀ y : T.HH ι, funOf ψ (T.stepH ι) y = y → ∃ v : T.HH ι, T.Occupied v ∧ EnergiesIn (T.stepH ι) (Iic b') v ∧ ‖v‖ ≤ ‖y‖ ∧
      ‖Em.emb ι v - S.KE ω (ball0 ι (r + t ^ (1 / 4 : ℝ))) (Em.emb ι v)‖ ≤ ‖y‖ * Real.exp (-(1 * t ^ (1 / 20 : ℝ))) ∧ ‖T.occ y - v‖ ≤ ‖Em.emb ι y - S.KE ω (ball0 ι r) (Em.emb ι y)‖ := by
  obtain ⟨C, c, d₀, hC, hc, h1⟩ := k_ql_fun hψ hIn hω
  obtain ⟨C', d₁, hC', hd₁, h2⟩ := occ_local Em hIn hω
  have hm := T.m_pos
  set n := Fintype.card ι with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((((ev_small 4 (3 * (2 ^ n * (C * (25 * 25 * n)))) hc (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1 / 10)).and
    (ev_small 4 (3 * (2 ^ n * (C' * (n * (n + 7) ^ 2)))) (half_pos hm) (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1 / 5))).and
    (ev_small 0 (3 * 2 ^ n) hm (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1 / 5))).and
    ((ev_pow (by norm_num : (0 : ℝ) < 1 / 5) (max d₀ d₁)).and (ev_pow (by norm_num : (0 : ℝ) < 1 / 20) (n + 1))))
  refine ⟨t₀, ht₀, fun t h3 r hr hr4 y hy => ?_⟩
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4, n5⟩ := ht t h3
  have ht1 : 1 ≤ t := ht₀.trans h3
  have ht0 : 0 < t := by linarith
  set s := t ^ (1 / 5 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow ht1 (by norm_num)
  have hst : s ≤ t := by
    have := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 / 5 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hzt : t ^ (1 + P.δ) ≤ t ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith [delta_le P])
  have h1t : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have ht2 : t ≤ t ^ 2 := by nlinarith
  obtain ⟨y₁, hy₁⟩ := exists_fun Em hψ hIn hω (LimB.bounded_balls (fun _ : ι => (0 : Plane)) fun _ => r) (Em.emb ι y)
  have hy₁n : ‖y₁‖ ≤ ‖y‖ := by
    rw [← LinearIsometry.norm_map (Em.emb ι), hy₁, ← LinearIsometry.norm_map (Em.emb ι) y]
    exact (fun_norm hψ _ _).trans (LimB.norm_KE_apply_le S _ _)
  -- the tail of `y₁`
  obtain ⟨p, hp, hp'⟩ := LimB.covered_balls (fun _ : ι => (0 : Plane)) r hr
  have a1 : ‖Em.emb ι y₁ - S.KE ω (ball0 ι (r + s)) (Em.emb ι y₁)‖ ≤ C * (25 * 25 * n) * t ^ (4 : ℝ) * Real.exp (-(c * t ^ (1 / 10 : ℝ))) * ‖y‖ := by
    rw [hy₁]
    have b1 := h1 ι p s (ball0 ι r) ((le_max_left _ _).trans n4) hp (Em.emb ι y)
    have b2 := (LimB.norm_sub_KE_mono S (LimB.nbhd_balls (fun _ : ι => (0 : Plane)) r s) (funOf ψ (kk1 S ω ι) (S.KE ω (ball0 ι r) (Em.emb ι y)))).trans b1
    refine b2.trans ?_
    have b3 : Real.sqrt s = t ^ (1 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, hs, ← Real.rpow_mul ht0.le]
      norm_num
    have b4 : (p : ℝ) ≤ 25 * 25 * n * t ^ (4 : ℝ) := by
      refine hp'.trans ?_
      have b5 : 1 + r ≤ 5 * t ^ 2 := by linarith
      have b6 : (1 + r) ^ 2 ≤ (5 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) b5 2
      have b7 : t ^ (4 : ℝ) = t ^ 4 := by norm_cast
      rw [b7]
      calc 25 * (1 + r) ^ 2 * (Fintype.card ι : ℝ) ≤ 25 * (5 * t ^ 2) ^ 2 * (Fintype.card ι : ℝ) := by gcongr
        _ = _ := by rw [← hn]; ring
    rw [b3, LinearIsometry.norm_map]
    calc C * p * Real.exp (-(c * t ^ (1 / 10 : ℝ))) * ‖y‖ ≤ C * (25 * 25 * n * t ^ (4 : ℝ)) * Real.exp (-(c * t ^ (1 / 10 : ℝ))) * ‖y‖ := by gcongr
      _ = _ := by ring
  have a2 := h2 ι (r + s) s y₁ (by linarith) ((le_max_right _ _).trans n4)
  rw [← hn] at a2
  refine ⟨T.occ y₁, occ_occupied T y₁, fun g hg h0 => ?_, (occ_norm T y₁).trans hy₁n, ?_, ?_⟩
  · have b1 : Em.emb ι (cfc g (T.stepH ι) y₁) = 0 := by
      rw [emb_cfc Em hIn hω hg, hy₁]
      exact fun_energies' _ hψ _ g hg h0
    have b2 : cfc g (T.stepH ι) y₁ = 0 := by
      rw [← norm_eq_zero, ← LinearIsometry.norm_map (Em.emb ι), b1, norm_zero]
    rw [← occ_cfc, b2, map_zero]
  · have b1 : r + s + n * s ≤ r + t ^ (1 / 4 : ℝ) := by
      have b2 : t ^ (1 / 4 : ℝ) = t ^ (1 / 20 : ℝ) * s := by rw [hs, ← Real.rpow_add ht0]; norm_num
      rw [b2]
      have b3 := mul_le_mul_of_nonneg_right n5 (by linarith : 0 ≤ s)
      rw [add_mul, one_mul] at b3
      linarith
    refine (LimB.norm_sub_KE_mono S (ball0_mono b1) _).trans (a2.trans ?_)
    have b3 : (1 + (r + s) + n * s) ^ 2 ≤ (n + 7) ^ 2 * t ^ (4 : ℝ) := by
      have b4 : 1 + (r + s) + n * s ≤ (n + 7) * t ^ 2 := by
        have b6 := mul_le_mul_of_nonneg_left (hst.trans ht2) hn0
        rw [add_mul]
        linarith
      have b5 : t ^ (4 : ℝ) = (t ^ 2) ^ 2 := by rw [← pow_mul]; norm_cast
      rw [b5, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) b4 2
    have b6 : (C' * (n * (1 + (r + s) + n * s) ^ 2) * Real.exp (-(T.m / 2 * s)) + Real.exp (-(T.m * s))) * ‖y₁‖ ≤
        (C' * (n * ((n + 7) ^ 2 * t ^ (4 : ℝ))) * Real.exp (-(T.m / 2 * s)) + Real.exp (-(T.m * s))) * ‖y‖ := by gcongr
    refine (mul_le_mul_of_nonneg_left (add_le_add a1 b6) (by positivity)).trans ?_
    rw [Real.rpow_zero, mul_one] at n3
    rw [one_mul]
    exact cut_arith (norm_nonneg y) n1 n2 n3
  · have b1 : T.occ y - T.occ y₁ = T.occ (y - y₁) := (map_sub _ _ _).symm
    rw [b1]
    refine (occ_norm T _).trans ?_
    have b2 : Em.emb ι (y - y₁) = funOf ψ (kk1 S ω ι) (Em.emb ι y - S.KE ω (ball0 ι r) (Em.emb ι y)) := by
      rw [map_sub, map_sub, hy₁]
      congr 1
      conv_lhs => rw [← hy]
      exact emb_cfc Em hIn hω hψ.cont y
    rw [← LinearIsometry.norm_map (Em.emb ι), b2]
    exact fun_norm hψ _ _

/-- A vector `φ(H) E_B f` is not changed by a cutoff that is one on the support of `φ`, at all times. -/
theorem fun_fix (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] {φ ψ : ℝ → ℝ} {Λ a b Λ' a' b' : ℝ} (hφ : IsCut φ Λ a b) (hψ : IsCut ψ Λ' a' b') (h1 : ∀ E ∈ Icc a b, ψ E = 1) {x : T.HH ι} {f : S.KK ω ι}
    (hx : Em.emb ι x = funOf φ (kk1 S ω ι) f) (s : ℝ) : funOf ψ (T.stepH ι) (T.evol s x) = T.evol s x := by
  have h2 : funOf ψ (T.stepH ι) x = x := by
    have h3 : Em.emb ι (funOf ψ (T.stepH ι) x) = Em.emb ι x := by
      rw [hx, ← fun_fun hφ hψ h1 _ f, ← hx]
      exact emb_cfc Em hIn hω hψ.cont x
    exact (Em.emb ι).injective h3
  refine (evol_cfc T s _ x).symm.trans ?_
  exact congrArg (T.evol s) h2

/-- **States at late times**, with uniform constants. -/
theorem late_core (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (P : CalcParam) (ι : Type) [Fintype ι] {φ ψ : ℝ → ℝ} {Λ a b Λ' a' b' : ℝ} (hφ : IsCut φ Λ a b) (hψ : IsCut ψ Λ' a' b') (hφψ : ∀ E ∈ Icc a b, ψ E = 1) :
    ∃ C c t₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ ρ r s : ℝ, 1 ≤ ρ → ρ + 1 / 4 * t ^ (1 + P.δ) ≤ r → r ≤ 4 * t ^ (1 + P.δ) → |s| ≤ t + 1 → ∀ (f : S.KK ω ι) (x : T.HH ι), Em.emb ι x = funOf φ (kk1 S ω ι) (S.KE ω (ball0 ι ρ) f) →
      ∃ v : T.HH ι, T.Occupied v ∧ EnergiesIn (T.stepH ι) (Iic b') v ∧ ‖v‖ ≤ ‖x‖ ∧ ‖Em.emb ι v - S.KE ω (ball0 ι (r + t ^ (1 / 4 : ℝ))) (Em.emb ι v)‖ ≤ ‖x‖ * Real.exp (-(1 * t ^ (1 / 20 : ℝ))) ∧
        ‖T.evol s (T.occ x) - v‖ ≤ C * ‖f‖ * Real.exp (-(c * t ^ (P.δ / 4))) := by
  obtain ⟨C₁, c₁, C₂, c₂, hC₁, hc₁, hC₂, hc₂, h1⟩ := loc_fun Em hφ hIn hω
  obtain ⟨t₁, ht₁, h2⟩ := cut_vec Em hIn hω P ι hψ
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((ev_num P.δ P.δ_pos hC₁ hc₁ hc₂).and (ev_log P.δ P.δ_pos (by linarith [delta_le P]) C₂ hC₂ (Fintype.card ι)))
  refine ⟨2 * C₁, c₁, max t₀ t₁, by linarith, hc₁, ht₀.trans (le_max_left _ _), fun t h3 ρ r s hρ hρr hr hs f x hx => ?_⟩
  obtain ⟨n1, n2⟩ := ht t ((le_max_left _ _).trans h3)
  have ht1 : 1 ≤ t := ht₀.trans ((le_max_left _ _).trans h3)
  have hz : 0 < t ^ (1 + P.δ) := Real.rpow_pos_of_pos (by linarith) _
  have hlog := n2 ρ hρ (by linarith)
  have hN : 1 ≤ ⌈t ^ (P.δ / 2)⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)).ne'
  have a1 := h1 ι ρ r s _ f x hρ (by linarith) (by linarith) hN hx
  have a2 := a1.trans (mul_le_mul_of_nonneg_right (n1 s (r - ρ) hs (by linarith)) (norm_nonneg f))
  obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := h2 t ((le_max_right _ _).trans h3) r (by linarith) hr (T.evol s x) (fun_fix Em hIn hω hφ hψ hφψ hx s)
  rw [evol_norm] at hv3 hv4
  refine ⟨v, hv1, hv2, hv3, hv4, ?_⟩
  rw [evol_occ]
  exact hv5.trans (a2.trans (le_of_eq (by ring)))

/-! ### No copies -/

section
variable {ι : Type} [Fintype ι] [IsEmpty ι]

theorem empty_map (A : ι → T.H →L[ℂ] T.H) (v : T.HH ι) : HT.map A v = v := by
  have h : HT.map A = ContinuousLinearMap.id ℂ (T.HH ι) := HT.ext_clm fun x => by
    rw [HT.map_tp, ContinuousLinearMap.id_apply]
    exact congrArg HT.tp (funext fun i => isEmptyElim i)
  rw [h]
  rfl

theorem empty_ke (B : Set (ι × Plane)) (v : T.HH ι) : S.KE ω B (Em.emb ι v) = Em.emb ι v := by
  have h : (S.KE ω B).comp (Em.emb ι).toContinuousLinearMap = (Em.emb ι).toContinuousLinearMap := HT.ext_clm fun x => by
    have e : (HT.tp x : T.HH ι) = T.vacN ι := congrArg HT.tp (funext fun i => isEmptyElim i)
    rw [e]
    change S.KE ω B (Em.emb ι (T.vacN ι)) = Em.emb ι (T.vacN ι)
    rw [Em.emb_vac]
    have hb : Ultra.Bdd fun k => S.oneN ι k := by
      refine ⟨1, fun k => ?_⟩
      unfold ScalingSequence.oneN
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp
    refine (Ultra.map_mk _ (LimB.opBdd_EB S B) _ hb).trans ?_
    exact congrArg (Ultra.mk ω) (funext fun k => EB_one S k B)
  exact congrArg (fun A : T.HH ι →L[ℂ] S.KK ω ι => A v) h

theorem empty_energy {Y' : ℝ} (hY : 0 ≤ Y') (v : T.HH ι) : EnergiesIn (T.stepH ι) (Iic Y') v := fun g hg h0 => by
  have h1 : T.stepH ι = 1 := ContinuousLinearMap.ext fun v => empty_map _ v
  have h2 : g 1 = 0 := by
    have := h0 0 (mem_Iic.2 hY)
    rwa [neg_zero, Real.exp_zero] at this
  rw [h1, cfc_apply_one, h2, map_zero]
  rfl

/-- Without copies every vector is a state. -/
theorem empty_state [DecidableEq ι] {c t Y' q : ℝ} (hY : 0 ≤ Y') (B : Reg (Idx.single ι)) (v : T.Fam (Idx.single ι)) (hq : ‖v‖ ≤ q) : IsState Em c t Y' q B v :=
  isState_single ((norm_nonneg _).trans hq) (empty_map _ _) (empty_energy hY _) hq (by
    rw [empty_ke, sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hq) (Real.exp_pos _).le)

theorem empty_evol [DecidableEq ι] (s : ℝ) (v : T.Fam (Idx.single ι)) : T.evolF (Idx.single ι) s v = v :=
  lp.ext (funext fun w => by rw [evolF_apply]; exact empty_map (T := T) (ι := ι) (fun _ => T.U (0, 0, -s)) (v w))

end

/-! ### Seeds -/

/-- A vector as a family with one component. -/
noncomputable def fs {ι : Type} [Fintype ι] [DecidableEq ι] (v : T.HH ι) : T.Fam (Idx.single ι) := T.famSingle (Idx.single ι) (one ι) v

theorem val1_fs {ι : Type} [Fintype ι] [DecidableEq ι] (v : T.HH ι) : val1 (fs v) = v := famSingle_self (T := T) (Idx.single ι) (one ι) v

theorem norm_fs {ι : Type} [Fintype ι] [DecidableEq ι] (v : T.HH ι) : ‖fs v‖ = ‖v‖ := (T.famSingle (Idx.single ι) (one ι)).norm_map v

theorem fs_val1 {ι : Type} [Fintype ι] [DecidableEq ι] (v : T.Fam (Idx.single ι)) : v = fs (val1 v) := fam_single v

theorem evol_fs {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℝ) (v : T.HH ι) : T.evolF (Idx.single ι) s (fs v) = fs (T.evol s v) := by
  rw [fs_val1 (T.evolF (Idx.single ι) s (fs v))]
  congr 1
  refine (evolF_apply s _ (one ι)).trans ?_
  exact congrArg (T.evol s) (val1_fs v)

theorem fs_sub {ι : Type} [Fintype ι] [DecidableEq ι] (v w : T.HH ι) : fs v - fs w = fs (v - w) := (map_sub (T.famSingle (Idx.single ι) (one ι)) v w).symm

/-- **Seeds**: the property that the method of Cook needs. -/
theorem seedOK (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (P : CalcParam) (hm : P.m = T.m) (κ : Type) [Fintype κ] [DecidableEq κ] : SeedOK Em P κ := by
  intro c hc
  have hm0 := P.m_pos
  have hYm := P.Y_large
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, one_pos, 1, 1, zero_le_one, le_rfl, fun t₁ ht₁ x q hx => ⟨x, ?_, fun t ht => ⟨x, ?_, ?_⟩⟩⟩
    · rw [empty_evol, sub_self, norm_zero]
      have := hx.q_nonneg
      positivity
    · rw [one_mul]
      exact empty_state Em (by linarith) _ x hx.norm
    · rw [empty_evol, sub_self, norm_zero, one_mul]
      exact mul_nonneg hx.q_nonneg (Real.rpow_nonneg (by linarith) _)
  · obtain ⟨φ, Λ, hφ, hφ1⟩ := exists_cut (P.m / 4) (P.m / 2) (P.Y / 2) (3 / 4 * P.Y) (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨ψ, Λ', hψ, hψ1⟩ := exists_cut (P.m / 8) (P.m / 4) (3 / 4 * P.Y) P.Y (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨C, c', t₁', hC, hc', ht₁', h1⟩ := late_core Em hIn hω P κ hφ hψ hψ1
    obtain ⟨t₀, ht₀, ht⟩ := ev_all ((((ev_exp_neg (-1) 3 hc (by norm_num : (0 : ℝ) < 1 / 20)).and (ev_exp_neg (-(3 / 2)) 1 hc' (by linarith [P.δ_pos] : 0 < P.δ / 4))).and (ev_pow P.δ_pos 2)).and (eventually_ge_atTop t₁'))
    refine ⟨1, one_pos, C + 1, t₀, by linarith, ht₀, fun t₁ ht₁ x q hx => ?_⟩
    obtain ⟨⟨⟨n1, -⟩, -⟩, -⟩ := ht t₁ ht₁
    have ht₁1 : 1 ≤ t₁ := ht₀.trans ht₁
    have ht₁0 : 0 < t₁ := by linarith
    have hq := hx.q_nonneg
    set e := Real.exp (-(c * t₁ ^ (1 / 20 : ℝ))) with he
    have he0 : 0 < e := Real.exp_pos _
    set ρ := 2 * t₁ ^ (1 + P.δ) with hρ
    have hz1 : 1 ≤ t₁ ^ (1 + P.δ) := Real.one_le_rpow ht₁1 (by linarith [P.δ_pos])
    set x' := val1 x with hx'
    have hx'n : ‖x'‖ ≤ q := by rw [hx', norm_val1]; exact hx.norm
    -- an occupied vector with exact bounds of the energies
    obtain ⟨u, hu, hu'⟩ := hx.energy
    have hoccx : T.occ x' = x' := hx.occupied (one κ)
    set u' := val1 u with hudef
    have hu1 : ‖x' - T.occ u'‖ ≤ q * e := by
      have : x' - T.occ u' = T.occ (x' - u') := by rw [map_sub, hoccx]
      rw [this]
      refine (occ_norm T _).trans ?_
      have h2 : ‖x' - u'‖ = ‖x - u‖ := norm_val1 (x - u)
      rw [h2]
      exact hu'
    have hfix : funOf φ (T.stepH κ) (T.occ u') = T.occ u' := by
      refine occ_fun T (occ_occupied T u') (Y' := P.Y / 2) (a := P.m / 2) (by linarith) (by linarith) (fun g hg h0 => ?_) hφ.cont hφ1
      rw [← occ_cfc]
      have h2 : cfc g (T.stepH κ) u' = 0 := hu (one κ) g hg h0
      rw [h2, map_zero]
    obtain ⟨x₀, hx₀⟩ := exists_fun Em hφ hIn hω (LimB.bounded_balls (fun _ : κ => (0 : Plane)) fun _ => ρ) (Em.emb κ x')
    have hx₀n : ‖x₀‖ ≤ q := by
      rw [← LinearIsometry.norm_map (Em.emb κ), hx₀]
      refine ((fun_norm hφ _ _).trans (LimB.norm_KE_apply_le S _ _)).trans ?_
      rw [LinearIsometry.norm_map]
      exact hx'n
    have hclose : ‖x₀ - x'‖ ≤ 3 * (q * e) := by
      have h2 : Em.emb κ (x₀ - x') = -funOf φ (kk1 S ω κ) (Em.emb κ x' - S.KE ω (ball0 κ ρ) (Em.emb κ x')) + (funOf φ (kk1 S ω κ) (Em.emb κ (x' - T.occ u')) - Em.emb κ (x' - T.occ u')) := by
        have h3 : funOf φ (kk1 S ω κ) (Em.emb κ (T.occ u')) = Em.emb κ (T.occ u') := by
          rw [← hfix]
          conv_rhs => rw [← hfix]
          exact (emb_cfc Em hIn hω hφ.cont _).symm
        simp only [map_sub]
        rw [hx₀, h3]
        abel
      rw [← LinearIsometry.norm_map (Em.emb κ), h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have h4 := (fun_norm hφ (kk1 S ω κ) (Em.emb κ x' - S.KE ω (ball0 κ ρ) (Em.emb κ x'))).trans hx.tail_single
      have h5 := (norm_sub_le (funOf φ (kk1 S ω κ) (Em.emb κ (x' - T.occ u'))) (Em.emb κ (x' - T.occ u'))).trans (add_le_add (fun_norm hφ _ _) le_rfl)
      rw [LinearIsometry.norm_map] at h5
      linarith
    refine ⟨fs (T.evol (-t₁) (T.occ x₀)), ?_, fun t ht' => ?_⟩
    · rw [evol_fs t₁ (T.evol (-t₁) (T.occ x₀)), ← evol_add, add_neg_cancel, evol_zero]
      rw [fs_val1 x, fs_sub (T.occ x₀) (val1 x), norm_fs (T.occ x₀ - val1 x)]
      have h2 : T.occ x₀ - val1 x = T.occ (x₀ - x') := by rw [map_sub, hoccx]
      rw [h2]
      refine (occ_norm T _).trans (hclose.trans ?_)
      rw [Real.rpow_neg_one] at n1
      calc 3 * (q * e) = 3 * e * q := by ring
        _ ≤ t₁⁻¹ * q := mul_le_mul_of_nonneg_right n1 hq
        _ = 1 * q / t₁ := by ring
        _ ≤ (C + 1) * q / t₁ := by gcongr; linarith
    · obtain ⟨⟨⟨-, n2⟩, n3⟩, n4⟩ := ht t (ht₁.trans ht')
      have ht1 : 1 ≤ t := ht₁1.trans ht'
      have ht0 : 0 < t := by linarith
      have hzz : t₁ ^ (1 + P.δ) ≤ t ^ (1 + P.δ) := Real.rpow_le_rpow ht₁0.le ht' (by linarith [P.δ_pos])
      have hzt : 1 ≤ t ^ (1 + P.δ) := hz1.trans hzz
      obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := h1 t n4 ρ (5 / 2 * t ^ (1 + P.δ)) (t + -t₁) (by linarith) (by linarith) (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith) (Em.emb κ x') x₀ hx₀
      have hreg : 5 / 2 * t ^ (1 + P.δ) + t ^ (1 / 4 : ℝ) ≤ 3 * t ^ (1 + P.δ) := by
        have h2 : t ^ (1 / 4 : ℝ) ≤ t := by
          have := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        have h3 : t ^ (1 + P.δ) = t * t ^ P.δ := by rw [Real.rpow_add ht0, Real.rpow_one]
        rw [h3]
        nlinarith
      refine ⟨fs v, ?_, ?_⟩
      · have hqC : q ≤ (C + 1) * q := by nlinarith
        refine isState_single (by positivity) (by rw [val1_fs v]; exact hv1) (by rw [val1_fs v]; exact hv2) (by rw [norm_fs v]; linarith) ?_
        rw [val1_fs v]
        refine ((LimB.norm_sub_KE_mono S (ball0_mono hreg) _).trans hv4).trans ?_
        exact mul_le_mul_of_nonneg_right (hx₀n.trans hqC) (Real.exp_pos _).le
      · rw [evol_fs t (T.evol (-t₁) (T.occ x₀)), ← evol_add, fs_sub (T.evol (t + -t₁) (T.occ x₀)) v, norm_fs (T.evol (t + -t₁) (T.occ x₀) - v)]
        refine hv5.trans ?_
        rw [LinearIsometry.norm_map]
        rw [one_mul] at n2
        calc C * ‖x'‖ * Real.exp (-(c' * t ^ (P.δ / 4))) ≤ (C + 1) * q * t ^ (-(3 / 2) : ℝ) := by gcongr; linarith
          _ = _ := rfl

/-! ### The vectors that are states at all late times are dense -/

/-- An occupied vector with energies below `m` is zero. -/
theorem occ_zero {ι : Type} [Fintype ι] [Nonempty ι] {v : T.HH ι} (hv : T.Occupied v) {y : ℝ} (hy : y < T.m) (hE : EnergiesIn (T.stepH ι) (Iic y) v) : v = 0 := by
  have he : Real.exp (-T.m) < Real.exp (-y) := Real.exp_lt_exp.2 (by linarith)
  let g₂ : ℝ → ℝ := fun x => max 0 (min 1 ((x - Real.exp (-T.m)) / (Real.exp (-y) - Real.exp (-T.m))))
  have hg₂ : Continuous g₂ := by fun_prop
  have hd : 0 < Real.exp (-y) - Real.exp (-T.m) := by linarith
  have e1 : cfc g₂ (T.stepH ι) v = 0 := occ_low T hv hg₂ fun x hx => by
    have h1 : (x - Real.exp (-T.m)) / (Real.exp (-y) - Real.exp (-T.m)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp only [g₂]
    exact max_eq_left ((min_le_right _ _).trans h1)
  have e2 : cfc (fun x => 1 - g₂ x) (T.stepH ι) v = 0 := hE _ (continuous_const.sub hg₂) fun E hE' => by
    have h1 : 1 ≤ (Real.exp (-E) - Real.exp (-T.m)) / (Real.exp (-y) - Real.exp (-T.m)) := by
      rw [le_div_iff₀ hd]
      have : Real.exp (-y) ≤ Real.exp (-E) := Real.exp_le_exp.2 (neg_le_neg (mem_Iic.1 hE'))
      linarith
    simp only [g₂]
    rw [min_eq_left h1, max_eq_right zero_le_one, sub_self]
  rw [cfc_sub (fun _ => (1 : ℝ)) g₂ (T.stepH ι) continuousOn_const hg₂.continuousOn, cfc_const_one ℝ (T.stepH ι) (step_selfAdjoint T)] at e2
  have e3 : (1 - cfc g₂ (T.stepH ι)) v = v - cfc g₂ (T.stepH ι) v := rfl
  rw [e3, e1, sub_zero] at e2
  exact e2

/-- The approximation of an occupied vector by a vector `φ(H) E_B f`. -/
theorem exists_approx (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] [Nonempty ι] {u : T.HH ι} (hu : T.Occupied u) {y a : ℝ} (ha : a ≤ T.m) (hay : a ≤ y) (hE : EnergiesIn (T.stepH ι) (Iic y) u)
    {φ : ℝ → ℝ} {Λ a₀ b : ℝ} (hφ : IsCut φ Λ a₀ b) (hφ1 : ∀ E ∈ Icc a y, φ E = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (ρ : ℝ) (x : T.HH ι), 1 ≤ ρ ∧ Em.emb ι x = funOf φ (kk1 S ω ι) (S.KE ω (ball0 ι ρ) (Em.emb ι u)) ∧ ‖u - T.occ x‖ ≤ ε ∧ ‖x‖ ≤ ‖u‖ := by
  obtain ⟨ρ₀, hρ₀⟩ := emb_local Em hIn hω u ε hε
  obtain ⟨x, hx⟩ := exists_fun Em hφ hIn hω (LimB.bounded_balls (fun _ : ι => (0 : Plane)) fun _ => max ρ₀ 1) (Em.emb ι u)
  have hfix := occ_fun T hu ha hay hE hφ.cont hφ1
  refine ⟨max ρ₀ 1, x, le_max_right _ _, hx, ?_, ?_⟩
  · have h1 : u - T.occ x = T.occ (u - x) := by
      rw [map_sub]
      congr 1
      exact hu.symm
    rw [h1]
    refine (occ_norm T _).trans ?_
    have h2 : Em.emb ι (u - x) = funOf φ (kk1 S ω ι) (Em.emb ι u - S.KE ω (ball0 ι (max ρ₀ 1)) (Em.emb ι u)) := by
      rw [map_sub, map_sub, hx]
      congr 1
      conv_lhs => rw [← hfix]
      exact emb_cfc Em hIn hω hφ.cont u
    rw [← LinearIsometry.norm_map (Em.emb ι), h2]
    exact (fun_norm hφ _ _).trans (hρ₀ _ (le_max_left _ _))
  · rw [← LinearIsometry.norm_map (Em.emb ι), hx, ← LinearIsometry.norm_map (Em.emb ι) u]
    exact (fun_norm hφ _ _).trans (LimB.norm_KE_apply_le S _ _)

theorem zero_state {ι : Type} [Fintype ι] [DecidableEq ι] {c t Y' q : ℝ} (hq : 0 ≤ q) (B : Reg (Idx.single ι)) : IsState Em c t Y' q B (0 : T.Fam (Idx.single ι)) := by
  have h0 : val1 (0 : T.Fam (Idx.single ι)) = 0 := rfl
  refine isState_single hq ?_ ?_ (by rw [norm_zero]; exact hq) ?_
  · rw [h0]; exact map_zero _
  · rw [h0]; exact fun g _ _ => map_zero _
  · rw [h0, map_zero, map_zero, sub_self, norm_zero]
    exact mul_nonneg hq (Real.exp_pos _).le

/-- **States at late times** (Lemma 5.10), the proof of `late_states`. -/
theorem late_states_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (P : CalcParam) (ι : Type) [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) (hu : T.Occupied (val1 u)) (y : ℝ) (hE : EnergiesIn (T.stepH ι) (Iic y) (val1 u)) (ε : ℝ)
    (hε : 0 < ε) : ∃ (u' : T.Fam (Idx.single ι)) (c' t₀ : ℝ), 0 < c' ∧ ‖u - u'‖ ≤ ε ∧ ‖u'‖ ≤ ‖u‖ ∧ ∀ t ≥ t₀, ∀ s : ℝ, 0 ≤ s → s ≤ t + 1 → ∃ u'' : T.Fam (Idx.single ι),
      IsState Em c' t (2 * y) (‖u‖ + 1) (fun _ => {x | dist x.2 0 ≤ 2 * t ^ (1 + P.δ)}) u'' ∧ ‖T.evolF (Idx.single ι) s u' - u''‖ ≤ Real.exp (-(t ^ (P.δ / 5))) := by
  have hzero : val1 u = 0 → ∃ (u' : T.Fam (Idx.single ι)) (c' t₀ : ℝ), 0 < c' ∧ ‖u - u'‖ ≤ ε ∧ ‖u'‖ ≤ ‖u‖ ∧ ∀ t ≥ t₀, ∀ s : ℝ, 0 ≤ s → s ≤ t + 1 → ∃ u'' : T.Fam (Idx.single ι),
      IsState Em c' t (2 * y) (‖u‖ + 1) (fun _ => {x | dist x.2 0 ≤ 2 * t ^ (1 + P.δ)}) u'' ∧ ‖T.evolF (Idx.single ι) s u' - u''‖ ≤ Real.exp (-(t ^ (P.δ / 5))) := fun h0 => by
    have h1 : u = 0 := by rw [← norm_eq_zero, ← norm_val1, h0, norm_zero]
    refine ⟨0, 1, 0, one_pos, by rw [h1, sub_zero, norm_zero]; exact hε.le, by rw [norm_zero]; exact norm_nonneg _, fun t _ s _ _ => ⟨0, zero_state Em (by positivity) _, ?_⟩⟩
    rw [map_zero, sub_zero, norm_zero]
    exact (Real.exp_pos _).le
  rcases isEmpty_or_nonempty ι with hι | hι
  · by_cases hy : 0 ≤ y
    · refine ⟨u, 1, 0, one_pos, by rw [sub_self, norm_zero]; exact hε.le, le_rfl, fun t _ s _ _ => ⟨u, empty_state Em (by linarith) _ u (by linarith), ?_⟩⟩
      rw [empty_evol, sub_self, norm_zero]
      exact (Real.exp_pos _).le
    · refine hzero ?_
      push Not at hy
      have h1 : T.stepH ι = 1 := ContinuousLinearMap.ext fun v => empty_map _ v
      have he : 1 < Real.exp (-y) := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      have h2 := hE (fun x => max 0 ((Real.exp (-y) - x) / (Real.exp (-y) - 1))) (by fun_prop) fun E hE' => by
        have : Real.exp (-y) ≤ Real.exp (-E) := Real.exp_le_exp.2 (neg_le_neg (mem_Iic.1 hE'))
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      rw [h1, cfc_apply_one] at h2
      have h3 : max 0 ((Real.exp (-y) - 1) / (Real.exp (-y) - 1)) = 1 := by rw [div_self (by linarith)]; exact max_eq_right zero_le_one
      rw [h3, map_one] at h2
      exact h2
  · by_cases hy : y < T.m
    · exact hzero (occ_zero hu hy hE)
    · push Not at hy
      have hm0 := T.m_pos
      obtain ⟨φ, Λ, hφ, hφ1⟩ := exists_cut (T.m / 4) (T.m / 2) y (3 / 2 * y) (by linarith) (by linarith) (by linarith) (by linarith)
      obtain ⟨ψ, Λ', hψ, hψ1⟩ := exists_cut (T.m / 8) (T.m / 4) (3 / 2 * y) (2 * y) (by linarith) (by linarith) (by linarith) (by linarith)
      obtain ⟨C, c', t₁', hC, hc', ht₁', h1⟩ := late_core Em hIn hω P ι hφ hψ hψ1
      obtain ⟨ρ, x, hρ, hx, hx1, hx2⟩ := exists_approx Em hIn hω hu (by linarith : T.m / 2 ≤ T.m) (by linarith) hE hφ hφ1 ε hε
      have hδ := P.δ_pos
      obtain ⟨t₀, ht₀, ht⟩ := ev_all ((((ev_small 0 (C * ‖val1 u‖) hc' (by linarith : 0 < P.δ / 5) (by linarith : P.δ / 5 < P.δ / 4)).and (ev_pow (by linarith : 0 < 1 + P.δ) ρ)).and (ev_pow hδ 4)).and (eventually_ge_atTop t₁'))
      refine ⟨fs (T.occ x), 1, t₀, one_pos, ?_, ?_, fun t h2 s hs0 hs1 => ?_⟩
      · conv_lhs => rw [fs_val1 u]
        rw [fs_sub (val1 u) (T.occ x), norm_fs (val1 u - T.occ x)]
        exact hx1
      · rw [norm_fs (T.occ x), ← norm_val1 u]
        exact (occ_norm T x).trans hx2
      · obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := ht t h2
        have ht1 : 1 ≤ t := ht₀.trans h2
        have ht0 : 0 < t := by linarith
        obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := h1 t n4 ρ (3 / 2 * t ^ (1 + P.δ)) s hρ (by linarith) (by linarith) (by rw [abs_of_nonneg hs0]; exact hs1) (Em.emb ι (val1 u)) x hx
        have hreg : 3 / 2 * t ^ (1 + P.δ) + t ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 + P.δ) := by
          have h2 : t ^ (1 / 4 : ℝ) ≤ t := by
            have := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
            rwa [Real.rpow_one] at this
          have h3 : t ^ (1 + P.δ) = t * t ^ P.δ := by rw [Real.rpow_add ht0, Real.rpow_one]
          rw [h3]
          nlinarith
        have hxu : ‖x‖ ≤ ‖u‖ + 1 := by rw [← norm_val1 u]; linarith
        refine ⟨fs v, ?_, ?_⟩
        · refine isState_single (by positivity) (by rw [val1_fs v]; exact hv1) (by rw [val1_fs v]; exact hv2) (by rw [norm_fs v]; linarith) ?_
          rw [val1_fs v]
          refine ((LimB.norm_sub_KE_mono S (ball0_mono hreg) _).trans hv4).trans ?_
          exact mul_le_mul_of_nonneg_right hxu (Real.exp_pos _).le
        · rw [evol_fs s (T.occ x), fs_sub (T.evol s (T.occ x)) v, norm_fs (T.evol s (T.occ x) - v)]
          refine hv5.trans ?_
          rw [LinearIsometry.norm_map]
          rw [Real.rpow_zero, mul_one] at n1
          exact n1

/-- **Localization at the scale of the time**: up to `ε` the vector at the time `t` is a state on a ball of radius `ϱ t`. -/
theorem late_ball (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (P : CalcParam) (ι : Type) [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) (hu : T.Occupied (val1 u)) (y : ℝ) (hy0 : 0 ≤ y) (hE : EnergiesIn (T.stepH ι) (Iic y) (val1 u)) (ε : ℝ)
    (hε : 0 < ε) : ∃ (ϱ t₀ : ℝ), 1 ≤ ϱ ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∃ v : T.Fam (Idx.single ι), IsState Em 1 t (2 * y) ‖u‖ (fun _ => {x | dist x.2 0 ≤ ϱ * t}) v ∧ ‖T.evolF (Idx.single ι) t u - v‖ ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, 1, le_rfl, le_rfl, fun t _ => ⟨u, empty_state Em (by linarith) _ u le_rfl, ?_⟩⟩
    rw [empty_evol, sub_self, norm_zero]
    exact hε.le
  · by_cases hy : y < T.m
    · have h0 := occ_zero hu hy hE
      have h1 : u = 0 := by rw [← norm_eq_zero, ← norm_val1, h0, norm_zero]
      refine ⟨1, 1, le_rfl, le_rfl, fun t _ => ⟨0, zero_state Em (norm_nonneg _) _, ?_⟩⟩
      rw [h1, map_zero, sub_zero, norm_zero]
      exact hε.le
    · push Not at hy
      have hm0 := T.m_pos
      obtain ⟨φ, Λ, hφ, hφ1⟩ := exists_cut (T.m / 4) (T.m / 2) y (3 / 2 * y) (by linarith) (by linarith) (by linarith) (by linarith)
      obtain ⟨ψ, Λ', hψ, hψ1⟩ := exists_cut (T.m / 8) (T.m / 4) (3 / 2 * y) (2 * y) (by linarith) (by linarith) (by linarith) (by linarith)
      obtain ⟨C₁, c₁, C₂, c₂, hC₁, hc₁, hC₂, hc₂, h1⟩ := loc_fun Em hφ hIn hω
      obtain ⟨t₁, ht₁, h2⟩ := cut_vec Em hIn hω P ι hψ
      obtain ⟨ρ, x, hρ, hx, hx1, hx2⟩ := exists_approx Em hIn hω hu (by linarith : T.m / 2 ≤ T.m) (by linarith) hE hφ hφ1 (ε / 2) (by positivity)
      set F := ‖Em.emb ι (val1 u)‖ with hF
      have hF0 : 0 ≤ F := norm_nonneg _
      -- first the number of terms, then the radius
      have hlim1 : Tendsto (fun N : ℕ => C₁ * Real.exp (-(c₁ * Real.sqrt N)) * F) atTop (nhds 0) := by
        have h2 : Tendsto (fun N : ℕ => c₁ * Real.sqrt N) atTop atTop := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁
        have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul C₁).mul_const F
        rwa [mul_zero, zero_mul] at h3
      obtain ⟨N, hN1, hN⟩ := ((hlim1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and (eventually_ge_atTop 1)).exists
      have hlim2 : Tendsto (fun R : ℝ => C₁ ^ (1 + N) * Real.exp (-(c₂ * R)) * F) atTop (nhds 0) := by
        have h2 : Tendsto (fun R : ℝ => c₂ * R) atTop atTop := tendsto_id.const_mul_atTop hc₂
        have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (C₁ ^ (1 + N))).mul_const F
        rwa [mul_zero, zero_mul] at h3
      obtain ⟨R, hR1, hR⟩ := ((hlim2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and (eventually_ge_atTop 1)).exists
      -- `ϱ = 8 R`, and the inner radius is `4 R t`
      obtain ⟨t₀, ht₀, ht⟩ := ev_all (((eventually_ge_atTop (ρ + C₂ * Real.log ((1 + ρ) * (Fintype.card ι + 1)) + C₂)).and (ev_pow P.δ_pos R)).and ((eventually_ge_atTop t₁).and (eventually_ge_atTop ρ)))
      refine ⟨8 * R, t₀, by linarith, ht₀, fun t h3 => ?_⟩
      obtain ⟨⟨n1, n2⟩, n3, n4⟩ := ht t h3
      have ht1 : 1 ≤ t := ht₀.trans h3
      have ht0 : 0 < t := by linarith
      have hRt : t ≤ R * t := by nlinarith
      have a1 := h1 ι ρ (4 * (R * t)) t N (Em.emb ι (val1 u)) x hρ (by linarith) (by linarith) hN hx
      have a2 : C₁ ^ (1 + N) * Real.exp (-(c₂ * (4 * (R * t) - ρ) / (1 + |t|))) * F ≤ C₁ ^ (1 + N) * Real.exp (-(c₂ * R)) * F := by
        have b1 : c₂ * R ≤ c₂ * (4 * (R * t) - ρ) / (1 + |t|) := by
          rw [abs_of_pos ht0, le_div_iff₀ (by linarith)]
          have : R * (1 + t) ≤ 4 * (R * t) - ρ := by nlinarith
          nlinarith
        have b2 := Real.exp_le_exp.2 (neg_le_neg b1)
        gcongr
      have hr4 : 4 * (R * t) ≤ 4 * t ^ (1 + P.δ) := by
        have : t ^ (1 + P.δ) = t * t ^ P.δ := by rw [Real.rpow_add ht0, Real.rpow_one]
        rw [this]
        nlinarith
      obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := h2 t n3 (4 * (R * t)) (by linarith) hr4 (T.evol t x) (fun_fix Em hIn hω hφ hψ hψ1 hx t)
      rw [evol_norm] at hv3 hv4
      have hxu : ‖x‖ ≤ ‖u‖ := by rw [← norm_val1 u]; exact hx2
      have hreg : 4 * (R * t) + t ^ (1 / 4 : ℝ) ≤ 8 * R * t := by
        have h2 : t ^ (1 / 4 : ℝ) ≤ t := by
          have := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        nlinarith
      refine ⟨fs v, ?_, ?_⟩
      · refine isState_single (norm_nonneg _) (by rw [val1_fs v]; exact hv1) (by rw [val1_fs v]; exact hv2) (by rw [norm_fs v]; linarith) ?_
        rw [val1_fs v]
        refine ((LimB.norm_sub_KE_mono S (ball0_mono hreg) _).trans hv4).trans ?_
        exact mul_le_mul_of_nonneg_right hxu (Real.exp_pos _).le
      · conv_lhs => rw [fs_val1 u]
        rw [evol_fs t (val1 u), fs_sub (T.evol t (val1 u)) v, norm_fs (T.evol t (val1 u) - v)]
        have b1 : T.evol t (val1 u) - v = T.evol t (val1 u - T.occ x) + (T.occ (T.evol t x) - v) := by
          rw [map_sub, evol_occ]
          abel
        rw [b1]
        refine (norm_add_le _ _).trans ?_
        rw [evol_norm]
        have b2 := hv5.trans a1
        rw [add_mul] at b2
        linarith

end

end IsingCompleteness.Vel
