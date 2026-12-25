-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionPair

/-!
# Chains of small boosts, translations and evolutions

The scale is `L = u ^ 100`. A chain has a bounded number of boosts of the size `u / r`, one translation in space and one in time of the size `u`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

theorem nat_steps (c₁ : ℝ) (hc₁ : 0 < c₁) : ∃ κ : ℝ, 0 < κ ∧ ∀ u : ℝ, 1 ≤ u → ∃ N : ℕ, 1 ≤ N ∧ u / c₁ ≤ N ∧ (N : ℝ) ≤ κ * u := by
  refine ⟨1 / c₁ + 2, by positivity, fun u hu => ⟨⌈u / c₁⌉₊ + 1, by omega, ?_, ?_⟩⟩
  · push_cast
    linarith [Nat.le_ceil (u / c₁)]
  · have := (Nat.ceil_lt_add_one (show 0 ≤ u / c₁ by positivity)).le
    push_cast
    calc (⌈u / c₁⌉₊ : ℝ) + 1 ≤ u / c₁ + 1 + 1 := by linarith
      _ ≤ 1 / c₁ * u + 2 * u := by rw [div_mul_eq_mul_div, one_mul]; linarith
      _ = _ := by ring

/-- The errors in terms of the original ones. -/
theorem err_nest {c u P P' ε K K' K₁ : ℝ} (hu : 1 ≤ u) (hP : 0 ≤ P) (hP' : 0 ≤ P') (hε : 0 ≤ ε) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hK₁ : 0 ≤ K₁) (h : P' ≤ Real.exp (K₁ * u) * P) :
    err c u P' (err c u P ε K) K' ≤ err c u P ε (K' + K + K₁ + 1) :=
  err_step (c := c) (P := P) (ε := ε) hu hP hε hK' hK₁ le_rfl hP' h (Real.exp_pos _).le hK

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- **A boost of the size `u / r`**, alone. -/
theorem boost_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ι : Type) [Fintype ι] (P ε q r l Y' : ℝ) (j : Fin 2) (z : ι → Plane) (η : ι → ℝ) (A : Set (ι × Plane)) (v : T.HH ι), Cov P A → 0 ≤ ε → 1 ≤ r → nbhd (u ^ 22) A ⊆ balls z (fun _ => r) →
      (∀ i, |η i| * r ≤ u) → (∀ i, |η i| ≤ l) → 0 ≤ l → 0 ≤ Y' → Real.exp l * Y' ≤ Y → St Em ε Y' q A v → St Em (err c u P ε K) (Real.exp l * Y') q (nbhd (u ^ 22) A) (T.boostH j z η v) := by
  obtain ⟨C, c, d₀, c₁, hC, hc, hd₀, hc₁, H⟩ := boost_many (Em := Em) hIn hω Y
  obtain ⟨κ, hκ, hsteps⟩ := nat_steps c₁ hc₁
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * (1 + 3 * κ) ^ 2) (by positivity) 42
  have hlog : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (2 * C) * κ + 0 + K₁ + 1, c, max d₀ (3 * κ), by positivity, hc, hd₀.trans (le_max_left _ _), fun u hu ι _ P ε q r l Y' j z η A v hA hε hr hball hη hηl hl hY0 hY' hv => ?_⟩
  have hu0 : d₀ ≤ u := (le_max_left _ _).trans hu
  have huκ : 3 * κ ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := hd₀.trans hu0
  have hP0 : 0 ≤ P := zero_le_one.trans hA.1
  obtain ⟨N, hN1, hNl, hNu⟩ := hsteps u hu1
  have hsd : Real.sqrt (u ^ 20) = u ^ 10 := by rw [show u ^ 20 = (u ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hNd : 3 * N * u ^ 20 ≤ u ^ 22 := by
    calc 3 * (N : ℝ) * u ^ 20 ≤ 3 * (κ * u) * u ^ 20 := by gcongr
      _ = (3 * κ) * u ^ 21 := by ring
      _ ≤ u * u ^ 21 := by gcongr
      _ = _ := by ring
  have hs := H ι N P (u ^ 20) ε q r l Y' j z η A v hN1 (hu0.trans (le_self_pow₀ hu1 (by norm_num))) hA hε hr ((nbhd_mono hNd subset_rfl).trans hball) (fun i => ?_) hηl hl hY0 hY' hv
  · refine hs.mono (le_trans ?_ (err_step (c := c) (P := P) (ε := ε) (K := 0) (K₁ := Real.log (2 * C) * κ) (K₂ := K₁) (x := (2 * C) ^ N) (y := 49 * (1 + 3 * N * u ^ 20) ^ 2 * P) hu1 hP0 hε (by positivity) hK₁ ?_ (by positivity) ?_ (by positivity) le_rfl)) le_rfl (nbhd_mono hNd subset_rfl)
    · rw [hsd]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
      unfold err
      rw [zero_mul, Real.exp_zero, one_mul]
      linarith [mul_nonneg hP0 (Real.exp_pos (-(c * u ^ 10))).le]
    · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.2 ?_
      calc Real.log (2 * C) * N ≤ Real.log (2 * C) * (κ * u) := by gcongr
        _ = _ := by ring
    · refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 u hu1)) hP0
      have h5 : 1 + 3 * N * u ^ 20 ≤ (1 + 3 * κ) * u ^ 21 := by
        have h6 : 1 ≤ u ^ 21 := one_le_pow₀ hu1
        have h7 : 3 * (N : ℝ) * u ^ 20 ≤ 3 * κ * u ^ 21 := by
          calc 3 * (N : ℝ) * u ^ 20 ≤ 3 * (κ * u) * u ^ 20 := by gcongr
            _ = _ := by ring
        linarith
      calc 49 * (1 + 3 * N * u ^ 20) ^ 2 ≤ 49 * ((1 + 3 * κ) * u ^ 21) ^ 2 := by gcongr
        _ = _ := by ring
  · have hr0 : 0 < r := by linarith
    rw [mul_div_assoc', le_div_iff₀ hr0]
    have := (div_le_iff₀ hc₁).1 hNl
    linarith [hη i]

set_option maxHeartbeats 1600000 in
-- one long estimate with many constants
/-- **A boost of the size `u / r` and the product map.** -/
theorem pair_boost_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ e₀ : ℝ} (hC₀ : 0 < C₀) (hread : Reads T ω C₀ e₀) (Y : ℝ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P ε q r l Y' e P' D' : ℝ) (j : Fin 2) (z : κ → Plane) (η : κ → ℝ) (B G : Set (ν × Plane)) (v : T.HH κ) (x : T.HH ν), Cov P B → P ≤ Real.exp (u ^ 3) → 0 ≤ ε → 1 ≤ r →
      nbhd (u ^ 22) B ⊆ liftReg β (balls z fun _ => r) → (∀ i, |η i| * r ≤ u) → (∀ i, |η i| ≤ l) → 0 ≤ l → 0 ≤ Y' → Real.exp l * Y' ≤ Y → SeparatedBy β (u ^ 23) B → nbhd (u ^ 22) B ⊆ G → KRead T ω C₀ β P' D' G → St Em ε Y' q B x →
      ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e → ‖Em.emb κ (T.boostH j z η v) - S.Kread ω β G (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x))‖ ≤ e + err c u P ε K * q := by
  obtain ⟨C, c, d₀, c₁, hC, hc, hd₀, hc₁, H⟩ := boost_many (Em := Em) hIn hω Y
  obtain ⟨C', c', d₀', c₁', hC', hc', hd₀', hc₁', H'⟩ := pair_boost (Em := Em) hIn hω hC₀ hread Y
  obtain ⟨κ₀, hκ, hsteps⟩ := nat_steps (min c₁ c₁') (lt_min hc₁ hc₁')
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * (1 + 3 * κ₀) ^ 2) (by positivity) 42
  obtain ⟨K₃, hK₃, h3⟩ := poly_le_exp (κ₀ * C') (by positivity) 1
  have hlog : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  set c₂ := min c c' with hc₂
  set Ka := Real.log (2 * C) * κ₀ + 0 + K₁ + 1 with hKa
  refine ⟨K₃ + Ka + K₁ + 1, c₂, max (max d₀ d₀') (max (3 * κ₀) (max 10 (K₁ + 1))), by positivity, lt_min hc hc', hd₀.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun u hu ν κ _ _ β P ε q r l Y' e P' D' j z η B G v x hB hPu hε hr hball hη hηl hl hY0 hY' hsep hG hKG hx hv => ?_⟩
  have hu0 : d₀ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu0' : d₀' ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have huκ : 3 * κ₀ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu10 : 10 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have huK : K₁ + 1 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hu1 : 1 ≤ u := hd₀.trans hu0
  have hP0 : 0 ≤ P := zero_le_one.trans hB.1
  have hq := hx.q_nonneg
  have hr0 : 0 < r := by linarith
  obtain ⟨N, hN1, hNl, hNu⟩ := hsteps u hu1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  set d := u ^ 20 with hd
  have hud : u ≤ d := le_self_pow₀ hu1 (by norm_num)
  have hd0 : 0 ≤ d := by positivity
  have hsd : Real.sqrt d = u ^ 10 := by rw [hd, show u ^ 20 = (u ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hNd : 3 * N * d ≤ u ^ 22 := by
    calc 3 * (N : ℝ) * d ≤ 3 * (κ₀ * u) * d := by gcongr
      _ = (3 * κ₀) * u ^ 21 := by rw [hd]; ring
      _ ≤ u * u ^ 21 := by gcongr
      _ = _ := by ring
  have hmin : u ≤ N * min c₁ c₁' := (div_le_iff₀ (lt_min hc₁ hc₁')).1 hNl
  have hηN : ∀ c₃, min c₁ c₁' ≤ c₃ → ∀ i, |η i| ≤ N * (c₃ / r) := fun c₃ hc₃ i => by
    rw [mul_div_assoc', le_div_iff₀ hr0]
    exact (hη i).trans (hmin.trans (mul_le_mul_of_nonneg_left hc₃ hN0.le))
  -- the errors of the steps
  set P₁ := 49 * (1 + 3 * N * d) ^ 2 * P with hP₁
  have hpoly : 49 * (1 + 3 * N * d) ^ 2 ≤ Real.exp (K₁ * u) := by
    refine le_trans ?_ (h1 u hu1)
    have h5 : 1 + 3 * N * d ≤ (1 + 3 * κ₀) * u ^ 21 := by
      have h6 : 1 ≤ u ^ 21 := one_le_pow₀ hu1
      have h7 : 3 * (N : ℝ) * d ≤ 3 * κ₀ * u ^ 21 := by
        calc 3 * (N : ℝ) * d ≤ 3 * (κ₀ * u) * d := by gcongr
          _ = _ := by rw [hd]; ring
      linarith
    calc 49 * (1 + 3 * N * d) ^ 2 ≤ 49 * ((1 + 3 * κ₀) * u ^ 21) ^ 2 := by gcongr
      _ = _ := by ring
  have hP₁le : P₁ ≤ Real.exp (K₁ * u) * P := mul_le_mul_of_nonneg_right hpoly hP0
  have hP₁d : P₁ ≤ Real.exp (Real.sqrt d) := by
    rw [hsd]
    calc P₁ ≤ Real.exp (K₁ * u) * Real.exp (u ^ 3) := hP₁le.trans (by gcongr)
      _ = Real.exp (K₁ * u + u ^ 3) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have e1 : K₁ * u ≤ u ^ 3 := by nlinarith [pow_le_pow_right₀ hu1 (show 2 ≤ 3 by norm_num)]
        have e2 : 2 * u ^ 3 ≤ u ^ 10 := by
          calc 2 * u ^ 3 ≤ u * u ^ 3 := by gcongr; linarith
            _ = u ^ 4 := by ring
            _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
        linarith
  have hrate : ∀ {c₃ : ℝ}, c₂ ≤ c₃ → Real.exp (-(c₃ * Real.sqrt d)) ≤ Real.exp (-(c₂ * u ^ 10)) := fun {c₃} h => by
    rw [hsd]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (by positivity)))
  set εm := err c₂ u P ε Ka with hεm
  have hεm0 : 0 ≤ εm := err_nonneg hP0 hε
  -- the states after `k` steps
  have hst : ∀ k : ℕ, k ≤ N → St Em εm Y q (nbhd (3 * k * d) B) (T.boostH j (fun i => z (β i)) (fun i => k * (η (β i) / N)) x) := by
    intro k hk
    have hkN : (k : ℝ) ≤ N := Nat.cast_le.2 hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      have e1 : (fun i : ν => ((0 : ℕ) : ℝ) * (η (β i) / N)) = fun _ => 0 := funext fun i => by simp
      rw [e1, boostH_zero]
      refine hx.mono ?_ (le_trans ?_ hY') (subset_nbhd (by simp) B)
      · rw [hεm]
        unfold err
        have h6 : 1 ≤ Real.exp (Ka * u) := Real.one_le_exp (by positivity)
        have h7 : 0 ≤ P * Real.exp (-(c₂ * u ^ 10)) := by positivity
        nlinarith
      · exact le_mul_of_one_le_left hY0 (Real.one_le_exp hl)
    · have habs : ∀ i, |(k : ℝ) * (η (β i) / N)| ≤ |η (β i)| := fun i => by
        rw [abs_mul, abs_div, abs_of_pos hN0, abs_of_nonneg (Nat.cast_nonneg k), mul_div_assoc', div_le_iff₀ hN0, mul_comm]
        exact mul_le_mul_of_nonneg_left hkN (abs_nonneg _)
      have hk3 : 3 * (k : ℝ) * d ≤ 3 * N * d := by gcongr
      have hs := H ν k P d ε q r l Y' j (fun i => z (β i)) (fun i => k * (η (β i) / N)) B x h0 (hu0.trans hud) hB hε hr (fun y hy => hball ((nbhd_mono (hk3.trans hNd) subset_rfl) hy))
        (fun i => ?_) (fun i => (habs i).trans (hηl _)) hl hY0 hY' hx
      · refine hs.mono (le_trans ?_ (err_step (c := c₂) (P := P) (ε := ε) (K := 0) (K₁ := Real.log (2 * C) * κ₀) (K₂ := K₁) (x := (2 * C) ^ N) (y := P₁) hu1 hP0 hε (by positivity) hK₁ ?_ (by positivity) hP₁le (by positivity) le_rfl)) hY' subset_rfl
        · refine mul_le_mul (pow_le_pow_right₀ (by linarith) hk) (add_le_add ?_ ?_) (by positivity) (by positivity)
          · unfold err
            rw [zero_mul, Real.exp_zero, one_mul]
            linarith [mul_nonneg hP0 (Real.exp_pos (-(c₂ * u ^ 10))).le]
          · exact mul_le_mul (by rw [hP₁]; gcongr) (hrate (min_le_left _ _)) (Real.exp_pos _).le (by positivity)
        · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
          refine Real.exp_le_exp.2 ?_
          calc Real.log (2 * C) * N ≤ Real.log (2 * C) * (κ₀ * u) := by gcongr
            _ = _ := by ring
      · rw [abs_mul, abs_div, abs_of_pos hN0, abs_of_nonneg (Nat.cast_nonneg k)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
        rw [div_le_iff₀ hN0]
        linarith [hηN c₁ (min_le_left _ _) (β i)]
  -- the induction
  set δ := C' * (εm + P₁ * Real.exp (-(c₂ * u ^ 10))) * q with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have key : ∀ k : ℕ, k ≤ N → ‖Em.emb κ (T.boostH j z (fun i => k * (η i / N)) v) - S.Kread ω β G (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => k * (η (β i) / N)) x))‖ ≤ e + k * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      have e1 : (fun i : ν => ((0 : ℕ) : ℝ) * (η (β i) / N)) = fun _ => 0 := funext fun i => by simp
      have e2 : (fun i : κ => ((0 : ℕ) : ℝ) * (η i / N)) = fun _ => 0 := funext fun i => by simp
      rw [e1, e2, boostH_zero, boostH_zero]
      simpa using hv
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have e1 : (fun i : κ => ((k + 1 : ℕ) : ℝ) * (η i / N)) = fun i => η i / N + k * (η i / N) := funext fun i => by push_cast; ring
      have e2 : (fun i : ν => ((k + 1 : ℕ) : ℝ) * (η (β i) / N)) = fun i => η (β i) / N + k * (η (β i) / N) := funext fun i => by push_cast; ring
      have hcov : Cov P₁ (nbhd (3 * k * d) B) := by
        refine (hB.nbhd (3 * k * d) (by positivity)).mono ?_ subset_rfl
        rw [hP₁]
        gcongr
        linarith
      have hkd : d + 3 * k * d ≤ u ^ 22 := by nlinarith
      have hkd3 : 3 * d + 3 * k * d ≤ u ^ 22 := by nlinarith
      have h23 : 8 * d + 2 * (3 * k * d) ≤ u ^ 23 := by
        have h8 : 2 * (3 * k * d) + 6 * d ≤ 2 * u ^ 22 := by nlinarith
        have h9 : 2 * d ≤ u ^ 22 := by
          calc 2 * d ≤ u * d := by gcongr; linarith
            _ = u ^ 21 := by rw [hd]; ring
            _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
        have h10 : 3 * u ^ 22 ≤ u ^ 23 := by
          calc 3 * u ^ 22 ≤ u * u ^ 22 := by gcongr; linarith
            _ = _ := by ring
        linarith
      have hs := H' ν κ β P₁ d εm q r (e + k * δ) P' D' j z (fun i => η i / N) (nbhd (3 * k * d) B) G _ _ (hu0'.trans hud) hcov hP₁d hεm0 hr
        (((nbhd_nbhd _ _ B).trans (nbhd_mono hkd subset_rfl)).trans hball) (fun i => ?_) (sep_nbhd hsep h23) (((nbhd_nbhd _ _ B).trans (nbhd_mono hkd3 subset_rfl)).trans hG) hKG
        (hst k (Nat.le_of_succ_le hk)) ih'
      · rw [e1, e2, boostH_add, boostH_add j (fun i => z (β i)) (fun i => η (β i) / N)]
        refine hs.trans ?_
        have h8 : C' * (εm + P₁ * Real.exp (-(c' * Real.sqrt d))) * q ≤ δ := by
          rw [hδ]
          have := hrate (min_le_right c c')
          gcongr
        push_cast
        linarith
      · rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
        linarith [hηN c₁' (min_le_right _ _) i]
  have h := key N le_rfl
  have e1 : (fun i : κ => (N : ℝ) * (η i / N)) = η := funext fun i => mul_div_cancel₀ _ hN0.ne'
  have e2 : (fun i : ν => (N : ℝ) * (η (β i) / N)) = fun i => η (β i) := funext fun i => mul_div_cancel₀ _ hN0.ne'
  rw [e1, e2] at h
  refine h.trans (add_le_add le_rfl ?_)
  calc N * δ = (N * C') * (εm + P₁ * Real.exp (-(c₂ * u ^ 10))) * q := by rw [hδ]; ring
    _ ≤ err c₂ u P ε (K₃ + Ka + K₁ + 1) * q := by
      refine mul_le_mul_of_nonneg_right (err_step (c := c₂) (P := P) (ε := ε) hu1 hP0 hε hK₃ hK₁ ?_ (by positivity) hP₁le (by positivity) (by positivity)) hq
      refine le_trans ?_ (h3 u hu1)
      calc (N : ℝ) * C' ≤ (κ₀ * u) * C' := by gcongr
        _ = _ := by ring

end

end IsingCompleteness.Mot
