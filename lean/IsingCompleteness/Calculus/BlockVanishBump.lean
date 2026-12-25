-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockCentre

/-!
# Averages of the boosts with a transform of compact support

`centre_tail` holds for the average with any Schwartz function `g` whose transform is one on `[-1, 1]`. Here `g₁` is one whose transform vanishes outside of `[-2, 2]`. So the average is a cutoff: it does not change a localized vector, and its symbol vanishes for large variables.
-/

@[expose] public section

namespace IsingCompleteness.Van
open scoped BigOperators InnerProductSpace SchwartzMap FourierTransform
open MeasureTheory Filter LimB Blk

/-- A Schwartz function whose transform is one on `[-1, 1]` and zero outside of `[-2, 2]`. -/
theorem exists_g1 : ∃ g : 𝓢(ℝ, ℂ), (∀ k : ℝ, |k| ≤ 1 → ∫ t, g t * Complex.exp (Complex.I * (t * k : ℝ)) = 1) ∧ ∀ k : ℝ, 2 ≤ |k| → ∫ t, g t * Complex.exp (Complex.I * (t * k : ℝ)) = 0 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨1 / (2 * Real.pi), 2 / (2 * Real.pi), by positivity, by gcongr; norm_num⟩
  have hs : HasCompactSupport fun x => ((b x : ℝ) : ℂ) := b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun x => ((b x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  let χ : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hc
  have key : ∀ k : ℝ, ∫ t, (𝓕 χ : 𝓢(ℝ, ℂ)) t * Complex.exp (Complex.I * (t * k : ℝ)) = ((b (k / (2 * Real.pi)) : ℝ) : ℂ) := fun k => by
    have h1 : 𝓕⁻ (𝓕 χ) = χ := FourierTransform.fourierInv_fourier_eq χ
    have h2 : (𝓕⁻ (𝓕 χ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) (k / (2 * Real.pi)) = ((b (k / (2 * Real.pi)) : ℝ) : ℂ) := by rw [h1]; rfl
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [smul_eq_mul, mul_comm]
    congr 2
    have h3 : ⟪t, k / (2 * Real.pi)⟫_ℝ = k / (2 * Real.pi) * t := by simp
    rw [h3, mul_comm]
    congr 2
    field_simp
  refine ⟨𝓕 χ, fun k hk => ?_, fun k hk => ?_⟩
  · rw [key, b.one_of_mem_closedBall, Complex.ofReal_one]
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hpi]
    exact div_le_div_of_nonneg_right hk hpi.le
  · rw [key, b.zero_of_le_dist, Complex.ofReal_zero]
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hpi]
    exact div_le_div_of_nonneg_right hk hpi.le

/-- The function of the cutoffs. -/
noncomputable def g₁ : 𝓢(ℝ, ℂ) := exists_g1.choose

theorem g₁_one (k : ℝ) (hk : |k| ≤ 1) : ∫ t, g₁ t * Complex.exp (Complex.I * (t * k : ℝ)) = 1 := exists_g1.choose_spec.1 k hk

theorem g₁_zero (k : ℝ) (hk : 2 ≤ |k|) : ∫ t, g₁ t * Complex.exp (Complex.I * (t * k : ℝ)) = 0 := exists_g1.choose_spec.2 k hk

/-- The mass of `g₁`. -/
noncomputable def m₁ : ℝ := ∫ u, ‖g₁ u‖

theorem m₁_nonneg : 0 ≤ m₁ := integral_nonneg fun _ => norm_nonneg _

section avg
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (V : UGroup X)

theorem av_int (x : X) : Integrable fun u => g₁ u • V.op u x :=
  (g₁.integrable.norm.mul_const ‖x‖).mono' (g₁.continuous.smul (V.cont x)).aestronglyMeasurable (Eventually.of_forall fun u => by rw [norm_smul, V.norm])

/-- The average of the group with the function `g₁`. -/
noncomputable def av : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ u, g₁ u • V.op u x
      map_add' := fun x y => by rw [← integral_add (av_int V x) (av_int V y)]; simp only [map_add, smul_add]
      map_smul' := fun c x => by rw [RingHom.id_apply, ← integral_smul]; simp only [map_smul, smul_comm c] } m₁ fun x => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [m₁, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only; rw [norm_smul, V.norm])

theorem av_apply (x : X) : av V x = ∫ u, g₁ u • V.op u x := rfl

theorem av_norm (x : X) : ‖av V x‖ ≤ m₁ * ‖x‖ := (av V).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ m₁_nonneg _) x

end avg

theorem av_congr {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (V V' : UGroup X) (h : ∀ t, V.op t = V'.op t) : av V = av V' :=
  ContinuousLinearMap.ext fun x => by rw [av_apply, av_apply]; simp only [h]

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The change by the average, from the exponential bounds in both directions. -/
theorem tail_av {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (V : UGroup X) (u v v' : X) (C M : ℝ) (hM : 0 < M) (h : V.ExpAt 1 u v) (h' : V.ExpAt (-1) u v') (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C) :
    ‖u - av (spd V M⁻¹) u‖ ≤ 2 * C * (1 + m₁) * Real.exp (-M) := by
  have hg : Integrable fun t => (M : ℂ) * g₁ (M * t) := (g₁.integrable.comp_mul_left' hM.ne').const_mul _
  have e1 : ∀ k : ℝ, ∫ t, (M : ℂ) * g₁ (M * t) * Complex.exp (Complex.I * (t * k : ℝ)) = ∫ u, g₁ u * Complex.exp (Complex.I * (u * (k / M) : ℝ)) := fun k => by
    have h1 := Measure.integral_comp_mul_left (fun u : ℝ => g₁ u * Complex.exp (Complex.I * (u * (k / M) : ℝ))) M
    rw [abs_of_pos (inv_pos.2 hM)] at h1
    have h3 : ∫ t, (M : ℂ) * g₁ (M * t) * Complex.exp (Complex.I * (t * k : ℝ)) = (M : ℂ) * ∫ t, g₁ (M * t) * Complex.exp (Complex.I * (M * t * (k / M) : ℝ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [mul_assoc]
      congr 4
      field_simp
    rw [h3, h1, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_mul]
  have hexp : ∀ k : ℝ, Integrable fun t => (M : ℂ) * g₁ (M * t) * Complex.exp (Complex.I * (t * k : ℝ)) := fun k => by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun t => ?_)
    rw [norm_mul _ (Complex.exp _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- the bound of the function: `1 + m₁`
  have b1 : ∀ k : ℝ, ‖(∫ t, (M : ℂ) * g₁ (M * t) * Complex.exp (Complex.I * (t * k : ℝ))) - 1‖ ≤ 1 + m₁ := fun k => by
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, add_comm]
    refine add_le_add le_rfl ((norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun u => ?_))))
    simp only
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- the same line without the parentheses, as it stands in `Hilbert/Strip.lean` at the time of writing
  have b2 : ∀ k : ℝ, ‖∫ t, ((M : ℂ) * g₁ (M * t) * Complex.exp (Complex.I * (t * k : ℝ)) - 1)‖ ≤ 1 + m₁ := fun k => by
    have h3 : ¬ Integrable fun t : ℝ => (M : ℂ) * g₁ (M * t) * Complex.exp (Complex.I * (t * k : ℝ)) - 1 := fun h4 => by
      have h5 := (hexp k).sub h4
      have h6 : Integrable fun _ : ℝ => (1 : ℂ) := h5.congr (Eventually.of_forall fun t => by simp)
      rw [integrable_const_iff] at h6
      rcases h6 with h7 | h7
      · exact one_ne_zero h7
      · have := h7.measure_univ_lt_top
        simp at this
    rw [integral_undef h3, norm_zero]
    linarith [m₁_nonneg]
  have h2 := V.expAt_tail 1 C M (1 + m₁) one_pos u v v' h h' hv hv' (fun t => (M : ℂ) * g₁ (M * t)) hg (fun k hk => by
    refine (e1 k).trans (g₁_one _ ?_)
    rw [abs_div, abs_of_pos hM]; exact (div_le_one hM).2 hk) (fun k => by first | exact b1 k | exact b2 k)
  have e2 : (∫ t, ((M : ℂ) * g₁ (M * t)) • V.op t u) = av (spd V M⁻¹) u := by
    have h1 := Measure.integral_comp_mul_left (fun s : ℝ => g₁ s • V.op (M⁻¹ * s) u) M
    rw [abs_of_pos (inv_pos.2 hM)] at h1
    have h3 : (∫ t, ((M : ℂ) * g₁ (M * t)) • V.op t u) = (M : ℂ) • ∫ t, g₁ (M * t) • V.op (M⁻¹ * (M * t)) u := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [← mul_assoc M⁻¹, inv_mul_cancel₀ hM.ne', one_mul, smul_smul]
    rw [h3, h1, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]; rfl
  have h7 : ‖av (spd V M⁻¹) u - u‖ ≤ 2 * C * (1 + m₁) * Real.exp (-(1 * M)) := by rw [← e2]; exact h2
  rw [norm_sub_rev, one_mul] at h7
  exact h7

set_option maxHeartbeats 1600000 in
/-- **A cluster is where its energy is.** -/
theorem centre_av (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (hY : T.m ≤ Y) : ∃ C₁ ≥ 1, ∀ (N : ℕ) (n₁ : ℕ), ∃ C D L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (i : ι) (j : Fin 2) (z : ι → Plane) (ρ ε : ℝ) (x : T.HH ι), Fintype.card ι ≤ n₁ → L ^ (1 / 2 : ℝ) ≤ ρ → ρ ≤ L ^ (2 : ℝ) → 0 ≤ ε → T.Occupied x → EnergiesIn (T.stepH ι) (Set.Iic Y) x → OnReg Em (balls z fun _ => ρ) ε x →
      ‖x - av (spd (elF T z (i, if j = 0 then 3 else 4)) (C₁ * ρ)⁻¹) x‖ ≤ C * (L ^ (-(N : ℝ)) * ‖x‖ + L ^ D * ε) := by
  have hm := T.m_pos
  obtain ⟨K, Cq, cq, d₀, hK, hCq, hcq, hd₀, hp⟩ := loc_power Em hIn hω Y hY
  obtain ⟨c, C', hc, hC', hcen⟩ := lim_centre Em hIn hω (T.m / 2) (by linarith) (by linarith)
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨max 1 (2 * (Real.log K + 1) / c), le_max_left _ _, fun N n₁ => ?_⟩
  set C₁ := max 1 (2 * (Real.log K + 1) / c) with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁c : Real.log K + 1 ≤ C₁ * c / 2 := by
    have h1 : 2 * (Real.log K + 1) / c ≤ C₁ := le_max_right _ _
    rw [div_le_iff₀ hc] at h1; linarith
  set N' : ℝ := N + 1 with hN'
  have hN'1 : 1 ≤ N' := by rw [hN']; linarith [Nat.cast_nonneg (α := ℝ) N]
  set D := (N' + 1) * Real.log K with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨C₂, hC₂, hbd⟩ := pow_exp_bdd (D + 5 + N) (1 / 8) cq (by norm_num) hcq
  have hcG := m₁_nonneg
  have ev1 : ∀ᶠ L : ℝ in atTop, d₀ ≤ L ^ (1 / 4 : ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev2 : ∀ᶠ L : ℝ in atTop, (N' + 1) * Real.log L ≤ L ^ (1 / 4 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).def (c := (N' + 1)⁻¹) (by positivity)
    filter_upwards [h1, eventually_ge_atTop 1] with L h2 hL
    rw [Real.norm_of_nonneg (Real.log_nonneg hL), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨(1 + m₁) * (3 + 9 * Cq * n₁ * C₂), D, max (max L₁ (Real.exp 1)) 1, by positivity, hD0, le_max_right _ _, fun L hL ι _ _ i j z ρ ε x hn₁ hρ hρ2 hε hx hE hreg => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hLe : Real.exp 1 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  obtain ⟨hd, hlog⟩ := hL₁ L (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
  have hl1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have hne : Nonempty ι := ⟨i⟩
  set n := ⌈N' * Real.log L⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_ceil_iff.2 (by positivity)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnl : N' * Real.log L ≤ n := Nat.le_ceil _
  have hnu : (n : ℝ) ≤ (N' + 1) * Real.log L := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ N' * Real.log L by positivity)).le
    linarith
  set d := L ^ (1 / 4 : ℝ) with hdd
  have hd0 : 0 < d := Real.rpow_pos_of_pos hL0 _
  have hdd2 : d * d = L ^ (1 / 2 : ℝ) := by rw [hdd, ← Real.rpow_add hL0]; norm_num
  have hd1 : 1 ≤ d := hd₀.trans hd
  have hnd : n * d ≤ ρ := (mul_le_mul_of_nonneg_right (hnu.trans hlog) hd0.le).trans (hdd2.le.trans hρ)
  have hnρ : (n : ℝ) ≤ ρ := by nlinarith
  have hρ1 : 1 ≤ ρ := hn1'.trans hnρ
  have hρ0 : 0 < ρ := by linarith
  -- the preimage
  obtain ⟨w, hw1, hw2, hw3⟩ := hp ι z ρ d ε x n hρ1 hd hε hx hE hreg
  set εw := K ^ n * (ε + n * (Cq * (1 + ρ + n * d) ^ 2 * Fintype.card ι * Real.exp (-(cq * Real.sqrt d)) * ‖x‖)) with hεw
  have hKn : K ^ n ≤ L ^ D := by
    have h1 : K ^ n = Real.exp (n * Real.log K) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h1, Real.rpow_def_of_pos hL0]
    refine Real.exp_le_exp.2 ?_
    rw [hD]
    calc n * Real.log K ≤ (N' + 1) * Real.log L * Real.log K := mul_le_mul_of_nonneg_right hnu hlK
      _ = _ := by ring
  have hεw' : εw ≤ L ^ D * ε + 9 * Cq * n₁ * C₂ * (L ^ (-(N : ℝ)) * ‖x‖) := by
    have h1 : 1 + ρ + n * d ≤ 3 * L ^ (2 : ℝ) := by
      have : 1 ≤ L ^ (2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith
    have h2 : (n : ℝ) ≤ L := (hnu.trans hlog).trans ((Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (Real.rpow_one L).le)
    have h3 : Real.sqrt d = L ^ (1 / 8 : ℝ) := by rw [Real.sqrt_eq_rpow, hdd, ← Real.rpow_mul hL0.le]; norm_num
    have h4 : (Fintype.card ι : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    have h5 : L ^ D * (L * (Cq * (3 * L ^ (2 : ℝ)) ^ 2 * n₁ * Real.exp (-(cq * L ^ (1 / 8 : ℝ))))) = 9 * Cq * n₁ * (L ^ (D + 5 + N) * Real.exp (-(cq * L ^ (1 / 8 : ℝ)))) * L ^ (-(N : ℝ)) := by
      have h6 : L ^ (D + 5 + N) = L ^ D * L ^ (5 : ℝ) * L ^ (N : ℝ) := by rw [Real.rpow_add hL0, Real.rpow_add hL0]
      have h7 : L ^ (N : ℝ) * L ^ (-(N : ℝ)) = 1 := by rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
      have h8 : L ^ (5 : ℝ) = L ^ (5 : ℕ) := by exact_mod_cast Real.rpow_natCast L 5
      have h9 : L ^ (2 : ℝ) = L ^ (2 : ℕ) := by exact_mod_cast Real.rpow_natCast L 2
      rw [h6, h8, h9]
      calc _ = 9 * Cq * n₁ * (L ^ D * L ^ 5 * Real.exp (-(cq * L ^ (1 / 8 : ℝ)))) * 1 := by ring
        _ = 9 * Cq * n₁ * (L ^ D * L ^ 5 * Real.exp (-(cq * L ^ (1 / 8 : ℝ)))) * (L ^ (N : ℝ) * L ^ (-(N : ℝ))) := by rw [h7]
        _ = _ := by ring
    have h10 := hbd L hL1
    have hLD : 0 < L ^ D := Real.rpow_pos_of_pos hL0 _
    have hLN : 0 < L ^ (-(N : ℝ)) := Real.rpow_pos_of_pos hL0 _
    rw [hεw, h3, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hKn hε) ?_
    calc K ^ n * (n * (Cq * (1 + ρ + n * d) ^ 2 * Fintype.card ι * Real.exp (-(cq * L ^ (1 / 8 : ℝ))) * ‖x‖))
        ≤ L ^ D * (L * (Cq * (3 * L ^ (2 : ℝ)) ^ 2 * n₁ * Real.exp (-(cq * L ^ (1 / 8 : ℝ))) * ‖x‖)) := by gcongr
      _ = L ^ D * (L * (Cq * (3 * L ^ (2 : ℝ)) ^ 2 * n₁ * Real.exp (-(cq * L ^ (1 / 8 : ℝ))))) * ‖x‖ := by ring
      _ = 9 * Cq * n₁ * (L ^ (D + 5 + N) * Real.exp (-(cq * L ^ (1 / 8 : ℝ)))) * L ^ (-(N : ℝ)) * ‖x‖ := by rw [h5]
      _ ≤ 9 * Cq * n₁ * C₂ * L ^ (-(N : ℝ)) * ‖x‖ := by gcongr
      _ = _ := by ring
  have hεw0 : 0 ≤ εw := by rw [hεw]; positivity
  -- the vector in the domain of the exponentials
  set r : ι → ℝ := fun _ => 2 * ρ with hr
  obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (n : ℝ) (by linarith) (balls z r) (bounded_balls z r)
  set f := Em.emb ι w with hf
  set u := Q f with hu
  have hu1 : Em.emb ι u = S.Kheat ω (fun _ => (n : ℝ)) (S.KE ω (balls z r) f) := hQ f
  have hxu : ‖x - u‖ ≤ εw := by
    rw [← (Em.emb ι).norm_map, map_sub, hu1]
    have h1 : Em.emb ι x = S.Kheat ω (fun _ => (n : ℝ)) f := by
      rw [← hw1, stepH_pow n hn1]
      exact Em.emb_heat ι _ w fun _ => Nat.cast_nonneg n
    rw [h1, ← map_sub]
    refine (norm_Kheat_apply_le S _ _).trans ?_
    exact OnReg.mono Em hw3 (balls_mono z (by linarith)) le_rfl
  have hfn : ‖f‖ ≤ K ^ n * ‖x‖ := by rw [hf, (Em.emb ι).norm_map]; exact hw2
  set α₀ := c * n / (2 * ρ) with hα₀
  have hα₀0 : 0 < α₀ := by positivity
  set E := elF T z (i, if j = 0 then 3 else 4) with hEdef
  have hcond : ∀ s : ℝ, |s| = α₀ → ∀ l : ι, 1 ≤ r l ∧ (n : ℝ) ≤ r l ∧ |(Pi.single i s : ι → ℝ) l| ≤ c * n / r l := fun s hs l => by
    refine ⟨by simp only [hr]; linarith, by simp only [hr]; linarith, ?_⟩
    by_cases hl : l = i
    · subst hl; rw [Pi.single_eq_same, hs]
    · rw [Pi.single_eq_of_ne hl, abs_zero]; positivity
  have hop : ∀ s τ : ℝ, (spd E s).op τ = T.boostH j z fun l => τ * (Pi.single i s : ι → ℝ) l := fun s τ => by
    change E.op (s * τ) = _
    rw [hEdef, elF_boost]
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl; rw [Pi.single_eq_same, Pi.single_eq_same, mul_comm]
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, mul_zero]
  obtain ⟨v, hv1, hv2, -⟩ := hcen ι z r (Pi.single i α₀) n j (spd E α₀) f u (by linarith) (hcond α₀ (abs_of_pos hα₀0)) (hop α₀) hu1
  obtain ⟨v', hv1', hv2', -⟩ := hcen ι z r (Pi.single i (-α₀)) n j (spd E (-α₀)) f u (by linarith) (hcond (-α₀) (by rw [abs_neg, abs_of_pos hα₀0])) (hop (-α₀)) hu1
  have hv3 : (spd E α₀).ExpAt (-1) u v' := expAt_neg (fun τ => by change E.op (-α₀ * τ) = E.op (α₀ * -τ); congr 1; ring) hv1'
  set M := C₁ * ρ * α₀ with hM
  have hMeq : M = C₁ * c / 2 * n := by rw [hM, hα₀]; field_simp
  have hM0 : 0 < M := by positivity
  have h1 := tail_av (spd E α₀) u v v' (K ^ n * ‖x‖) M hM0 hv1 hv3 (hv2.trans hfn) (hv2'.trans hfn)
  have h2 : av (spd (spd E α₀) M⁻¹) = av (spd E (C₁ * ρ)⁻¹) := av_congr _ _ (fun t => by
    change E.op (α₀ * (M⁻¹ * t)) = E.op ((C₁ * ρ)⁻¹ * t)
    congr 1
    rw [hM]; field_simp)
  rw [h2] at h1
  have h3 : K ^ n * Real.exp (-M) ≤ L ^ (-(N : ℝ)) := by
    have h4 : K ^ n = Real.exp (n * Real.log K) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h4, ← Real.exp_add, Real.rpow_def_of_pos hL0]
    refine Real.exp_le_exp.2 ?_
    rw [hMeq]
    have h5 : (Real.log K + 1) * n ≤ C₁ * c / 2 * n := mul_le_mul_of_nonneg_right hC₁c (by linarith)
    have h6 : Real.log L * N ≤ n := by
      refine le_trans ?_ hnl
      rw [hN']; nlinarith
    linarith
  set Sm := av (spd E (C₁ * ρ)⁻¹) with hSm
  have h7 : x - Sm x = (x - u) + (u - Sm u) - Sm (x - u) := by rw [map_sub]; abel
  have h8 : ‖Sm (x - u)‖ ≤ m₁ * εw := (av_norm _ _).trans (mul_le_mul_of_nonneg_left hxu hcG)
  have h9 : 2 * (K ^ n * ‖x‖) * (1 + m₁) * Real.exp (-M) ≤ 2 * (1 + m₁) * (L ^ (-(N : ℝ)) * ‖x‖) := by
    calc _ = 2 * (1 + m₁) * ((K ^ n * Real.exp (-M)) * ‖x‖) := by ring
      _ ≤ _ := by gcongr
  have h10 : 0 ≤ L ^ (-(N : ℝ)) * ‖x‖ := by positivity
  have h11 : 0 ≤ L ^ D * ε := by positivity
  rw [h7]
  calc _ ≤ ‖x - u‖ + ‖u - Sm u‖ + ‖Sm (x - u)‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ εw + 2 * (1 + m₁) * (L ^ (-(N : ℝ)) * ‖x‖) + m₁ * εw := add_le_add (add_le_add hxu (h1.trans h9)) h8
    _ = (1 + m₁) * (εw + 2 * (L ^ (-(N : ℝ)) * ‖x‖)) := by ring
    _ ≤ (1 + m₁) * ((L ^ D * ε + 9 * Cq * n₁ * C₂ * (L ^ (-(N : ℝ)) * ‖x‖)) + 2 * (L ^ (-(N : ℝ)) * ‖x‖)) := by gcongr
    _ ≤ (1 + m₁) * ((3 + 9 * Cq * n₁ * C₂) * (L ^ (-(N : ℝ)) * ‖x‖ + L ^ D * ε)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h12 : 0 ≤ 9 * Cq * n₁ * C₂ := by positivity
      nlinarith [mul_nonneg h12 h11]
    _ = _ := by ring

end

end IsingCompleteness.Van
