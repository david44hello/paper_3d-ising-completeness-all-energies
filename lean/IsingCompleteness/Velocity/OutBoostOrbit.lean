-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutBoostSmear

/-!
# The orbit of the boosts consists of localized states at late times (Lemma 5.11)

`orbit_one`: every vector of bounded energy is close to ONE vector `x'` such that `e^{-itH} e^{iηK} x'` is, for all `|η| ≤ 1` and all late times `t`, a localized state on the ball of radius `2 t^{1+δ}`, up to `t^{-2}`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-- Stretched exponentials beat powers. -/
lemma exp_beats {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (N : ℕ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop, K * (t ^ N * Real.exp (-(c * t ^ κ))) ≤ ε := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop hc (-((N : ℝ) / κ))).comp_tendsto (tendsto_rpow_atTop hκ)
  have h2 := h1.bound (c := ε / (|K| + 1)) (by positivity)
  filter_upwards [h2, eventually_gt_atTop 0] with t ht h0
  simp only [Function.comp] at ht
  have h3 : κ * -((N : ℝ) / κ) = -(N : ℝ) := by field_simp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), ← Real.rpow_mul h0.le, h3, Real.rpow_neg h0.le, Real.rpow_natCast, neg_mul] at ht
  have h5 : 0 < t ^ N := by positivity
  have h4 : t ^ N * Real.exp (-(c * t ^ κ)) ≤ ε / (|K| + 1) := by
    calc t ^ N * Real.exp (-(c * t ^ κ)) ≤ t ^ N * (ε / (|K| + 1) * (t ^ N)⁻¹) := mul_le_mul_of_nonneg_left ht h5.le
      _ = _ := by field_simp
  calc K * (t ^ N * Real.exp (-(c * t ^ κ))) ≤ |K| * (t ^ N * Real.exp (-(c * t ^ κ))) := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul (by linarith) h4 (by positivity) (by positivity)
    _ = ε := by field_simp

lemma boostMap_le (j : Fin 2) {η : ℝ} (hη : |η| ≤ 1) (a : Vec3) : ‖boostMap j η a‖ ≤ 3 * ‖a‖ := by
  have h1 : ‖a.1‖ ≤ ‖a‖ := norm_fst_le a
  have h2 : ‖a.2.1‖ ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
  have h3 : ‖a.2.2‖ ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have e3 : Real.exp |η| ≤ 3 := (Real.exp_le_exp.2 hη).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have a3 : |Real.sinh η| + |Real.cosh η| ≤ 3 := by
    rw [Real.abs_sinh, abs_of_pos (Real.cosh_pos η), ← Real.cosh_abs η, Real.sinh_add_cosh]; exact e3
  have hcosh : |Real.cosh η| ≤ 3 := by linarith [abs_nonneg (Real.sinh η)]
  have h0 := norm_nonneg a
  have hcs : 1 ≤ |Real.cosh η| := by rw [abs_of_pos (Real.cosh_pos η)]; exact Real.one_le_cosh η
  have key : ∀ x y : ℝ, ‖x‖ ≤ ‖a‖ → ‖y‖ ≤ ‖a‖ → ‖Real.cosh η * x + Real.sinh η * y‖ ≤ 3 * ‖a‖ := fun x y hx hy => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cosh η), Real.norm_eq_abs (Real.sinh η)]
    calc |Real.cosh η| * ‖x‖ + |Real.sinh η| * ‖y‖ ≤ |Real.cosh η| * ‖a‖ + |Real.sinh η| * ‖a‖ := by gcongr
      _ = (|Real.sinh η| + |Real.cosh η|) * ‖a‖ := by ring
      _ ≤ 3 * ‖a‖ := by gcongr
  have key' : ∀ x y : ℝ, ‖x‖ ≤ ‖a‖ → ‖y‖ ≤ ‖a‖ → ‖Real.sinh η * x + Real.cosh η * y‖ ≤ 3 * ‖a‖ := fun x y hx hy => by rw [add_comm]; exact key y x hy hx
  have htriv : ∀ x : ℝ, ‖x‖ ≤ ‖a‖ → ‖x‖ ≤ 3 * ‖a‖ := fun x hx => by linarith
  unfold boostMap
  split_ifs
  · exact max_le (key _ _ h1 h3) (max_le (htriv _ h2) (key' _ _ h1 h3))
  · exact max_le (htriv _ h1) (max_le (key _ _ h2 h3) (key' _ _ h2 h3))

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

set_option maxHeartbeats 1600000 in
/-- **The tails of the orbit** decrease faster than `t^{-2}`, uniformly in the rapidity. -/
lemma orbit_tail (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a₀ b₀ : ℝ} (ha : 0 < a₀) (hab : a₀ < b₀) (hΛ : 1 ≤ Λ) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a₀ b₀) {G : Vec3 → ℂ} (hG : HR.RD G)
    {s₁ r₁ : ℝ} (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1) (hr₁ : 1 ≤ r₁) {f : S.KK ω Unit} {w : T.H} (hw : Fib.inj Em w = S.Kheat ω (fun _ => s₁) (S.KE ω (disc r₁) f)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (j : Fin 2) (η : ℝ), |η| ≤ 1 → tl Em (t ^ (1 + δ)) (funOf F (T.heat 1) (T.heat 1 (T.U (0, 0, -t) (T.boost j η (smear G w))))) ≤ ε * (t ^ 2)⁻¹ := by
  obtain ⟨C₁, c₁, D₁, hC₁, hc₁, hD₁, hprop⟩ := prop_tail Em hIn hω ha hab hΛ hF
  obtain ⟨C₄, c₄, hC₄, hc₄, hboost⟩ := boost_tail Em hIn hω hr₁ one_pos hs₁ hs₁1
  set Φ : T.H →L[ℂ] T.H := (funOf F (T.heat 1)).comp (T.heat 1) with hΦ
  have hΦa : ∀ v, funOf F (T.heat 1) (T.heat 1 v) = Φ v := fun v => rfl
  set M₂ := ‖Φ‖ with hM₂
  have hM₂0 : 0 ≤ M₂ := norm_nonneg _
  set N₀ := ‖f‖ with hN₀
  have hN₀0 : 0 ≤ N₀ := norm_nonneg _
  have hwn : ‖w‖ ≤ N₀ := by
    rw [← (Fib.inj Em).norm_map, hw]
    exact (LimB.norm_Kheat_apply_le S _ _).trans (LimB.norm_KE_apply_le S _ _)
  -- the weight
  have hi₀ : Integrable fun a => ‖G a‖ := hG.integrable.norm
  have hi₃ : Integrable fun a : Vec3 => ‖a‖ ^ 3 * ‖G a‖ := by
    have h1 := (hG.integrable_smul (v := fun a => ((‖a‖ ^ 3 : ℝ) : ℂ)) (by fun_prop) 1 3 (fun a => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3)).norm
    refine h1.congr (Eventually.of_forall fun a => ?_)
    simp only [norm_smul, Complex.norm_real, norm_pow, norm_norm]
    ring
  set I₀ := ∫ a, ‖G a‖ with hI₀
  set I₃ := ∫ a : Vec3, ‖a‖ ^ 3 * ‖G a‖ with hI₃
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun _ => norm_nonneg _
  have hI₃0 : 0 ≤ I₃ := integral_nonneg fun _ => by positivity
  set K₆ := (r₁ + 1) + 2 * D₁ * (2 + r₁) + D₁ + 5 + 2 * (6 + r₁) with hK₆
  -- the conditions for the time
  have ev1 := exp_beats hc₄ one_pos 2 (I₀ * C₁ * C₄ * N₀) (show (0 : ℝ) < ε / 4 by positivity)
  have ev2 := exp_beats hc₁ (show (0 : ℝ) < 1 / 2 by norm_num) 6 (4 * I₀ * C₁ * N₀) (show (0 : ℝ) < ε / 4 by positivity)
  have ev3 := exp_beats (show 0 < c₁ / 10 by positivity) hδ 2 (I₀ * C₁ * N₀) (show (0 : ℝ) < ε / 4 by positivity)
  filter_upwards [ev1, ev2, ev3, eventually_ge_atTop 1, eventually_ge_atTop D₁, (tendsto_rpow_atTop hδ).eventually_ge_atTop K₆, eventually_ge_atTop (4 * (M₂ * N₀ * I₃) / ε)] with t e1 e2 e3 ht1 htD htδ e4
  intro j η hη
  have ht0 : 0 < t := by linarith
  set R := t ^ (1 + δ) with hR
  have hRt : R = t * t ^ δ := by rw [hR, Real.rpow_add ht0, Real.rpow_one]
  have hRK : K₆ * t ≤ R := by rw [hRt, mul_comm]; exact mul_le_mul_of_nonneg_left htδ ht0.le
  have hR2 : R ≤ t ^ 2 := by
    rw [hR, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith)
  set ς := r₁ + t with hς
  set r' := R - 4 * t - 1 with hr'
  set v := T.boost j η w with hv
  have hvn : ‖v‖ ≤ N₀ := by rw [hv, T.boost_norm]; exact hwn
  have hr₁t : r₁ ≤ r₁ * t := le_mul_of_one_le_right (by linarith) ht1
  have hD₁t : D₁ ≤ D₁ * t := le_mul_of_one_le_right hD₁.le ht1
  have hD₁r : D₁ * r₁ ≤ D₁ * r₁ * t := le_mul_of_one_le_right (by positivity) ht1
  have hK₆t : K₆ * t = (r₁ * t + t) + (4 * (D₁ * t) + 2 * (D₁ * r₁ * t)) + D₁ * t + 5 * t + (12 * t + 2 * (r₁ * t)) := by rw [hK₆]; ring
  have p1 : 0 < r₁ * t := by positivity
  have p2 : 0 < D₁ * t := by positivity
  have p3 : 0 < D₁ * r₁ * t := by positivity
  have hcond : ς + D₁ * Real.log ((1 + ς) * 2) + D₁ ≤ r' := by
    have h1 : Real.log ((1 + ς) * 2) ≤ (1 + ς) * 2 := Real.log_le_self (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hD₁.le
    have h3 : D₁ * ((1 + ς) * 2) = 2 * D₁ + 2 * (D₁ * r₁) + 2 * (D₁ * t) := by rw [hς]; ring
    rw [h3] at h2
    rw [hr', hς] at *
    linarith
  have hgap : R / 2 ≤ r' - ς := by rw [hr', hς]; linarith
  have hr'0 : 0 ≤ r' := by
    have h0 : 0 ≤ ς := by positivity
    have : 0 ≤ R := by positivity
    linarith
  set X₁ := Real.exp (-(c₄ * t)) with hX₁
  set X₂ := Real.exp (-(c₁ * Real.sqrt t)) with hX₂
  set X₃ := Real.exp (-(c₁ / 10 * t ^ δ)) with hX₃
  set E := C₁ * (C₄ * X₁ * N₀) + C₁ * (1 + R) ^ 2 * X₂ * N₀ + C₁ * X₃ * N₀ with hE
  have hE0 : 0 ≤ E := by positivity
  -- the bound at every point
  have hpt : ∀ a : Vec3, tl Em R (Φ (T.U ((0, 0, -t) + boostMap j η a) v)) ≤ E + M₂ * N₀ / t ^ 3 * ‖a‖ ^ 3 := by
    intro a
    have hpos : 0 ≤ M₂ * N₀ / t ^ 3 * ‖a‖ ^ 3 := by positivity
    rcases le_or_gt ‖a‖ t with hat | hat
    · refine le_trans ?_ (le_add_of_nonneg_right hpos)
      set q := boostMap j η a with hq
      have hqn : ‖q‖ ≤ 3 * t := (boostMap_le j hη a).trans (by linarith)
      have q1 : ‖q.1‖ ≤ 3 * t := (norm_fst_le q).trans hqn
      have q2 : ‖q.2.1‖ ≤ 3 * t := ((norm_fst_le q.2).trans (norm_snd_le q)).trans hqn
      have q3 : ‖q.2.2‖ ≤ 3 * t := ((norm_snd_le q.2).trans (norm_snd_le q)).trans hqn
      have h1 : Φ (T.U ((0, 0, -t) + q) v) = T.U (q.1, q.2.1, 0) (Φ (T.U (0, 0, -t + q.2.2) v)) := by
        have e5 : ((0, 0, -t) + q : Vec3) = (q.1, q.2.1, 0) + (0, 0, -t + q.2.2) := by
          ext <;> simp
        rw [e5, T.U_add, ← hΦa, heat_U, funOf_U]; rfl
      have h2 := tl_move Em hIn.lattice hω (q.1, q.2.1) (ρ := r' + t) (d := 3 * t + 1) (by
        have : ‖((q.1, q.2.1) : Plane)‖ ≤ 3 * t := max_le q1 q2
        linarith) (Φ (T.U (0, 0, -t + q.2.2) v))
      have e6 : r' + t + (3 * t + 1) = R := by rw [hr']; ring
      rw [e6] at h2
      rw [h1]
      refine h2.trans ?_
      have h3 := hprop v ς r' t (-t + q.2.2) (by rw [hς]; linarith) hcond htD
      refine h3.trans ?_
      have h4 : tl Em ς v ≤ C₄ * X₁ * N₀ := hboost f w hw j η hη t ht0.le
      have h5 : (1 + r') ^ 2 ≤ (1 + R) ^ 2 := pow_le_pow_left₀ (by linarith) (by rw [hr']; linarith) 2
      have h6 : Real.exp (-(c₁ * (r' - ς) / (1 + |-t + q.2.2|))) ≤ X₃ := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have h7 : 1 + |-t + q.2.2| ≤ 5 * t := by
          have := abs_add_le (-t) q.2.2
          rw [abs_neg, abs_of_pos ht0] at this
          rw [Real.norm_eq_abs] at q3
          linarith
        rw [le_div_iff₀ (by positivity)]
        have h8 : 0 ≤ c₁ / 10 * t ^ δ := by positivity
        calc c₁ / 10 * t ^ δ * (1 + |-t + q.2.2|) ≤ c₁ / 10 * t ^ δ * (5 * t) := mul_le_mul_of_nonneg_left h7 h8
          _ = c₁ * (R / 2) := by rw [hRt]; ring
          _ ≤ c₁ * (r' - ς) := mul_le_mul_of_nonneg_left hgap hc₁.le
      have h9 : 0 ≤ X₂ := (Real.exp_pos _).le
      rw [hE]
      gcongr
    · refine (tl_le Em _ _).trans ((Φ.le_opNorm _).trans ?_)
      rw [T.U_norm]
      have h1 : 1 ≤ ‖a‖ ^ 3 / t ^ 3 := by rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ ht0.le hat.le 3
      calc M₂ * ‖v‖ ≤ M₂ * N₀ := mul_le_mul_of_nonneg_left hvn hM₂0
        _ ≤ M₂ * N₀ * (‖a‖ ^ 3 / t ^ 3) := le_mul_of_one_le_right (by positivity) h1
        _ = M₂ * N₀ / t ^ 3 * ‖a‖ ^ 3 := by ring
        _ ≤ _ := le_add_of_nonneg_left hE0
  -- the integral
  let L : T.H →L[ℂ] S.KK ω Unit := ((ContinuousLinearMap.id ℂ (S.KK ω Unit) - S.KE ω (disc R)).comp (Fib.inj Em).toContinuousLinearMap).comp Φ
  have hL : ∀ u, ‖L u‖ = tl Em R (Φ u) := fun u => rfl
  have h1 : tl Em R (Φ (T.U (0, 0, -t) (T.boost j η (smear G w)))) ≤ E * I₀ + M₂ * N₀ / t ^ 3 * I₃ := by
    rw [← hL, clm_boost_smear L hG w j η (0, 0, -t)]
    have hint : Integrable fun a : Vec3 => E * ‖G a‖ + M₂ * N₀ / t ^ 3 * (‖a‖ ^ 3 * ‖G a‖) := (hi₀.const_mul E).add (hi₃.const_mul _)
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun a => ?_)).trans (le_of_eq ?_)
    · rw [norm_smul, hL]
      calc ‖G a‖ * tl Em R (Φ (T.U ((0, 0, -t) + boostMap j η a) v)) ≤ ‖G a‖ * (E + M₂ * N₀ / t ^ 3 * ‖a‖ ^ 3) := mul_le_mul_of_nonneg_left (hpt a) (norm_nonneg _)
        _ = _ := by ring
    · rw [integral_add (hi₀.const_mul E) (hi₃.const_mul _), integral_const_mul, integral_const_mul]
  refine h1.trans ?_
  -- the sizes of the four terms
  have ht2 : 0 < t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ ht2]
  have b1 : I₀ * C₁ * C₄ * N₀ * (t ^ 2 * X₁) ≤ ε / 4 := by rw [Real.rpow_one] at e1; exact e1
  have b2 : 4 * I₀ * C₁ * N₀ * (t ^ 6 * X₂) ≤ ε / 4 := by rw [hX₂, Real.sqrt_eq_rpow]; exact e2
  have b3 : I₀ * C₁ * N₀ * (t ^ 2 * X₃) ≤ ε / 4 := e3
  have b4 : M₂ * N₀ / t ^ 3 * I₃ * t ^ 2 ≤ ε / 4 := by
    have h2 : M₂ * N₀ / t ^ 3 * I₃ * t ^ 2 = M₂ * N₀ * I₃ / t := by field_simp
    rw [h2, div_le_iff₀ ht0]
    rw [div_le_iff₀ hε] at e4
    linarith
  have b5 : I₀ * C₁ * N₀ * ((1 + R) ^ 2 * X₂) * t ^ 2 ≤ 4 * I₀ * C₁ * N₀ * (t ^ 6 * X₂) := by
    have h2 : (1 + R) ^ 2 ≤ (2 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h3 : 0 ≤ X₂ := (Real.exp_pos _).le
    calc I₀ * C₁ * N₀ * ((1 + R) ^ 2 * X₂) * t ^ 2 ≤ I₀ * C₁ * N₀ * ((2 * t ^ 2) ^ 2 * X₂) * t ^ 2 := by gcongr
      _ = _ := by ring
  have h5 : (E * I₀ + M₂ * N₀ / t ^ 3 * I₃) * t ^ 2 = I₀ * C₁ * C₄ * N₀ * (t ^ 2 * X₁) + I₀ * C₁ * N₀ * ((1 + R) ^ 2 * X₂) * t ^ 2 + I₀ * C₁ * N₀ * (t ^ 2 * X₃) + M₂ * N₀ / t ^ 3 * I₃ * t ^ 2 := by
    rw [hE]; ring
  rw [h5]
  linarith

/-- **One vector whose whole orbit under the boosts is localized at late times.** -/
theorem orbit_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {y : ℝ} (hy : T.m ≤ y) : ∃ Y : ℝ, ∀ x : T.H, Fib.Cut T y x → ∀ ε > 0, ∃ x' : T.H, Fib.Cut T (2 * y) x' ∧ ‖x - x'‖ ≤ ε ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ t : ℝ in atTop, ∀ (j : Fin 2) (η : ℝ), |η| ≤ 1 → ∃ z : T.H, Fib.Cut T Y z ∧ ‖z‖ ≤ q ∧ ‖T.U (0, 0, -t) (T.boost j η x') - z‖ ≤ (t ^ 2)⁻¹ ∧
      tl Em (2 * t ^ (1 + δ)) z ≤ q * Real.exp (-(1 * t ^ (1 / 20 : ℝ))) := by
  have hm := T.m_pos
  obtain ⟨Λ, b, F, hΛ, hmb, hF, hF1⟩ := Fib.exists_exp_cutoff (m := T.m) (y := 6 * y) hm
  have ha : 0 < T.m / 2 := half_pos hm
  have hFo := Fib.gevrey_ofEnergy hF
  obtain ⟨C₂, c₂, D₂, hC₂, hc₂, hD₂, hcut⟩ := cut_tail Em hIn hω ha hmb hΛ hF
  obtain ⟨C₅, hC₅, hhalf⟩ := Fib.pow_mul_exp_half 2 hc₂
  obtain ⟨f, hf1, hf2, hf0, hf3, hf4⟩ := exists_cutfun hm hy
  obtain ⟨G, c₀, hc₀, -, hG⟩ := HR.exists_packet f hf1 hf2
  have hRD : HR.RD (G : Vec3 → ℂ) := HR.RD.of_schwartz G
  set M₁ := ‖funOf F (T.heat 1)‖ with hM₁
  have hM₁0 : 0 ≤ M₁ := norm_nonneg _
  refine ⟨b, fun x hx ε hε => ?_⟩
  set I₀ := ∫ a, ‖G a‖ with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨s₁, r₁, w, hs₁, hs₁1, hr₁, hw, hxw⟩ := exists_near Em hIn hω x (show 0 < ε / (‖c₀⁻¹‖ * I₀ + 1) by positivity)
  have hfix : smear G x = c₀ • x := smear_fix hRD x (by
    filter_upwards [cut_norm hx] with k hk
    rw [hG, hf3 k hk.1 hk.2, mul_one])
  have hmeas : MeasurableSet {k : Vec3 | 2 * y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  set x' := c₀⁻¹ • smear G w with hx'
  have hcutx : Fib.Cut T (2 * y) x' := by
    refine ⟨?_, HR.spec_eq_zero T hmeas ?_⟩
    · rw [hx', inner_smul_right, smear_vac hRD w (by rw [hG, hf0, mul_zero]), mul_zero]
    · rw [hx', map_smul, HR.E_eq_zero T hmeas (smear_spec hRD w hmeas fun k hk => ?_), smul_zero]
      have h1 : 2 * y ≤ ‖k‖ := (show 2 * y < k.2.2 from hk).le.trans ((le_abs_self _).trans ((norm_snd_le k.2).trans (norm_snd_le k)))
      rw [hG, hf4 k h1, mul_zero]
  refine ⟨x', hcutx, ?_, fun δ hδ hδ1 => ?_⟩
  · have h1 : x - x' = c₀⁻¹ • smear G (x - w) := by rw [smear_sub hRD, hfix, smul_sub, inv_smul_smul₀ hc₀]
    rw [h1, norm_smul]
    calc ‖c₀⁻¹‖ * ‖smear G (x - w)‖ ≤ ‖c₀⁻¹‖ * (I₀ * (ε / (‖c₀⁻¹‖ * I₀ + 1))) := by
          refine mul_le_mul_of_nonneg_left ((norm_smear_le _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hxw hI₀0
      _ = ‖c₀⁻¹‖ * I₀ * ε / (‖c₀⁻¹‖ * I₀ + 1) := by ring
      _ ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg (norm_nonneg c₀⁻¹) hI₀0]
  -- the orbit at late times
  refine ⟨9 * C₂ * C₅ * ‖x'‖ + M₁ * ‖x'‖, by positivity, ?_⟩
  have hε' : 0 < 1 / (M₁ * ‖c₀⁻¹‖ + 1) := by positivity
  filter_upwards [orbit_tail Em hIn hω ha hmb hΛ hF hRD hs₁ hs₁1 hr₁ hw hδ hδ1 hε', eventually_ge_atTop 1, (tendsto_rpow_atTop hδ).eventually_ge_atTop 2, eventually_ge_atTop D₂,
    (tendsto_rpow_atTop (y := (9 / 20 : ℝ)) (by norm_num)).eventually_ge_atTop (2 / c₂)] with t htail ht1 htδ htD ht9 j η hη
  have ht0 : 0 < t := by linarith
  set R := t ^ (1 + δ) with hR
  have hRt : R = t * t ^ δ := by rw [hR, Real.rpow_add ht0, Real.rpow_one]
  have hR2 : t ≤ R / 2 := by rw [hRt]; nlinarith
  have hR0 : 0 ≤ R := by positivity
  set z := T.U (0, 0, -t) (T.boost j η x') with hz
  have hzn : ‖z‖ = ‖x'‖ := by rw [hz, T.U_norm, T.boost_norm]
  have hzc : Fib.Cut T (6 * y) z := by
    have h1 := cut_U (cut_boost hcutx j hη) (0, 0, -t)
    have h2 : 3 * (2 * y) = 6 * y := by ring
    rwa [h2] at h1
  have hΦz : funOf F (T.heat 1) (T.heat 1 z) = z := funOf_heat hFo hF1 hzc
  have hzt : tl Em R z ≤ ‖c₀⁻¹‖ * (1 / (M₁ * ‖c₀⁻¹‖ + 1) * (t ^ 2)⁻¹) := by
    have h1 : z = c₀⁻¹ • funOf F (T.heat 1) (T.heat 1 (T.U (0, 0, -t) (T.boost j η (smear G w)))) := by
      conv_lhs => rw [← hΦz, hz, hx']
      simp only [map_smul]
    rw [h1, tl_smul]
    exact mul_le_mul_of_nonneg_left (htail j η hη) (norm_nonneg _)
  obtain ⟨u, hu⟩ := exists_ball_vec Em hIn hω 1 R one_pos (Fib.inj Em z)
  have hun : ‖u‖ ≤ ‖x'‖ := by
    rw [← (Fib.inj Em).norm_map, hu, ← hzn, ← (Fib.inj Em).norm_map z]
    exact (LimB.norm_Kheat_apply_le S _ _).trans (LimB.norm_KE_apply_le S _ _)
  have hpos1 : 0 ≤ 9 * C₂ * C₅ * ‖x'‖ := by positivity
  have hpos2 : 0 ≤ M₁ * ‖x'‖ := by positivity
  refine ⟨funOf F (T.heat 1) u, cut_funOf ha hF u, ?_, ?_, ?_⟩
  · have h1 : ‖funOf F (T.heat 1) u‖ ≤ M₁ * ‖x'‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hun hM₁0)
    linarith
  · have h1 : z - funOf F (T.heat 1) u = funOf F (T.heat 1) (T.heat 1 z - u) := by rw [map_sub, hΦz]
    have h2 : ‖T.heat 1 z - u‖ ≤ tl Em R z := by
      rw [← (Fib.inj Em).norm_map, map_sub, Fib.inj_heat, hu]
      change ‖S.Kheat ω (fun _ => 1) (Fib.inj Em z) - S.Kheat ω (fun _ => 1) (S.KE ω (disc R) (Fib.inj Em z))‖ ≤ _
      rw [← map_sub]
      exact LimB.norm_Kheat_apply_le S _ _
    rw [h1]
    have h3 : 0 < (t ^ 2)⁻¹ := by positivity
    calc ‖funOf F (T.heat 1) (T.heat 1 z - u)‖ ≤ M₁ * (‖c₀⁻¹‖ * (1 / (M₁ * ‖c₀⁻¹‖ + 1) * (t ^ 2)⁻¹)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (h2.trans hzt) hM₁0)
      _ = M₁ * ‖c₀⁻¹‖ / (M₁ * ‖c₀⁻¹‖ + 1) * (t ^ 2)⁻¹ := by ring
      _ ≤ 1 * (t ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ h3.le
          rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  · have h1 := hcut (Fib.inj Em z) u R (R / 2) hR0 (htD.trans hR2) hu
    have h2 : R + 2 * (R / 2) = 2 * R := by ring
    rw [h2, (Fib.inj Em).norm_map, hzn] at h1
    refine h1.trans ?_
    have h3 : (1 + R + R / 2) ^ 2 ≤ 9 * (1 + R / 2) ^ 2 := by
      have : (1 + R + R / 2) ^ 2 ≤ (3 * (1 + R / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc _ ≤ _ := this
        _ = _ := by ring
    have h4 := hhalf (R / 2) (by positivity)
    have h5 : Real.exp (-(c₂ / 2 * Real.sqrt (R / 2))) ≤ Real.exp (-(1 * t ^ (1 / 20 : ℝ))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h6 : t ^ (1 / 20 : ℝ) * t ^ (9 / 20 : ℝ) = Real.sqrt t := by rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
      have h7 : Real.sqrt t ≤ Real.sqrt (R / 2) := Real.sqrt_le_sqrt hR2
      rw [div_le_iff₀ hc₂] at ht9
      have h8 : 0 ≤ t ^ (1 / 20 : ℝ) := by positivity
      calc 1 * t ^ (1 / 20 : ℝ) ≤ c₂ / 2 * (t ^ (1 / 20 : ℝ) * t ^ (9 / 20 : ℝ)) := by nlinarith
        _ = c₂ / 2 * Real.sqrt t := by rw [h6]
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    set X := Real.exp (-(1 * t ^ (1 / 20 : ℝ))) with hX
    have hX0 : 0 < X := Real.exp_pos _
    calc C₂ * (1 + R + R / 2) ^ 2 * Real.exp (-(c₂ * Real.sqrt (R / 2))) * ‖x'‖
        ≤ C₂ * (9 * (1 + R / 2) ^ 2) * Real.exp (-(c₂ * Real.sqrt (R / 2))) * ‖x'‖ := by gcongr
      _ = 9 * C₂ * ((1 + R / 2) ^ 2 * Real.exp (-(c₂ * Real.sqrt (R / 2)))) * ‖x'‖ := by ring
      _ ≤ 9 * C₂ * (C₅ * X) * ‖x'‖ := by
          have := h4.trans (mul_le_mul_of_nonneg_left h5 hC₅.le)
          gcongr
      _ = 9 * C₂ * C₅ * ‖x'‖ * X := by ring
      _ ≤ (9 * C₂ * C₅ * ‖x'‖ + M₁ * ‖x'‖) * X := mul_le_mul_of_nonneg_right (by linarith) hX0.le

end

end IsingCompleteness.VelMain.OutBoost
