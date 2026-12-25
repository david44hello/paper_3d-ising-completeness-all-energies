-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsPot

/-!
# Convergence on controlled vectors

If the derivative of `Γ` along the motion is bounded by `der f`, the vectors `e^{itH} Op_t(Γ) e^{-itH} u` converge for every controlled vector `u` (`conv_ctrl`). A symbol whose square is bounded by `der f` gives vectors that tend to zero
(`van_ctrl`).
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-- Values that change by at most the increments of a convergent function have a limit. -/
theorem small_of_tele {x p : ℝ → ℝ} {s C C' L : ℝ} (hs : 1 ≤ s) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hp : Tendsto p atTop (nhds L)) (h : ∀ t₁ ≥ s, ∀ t ≥ t₁, ∃ N : ℕ, t₁ + N ≤ t ∧ t ≤ t₁ + N + 1 ∧ |x t - x t₁| ≤ C * (p (t₁ + N) - p t₁) + C' / t₁) :
    ∀ ε > 0, ∃ T ≥ s, ∀ t₁ ≥ T, ∀ t ≥ t₁, |x t - x t₁| ≤ ε := by
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hp (ε / (4 * (C + 1))) (by positivity)
  refine ⟨max s (max T (2 * C' / ε)), le_max_left _ _, fun t₁ ht₁ t ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht₁
  obtain ⟨N, -, -, h1⟩ := h t₁ ht₁.1 t ht
  have h2 := hT t₁ ht₁.2.1
  have h3 := hT (t₁ + N) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [Real.dist_eq] at h2 h3
  have h4 : p (t₁ + N) - p t₁ ≤ ε / (2 * (C + 1)) := by
    have : ε / (2 * (C + 1)) = ε / (4 * (C + 1)) + ε / (4 * (C + 1)) := by field_simp; ring
    rw [this]
    linarith [(abs_lt.1 h2).1, (abs_lt.1 h3).2]
  have h5 : C * (p (t₁ + N) - p t₁) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h4 hC).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have ht0 : 0 < t₁ := by linarith
  have h6 : C' / t₁ ≤ ε / 2 := by
    have := ht₁.2.2
    rw [div_le_iff₀ hε] at this
    rw [div_le_div_iff₀ ht0 two_pos]
    linarith
  linarith

section
variable {P : CalcParam} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The derivative of `Γ* Γ` along the motion. -/
theorem derS_square {Γ : Sym (Idx.single ι) (Idx.single κ)} (hΓ : VS P Γ) {f : ∀ n, (Fin n → Pt) → ℝ} {C₀ : ℝ} (hb : ∀ n o t, ∀ l ∈ RS P n, ‖derS Γ () () n o t l‖ ≤ C₀ * der (f n) l) (hf : Obs P f) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n o t, ∀ l ∈ RS P n, ‖derS (Γ.adj.comp Γ) () () n o t l‖ ≤ C * der (f n) l := by
  obtain ⟨K, E, hsb⟩ := hΓ.sbK
  have hK0 := hsb.pos 0
  refine ⟨labels P κ * (2 * K 0 * C₀), mul_nonneg (by linarith [labels_one P κ]) (by positivity), fun n o t l hl => ?_⟩
  have e : ∀ l, Γ.adj.comp Γ () () n o t l = ∑ a : Fin n → κ, star (Γ () () n t a l) * Γ () () n o a l := fun l => single_sum (ι := κ) (fun y => ∑ a : Fin n → κ, star (Γ () y n t a l) * Γ () y n o a l)
  have hd : ∀ o a, HasDerivAt (fun r : ℝ => Γ () () n o a (adv r l)) (derS Γ () () n o a l) 0 := fun o a => (hΓ.differentiableAt () () n o a hl jj_zero).hasDerivAt
  have h1 : HasDerivAt (fun r : ℝ => Γ.adj.comp Γ () () n o t (adv r l)) (∑ a : Fin n → κ, (star (derS Γ () () n t a l) * Γ () () n o a (adv 0 l) + star (Γ () () n t a (adv 0 l)) * derS Γ () () n o a l)) 0 := by
    simp only [e]
    exact HasDerivAt.fun_sum fun a _ => (hd t a).star.mul (hd o a)
  have h2 : derS (Γ.adj.comp Γ) () () n o t l = _ := h1.deriv
  rw [h2]
  have hp := hf.mono n l hl
  have hn : ∀ o a, ‖Γ () () n o a l‖ ≤ K 0 := fun o a => by simpa using hsb.norm_le () () n o a hl
  have h3 : ∀ a : Fin n → κ, ‖star (derS Γ () () n t a l) * Γ () () n o a (adv 0 l) + star (Γ () () n t a (adv 0 l)) * derS Γ () () n o a l‖ ≤ 2 * K 0 * C₀ * der (f n) l := fun a => by
    rw [adv_zero]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star]
    have a1 : ‖derS Γ () () n t a l‖ * ‖Γ () () n o a l‖ ≤ C₀ * der (f n) l * K 0 := mul_le_mul (hb n t a l hl) (hn o a) (norm_nonneg _) (by positivity)
    have a2 : ‖Γ () () n t a l‖ * ‖derS Γ () () n o a l‖ ≤ K 0 * (C₀ * der (f n) l) := mul_le_mul (hn t a) (hb n o a l hl) (norm_nonneg _) hK0
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ => h3 a).trans ?_)
  rw [nsmul_eq_mul, Finset.card_univ]
  calc _ ≤ labels P κ * (2 * K 0 * C₀ * der (f n) l) := mul_le_mul_of_nonneg_right (card_labels (rs_card' hl)) (by positivity)
    _ = _ := by ring

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P)

/-- States at the time `t₁` on balls of radius `2 t₁^{1 + δ}` are close to vectors that are controlled from `t₁` on, with constants that do not depend on `t₁`. -/
def SeedOK (Em : T.Embedding ω) (P : CalcParam) (κ : Type) [Fintype κ] [DecidableEq κ] : Prop := ∀ c > 0, ∃ c' > 0, ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t₁ ≥ t₀, ∀ (x : T.Fam (Idx.single κ)) (q : ℝ),
  IsState Em c t₁ (P.Y / 2) q (fun _ => {x | dist x.2 0 ≤ 2 * t₁ ^ (1 + P.δ)}) x → ∃ w : T.Fam (Idx.single κ), ‖T.evolF (Idx.single κ) t₁ w - x‖ ≤ C * q / t₁ ∧ Ctrl Em P c' P.Y (C * q) t₁ w

/-- The operator in the moving frame. -/
noncomputable def mov {I J : Idx} (Λ : Sym I J) (u : T.Fam I) (t : ℝ) : T.Fam J := T.evolF J (-t) (opt 𝒞 t Λ (T.evolF I t u))

theorem mov_inner {I J : Idx} (Λ : Sym I J) (u : T.Fam I) (w : T.Fam J) (t : ℝ) : (⟪w, mov 𝒞 Λ u t⟫_ℂ).re = me 𝒞 Λ t w u := by
  rw [mov, me, ← evolF_inner t w, ← evolF_add, add_neg_cancel, evolF_zero]

theorem mov_norm {I J : Idx} (Λ : Sym I J) (u : T.Fam I) (t : ℝ) : ‖mov 𝒞 Λ u t‖ = ‖opt 𝒞 t Λ (T.evolF I t u)‖ := evolF_norm _ _

/-- The norm of the image, computed with the square of the symbol. -/
theorem norm_sq_me (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Λ : Sym (Idx.single ι) (Idx.single κ)} (hΛ : VS P Λ) (c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ (u : T.Fam (Idx.single ι)) (Y' q t₁ : ℝ), Y' ≤ P.Y →
    Ctrl Em P c Y' q t₁ u → ∀ t ≥ t₀, t₁ ≤ t → |‖mov 𝒞 Λ u t‖ ^ 2 - me 𝒞 (Λ.adj.comp Λ) t u u| ≤ C * q ^ 2 * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K, E, hsb⟩ := hΛ.sbK
  obtain ⟨K2, E2, hsb2⟩ := (hΛ.comp hΛ.adj).sbK
  obtain ⟨C1, t1, hC1, ht1, h1⟩ := opt_adj 𝒞 (I := Idx.single ι) (J := Idx.single κ) K E c hc
  obtain ⟨C2, t2, hC2, ht2, h2⟩ := opt_comp 𝒞 (I := Idx.single ι) (J := Idx.single κ) (J' := Idx.single ι) K E c hc
  obtain ⟨C3, t3, hC3, ht3, h3⟩ := me_bound 𝒞 (I := Idx.single ι) (J := Idx.single κ) K
  obtain ⟨C4, t4, hC4, ht4, h4⟩ := me_approx 𝒞 (I := Idx.single ι) (J := Idx.single ι) K2
  refine ⟨3 * C3 * C3 + C1 * C3 + C2 + C4, max t1 (max t2 (max t3 t4)), by positivity, ht1.trans (le_max_left _ _), fun u Y' q t₁ hY hu t ht ht' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨g1, g2, g3, g4⟩ := ht
  obtain ⟨v, hv, hv'⟩ := hu t ht'
  have ht0 : 1 ≤ t := by linarith
  have hq := hu.q_nonneg
  have hvw := hv.mono_reg (core_sub_wide (by linarith : (0 : ℝ) ≤ t) _)
  have hop := (h3 t g3 E 1 Λ hsb).1
  rw [mul_one] at hop
  set r := t ^ (-(1 / 2) : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hr1 : t ^ (-(3 / 2) : ℝ) ≤ r := Real.rpow_le_rpow_of_exponent_le ht0 (by norm_num)
  have hr2 : 0 ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  set a := opt 𝒞 t Λ (T.evolF _ t u) with ha
  set b := opt 𝒞 t Λ v with hbb
  have hb1 : ‖b‖ ≤ C3 * q := ((opt 𝒞 t Λ).le_of_opNorm_le hop v).trans (mul_le_mul_of_nonneg_left hv.norm hC3)
  have hab : ‖a - b‖ ≤ C3 * (q * r) := by
    rw [ha, hbb, ← map_sub]
    exact ((opt 𝒞 t Λ).le_of_opNorm_le hop _).trans (mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_left hr1 hq)) hC3)
  have ha1 : ‖a‖ ≤ C3 * (2 * q) := by
    have := (opt 𝒞 t Λ).le_of_opNorm_le hop (T.evolF _ t u)
    rw [evolF_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hu.norm_le hC3)
  -- first replace `u` by the state
  have s1 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 3 * C3 * C3 * q ^ 2 * r := by
    have e1 : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
    rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
    calc |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) ≤ C3 * (q * r) * (C3 * (2 * q) + C3 * q) := mul_le_mul ((abs_norm_sub_norm_le a b).trans hab) (add_le_add ha1 hb1) (by positivity) (by positivity)
      _ = _ := by ring
  have s2 := h1 t g1 _ _ 1 Λ v b Y' q le_rfl le_rfl hsb hY hvw
  have s3 := h2 t g2 E _ _ _ _ 1 1 Λ Λ.adj v Y' q le_rfl le_rfl le_rfl le_rfl hsb hsb.adj hY hvw
  have s4 := h4 t g4 E2 1 _ hsb2 u v u v q q hv' hv' hv.norm hu.norm_le
  have s5 : |‖b‖ ^ 2 - (⟪v, opt 𝒞 t (Λ.adj.comp Λ) v⟫_ℂ).re| ≤ C1 * C3 * q ^ 2 * r + C2 * q ^ 2 * r := by
    have e1 : ‖b‖ ^ 2 = (⟪b, opt 𝒞 t Λ v⟫_ℂ).re := by
      rw [← hbb, inner_self_eq_norm_sq_to_K]
      norm_cast
    have e2 : (⟪v, opt 𝒞 t (Λ.adj.comp Λ) v⟫_ℂ).re = (⟪opt 𝒞 t (Λ.adj.comp Λ) v, v⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    have e3 : ‖b‖ ^ 2 - (⟪v, opt 𝒞 t (Λ.adj.comp Λ) v⟫_ℂ).re = ((⟪b, opt 𝒞 t Λ v⟫_ℂ - ⟪opt 𝒞 t Λ.adj b, v⟫_ℂ) + ⟪opt 𝒞 t Λ.adj b - opt 𝒞 t (Λ.adj.comp Λ) v, v⟫_ℂ).re := by
      rw [e1, e2, ← Complex.sub_re, inner_sub_left]
      congr 1
      ring
    rw [e3]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (s2.trans ?_) ((norm_inner_le_norm _ _).trans ?_)))
    · calc C1 * 1 * q * ‖b‖ * t ^ (-(1 / 2) : ℝ) ≤ C1 * 1 * q * (C3 * q) * t ^ (-(1 / 2) : ℝ) := by gcongr
        _ = _ := by rw [← hr]; ring
    · calc _ ≤ C2 * 1 * 1 * q * t ^ (-(1 / 2) : ℝ) * q := mul_le_mul s3 hv.norm (norm_nonneg _) (by positivity)
        _ = _ := by rw [← hr]; ring
  have s6 : C4 * 1 * (q * q) * t ^ (-(3 / 2) : ℝ) ≤ C4 * q ^ 2 * r := by
    calc _ ≤ C4 * 1 * (q * q) * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = _ := by ring
  rw [mov_norm, ← ha]
  have k1 := abs_le.1 s1
  have k5 := abs_le.1 s5
  have k4 := abs_le.1 (s4.trans s6)
  have e4 : (3 * C3 * C3 + C1 * C3 + C2 + C4) * q ^ 2 * r = 3 * C3 * C3 * q ^ 2 * r + (C1 * C3 * q ^ 2 * r + C2 * q ^ 2 * r) + C4 * q ^ 2 * r := by ring
  rw [e4, abs_le]
  constructor <;> linarith

/-- Matrix elements change slowly. -/
theorem me_slow (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Γ : Sym (Idx.single ι) (Idx.single κ)} (hΓ : VS P Γ) (c : ℝ) (hc : 0 < c) : ∃ D t₀ : ℝ, 0 ≤ D ∧ 1 ≤ t₀ ∧ ∀ (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)) (Y' q t₁ : ℝ), Y' ≤ P.Y →
    Ctrl Em P c Y' q t₁ u → ∀ t ≥ t₀, t₁ ≤ t → ∀ τ, 0 ≤ τ → τ ≤ 1 → |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u| ≤ D * (q * ‖w‖) / t := by
  obtain ⟨K, E, h₀, hh₀, hh₁, hK⟩ := hΓ.adv
  obtain ⟨Cs, t5, hCs, ht5, g5⟩ := ctrl_step 𝒞 hΓ c hc
  obtain ⟨Cd, t7, hCd, ht7, g7⟩ := me_bound 𝒞 (I := Idx.single ι) (J := Idx.single κ) K
  refine ⟨2 * Cd + Cs, max t5 (max t7 (1 / h₀ + 1)), by positivity, ht5.trans (le_max_left _ _), fun u w Y' q t₁ hY hu t ht ht' τ hτ0 hτ1 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨ht5', ht7', ht8'⟩ := ht
  have ht0 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hq := hu.q_nonneg
  have hun := hu.norm_le
  obtain ⟨-, -, r3, -, -, -⟩ := small_terms P ht0
  obtain ⟨b1, b2, b3⟩ := step_h ht0 hτ0 hτ1
  have e6 := g5 u w Y' q t₁ hY hu t ht5' ht' τ hτ0 hτ1
  set h := τ / (t + τ) with hh
  have hhs : h ≤ h₀ := b2.trans (small_h hh₀ ht8')
  have e7 := (g7 t ht7' E h _ (hK h b1 hhs).2).2 u w
  have a1 : Cd * h * (‖w‖ * ‖u‖) ≤ Cd * (1 / t) * (‖w‖ * (2 * q)) := by gcongr
  have a2 : Cs * q * ‖w‖ * t ^ (-(3 / 2) : ℝ) ≤ Cs * q * ‖w‖ * (1 / t) := by gcongr
  have a3 : |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u| ≤ |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u - me 𝒞 (dif h Γ) t w u| + |me 𝒞 (dif h Γ) t w u| := by
    have := abs_add_le (me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u - me 𝒞 (dif h Γ) t w u) (me 𝒞 (dif h Γ) t w u)
    rwa [sub_add_cancel] at this
  calc _ ≤ Cs * q * ‖w‖ * (1 / t) + Cd * (1 / t) * (‖w‖ * (2 * q)) := a3.trans (add_le_add (e6.trans a2) (e7.trans a1))
    _ = _ := by ring

/-- The values of the derivative of `f` on a controlled vector tend to zero. -/
theorem der_vanish (ι : Type) [Fintype ι] [DecidableEq ι] {f : ∀ n, (Fin n → Pt) → ℝ} (hf : Obs P f) (hcut : CutOK P) (c : ℝ) (hc : 0 < c) (u : T.Fam (Idx.single ι)) (Y' q t₁ : ℝ) (hY : Y' ≤ P.Y) (hu : Ctrl Em P c Y' q t₁ u) :
    Tendsto (fun t => |me 𝒞 (dg ι fun n => der (f n)) t u u|) atTop (nhds 0) := by
  obtain ⟨B, C, t2, hB, hC, ht2, h2⟩ := pot_step 𝒞 ι hf hcut c hc
  obtain ⟨D, t3, hD, ht3, h3⟩ := me_slow 𝒞 ι ι (hf.fv.der.vs (ι := ι)) c hc
  have hq := hu.q_nonneg
  let s := max (max t2 t3) t₁
  have hs1 : 1 ≤ s := ht2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hst : ∀ t ≥ s, t2 ≤ t ∧ t3 ≤ t ∧ t₁ ≤ t := fun t ht => by
    have := ht
    simp only [s, ge_iff_le, max_le_iff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨L, hL⟩ := lim_of_mono (p := pot 𝒞 ι f B q u) hs1 (by positivity : 0 ≤ C * q ^ 2) (fun t ht => (h2 u Y' q t₁ hY hu t (hst t ht).1 (hst t ht).2.2).1) (fun t ht => by
    have := (h2 u Y' q t₁ hY hu t (hst t ht).1 (hst t ht).2.2).2.1
    have ht0 : 0 < t := by linarith [(hst t ht).1]
    have h4 : 0 ≤ 1 / (t + 1) * (|me 𝒞 (dg ι fun n => der (f n)) t u u| + q ^ 2 * t ^ (-(P.δ / 2))) := by positivity
    linarith) fun t ht => (h2 u Y' q t₁ hY hu t (hst t ht).1 (hst t ht).2.2).2.2
  refine vanish (C := D * (q * ‖u‖)) hs1 (by positivity) hL (fun t _ => abs_nonneg _) (fun t ht => ?_) fun t ht τ h0 h1 => ?_
  · have := (h2 u Y' q t₁ hY hu t (hst t ht).1 (hst t ht).2.2).2.1
    have ht0 : 0 < t := by linarith [(hst t ht).1]
    refine le_trans ?_ this
    rw [div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ q ^ 2 * t ^ (-(P.δ / 2)) := by positivity
    linarith
  · exact (abs_abs_sub_abs_le _ _).trans (h3 u u Y' q t₁ hY hu t (hst t ht).2.1 (hst t ht).2.2 τ h0 h1)

/-- **A symbol whose square is bounded by the derivative of `f` gives vectors that tend to zero.** -/
theorem van_ctrl (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Λ : Sym (Idx.single ι) (Idx.single κ)} (hΛ : VS P Λ) {f : ∀ n, (Fin n → Pt) → ℝ} (hf : Obs P f) (hcut : CutOK P) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ n o t, ∀ l ∈ RS P n, ‖Λ () () n o t l‖ ^ 2 ≤ C₀ * der (f n) l) (c : ℝ) (hc : 0 < c) (u : T.Fam (Idx.single ι)) (Y' q t₁ : ℝ) (hY : Y' ≤ P.Y) (hu : Ctrl Em P c Y' q t₁ u) : Tendsto (fun t => ‖mov 𝒞 Λ u t‖) atTop (nhds 0) := by
  set C₃ := labels P κ * C₀ with hC₃
  have hC₃0 : 0 ≤ C₃ := mul_nonneg (by linarith [labels_one P κ]) hC₀
  let p : ∀ n, (Fin n → Pt) → ℝ := fun n l => 0 + (C₃ * der (f n) l + 0 * der (f n) l)
  have hp : ∀ n, ∀ l ∈ RS P n, 0 ≤ p n l := fun n l hl => by
    have := mul_nonneg hC₃0 (hf.mono n l hl)
    dsimp only [p]; linarith
  have hsq : ∀ n o t, ∀ l ∈ RS P n, ‖Λ.adj.comp Λ () () n o t l‖ ≤ p n l := fun n o t l hl => by
    have e : Λ.adj.comp Λ () () n o t l = ∑ a : Fin n → κ, star (Λ () () n t a l) * Λ () () n o a l := single_sum (ι := κ) (fun y => ∑ a : Fin n → κ, star (Λ () y n t a l) * Λ () y n o a l)
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (C₀ * der (f n) l) fun a _ => ?_).trans ?_)
    · rw [norm_mul, norm_star]
      have a1 := hb n t a l hl
      have a2 := hb n o a l hl
      nlinarith [sq_nonneg (‖Λ () () n t a l‖ - ‖Λ () () n o a l‖)]
    · rw [nsmul_eq_mul, Finset.card_univ]
      have := mul_le_mul_of_nonneg_right (card_labels (P := P) (ι := κ) (rs_card' hl)) (mul_nonneg hC₀ (hf.mono n l hl))
      dsimp only [p]
      calc _ ≤ labels P κ * (C₀ * der (f n) l) := this
        _ = _ := by rw [hC₃]; ring
  obtain ⟨K1, E1, h1⟩ := (hΛ.comp hΛ.adj).sbK
  obtain ⟨K2, E2, h2⟩ := hf.fv.der.sbK
  let K : ℕ → ℝ := fun N => K1 N + K2 N
  let E := max E1 E2
  have s1 : SB P K E P.ε₀ P.ε₂ 1 (Λ.adj.comp Λ) := h1.mono (fun N => by dsimp only [K]; linarith [(h2 ι).pos N]) (le_max_left _ _) le_rfl le_rfl le_rfl
  have s2 : SB P K E P.ε₀ P.ε₂ 1 (dg ι fun n => der (f n)) := (h2 ι).mono (fun N => by dsimp only [K]; linarith [h1.pos N]) (le_max_right _ _) le_rfl le_rfl le_rfl
  have hB1 : (1 : ℝ) ≤ C₃ + 1 := by linarith
  let K' : ℕ → ℝ := fun N => (C₃ + 1) * (K N + (K N + K N))
  have hKK : ∀ N, K N ≤ K' N := fun N => by
    have : 0 ≤ K N := s1.pos N
    dsimp only [K']
    nlinarith
  have e1 : dg ι p = fun w z n o u l => (0 : ℂ) + ((C₃ : ℂ) * dg ι (fun n => der (f n)) w z n o u l + ((0 : ℝ) : ℂ) * dg ι (fun n => der (f n)) w z n o u l) := by
    have := dg_lin (ι := ι) (fun _ _ => 0) (fun n => der (f n)) (fun n => der (f n)) C₃ 0
    rw [dg_zero] at this
    exact this
  have s3 : SB P K' E P.ε₀ P.ε₂ 1 (dg ι p) := by
    rw [e1]
    exact SB.lin zero_le_one hB1 (by rw [abs_of_nonneg hC₃0]; linarith) (by rw [abs_zero]; linarith) (s2.zero zero_le_one) s2 s2
  obtain ⟨t1, ht1, g1⟩ := me_lin 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨Cb, t2, hCb, ht2, g2⟩ := me_bound 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨Cc, t3, hCc, ht3, g3⟩ := ctrl_cs 𝒞 ι ι K' E c hc
  obtain ⟨Cn, t4, hCn, ht4, g4⟩ := norm_sq_me 𝒞 ι κ hΛ c hc
  have hbv := der_vanish 𝒞 ι hf hcut c hc u Y' q t₁ hY hu
  have hpw : Tendsto (fun t : ℝ => t ^ (-(P.δ / 2))) atTop (nhds 0) := tendsto_rpow_neg_atTop (by linarith [P.δ_pos])
  have hpw2 : Tendsto (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
  let N := labels P ι + labels P ι
  have hN : 0 ≤ N := by dsimp only [N]; linarith [labels_one P ι]
  have hlim : Tendsto (fun t : ℝ => N * (2 * C₃ * |me 𝒞 (dg ι fun n => der (f n)) t u u|) + Cc * 1 * (q ^ 2 + q ^ 2) * t ^ (-(P.δ / 2)) + Cn * q ^ 2 * t ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := by
    have := (((hbv.const_mul (2 * C₃)).const_mul N).add (hpw.const_mul (Cc * 1 * (q ^ 2 + q ^ 2)))).add (hpw2.const_mul (Cn * q ^ 2))
    simpa using this
  have hsqlim : Tendsto (fun t => ‖mov 𝒞 Λ u t‖ ^ 2) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (max (max t1 t2) (max (max t3 t4) t₁))] with t ht
    simp only [max_le_iff] at ht
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := ht
    have k1 := g4 u Y' q t₁ hY hu t a4 a5
    have k2 := g3 t a3 1 p (Λ.adj.comp Λ) s3 s3 (s1.mono hKK le_rfl le_rfl le_rfl le_rfl) hp hsq u u Y' q q t₁ t₁ hY hu hu a5 a5
    have z1 : me 𝒞 (fun _ _ _ _ _ _ => 0 : Sym (Idx.single ι) (Idx.single ι)) t u u = 0 := by
      have := (g2 t a2 E 0 _ (s2.zero le_rfl)).2 u u
      rw [mul_zero, zero_mul] at this
      exact abs_nonpos_iff.1 this
    have k3 : me 𝒞 (dg ι p) t u u = C₃ * me 𝒞 (dg ι fun n => der (f n)) t u u := by
      rw [e1]
      refine (g1 t a1 E 1 1 1 C₃ 0 _ _ _ (s2.zero zero_le_one) s2 s2 u u).trans ?_
      rw [z1]
      ring
    have k4 : C₃ * me 𝒞 (dg ι fun n => der (f n)) t u u ≤ C₃ * |me 𝒞 (dg ι fun n => der (f n)) t u u| := mul_le_mul_of_nonneg_left (le_abs_self _) hC₃0
    rw [k3] at k2
    have k5 : N * (C₃ * me 𝒞 (dg ι fun n => der (f n)) t u u + C₃ * me 𝒞 (dg ι fun n => der (f n)) t u u) ≤ N * (2 * C₃ * |me 𝒞 (dg ι fun n => der (f n)) t u u|) := mul_le_mul_of_nonneg_left (by linarith) hN
    have k6 := (abs_le.1 k1).2
    have k7 := (le_abs_self _).trans k2
    linarith
  have := hsqlim.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

theorem conv_arith {nt n1 re ε : ℝ} (h1 : |nt - n1| ≤ ε) (h2 : n1 - ε ≤ re) (d : ℝ) (hd : d = nt + n1 - 2 * re) : d ≤ 3 * ε := by
  have := abs_le.1 h1
  linarith

set_option maxHeartbeats 1600000 in
/-- **Convergence on controlled vectors.** -/
theorem conv_ctrl (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Γ : Sym (Idx.single ι) (Idx.single κ)} (hΓ : VS P Γ) {f : ∀ n, (Fin n → Pt) → ℝ} (hf : Obs P f) (hcut : CutOK P) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ n o t, ∀ l ∈ RS P n, ‖derS Γ () () n o t l‖ ≤ C₀ * der (f n) l) (hseed : SeedOK Em P κ) (c : ℝ) (hc : 0 < c) (u : T.Fam (Idx.single ι)) (q t₁ : ℝ) (hu : Ctrl Em P c (P.Y / 4) q t₁ u) :
    ∃ v, Tendsto (fun t => mov 𝒞 Γ u t) atTop (nhds v) := by
  have hYpos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hq := hu.q_nonneg
  -- constants
  obtain ⟨K, E, hsb⟩ := hΓ.sbK
  obtain ⟨Cb, t1, hCb, ht1, g1⟩ := me_bound 𝒞 (I := Idx.single ι) (J := Idx.single κ) K
  obtain ⟨c', hc', Cx, t2, hCx, ht2, g2⟩ := opt_state 𝒞 (I := Idx.single ι) (J := Idx.single κ) K E c hc
  obtain ⟨c'', hc'', Cw, t3, hCw, ht3, g3⟩ := hseed c' hc'
  let c₀ := min c c''
  have hc₀ : 0 < c₀ := lt_min hc hc''
  obtain ⟨B, Cp, t4, hB, hCp, ht4, g4⟩ := pot_step 𝒞 ι hf hcut c₀ hc₀
  obtain ⟨B', Cp', t5, hB', hCp', ht5, g5⟩ := pot_step 𝒞 κ hf hcut c₀ hc₀
  obtain ⟨D, t6, hD, ht6, g6⟩ := cook_step 𝒞 ι κ hΓ hf hcut hC₀ hb c₀ hc₀
  obtain ⟨C2, hC2, hb2⟩ := derS_square hΓ hb hf hC₀
  obtain ⟨D2, t7, hD2, ht7, g7⟩ := cook_step 𝒞 ι ι (hΓ.comp hΓ.adj) hf hcut hC2 hb2 c₀ hc₀
  obtain ⟨Cn, t8, hCn, ht8, g8⟩ := norm_sq_me 𝒞 ι κ hΓ c₀ hc₀
  let s := max (max (max t1 t2) (max t3 t4)) (max (max t5 t6) (max (max t7 t8) t₁))
  have hst : ∀ t ≥ s, t1 ≤ t ∧ t2 ≤ t ∧ t3 ≤ t ∧ t4 ≤ t ∧ t5 ≤ t ∧ t6 ≤ t ∧ t7 ≤ t ∧ t8 ≤ t ∧ t₁ ≤ t := fun t ht => by
    have := ht
    simp only [s, ge_iff_le, max_le_iff] at this
    tauto
  have hs1 : 1 ≤ s := ht1.trans (hst s le_rfl).1
  -- the vector `u` with the smaller rate
  have hweak : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {c Y' q t₂ : ℝ} {w : T.Fam (Idx.single κ)}, 0 ≤ t₂ → c₀ ≤ c → Y' ≤ P.Y → Ctrl Em P c Y' q t₂ w → Ctrl Em P c₀ P.Y q t₂ w := fun h0 hcc hY hw t ht => by
    obtain ⟨v, hv, hv'⟩ := hw t ht
    exact ⟨v, hv.weaken (h0.trans ht) hcc hY le_rfl, hv'⟩
  have hu' : Ctrl Em P c₀ P.Y q s u := hweak (by linarith) (min_le_left _ _) (by linarith) (hu.mono (hst s le_rfl).2.2.2.2.2.2.2.2)
  -- the increasing function of `u`
  obtain ⟨L, hL⟩ := lim_of_mono (p := pot 𝒞 ι f B q u) hs1 (by positivity : 0 ≤ Cp * q ^ 2) (fun t ht => (g4 u P.Y q s le_rfl hu' t (hst t ht).2.2.2.1 ht).1) (fun t ht => by
    have h1 := (g4 u P.Y q s le_rfl hu' t (hst t ht).2.2.2.1 ht).2.1
    have ht0 : 0 < t := by linarith [show s ≤ t from ht]
    have h4 : 0 ≤ 1 / (t + 1) * (|me 𝒞 (dg ι fun n => der (f n)) t u u| + q ^ 2 * t ^ (-(P.δ / 2))) := by positivity
    linarith) fun t ht => (g4 u P.Y q s le_rfl hu' t (hst t ht).2.2.2.1 ht).2.2
  -- the norms converge
  have hnorm : ∀ ε > 0, ∃ T' ≥ s, ∀ t₁ ≥ T', ∀ t ≥ t₁, |‖mov 𝒞 Γ u t‖ ^ 2 - ‖mov 𝒞 Γ u t₁‖ ^ 2| ≤ ε := by
    intro ε hε
    have tele := telescope_le (x := fun t => me 𝒞 (Γ.adj.comp Γ) t u u) (p := pot 𝒞 ι f B q u) (C := 2 * D2) (C' := D2 * (q * q)) (s := s) (fun t ht => by
      have h1 := (g7 u u P.Y q q s s le_rfl hu' hu' t (hst t ht).2.2.2.2.2.2.1 ht ht).1
      have h2 := (g4 u P.Y q s le_rfl hu' t (hst t ht).2.2.2.1 ht).2.1
      refine h1.trans ?_
      calc _ = 2 * D2 * (1 / (t + 1) * (|me 𝒞 (dg ι fun n => der (f n)) t u u| + q ^ 2 * t ^ (-(P.δ / 2)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)) (fun t ht => (g7 u u P.Y q q s s le_rfl hu' hu' t (hst t ht).2.2.2.2.2.2.1 ht ht).2) (by positivity) hs1
    obtain ⟨T1, hT1, h1⟩ := small_of_tele hs1 (by positivity) (by positivity) hL tele (ε / 3) (by positivity)
    have hpw2 : Tendsto (fun t : ℝ => Cn * q ^ 2 * t ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Cn * q ^ 2)
      rwa [mul_zero] at this
    obtain ⟨T2, hT2⟩ := eventually_atTop.1 (hpw2.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
    refine ⟨max T1 T2, hT1.trans (le_max_left _ _), fun t₁ ht₁ t ht => ?_⟩
    simp only [ge_iff_le, max_le_iff] at ht₁
    have k1 := h1 t₁ ht₁.1 t ht
    have hts₁ : s ≤ t₁ := le_trans hT1 ht₁.1
    have hts : s ≤ t := hts₁.trans ht
    have k2 := (g8 u P.Y q s le_rfl hu' t (hst t hts).2.2.2.2.2.2.2.1 hts).trans (hT2 t (ht₁.2.trans ht)).le
    have k3 := (g8 u P.Y q s le_rfl hu' t₁ (hst t₁ hts₁).2.2.2.2.2.2.2.1 hts₁).trans (hT2 t₁ ht₁.2).le
    have a1 := abs_le.1 k1
    have a2 := abs_le.1 k2
    have a3 := abs_le.1 k3
    rw [abs_le]
    constructor <;> linarith
  -- the scalar products
  have hinner : ∀ ε > 0, ∃ T' ≥ s, ∀ t₁ ≥ T', ∀ t ≥ t₁, ‖mov 𝒞 Γ u t₁‖ ^ 2 - ε ≤ (⟪mov 𝒞 Γ u t₁, mov 𝒞 Γ u t⟫_ℂ).re := by
    intro ε hε
    set M := Cb * (2 * q) with hM
    have hM0 : 0 ≤ M := by positivity
    set q' := Cw * (Cx * 1 * q) with hq'
    have hq'0 : 0 ≤ q' := by positivity
    -- the weight of the two increasing functions
    obtain ⟨a, ha, haε⟩ : ∃ a : ℝ, 0 < a ∧ D * (a ^ 2 * (2 * (Cp' * q' ^ 2))) ≤ ε / 8 := by
      refine ⟨Real.sqrt (ε / (8 * (D * (2 * (Cp' * q' ^ 2)) + 1))), Real.sqrt_pos.2 (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      have h1 : 0 ≤ D * (2 * (Cp' * q' ^ 2)) := by positivity
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.1 hL (a ^ 2 * (ε / (16 * (D + 1)))) (by positivity)
    have hev1 : Tendsto (fun t : ℝ => D * (q * q') / t) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hev2 : Tendsto (fun t : ℝ => 2 * M * ((Cw * (Cx * 1 * q) + Cx * 1 * q + Cb * q) / t)) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := Cw * (Cx * 1 * q) + Cx * 1 * q + Cb * q)).div_atTop (tendsto_id (α := ℝ)) |>.const_mul (2 * M)
      rwa [mul_zero] at this
    obtain ⟨T2, hT2⟩ := eventually_atTop.1 ((hev1.eventually (gt_mem_nhds (by positivity : 0 < ε / 8))).and (hev2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))))
    refine ⟨max s (max T1 T2), le_max_left _ _, fun t₁ ht₁ t ht => ?_⟩
    simp only [ge_iff_le, max_le_iff] at ht₁
    obtain ⟨hts₁, hT₁, hT₂⟩ := ht₁
    have hts : s ≤ t := hts₁.trans ht
    have ht₁0 : 1 ≤ t₁ := hs1.trans hts₁
    have hstt := hst t₁ hts₁
    -- the seed
    obtain ⟨v, hv, hv'⟩ := hu t₁ hstt.2.2.2.2.2.2.2.2
    have hvw := hv.mono_reg (core_sub_wide (by linarith : (0 : ℝ) ≤ t₁) _)
    obtain ⟨x, hx, hx'⟩ := g2 t₁ hstt.2.1 _ _ 1 Γ v (P.Y / 4) q le_rfl le_rfl hsb (by linarith) (by linarith) hvw
    have hYY : 2 * (P.Y / 4) = P.Y / 2 := by ring
    rw [hYY] at hx
    obtain ⟨w, hw1, hw2⟩ := g3 t₁ hstt.2.2.1 _ _ hx
    have hw2' : Ctrl Em P c₀ P.Y q' t₁ w := hweak (by linarith) (min_le_right _ _) le_rfl hw2
    have hopn : ∀ t ≥ s, ‖opt 𝒞 t Γ‖ ≤ Cb := fun t ht => by
      have := (g1 t (hst t ht).1 E 1 Γ hsb).1
      rwa [mul_one] at this
    have hmovn : ∀ t ≥ s, ‖mov 𝒞 Γ u t‖ ≤ M := fun t ht => by
      rw [mov_norm]
      have := (opt 𝒞 t Γ).le_of_opNorm_le (hopn t ht) (T.evolF _ t u)
      rw [evolF_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hu.norm_le hCb)
    have hdist : ‖w - mov 𝒞 Γ u t₁‖ ≤ (Cw * (Cx * 1 * q) + Cx * 1 * q + Cb * q) / t₁ := by
      have e1 : ‖w - mov 𝒞 Γ u t₁‖ = ‖T.evolF _ t₁ w - opt 𝒞 t₁ Γ (T.evolF _ t₁ u)‖ := by
        rw [← evolF_norm t₁, map_sub, mov, ← evolF_add, add_neg_cancel, evolF_zero]
      rw [e1]
      have e2 : T.evolF _ t₁ w - opt 𝒞 t₁ Γ (T.evolF _ t₁ u) = (T.evolF _ t₁ w - x) - (opt 𝒞 t₁ Γ v - x) - opt 𝒞 t₁ Γ (T.evolF _ t₁ u - v) := by
        rw [map_sub]
        abel
      rw [e2]
      have e3 := (opt 𝒞 t₁ Γ).le_of_opNorm_le (hopn t₁ hts₁) (T.evolF _ t₁ u - v)
      have e4 : t₁ ^ (-(3 / 2) : ℝ) ≤ 1 / t₁ := (small_terms P ht₁0).2.2.1
      have e5 : Cb * ‖T.evolF _ t₁ u - v‖ ≤ Cb * (q * (1 / t₁)) := mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_left e4 hq)) hCb
      calc _ ≤ Cw * (Cx * 1 * q) / t₁ + Cx * 1 * q / t₁ + Cb * (q * (1 / t₁)) := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hw1 hx')) (e3.trans e5))
        _ = _ := by ring
    -- the change of the matrix element
    have hpw : ∀ t ≥ t₁, |pot 𝒞 κ f B' q' w t| ≤ Cp' * q' ^ 2 ∧ 1 / (t + 1) * (|me 𝒞 (dg κ fun n => der (f n)) t w w| + q' ^ 2 * t ^ (-(P.δ / 2))) ≤ pot 𝒞 κ f B' q' w (t + 1) - pot 𝒞 κ f B' q' w t := fun t ht => by
      have := g5 w P.Y q' t₁ le_rfl hw2' t (hst t (hts₁.trans ht)).2.2.2.2.1 ht
      exact ⟨this.1, this.2.1⟩
    have hstep : ∀ t ≥ t₁, |me 𝒞 Γ (t + 1) w u - me 𝒞 Γ t w u| ≤ D * (((a ^ 2)⁻¹ * pot 𝒞 ι f B q u (t + 1) + a ^ 2 * pot 𝒞 κ f B' q' w (t + 1)) - ((a ^ 2)⁻¹ * pot 𝒞 ι f B q u t + a ^ 2 * pot 𝒞 κ f B' q' w t)) := fun t ht => by
      have hts : s ≤ t := hts₁.trans ht
      have a0 : a ≠ 0 := ha.ne'
      have hua := hu'.smul ((a⁻¹ : ℝ) : ℂ)
      have hwa := hw2'.smul ((a : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hua hwa
      have k1 := (g6 _ _ P.Y _ _ s t₁ le_rfl hua hwa t (hst t hts).2.2.2.2.2.1 hts ht).1
      rw [me_smul, me_smul, me_smul, me_smul, mul_inv_cancel₀ a0, one_mul, one_mul] at k1
      have k2 := (g4 u P.Y q s le_rfl hu' t (hst t hts).2.2.2.1 hts).2.1
      have k3 := (hpw t ht).2
      refine k1.trans ?_
      have k4 : |a⁻¹ * a⁻¹ * me 𝒞 (dg ι fun n => der (f n)) t u u| = (a ^ 2)⁻¹ * |me 𝒞 (dg ι fun n => der (f n)) t u u| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a⁻¹ * a⁻¹)]
        congr 1
        rw [sq, mul_inv]
      have k5 : |a * a * me 𝒞 (dg κ fun n => der (f n)) t w w| = a ^ 2 * |me 𝒞 (dg κ fun n => der (f n)) t w w| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * a), sq]
      rw [k4, k5]
      have k6 : (a ^ 2)⁻¹ * (1 / (t + 1) * (|me 𝒞 (dg ι fun n => der (f n)) t u u| + q ^ 2 * t ^ (-(P.δ / 2)))) ≤ (a ^ 2)⁻¹ * (pot 𝒞 ι f B q u (t + 1) - pot 𝒞 ι f B q u t) := mul_le_mul_of_nonneg_left k2 (by positivity)
      have k7 : a ^ 2 * (1 / (t + 1) * (|me 𝒞 (dg κ fun n => der (f n)) t w w| + q' ^ 2 * t ^ (-(P.δ / 2)))) ≤ a ^ 2 * (pot 𝒞 κ f B' q' w (t + 1) - pot 𝒞 κ f B' q' w t) := mul_le_mul_of_nonneg_left k3 (by positivity)
      calc _ = D * ((a ^ 2)⁻¹ * (1 / (t + 1) * (|me 𝒞 (dg ι fun n => der (f n)) t u u| + q ^ 2 * t ^ (-(P.δ / 2)))) + a ^ 2 * (1 / (t + 1) * (|me 𝒞 (dg κ fun n => der (f n)) t w w| + q' ^ 2 * t ^ (-(P.δ / 2))))) := by
            rw [mul_pow, mul_pow, inv_pow]; ring
        _ ≤ D * ((a ^ 2)⁻¹ * (pot 𝒞 ι f B q u (t + 1) - pot 𝒞 ι f B q u t) + a ^ 2 * (pot 𝒞 κ f B' q' w (t + 1) - pot 𝒞 κ f B' q' w t)) := mul_le_mul_of_nonneg_left (add_le_add k6 k7) hD
        _ = _ := by ring
    have hslow : ∀ t ≥ t₁, ∀ τ, 0 ≤ τ → τ ≤ 1 → |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u| ≤ D * (q * q') / t := fun t ht =>
      (g6 u w P.Y q q' s t₁ le_rfl hu' hw2' t (hst t (hts₁.trans ht)).2.2.2.2.2.1 (hts₁.trans ht) ht).2
    obtain ⟨N, hN1, hN2, hN⟩ := telescope_le (x := fun t => me 𝒞 Γ t w u) (p := fun t => (a ^ 2)⁻¹ * pot 𝒞 ι f B q u t + a ^ 2 * pot 𝒞 κ f B' q' w t) hstep hslow (by positivity) ht₁0 t₁ le_rfl t ht
    have hNN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have z1 : pot 𝒞 ι f B q u (t₁ + N) - pot 𝒞 ι f B q u t₁ ≤ a ^ 2 * (ε / (8 * (D + 1))) := by
      have h2 := hT1 t₁ hT₁
      have h3 := hT1 (t₁ + N) (by linarith)
      rw [Real.dist_eq] at h2 h3
      have : a ^ 2 * (ε / (8 * (D + 1))) = a ^ 2 * (ε / (16 * (D + 1))) + a ^ 2 * (ε / (16 * (D + 1))) := by field_simp; ring
      rw [this]
      linarith [(abs_lt.1 h2).1, (abs_lt.1 h3).2]
    have z2 : pot 𝒞 κ f B' q' w (t₁ + N) - pot 𝒞 κ f B' q' w t₁ ≤ 2 * (Cp' * q' ^ 2) := by
      have h2 := abs_le.1 (hpw t₁ le_rfl).1
      have h3 := abs_le.1 (hpw (t₁ + N) (by linarith)).1
      linarith [h2.1, h3.2]
    have z3 : D * (((a ^ 2)⁻¹ * pot 𝒞 ι f B q u (t₁ + N) + a ^ 2 * pot 𝒞 κ f B' q' w (t₁ + N)) - ((a ^ 2)⁻¹ * pot 𝒞 ι f B q u t₁ + a ^ 2 * pot 𝒞 κ f B' q' w t₁)) ≤ ε / 8 + ε / 8 := by
      have h2 : (a ^ 2)⁻¹ * (pot 𝒞 ι f B q u (t₁ + N) - pot 𝒞 ι f B q u t₁) ≤ ε / (8 * (D + 1)) := by
        rw [inv_mul_le_iff₀ (by positivity)]
        exact z1
      have h3 : a ^ 2 * (pot 𝒞 κ f B' q' w (t₁ + N) - pot 𝒞 κ f B' q' w t₁) ≤ a ^ 2 * (2 * (Cp' * q' ^ 2)) := mul_le_mul_of_nonneg_left z2 (by positivity)
      have h4 : D * (ε / (8 * (D + 1))) ≤ ε / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc _ = D * ((a ^ 2)⁻¹ * (pot 𝒞 ι f B q u (t₁ + N) - pot 𝒞 ι f B q u t₁)) + D * (a ^ 2 * (pot 𝒞 κ f B' q' w (t₁ + N) - pot 𝒞 κ f B' q' w t₁)) := by ring
        _ ≤ D * (ε / (8 * (D + 1))) + D * (a ^ 2 * (2 * (Cp' * q' ^ 2))) := add_le_add (mul_le_mul_of_nonneg_left h2 hD) (mul_le_mul_of_nonneg_left h3 hD)
        _ ≤ _ := add_le_add h4 haε
    obtain ⟨y1, y2⟩ := hT2 t₁ hT₂
    have z4 : |me 𝒞 Γ t w u - me 𝒞 Γ t₁ w u| ≤ 3 * ε / 8 := by linarith
    -- back to the vector at the time `t₁`
    rw [← mov_inner, ← mov_inner] at z4
    set X := mov 𝒞 Γ u t₁ with hX
    set Z := mov 𝒞 Γ u t with hZ
    have z5 : (⟪X, Z⟫_ℂ).re = (⟪w, Z⟫_ℂ).re - (⟪w - X, Z⟫_ℂ).re := by rw [inner_sub_left, Complex.sub_re]; ring
    have z6 : (⟪w, X⟫_ℂ).re = ‖X‖ ^ 2 + (⟪w - X, X⟫_ℂ).re := by
      rw [inner_sub_left, Complex.sub_re]
      have : (⟪X, X⟫_ℂ).re = ‖X‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [this]
      ring
    have z7 : ∀ y : T.Fam (Idx.single κ), ‖y‖ ≤ M → |(⟪w - X, y⟫_ℂ).re| ≤ (Cw * (Cx * 1 * q) + Cx * 1 * q + Cb * q) / t₁ * M := fun y hy =>
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul hdist hy (norm_nonneg _) ((norm_nonneg _).trans hdist)))
    have z8 := abs_le.1 (z7 X (hmovn t₁ hts₁))
    have z9 := abs_le.1 (z7 Z (hmovn t hts))
    have z10 := abs_le.1 z4
    have z11 : 2 * M * ((Cw * (Cx * 1 * q) + Cx * 1 * q + Cb * q) / t₁) = (Cw * (Cx * 1 * q) + Cx * 1 * q + Cb * q) / t₁ * M + (Cw * (Cx * 1 * q) + Cx * 1 * q + Cb * q) / t₁ * M := by ring
    rw [z11] at y2
    linarith [z8.1, z9.2, z10.1]
  -- the limit
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨T1, hT1, h1⟩ := hnorm (ε ^ 2 / 4) (by positivity)
  obtain ⟨T2, hT2, h2⟩ := hinner (ε ^ 2 / 4) (by positivity)
  refine ⟨max T1 T2, fun t ht => ?_⟩
  have k1 := h1 (max T1 T2) (le_max_left _ _) t ht
  have k2 := h2 (max T1 T2) (le_max_right _ _) t ht
  rw [dist_eq_norm]
  have k3 := @norm_sub_sq ℂ _ _ _ _ (mov 𝒞 Γ u t) (mov 𝒞 Γ u (max T1 T2))
  have k4 : (⟪mov 𝒞 Γ u t, mov 𝒞 Γ u (max T1 T2)⟫_ℂ).re = (⟪mov 𝒞 Γ u (max T1 T2), mov 𝒞 Γ u t⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have k5 : ‖mov 𝒞 Γ u t - mov 𝒞 Γ u (max T1 T2)‖ ^ 2 ≤ 3 * (ε ^ 2 / 4) := conv_arith k1 k2 _ (by
    rw [k3]
    change _ - 2 * (⟪mov 𝒞 Γ u t, mov 𝒞 Γ u (max T1 T2)⟫_ℂ).re + _ = _
    rw [k4]
    ring)
  have k6 : ‖mov 𝒞 Γ u t - mov 𝒞 Γ u (max T1 T2)‖ ^ 2 < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le k6

end

end IsingCompleteness.Vel
