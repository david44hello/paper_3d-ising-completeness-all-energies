-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.SpanTauber

/-!
# From Euclidean to real times, one variable at a time

A functional that vanishes on the transforms of `M e^{-aλ}` for all `a ≥ 0`, where `λ` is bounded from below on the support of `M`,
vanishes on the transforms of `M Q(λ) e^{-ibλ}` for real `b`, with one fixed positive function `Q`.
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators Topology SchwartzMap ContDiff FourierTransform InnerProductSpace ComplexConjugate
open MeasureTheory Filter

/-- Integrals of holomorphic functions with a parameter. -/
lemma differentiableOn_param {F : ℂ → ℝ → ℂ} {Ω : Set ℂ} (hF : ∀ u, DifferentiableOn ℂ (fun z => F z u) Ω)
    (hc : ∀ z ∈ Ω, Continuous (F z))
    (hb : ∀ z₀ ∈ Ω, ∃ r > 0, Metric.closedBall z₀ r ⊆ Ω ∧ ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ z ∈ Metric.closedBall z₀ r, ∀ u, ‖F z u‖ ≤ B u) : DifferentiableOn ℂ (fun z => ∫ u, F z u) Ω := by
  intro z₀ hz₀
  obtain ⟨r, hr, hrΩ, B, hB, hFB⟩ := hb z₀ hz₀
  have hr2 : 0 < r / 2 := by linarith
  have hsub : ∀ z ∈ Metric.ball z₀ (r / 2), Metric.closedBall z (r / 2) ⊆ Metric.closedBall z₀ r := by
    intro z hz w hw
    rw [Metric.mem_closedBall] at hw ⊢
    rw [Metric.mem_ball] at hz
    linarith [dist_triangle w z z₀]
  have hball : Metric.ball z₀ (r / 2) ⊆ Metric.ball z₀ r := Metric.ball_subset_ball (by linarith)
  have hd : ∀ u, ∀ z ∈ Metric.ball z₀ (r / 2), HasDerivAt (fun z => F z u) (deriv (fun z => F z u) z) z := by
    intro u z hz
    have h1 : DifferentiableOn ℂ (fun z => F z u) (Metric.ball z₀ r) := (hF u).mono (Metric.ball_subset_closedBall.trans hrΩ)
    exact (h1.differentiableAt (Metric.isOpen_ball.mem_nhds (hball hz))).hasDerivAt
  have hm : AEStronglyMeasurable (fun u => deriv (fun z => F z u) z₀) (volume : Measure ℝ) := by
    have ht : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) * (r / 2) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (r / 2)
        rw [zero_mul] at h1
        exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h1
      · have : (1 / ((n : ℝ) + 1) * (r / 2) : ℝ) ≠ 0 := by positivity
        exact Complex.ofReal_ne_zero.mpr this
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) u =>
      (((1 / ((n : ℝ) + 1) * (r / 2) : ℝ)) : ℂ)⁻¹ • (F (z₀ + ((1 / ((n : ℝ) + 1) * (r / 2) : ℝ) : ℂ)) u - F z₀ u)) (fun n => ?_)
      (Eventually.of_forall fun u => ((hd u z₀ (Metric.mem_ball_self hr2)).tendsto_slope_zero.comp ht))
    have h2 : z₀ + ((1 / ((n : ℝ) + 1) * (r / 2) : ℝ) : ℂ) ∈ Ω := by
      refine hrΩ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    refine Continuous.aestronglyMeasurable ?_
    have h3 := (hc _ h2).sub (hc z₀ hz₀)
    simp only [smul_eq_mul]
    exact continuous_const.mul h3
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := (volume : Measure ℝ)) (F := F)
    (F' := fun z u => deriv (fun z => F z u) z) (x₀ := z₀) (s := Metric.ball z₀ (r / 2)) (bound := fun u => B u / (r / 2))
    (Metric.ball_mem_nhds z₀ hr2)
    (by
      filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      exact (hc z (hrΩ (Metric.ball_subset_closedBall hz))).aestronglyMeasurable)
    (hB.mono' (hc z₀ hz₀).aestronglyMeasurable (Eventually.of_forall fun u => hFB z₀ (Metric.mem_closedBall_self hr.le) u))
    hm (Eventually.of_forall fun u z hz => ?_) (hB.div_const _) (Eventually.of_forall fun u z hz => hd u z hz)
  · exact h.2.differentiableAt.differentiableWithinAt
  · refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 ?_ fun w hw =>
      hFB w (hsub z hz (Metric.sphere_subset_closedBall hw)) u
    exact ((hF u).mono hrΩ).diffContOnCl_ball (hsub z hz)

/-! ### One explicit Fourier pair -/

/-- `m! / (w (w + 1) ⋯ (w + m))`. -/
noncomputable def bet (m : ℕ) (w : ℂ) : ℂ := (m.factorial : ℂ) * ∏ j ∈ Finset.range (m + 1), (w + j)⁻¹

lemma bet_succ (m : ℕ) {w : ℂ} (hw : 0 < w.re) : bet (m + 1) w = bet m w - bet m (w + 1) := by
  have h0 : ∀ j : ℕ, w + j ≠ 0 := by
    intro j h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  unfold bet
  have h1 : ∏ j ∈ Finset.range (m + 1), (w + 1 + j)⁻¹ = ∏ j ∈ Finset.range (m + 1), (w + ((j + 1 : ℕ) : ℂ))⁻¹ :=
    Finset.prod_congr rfl fun j _ => by push_cast; ring
  rw [h1, Finset.prod_range_succ (fun j : ℕ => (w + (j : ℂ))⁻¹) (m + 1)]
  have h2 := Finset.prod_range_succ' (fun j : ℕ => (w + (j : ℂ))⁻¹) (m + 1)
  rw [Finset.prod_range_succ (fun j : ℕ => (w + (j : ℂ))⁻¹) (m + 1)] at h2
  simp only [Nat.cast_zero, add_zero] at h2
  set A := ∏ j ∈ Finset.range (m + 1), (w + (j : ℂ))⁻¹
  set B := ∏ j ∈ Finset.range (m + 1), (w + ((j + 1 : ℕ) : ℂ))⁻¹
  have hw0 : w ≠ 0 := by simpa using h0 0
  have hm0 := h0 (m + 1)
  have h3 : B = A * (w + ((m + 1 : ℕ) : ℂ))⁻¹ * w := by rw [h2]; field_simp
  rw [h3, Nat.factorial_succ]
  push_cast at hm0 ⊢
  field_simp
  ring

lemma integrableOn_bet (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => ((1 - Real.exp (-t) : ℝ) : ℂ) ^ m * Complex.exp (-(w * t))) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -w.re) (by linarith) 0).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  have h1 : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  have h2 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, Complex.norm_exp]
  have h3 : (-(w * t)).re = -w.re * t := by simp
  rw [h3]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ h1 h2)

lemma integral_bet (m : ℕ) : ∀ {w : ℂ}, 0 < w.re →
    ∫ t in Set.Ioi (0 : ℝ), ((1 - Real.exp (-t) : ℝ) : ℂ) ^ m * Complex.exp (-(w * t)) = bet m w := by
  induction m with
  | zero =>
    intro w hw
    have h := integral_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0
    simp only [pow_zero, one_mul]
    simp only [neg_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at h
    rw [h]
    simp [bet]
  | succ m ih =>
    intro w hw
    have hw1 : 0 < (w + 1).re := by simp; linarith
    rw [bet_succ m hw, ← ih hw, ← ih hw1, ← integral_sub (integrableOn_bet m hw) (integrableOn_bet m hw1)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have h1 : Complex.exp (-((w + 1) * t)) = Complex.exp (-(w * t)) * Complex.exp (-t) := by
      rw [← Complex.exp_add]; ring_nf
    simp only [h1]
    push_cast
    ring

/-- The function `(1 - e^{-t})^m e^{-zt}` for `t > 0`, and zero for `t ≤ 0`. -/
noncomputable def phf (m : ℕ) (z : ℂ) (t : ℝ) : ℂ := ((1 - Real.exp (-max t 0) : ℝ) : ℂ) ^ m * Complex.exp (-(z * t))

lemma phf_pos (m : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    phf m z t = ((1 - Real.exp (-t) : ℝ) : ℂ) ^ m * Complex.exp (-(z * t)) := by rw [phf, max_eq_left ht.le]

lemma phf_neg {m : ℕ} (hm : m ≠ 0) (z : ℂ) {t : ℝ} (ht : t ≤ 0) : phf m z t = 0 := by
  rw [phf, max_eq_right ht]; simp [hm]

lemma continuous_phf (m : ℕ) (z : ℂ) : Continuous (phf m z) := by unfold phf; fun_prop

lemma phf_eq_indicator {m : ℕ} (hm : m ≠ 0) (z : ℂ) : phf m z = (Set.Ioi (0 : ℝ)).indicator fun t =>
    ((1 - Real.exp (-t) : ℝ) : ℂ) ^ m * Complex.exp (-(z * t)) := by
  funext t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), phf_pos m z ht]
  · rw [Set.indicator_of_notMem (by simpa using ht), phf_neg hm z (not_lt.mp ht)]

/-- The Fourier transform of `phf`. -/
noncomputable def betu (m : ℕ) (z : ℂ) (u : ℝ) : ℂ := bet m (z + 2 * Real.pi * u * Complex.I)

lemma fourier_phf {m : ℕ} (hm : m ≠ 0) {z : ℂ} (hz : 0 < z.re) (u : ℝ) : 𝓕 (phf m z) u = betu m z u := by
  have hw : 0 < (z + 2 * Real.pi * u * Complex.I).re := by simpa using hz
  rw [Real.fourier_eq', betu, ← integral_bet m hw, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [phf_eq_indicator hm]
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]

lemma betu_bound (m : ℕ) {z : ℂ} {r B : ℝ} (hr : 0 < r) (hrz : r ≤ z.re) (hB : |z.im| ≤ B) (u : ℝ) :
    ‖betu m z u‖ ≤ (m.factorial * (1 + (1 + B) / r) ^ (m + 1)) * ((1 + |u|) ^ (m + 1))⁻¹ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hK : 0 < 1 + (1 + B) / r := by positivity
  have hu : 0 < 1 + |u| := by positivity
  have h1 : ∀ j : ℕ, ‖(z + 2 * Real.pi * u * Complex.I + j)⁻¹‖ ≤ (1 + (1 + B) / r) * (1 + |u|)⁻¹ := by
    intro j
    set w := z + 2 * Real.pi * u * Complex.I + j
    have hre : r ≤ ‖w‖ := by
      have : w.re = z.re + j := by simp [w]
      have h2 := Complex.re_le_norm w
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have him : |u| ≤ ‖w‖ + B := by
      have h2 : w.im = z.im + 2 * Real.pi * u := by simp [w]
      have h3 := Complex.abs_im_le_norm w
      have h4 : 2 * Real.pi * u = w.im - z.im := by rw [h2]; ring
      have h5 : |2 * Real.pi * u| ≤ |w.im| + |z.im| := by rw [h4]; exact abs_sub _ _
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h5
      have h6 : |u| ≤ 2 * Real.pi * |u| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
      linarith
    have hw0 : 0 < ‖w‖ := hr.trans_le hre
    rw [norm_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hw0 hu, one_mul]
    have h7 : (1 + B) ≤ (1 + B) / r * ‖w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hre (by linarith)
    calc 1 + |u| ≤ ‖w‖ + (1 + B) := by linarith
      _ ≤ ‖w‖ + (1 + B) / r * ‖w‖ := by linarith
      _ = _ := by ring
  rw [betu, bet, norm_mul, norm_prod, Complex.norm_natCast, mul_assoc (m.factorial : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) m.factorial)
  calc ∏ j ∈ Finset.range (m + 1), ‖(z + 2 * Real.pi * u * Complex.I + j)⁻¹‖
      ≤ ∏ _j ∈ Finset.range (m + 1), (1 + (1 + B) / r) * (1 + |u|)⁻¹ :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => h1 j
    _ = _ := by rw [Finset.prod_const, Finset.card_range, mul_pow, inv_pow]

lemma continuous_betu (m : ℕ) {z : ℂ} (hz : 0 < z.re) : Continuous (betu m z) := by
  unfold betu bet
  refine continuous_const.mul (continuous_finsetProd _ fun j _ => Continuous.inv₀ (by fun_prop) fun u h => ?_)
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma differentiableOn_betu (m : ℕ) (u : ℝ) : DifferentiableOn ℂ (fun z => betu m z u) {z | 0 < z.re} := by
  unfold betu bet
  refine DifferentiableOn.const_mul (DifferentiableOn.fun_finsetProd fun j _ => ?_) _
  refine DifferentiableOn.inv (by fun_prop) fun z hz h => ?_
  have hz' : 0 < z.re := hz
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma integrable_inv_pow (N : ℕ) : Integrable fun u : ℝ => (1 + |u|) ^ N * ((1 + |u|) ^ (N + 2 + 1))⁻¹ := by
  have h : Integrable fun u : ℝ => (1 + ‖u‖) ^ (-(3 : ℝ)) := integrable_one_add_norm (by simp)
  refine h.congr (Eventually.of_forall fun u => ?_)
  have hp : (0 : ℝ) < 1 + |u| := by positivity
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg hp.le, show N + 2 + 1 = N + 3 by ring, pow_add, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  norm_cast

lemma integrable_betu {m : ℕ} (hm : m ≠ 0) {z : ℂ} (hz : 0 < z.re) : Integrable (betu m z) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h : Integrable fun u : ℝ => (1 + ‖u‖) ^ (-(2 : ℝ)) := integrable_one_add_norm (by simp)
  refine (h.const_mul ((N + 1).factorial * (1 + (1 + |z.im|) / z.re) ^ (N + 1 + 1))).mono'
    (continuous_betu _ hz).aestronglyMeasurable (Eventually.of_forall fun u => (betu_bound (N + 1) hz le_rfl le_rfl u).trans ?_)
  have hp : (0 : ℝ) < 1 + |u| := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.norm_eq_abs, Real.rpow_neg hp.le]
  refine inv_anti₀ (by positivity) ?_
  norm_cast
  exact pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega)

lemma phf_inversion {m : ℕ} (hm : m ≠ 0) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    phf m z t = ∫ u : ℝ, betu m z u * Complex.exp (2 * Real.pi * u * t * Complex.I) := by
  have hi : Integrable (phf m z) := by
    rw [phf_eq_indicator hm]
    exact (integrableOn_bet m hz).integrable_indicator measurableSet_Ioi
  have hF : 𝓕 (phf m z) = betu m z := funext fun u => fourier_phf hm hz u
  have h := congrFun (Continuous.fourierInv_fourier_eq (continuous_phf m z) hi (by rw [hF]; exact integrable_betu hm hz)) t
  rw [← h, hF, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-! ### The step -/

section step
variable {n : ℕ}

lemma pr_sub_smul (k x e : EE n) (t : ℝ) : pr k (x - t • e) = pr k x - t * pr k e := by
  unfold pr mink
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

lemma ch_sub_smul (k x e : EE n) (t : ℝ) : ch k (x - t • e) = ch k x * Complex.exp (Complex.I * (t * pr k e : ℝ)) := by
  rw [ch, ch, pr_sub_smul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- What the averaging theorem gives for translations in one direction. -/
def AvN (S : 𝓢(EE n, ℂ) →L[ℂ] ℂ) (N : ℕ) : Prop :=
  (∀ g, Continuous fun c => S (tr c g)) ∧ (∀ g, ∃ K : ℝ, 0 ≤ K ∧ ∀ c, ‖S (tr c g)‖ ≤ K * (1 + ‖c‖) ^ N) ∧
    ∀ (e : EE n) (h : ℝ → ℂ) (g G : 𝓢(EE n, ℂ)), Continuous h → Integrable (fun u => ‖h u‖ * (1 + ‖u • e‖) ^ N) →
      (∀ x, G x = ∫ u, h u * g (x - u • e)) → S G = ∫ u, h u * S (tr (u • e) g)

lemma exists_avN (S : 𝓢(EE n, ℂ) →L[ℂ] ℂ) : ∃ N, AvN S N := by
  obtain ⟨N, h1, h2, h3⟩ := average S
  exact ⟨N, h1, h2, fun e h g G hc hi hG => h3 volume ((1 : ℝ →L[ℝ] ℝ).smulRight e) h g G hc hi hG⟩

/-- The fixed positive function of the step. -/
noncomputable def Qf (N : ℕ) (s : ℝ) : ℝ := (1 - Real.exp (-(s + 2))) ^ (N + 2) * Real.exp (-(s + 2))

lemma Qf_pos (N : ℕ) {s : ℝ} (hs : -2 < s) : 0 < Qf N s :=
  mul_pos (pow_pos (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -(s + 2) < 0)]) _) (Real.exp_pos _)

variable {S : 𝓢(EE n, ℂ) →L[ℂ] ℂ} {N : ℕ} {e : EE n} {M : EE n → ℂ}

lemma continuous_prr (e : EE n) : Continuous fun k : EE n => pr k e := by
  unfold pr mink
  fun_prop

lemma continuous_chl (x : EE n) : Continuous fun k : EE n => ch k x := by
  unfold ch
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_prr x))).neg

lemma integrable_exp (hM : Integrable M) (hs : ∀ k, pr k e ≤ -1 → M k = 0) {z : ℂ} (hz : 0 ≤ z.re) (x : EE n) :
    Integrable fun k => M k * Complex.exp (-(z * pr k e)) * ch k x := by
  have hc : Continuous fun k : EE n => Complex.exp (-(z * pr k e)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_prr e))).neg
  have hc2 : Continuous fun k : EE n => ch k x := continuous_chl x
  refine (hM.norm.mul_const (Real.exp z.re)).mono' ((hM.aestronglyMeasurable.mul hc.aestronglyMeasurable).mul
    hc2.aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
  rw [norm_mul, norm_mul, norm_ch, mul_one, Complex.norm_exp]
  by_cases hk : pr k e ≤ -1
  · rw [hs k hk]; simp
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have : (-(z * (pr k e : ℂ))).re = -(z.re * pr k e) := by simp
    rw [this]
    nlinarith [not_le.mp hk]

/-- The averaged functions are Schwartz functions, and the functional vanishes on them for real exponents. -/
lemma exists_avg (hM : Integrable M) (hs : ∀ k, pr k e ≤ -1 → M k = 0)
    (hg : ∀ a : ℝ, 0 ≤ a → ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, M k * Complex.exp (-((a : ℂ) * pr k e)) * ch k x) ∧ S g = 0)
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ∃ G : 𝓢(EE n, ℂ), (∀ x, G x = ∫ k, M k * phf m (a + b * Complex.I) (pr k e + 2) * ch k x) ∧ (b = 0 → S G = 0) := by
  have haj : ∀ j : ℕ, 0 ≤ a + j := fun j => add_nonneg ha (Nat.cast_nonneg j)
  choose g h1 h2 using fun j : ℕ => hg (a + j) (haj j)
  let co : ℕ → ℂ := fun j => (m.choose j : ℂ) * (-1) ^ j * Complex.exp (-(2 * (a + b * Complex.I + j)))
  refine ⟨∑ j ∈ Finset.range (m + 1), co j • tr ((-b) • e) (g j), fun x => ?_, fun hb => ?_⟩
  · have h3 : ∀ j x, tr ((-b) • e) (g j) x = ∫ k, M k * Complex.exp (-((a + b * Complex.I + j) * pr k e)) * ch k x := by
      intro j x
      change g j (x - (-b) • e) = _
      rw [h1]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only
      rw [ch_sub_smul, mul_comm (ch k x), ← mul_assoc, mul_assoc (M k), ← Complex.exp_add]
      congr 3
      push_cast
      ring
    rw [SchwartzMap.sum_apply]
    simp only [SchwartzMap.smul_apply, h3, smul_eq_mul]
    have hint : ∀ j : ℕ, Integrable fun k => co j * (M k * Complex.exp (-((a + b * Complex.I + j) * pr k e)) * ch k x) := fun j =>
      (integrable_exp hM hs (z := a + b * Complex.I + j) (by simpa using haj j) x).const_mul _
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => hint j]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    by_cases hk : pr k e ≤ -1
    · simp [hs k hk]
    · have hk2 : 0 < pr k e + 2 := by linarith [not_le.mp hk]
      simp only
      rw [phf_pos m _ hk2]
      have h4 : ((1 - Real.exp (-(pr k e + 2)) : ℝ) : ℂ) ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-1) ^ j *
          Complex.exp (-(j * (pr k e + 2))) := by
        have h5 := add_pow (-(Complex.exp (-(pr k e + 2)))) 1 m
        have h6 : ((1 - Real.exp (-(pr k e + 2)) : ℝ) : ℂ) = -(Complex.exp (-(pr k e + 2))) + 1 := by push_cast; ring
        rw [h6, h5]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [neg_pow, ← Complex.exp_nat_mul, one_pow]
        ring_nf
      rw [h4, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h7 : Complex.exp (-(2 * (a + b * Complex.I + j))) * Complex.exp (-((a + b * Complex.I + j) * pr k e)) =
          Complex.exp (-(j * (pr k e + 2))) * Complex.exp (-((a + b * Complex.I) * ((pr k e + 2 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [co]
      linear_combination ((m.choose j : ℂ) * (-1) ^ j * M k * ch k x) * h7
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h3 : tr ((-b) • e) (g j) = g j := by ext x; rw [hb]; simp
    rw [h3, map_smul, h2, smul_zero]

/-- The averaged function as an integral of translates. -/
lemma avg_eq (hM : Integrable M) {g₀ : 𝓢(EE n, ℂ)} (hg₀ : ∀ x, g₀ x = ∫ k, M k * ch k x) {m : ℕ} (hm : m ≠ 0) {z : ℂ}
    (hz : 0 < z.re) (x : EE n) : ∫ k, M k * phf m z (pr k e + 2) * ch k x =
      ∫ u : ℝ, betu m z u * Complex.exp (4 * Real.pi * u * Complex.I) * g₀ (x - u • ((2 * Real.pi) • e)) := by
  have hch : Continuous fun k : EE n => ch k x := continuous_chl x
  have e1 : ∀ k u, M k * (betu m z u * Complex.exp (2 * Real.pi * u * (pr k e + 2 : ℝ) * Complex.I)) * ch k x =
      betu m z u * Complex.exp (4 * Real.pi * u * Complex.I) * (M k * ch k (x - u • ((2 * Real.pi) • e))) := by
    intro k u
    have h1 : Complex.exp (2 * Real.pi * u * (pr k e + 2 : ℝ) * Complex.I) =
        Complex.exp (4 * Real.pi * u * Complex.I) * Complex.exp (Complex.I * ((u * (2 * Real.pi)) * pr k e : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [smul_smul, ch_sub_smul, h1]
    ring
  have hF : Integrable (Function.uncurry fun k (u : ℝ) =>
      M k * (betu m z u * Complex.exp (2 * Real.pi * u * (pr k e + 2 : ℝ) * Complex.I)) * ch k x)
      ((volume : Measure (EE n)).prod (volume : Measure ℝ)) := by
    have h1 := hM.mul_prod (integrable_betu hm hz)
    have hc : Continuous fun q : EE n × ℝ => Complex.exp (2 * Real.pi * q.2 * (pr q.1 e + 2 : ℝ) * Complex.I) * ch q.1 x := by
      have h2 : Continuous fun q : EE n × ℝ => pr q.1 e := (continuous_prr e).comp continuous_fst
      refine Continuous.mul (Complex.continuous_exp.comp ?_) (hch.comp continuous_fst)
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (h2.add continuous_const))).mul continuous_const
    have hcn : ∀ q : EE n × ℝ, ‖Complex.exp (2 * Real.pi * q.2 * (pr q.1 e + 2 : ℝ) * Complex.I) * ch q.1 x‖ = 1 := by
      intro q
      rw [norm_mul, norm_ch, mul_one, show (2 * Real.pi * q.2 * (pr q.1 e + 2 : ℝ) * Complex.I : ℂ) =
        ((2 * Real.pi * q.2 * (pr q.1 e + 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    refine h1.norm.mono' ?_ (Eventually.of_forall fun q => ?_)
    · refine (h1.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (Eventually.of_forall fun q => ?_)
      simp only [Function.uncurry, Pi.mul_apply]
      ring
    · have h3 : Function.uncurry (fun k (u : ℝ) =>
          M k * (betu m z u * Complex.exp (2 * Real.pi * u * (pr k e + 2 : ℝ) * Complex.I)) * ch k x) q =
          M q.1 * betu m z q.2 * (Complex.exp (2 * Real.pi * q.2 * (pr q.1 e + 2 : ℝ) * Complex.I) * ch q.1 x) := by
        simp only [Function.uncurry]; ring
      rw [h3, norm_mul _ (Complex.exp _ * _), hcn, mul_one]
  calc ∫ k, M k * phf m z (pr k e + 2) * ch k x
      = ∫ k, ∫ u : ℝ, M k * (betu m z u * Complex.exp (2 * Real.pi * u * (pr k e + 2 : ℝ) * Complex.I)) * ch k x := by
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        simp only
        rw [phf_inversion hm hz, integral_mul_const, integral_const_mul]
    _ = ∫ u : ℝ, ∫ k, M k * (betu m z u * Complex.exp (2 * Real.pi * u * (pr k e + 2 : ℝ) * Complex.I)) * ch k x :=
        integral_integral_swap hF
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [e1]
        rw [integral_const_mul, hg₀]

/-- **The step from Euclidean to real times.** -/
theorem laplace_step (hS : AvN S N) (hM : Integrable M) (hs : ∀ k, pr k e ≤ -1 → M k = 0)
    (hg : ∀ a : ℝ, 0 ≤ a → ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, M k * Complex.exp (-((a : ℂ) * pr k e)) * ch k x) ∧ S g = 0)
    (b : ℝ) : ∃ G : 𝓢(EE n, ℂ),
      (∀ x, G x = ∫ k, M k * Qf N (pr k e) * Complex.exp (-(b * pr k e * Complex.I)) * ch k x) ∧ S G = 0 := by
  obtain ⟨g₀, hg₀', -⟩ := hg 0 le_rfl
  have hg₀ : ∀ x, g₀ x = ∫ k, M k * ch k x := fun x => by rw [hg₀']; simp
  obtain ⟨h1, h2, h3⟩ := hS
  obtain ⟨K, hK, hKb⟩ := h2 g₀
  set e' : EE n := (2 * Real.pi) • e
  let s : ℝ → ℂ := fun u => S (tr (u • e') g₀)
  have hsc : Continuous s := (h1 g₀).comp (continuous_id.smul continuous_const)
  let D : ℝ := (1 + ‖e'‖) ^ N
  have hwt : ∀ u : ℝ, (1 + ‖u • e'‖) ^ N ≤ D * (1 + |u|) ^ N := by
    intro u
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg u, norm_nonneg e', mul_nonneg (abs_nonneg u) (norm_nonneg e')]
  have hexp : ∀ u : ℝ, ‖Complex.exp (4 * Real.pi * u * Complex.I)‖ = 1 := by
    intro u
    rw [show (4 * Real.pi * u * Complex.I : ℂ) = ((4 * Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  let h : ℂ → ℝ → ℂ := fun z u => betu (N + 2) z u * Complex.exp (4 * Real.pi * u * Complex.I)
  have hhc : ∀ z : ℂ, 0 < z.re → Continuous (h z) := fun z hz => (continuous_betu _ hz).mul (by fun_prop)
  let W : ℂ → ℂ := fun z => ∫ u, h z u * s u
  have hSG : ∀ z : ℂ, 0 < z.re → ∀ G : 𝓢(EE n, ℂ), (∀ x, G x = ∫ k, M k * phf (N + 2) z (pr k e + 2) * ch k x) → S G = W z := by
    intro z hz G hG
    refine h3 e' (h z) g₀ G (hhc z hz) ?_ fun x => by rw [hG, avg_eq hM hg₀ (by omega) hz]
    refine ((integrable_inv_pow N).const_mul (((N + 2).factorial * (1 + (1 + |z.im|) / z.re) ^ (N + 2 + 1)) * D)).mono'
      ((hhc z hz).norm.mul ((continuous_const.add (continuous_id.smul continuous_const).norm).pow N)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb1 := betu_bound (N + 2) hz le_rfl le_rfl u
    calc ‖h z u‖ * (1 + ‖u • e'‖) ^ N ≤ (((N + 2).factorial * (1 + (1 + |z.im|) / z.re) ^ (N + 2 + 1)) *
          ((1 + |u|) ^ (N + 2 + 1))⁻¹) * (D * (1 + |u|) ^ N) := by
          refine mul_le_mul ?_ (hwt u) (by positivity) (by positivity)
          change ‖betu (N + 2) z u * Complex.exp (4 * Real.pi * u * Complex.I)‖ ≤ _
          rw [norm_mul, hexp, mul_one]
          exact hb1
      _ = _ := by ring
  have hWd : DifferentiableOn ℂ W {z | 0 < z.re} := by
    refine differentiableOn_param (fun u => ?_) (fun z hz => (hhc z hz).mul hsc) fun z₀ hz₀ => ?_
    · exact ((differentiableOn_betu (N + 2) u).mul_const _).mul_const _
    · have hz₀' : 0 < z₀.re := hz₀
      have hr : 0 < z₀.re / 2 := by linarith
      have hin : ∀ z ∈ Metric.closedBall z₀ (z₀.re / 2), z₀.re / 2 ≤ z.re ∧ |z.im| ≤ |z₀.im| + z₀.re / 2 := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have a1 := (Complex.abs_re_le_norm (z - z₀)).trans hz
        have a2 := (Complex.abs_im_le_norm (z - z₀)).trans hz
        rw [Complex.sub_re] at a1
        rw [Complex.sub_im] at a2
        refine ⟨by linarith [(abs_le.mp a1).1], ?_⟩
        have := abs_add_le (z.im - z₀.im) z₀.im
        rw [sub_add_cancel] at this
        linarith
      refine ⟨z₀.re / 2, hr, fun z hz => hr.trans_le (hin z hz).1, _,
        (integrable_inv_pow N).const_mul (((N + 2).factorial * (1 + (1 + (|z₀.im| + z₀.re / 2)) / (z₀.re / 2)) ^ (N + 2 + 1)) * (K * D)),
        fun z hz u => ?_⟩
      have hb1 := betu_bound (N + 2) hr (hin z hz).1 (hin z hz).2 u
      calc ‖h z u * s u‖ = ‖betu (N + 2) z u‖ * ‖s u‖ := by
            change ‖betu (N + 2) z u * Complex.exp (4 * Real.pi * u * Complex.I) * s u‖ = _
            rw [norm_mul, norm_mul, hexp, mul_one]
        _ ≤ (((N + 2).factorial * (1 + (1 + (|z₀.im| + z₀.re / 2)) / (z₀.re / 2)) ^ (N + 2 + 1)) *
              ((1 + |u|) ^ (N + 2 + 1))⁻¹) * (K * (D * (1 + |u|) ^ N)) := by
            refine mul_le_mul hb1 ((hKb _).trans (mul_le_mul_of_nonneg_left (hwt u) hK)) (norm_nonneg _) ?_
            exact (norm_nonneg _).trans hb1
        _ = _ := by ring
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hreal : ∀ a : ℝ, 0 < a → W a = 0 := by
    intro a ha
    obtain ⟨G, hG, hG0⟩ := exists_avg hM hs hg (N + 2) ha.le 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hG
    rw [← hSG a (by simpa using ha) G hG]
    exact hG0 rfl
  have hW0 : Set.EqOn W 0 {z : ℂ | 0 < z.re} := by
    refine (hWd.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_
    have ht : Tendsto (fun j : ℕ => ((1 + 1 / ((j : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => ?_⟩
      · have a1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
        rw [add_zero] at a1
        exact_mod_cast (Complex.continuous_ofReal.tendsto 1).comp a1
      · have : (1 + 1 / ((j : ℝ) + 1) : ℝ) ≠ 1 := by
          have : 0 < 1 / ((j : ℝ) + 1) := by positivity
          linarith
        intro h
        apply this
        have h' : (((1 + 1 / ((j : ℝ) + 1) : ℝ)) : ℂ) = 1 := h
        exact_mod_cast h'
    exact ht.frequently (Frequently.of_forall fun j => hreal _ (by positivity))
  obtain ⟨G, hG, -⟩ := exists_avg hM hs hg (N + 2) zero_le_one b
  have hz1 : 0 < (((1 : ℝ) : ℂ) + b * Complex.I).re := by simp
  refine ⟨Complex.exp (2 * b * Complex.I) • G, fun x => ?_, ?_⟩
  · rw [SchwartzMap.smul_apply, hG, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    by_cases hk : pr k e ≤ -1
    · simp [hs k hk]
    · have hk2 : 0 < pr k e + 2 := by linarith [not_le.mp hk]
      simp only
      rw [phf_pos _ _ hk2, Qf]
      have h7 : Complex.exp (2 * b * Complex.I) * Complex.exp (-((((1 : ℝ) : ℂ) + b * Complex.I) * ((pr k e + 2 : ℝ) : ℂ))) =
          Complex.exp (-((pr k e + 2 : ℝ) : ℂ)) * Complex.exp (-(b * pr k e * Complex.I)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      push_cast at h7 ⊢
      linear_combination (M k * (1 - Complex.exp (-((pr k e : ℂ) + 2))) ^ (N + 2) * ch k x) * h7
  · rw [map_smul, hSG _ hz1 G hG, hW0 hz1]
    simp

end step

end IsingCompleteness.Span
