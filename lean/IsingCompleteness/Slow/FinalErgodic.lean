-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Means over the time of compact operators

The means `N⁻¹ ∑_{j < N} |⟨b, W^j x⟩|²` tend to zero uniformly for unit vectors `x`, if the spectral measure of `b` has no atoms (Wiener). The quadratic
form of a compact operator is bounded by finitely many such squares.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The quadratic form of a compact operator is bounded by finitely many squares, up to `ε`. -/
theorem compact_form {C : H →L[ℂ] H} (hC : IsCompactOperator C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset H) (κ : ℝ), 0 ≤ κ ∧ ∀ y, ‖⟪y, C y⟫_ℂ‖ ≤ κ * ∑ c ∈ s, ‖⟪c, y⟫_ℂ‖ ^ 2 + ε * ‖y‖ ^ 2 := by
  have hK : IsCompact (closure (C '' Metric.closedBall 0 1)) := hC.isCompact_closure_image_closedBall 1
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨ht.toFinset, 1 / (2 * ε), by positivity, ?_⟩
  -- unit vectors
  have key : ∀ y : H, ‖y‖ ≤ 1 → ‖⟪y, C y⟫_ℂ‖ ≤ 1 / (2 * ε) * ∑ c ∈ ht.toFinset, ‖⟪c, y⟫_ℂ‖ ^ 2 + ε := by
    intro y hy
    have h1 : C y ∈ closure (C '' Metric.closedBall 0 1) := subset_closure ⟨y, by simpa using hy, rfl⟩
    obtain ⟨c, hc, hcy⟩ := Set.mem_iUnion₂.1 (hcov h1)
    rw [Metric.mem_ball, dist_eq_norm] at hcy
    have h2 : ⟪y, C y⟫_ℂ = ⟪y, c⟫_ℂ + ⟪y, C y - c⟫_ℂ := by rw [← inner_add_right]; congr 1; abel
    have h3 : ‖⟪y, C y - c⟫_ℂ‖ ≤ ε / 2 := (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg y, norm_nonneg (C y - c)])
    have h4 : ‖⟪y, c⟫_ℂ‖ = ‖⟪c, y⟫_ℂ‖ := norm_inner_symm _ _
    have h5 : ‖⟪c, y⟫_ℂ‖ ≤ 1 / (2 * ε) * ‖⟪c, y⟫_ℂ‖ ^ 2 + ε / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖⟪c, y⟫_ℂ‖ - ε)]
    have h6 : ‖⟪c, y⟫_ℂ‖ ^ 2 ≤ ∑ c ∈ ht.toFinset, ‖⟪c, y⟫_ℂ‖ ^ 2 :=
      Finset.single_le_sum (f := fun c => ‖⟪c, y⟫_ℂ‖ ^ 2) (fun _ _ => by positivity) (ht.mem_toFinset.2 hc)
    calc ‖⟪y, C y⟫_ℂ‖ ≤ ‖⟪y, c⟫_ℂ‖ + ‖⟪y, C y - c⟫_ℂ‖ := by rw [h2]; exact norm_add_le _ _
      _ ≤ (1 / (2 * ε) * ‖⟪c, y⟫_ℂ‖ ^ 2 + ε / 2) + ε / 2 := add_le_add (h4 ▸ h5) h3
      _ = 1 / (2 * ε) * ‖⟪c, y⟫_ℂ‖ ^ 2 + ε := by ring
      _ ≤ _ := by gcongr
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hz := key ((‖y‖⁻¹ : ℂ) • y) (by rw [norm_smul]; simp [hn.ne'])
  have e1 : ‖⟪((‖y‖⁻¹ : ℂ)) • y, C (((‖y‖⁻¹ : ℂ)) • y)⟫_ℂ‖ = (‖y‖ ^ 2)⁻¹ * ‖⟪y, C y⟫_ℂ‖ := by
    rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul]
    simp only [map_inv₀, Complex.conj_ofReal, norm_inv, Complex.norm_real, norm_norm]
    ring
  have e2 : ∀ c : H, ‖⟪c, ((‖y‖⁻¹ : ℂ)) • y⟫_ℂ‖ ^ 2 = (‖y‖ ^ 2)⁻¹ * ‖⟪c, y⟫_ℂ‖ ^ 2 := by
    intro c
    rw [inner_smul_right, norm_mul]
    simp only [norm_inv, Complex.norm_real, norm_norm]
    ring
  rw [e1, Finset.sum_congr rfl fun c _ => e2 c, ← Finset.mul_sum] at hz
  have h2 : 0 < ‖y‖ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hz h2.le
  rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul] at this
  refine this.trans (le_of_eq ?_)
  field_simp

/-- The mean of the squares `|⟨b_j, x⟩|²` is bounded by the Gram matrix of the vectors `b_j`. -/
theorem sum_sq_le (N : ℕ) (b : ℕ → H) (x : H) :
    ∑ j ∈ Finset.range N, ‖⟪b j, x⟫_ℂ‖ ^ 2 ≤ Real.sqrt (∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖⟪b j, b l⟫_ℂ‖ ^ 2) * ‖x‖ ^ 2 := by
  set S := ∑ j ∈ Finset.range N, ‖⟪b j, x⟫_ℂ‖ ^ 2 with hS
  set G := ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖⟪b j, b l⟫_ℂ‖ ^ 2 with hG
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  set v := ∑ j ∈ Finset.range N, ⟪b j, x⟫_ℂ • b j with hv
  have h1 : ⟪v, x⟫_ℂ = (S : ℂ) := by
    rw [hv, sum_inner, hS]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have h2 : S ≤ ‖v‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) v x
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have h3 : ‖v‖ ^ 2 ≤ S * Real.sqrt G := by
    have e1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, (starRingEnd ℂ) ⟪b j, x⟫_ℂ * (⟪b l, x⟫_ℂ * ⟪b j, b l⟫_ℂ) := by
      have : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [this, hv, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right]
    have e2 : ‖v‖ ^ 2 ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, (‖⟪b p.1, x⟫_ℂ‖ * ‖⟪b p.2, x⟫_ℂ‖) * ‖⟪b p.1, b p.2⟫_ℂ‖ := by
      have : ‖v‖ ^ 2 = ‖((‖v‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [this, e1, Finset.sum_product]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      rw [norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
    have e3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N ×ˢ Finset.range N) (fun p => ‖⟪b p.1, x⟫_ℂ‖ * ‖⟪b p.2, x⟫_ℂ‖) fun p => ‖⟪b p.1, b p.2⟫_ℂ‖
    have e4 : ∑ p ∈ Finset.range N ×ˢ Finset.range N, (‖⟪b p.1, x⟫_ℂ‖ * ‖⟪b p.2, x⟫_ℂ‖) ^ 2 = S ^ 2 := by
      rw [Finset.sum_product, sq, hS, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    have e5 : ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖⟪b p.1, b p.2⟫_ℂ‖ ^ 2 = G := by rw [Finset.sum_product]
    rw [e4, e5] at e3
    have e6 : ∑ p ∈ Finset.range N ×ˢ Finset.range N, (‖⟪b p.1, x⟫_ℂ‖ * ‖⟪b p.2, x⟫_ℂ‖) * ‖⟪b p.1, b p.2⟫_ℂ‖ ≤ S * Real.sqrt G := by
      refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
      rwa [mul_pow, Real.sq_sqrt hG0]
    exact e2.trans e6
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have h4 : S ^ 2 ≤ S * Real.sqrt G * ‖x‖ ^ 2 := by
    calc S ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h5 : S * S ≤ S * (Real.sqrt G * ‖x‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h5 hpos

end

/-- The means of the powers of a number of modulus one that is not one tend to zero. -/
theorem mean_pow_tendsto {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : Tendsto (fun N : ℕ => ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, z ^ j‖) atTop (nhds 0) := by
  have hz1 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hb : ∀ N : ℕ, ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, z ^ j‖ ≤ (2 / ‖z - 1‖) * (N : ℝ)⁻¹ := fun N => by
    rw [norm_mul, geom_sum_eq h1, norm_div, norm_inv, Complex.norm_natCast, mul_comm]
    gcongr
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz]; norm_num
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 / ‖z - 1‖)

/-- `e^{i x}` for a real number `x`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem ee_norm (x : ℝ) : ‖ee x‖ = 1 := by rw [ee, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by simp only [ee]; rw [← Complex.exp_add]; push_cast; ring_nf

theorem ee_neg (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  simp only [ee]; rw [← Complex.exp_conj]; simp

theorem ee_nat (j : ℕ) (x : ℝ) : ee (j * x) = ee x ^ j := by simp only [ee]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

theorem ee_continuous : Continuous ee := by unfold ee; fun_prop

theorem ee_sub_le (x y : ℝ) : ‖ee x - ee y‖ ≤ |x - y| := by
  have h : ee x - ee y = ee y * (ee (x - y) - 1) := by rw [mul_sub, ← ee_add, mul_one]; ring_nf
  rw [h, norm_mul, ee_norm, one_mul, ee]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **Wiener's lemma** for a function `f` of the points: if the sets `{e^{i f(m)} = e^{i f(m')}}` have measure zero, the means of the squares of the Fourier coefficients tend to zero. -/
theorem wiener {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ m', μ {m | ee (f m - f m') = 1} = 0) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖∫ m, ee (((j : ℝ) - l) * f m) ∂μ‖ ^ 2) atTop (nhds 0) := by
  let D : Ω × Ω → ℝ := fun p => f p.1 - f p.2
  have hD : Measurable D := (hf.comp measurable_fst).sub (hf.comp measurable_snd)
  let Φ : ℕ → Ω × Ω → ℝ := fun N p => ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ee (D p) ^ j‖ ^ 2
  have hint : ∀ r : ℝ, Integrable (fun p : Ω × Ω => ee (r * D p)) (μ.prod μ) := fun r =>
    (integrable_const (1 : ℝ)).mono' (ee_continuous.measurable.comp (hD.const_mul r)).aestronglyMeasurable (Eventually.of_forall fun p => (ee_norm _).le)
  -- the square of a coefficient is an integral over pairs
  have h1 : ∀ r : ℝ, ((‖∫ m, ee (r * f m) ∂μ‖ ^ 2 : ℝ) : ℂ) = ∫ p, ee (r * D p) ∂(μ.prod μ) := fun r => by
    have e1 : (fun p : Ω × Ω => ee (r * D p)) = fun p => ee (r * f p.1) * (starRingEnd ℂ) (ee (r * f p.2)) := by
      funext p; rw [ee_neg, ← ee_add]; congr 1; simp only [D]; ring
    rw [e1, integral_prod_mul (fun m => ee (r * f m)) fun m => (starRingEnd ℂ) (ee (r * f m)), integral_conj, RCLike.mul_conj]
    push_cast; rfl
  have h2 : ∀ N : ℕ, ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖∫ m, ee (((j : ℝ) - l) * f m) ∂μ‖ ^ 2 = ∫ p, Φ N p ∂(μ.prod μ) := fun N => by
    have e2 : ∀ p, ((Φ N p : ℝ) : ℂ) = ((N : ℂ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ee (((j : ℝ) - l) * D p) := fun p => by
      have : ((Φ N p : ℝ) : ℂ) = ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ee (D p) ^ j) * (starRingEnd ℂ) ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ee (D p) ^ j) := by
        rw [RCLike.mul_conj]; simp only [Φ]; push_cast; rfl
      rw [this, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      have e3 : (∑ j ∈ Finset.range N, ee (D p) ^ j) * ∑ l ∈ Finset.range N, (starRingEnd ℂ) (ee (D p) ^ l) =
          ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ee (((j : ℝ) - l) * D p) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [map_pow, ee_neg, ← ee_nat, ← ee_nat, ← ee_add]; congr 1; ring
      rw [← e3]; ring
    have e4 : ((∫ p, Φ N p ∂(μ.prod μ) : ℝ) : ℂ) = ((N : ℂ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ((‖∫ m, ee (((j : ℝ) - l) * f m) ∂μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, integral_congr_ae (Eventually.of_forall e2), integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint _]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun l _ => hint _]
      exact Finset.sum_congr rfl fun l _ => (h1 _).symm
    refine Complex.ofReal_injective ?_
    rw [e4]
    push_cast
    rfl
  simp_rw [h2]
  have hz : ∀ᵐ p ∂(μ.prod μ), ee (D p) ≠ 1 := by
    have hm : MeasurableSet {p : Ω × Ω | ee (D p) = 1} := (ee_continuous.measurable.comp hD) (measurableSet_singleton 1)
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Measure.prod_apply_symm hm]
    refine (lintegral_congr fun m' => ?_).trans lintegral_zero
    exact h0 m'
  have h3 := tendsto_integral_of_dominated_convergence (μ := μ.prod μ) (F := Φ) (f := fun _ => 0) (fun _ => 1)
    (fun N => by
      have : Measurable (Φ N) := ((measurable_const.mul (Finset.measurable_sum _ fun j _ => (ee_continuous.measurable.comp hD).pow_const j)).norm).pow_const 2
      exact this.aestronglyMeasurable)
    (integrable_const _)
    (fun N => Eventually.of_forall fun p => by
      have h4 : ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ee (D p) ^ j‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have : ‖∑ j ∈ Finset.range N, ee (D p) ^ j‖ ≤ N := by
          refine (norm_sum_le _ _).trans ?_
          simp [norm_pow, ee_norm]
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          rw [inv_mul_le_iff₀ hN', mul_one]; exact this
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (norm_nonneg _) h4)
    (hz.mono fun p hp => by
      have := (mean_pow_tendsto (ee_norm (D p)) hp).pow 2
      simpa [Φ] using this)
  simpa using h3

end IsingCompleteness.Fin6
