-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsStrip

/-!
# Interpolation for imaginary times of a unitary group, and weak limits
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {V V' : UGroup X}

/-- The group with the reversed time. -/
lemma expAt_neg (h : ∀ τ, V'.op τ = V.op (-τ)) {u v : X} (hv : V'.ExpAt 1 u v) : V.ExpAt (-1) u v := by
  obtain ⟨F, h1, h2, ⟨C, h3⟩, h4, h5⟩ := hv
  have e1 : ∀ w : ℂ, w.re ∈ Set.uIcc (0 : ℝ) (-1) → (-w).re ∈ Set.uIcc (0 : ℝ) 1 := fun w hw => by
    rw [Set.uIcc_of_ge (by norm_num)] at hw
    rw [Set.uIcc_of_le zero_le_one, Complex.neg_re]
    constructor <;> linarith [hw.1, hw.2]
  refine ⟨fun w => F (-w), h1.comp continuous_neg.continuousOn e1, h2.comp differentiable_neg.differentiableOn fun w hw => ?_, ⟨C, fun w hw => h3 _ (e1 w hw)⟩, fun t => ?_, ?_⟩
  · have hw' : w.re ∈ Set.Ioo (min (0 : ℝ) (-1)) (max 0 (-1)) := hw
    rw [min_eq_right (by norm_num), max_eq_left (by norm_num)] at hw'
    change (-w).re ∈ Set.Ioo (min (0 : ℝ) 1) (max 0 1)
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one, Complex.neg_re]
    constructor <;> linarith [hw'.1, hw'.2]
  · have h6 := h4 (-t)
    rw [h, neg_neg] at h6
    rw [← h6]; congr 1; push_cast; ring
  · rw [← h5]; congr 1; push_cast; ring

/-- The group with another speed. -/
lemma expAt_scale {x : ℝ} (hx : x ≠ 0) (h : ∀ τ, V'.op τ = V.op (τ * x)) {u v : X} (hv : V'.ExpAt 1 u v) : V.ExpAt x u v := by
  obtain ⟨F, h1, h2, ⟨C, h3⟩, h4, h5⟩ := hv
  have hre : ∀ w : ℂ, (w * ((x⁻¹ : ℝ) : ℂ)).re = w.re * x⁻¹ := fun w => by simp
  have e1 : ∀ w : ℂ, w.re ∈ Set.uIcc 0 x → (w * ((x⁻¹ : ℝ) : ℂ)).re ∈ Set.uIcc (0 : ℝ) 1 := fun w hw => by
    rw [hre, Set.uIcc_of_le zero_le_one]
    rcases lt_or_gt_of_ne hx with h0 | h0
    · rw [Set.uIcc_of_ge h0.le] at hw
      have h6 : x⁻¹ < 0 := inv_lt_zero.2 h0
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hw.2 h6.le, by
        have := mul_le_mul_of_nonpos_right hw.1 h6.le; rwa [mul_inv_cancel₀ hx] at this⟩
    · rw [Set.uIcc_of_le h0.le] at hw
      have h6 : 0 < x⁻¹ := inv_pos.2 h0
      exact ⟨mul_nonneg hw.1 h6.le, by have := mul_le_mul_of_nonneg_right hw.2 h6.le; rwa [mul_inv_cancel₀ hx] at this⟩
  have hm : Continuous fun w : ℂ => w * ((x⁻¹ : ℝ) : ℂ) := by fun_prop
  have hmd : Differentiable ℂ fun w : ℂ => w * ((x⁻¹ : ℝ) : ℂ) := by fun_prop
  refine ⟨fun w => F (w * ((x⁻¹ : ℝ) : ℂ)), h1.comp hm.continuousOn e1, h2.comp hmd.differentiableOn fun w hw => ?_, ⟨C, fun w hw => h3 _ (e1 w hw)⟩, fun t => ?_, ?_⟩
  · have hw' : w.re ∈ Set.Ioo (min 0 x) (max 0 x) := hw
    change (w * ((x⁻¹ : ℝ) : ℂ)).re ∈ Set.Ioo (min (0 : ℝ) 1) (max 0 1)
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one, hre]
    rcases lt_or_gt_of_ne hx with h0 | h0
    · rw [min_eq_right h0.le, max_eq_left h0.le] at hw'
      have h6 : x⁻¹ < 0 := inv_lt_zero.2 h0
      exact ⟨mul_pos_of_neg_of_neg hw'.2 h6, by have := mul_lt_mul_of_neg_right hw'.1 h6; rwa [mul_inv_cancel₀ hx] at this⟩
    · rw [min_eq_left h0.le, max_eq_right h0.le] at hw'
      have h6 : 0 < x⁻¹ := inv_pos.2 h0
      exact ⟨mul_pos hw'.1 h6, by have := mul_lt_mul_of_pos_right hw'.2 h6; rwa [mul_inv_cancel₀ hx] at this⟩
  · have h6 := h4 (t * x⁻¹)
    rw [h, inv_mul_cancel_right₀ hx] at h6
    rw [← h6]; congr 1; push_cast; ring
  · rw [← h5]
    change F ((x : ℂ) * ((x⁻¹ : ℝ) : ℂ)) = F ((1 : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hx]

/-- The case of the angle zero. -/
lemma expAt_zero (u : X) : V.ExpAt 0 u u := by
  refine ⟨fun w => V.op w.im u, ((V.cont u).comp Complex.continuous_im).continuousOn, fun w hw => ?_, ⟨‖u‖, fun w _ => (V.norm _ _).le⟩, fun t => by simp, ?_⟩
  · have hw' : w.re ∈ Set.Ioo (min (0 : ℝ) 0) (max 0 0) := hw
    rw [min_self, max_self, Set.Ioo_self] at hw'
    exact absurd hw' (Set.notMem_empty _)
  · simp only [Complex.ofReal_zero, Complex.zero_im]; rw [V.zero]; rfl

lemma three_lines_half {F : ℂ → X} (h1 : ContinuousOn F {z | |z.re| ≤ 1}) (h2 : DifferentiableOn ℂ F {z | |z.re| < 1}) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (h3 : ∀ z, |z.re| ≤ 1 → ‖F z‖ ≤ M) (h4 : ∀ t : ℝ, ‖F (t * Complex.I)‖ ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : ‖F x‖ ≤ M * (m / M) ^ (1 / 2 : ℝ) := by
  have hM : 0 < M := hm.trans_le hmM
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆ {z : ℂ | |z.re| ≤ 1} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le (Complex.continuous_re.abs) continuous_const)
    have hz' : z.re ∈ Set.Ioo (0 : ℝ) 1 := hz
    change |z.re| ≤ 1
    rw [abs_of_pos hz'.1]; exact hz'.2.le
  have hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1) := ⟨h2.mono fun z hz => by
    have hz' : z.re ∈ Set.Ioo (0 : ℝ) 1 := hz
    change |z.re| < 1
    rw [abs_of_pos hz'.1]; exact hz'.2, h1.mono hcl⟩
  have hin : ∀ z : ℂ, z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 → |z.re| ≤ 1 := fun z hz => by
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    rw [abs_of_nonneg hz'.1]; exact hz'.2
  have h5 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F (z := (x : ℂ)) (a := m) (b := M)
    (by change ((x : ℂ)).re ∈ Set.Icc (0 : ℝ) 1; rw [Complex.ofReal_re]; exact ⟨hx0, by linarith⟩) hd
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact h3 z (hin z hz)⟩
    (fun z hz => by
      have hz' : z.re = 0 := hz
      have : z = ((z.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [hz']
      rw [this]; exact h4 _)
    (fun z hz => h3 z (by have hz' : z.re = 1 := hz; rw [hz', abs_one]))
  rw [Complex.ofReal_re] at h5
  refine h5.trans ?_
  have h6 : m ^ (1 - x) * M ^ x = M * (m / M) ^ (1 - x) := by
    rw [Real.div_rpow hm.le hM.le, mul_div_assoc', eq_div_iff (Real.rpow_pos_of_pos hM _).ne', mul_assoc, ← Real.rpow_add hM]
    rw [show x + (1 - x) = 1 by ring, Real.rpow_one]; ring
  rw [h6]
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hM).2 hmM) (by linarith)

/-- **Interpolation.** A small vector that is in the domains of `e^{K}` and `e^{-K}` with bounded images has small images under `e^{xK}`, `|x| ≤ 1/2`. -/
theorem interp {y y₁ y₂ : X} (h1 : V.ExpAt 1 y y₁) (h2 : V.ExpAt (-1) y y₂) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hy : ‖y‖ ≤ m) (hy₁ : ‖y₁‖ ≤ M) (hy₂ : ‖y₂‖ ≤ M)
    {x : ℝ} (hx : |x| ≤ 1 / 2) {w : X} (hw : V.ExpAt x y w) : ‖w‖ ≤ M * (m / M) ^ (1 / 2 : ℝ) := by
  obtain ⟨F, f1, f2, f3, f4, _, _, f7⟩ := V.expAt_strip 1 M one_pos y y₁ y₂ h1 h2 hy₁ hy₂ (hy.trans hmM)
  have e1 : w = F x := V.expAt_unique x y _ _ hw (f7 x (by linarith))
  rw [e1]
  have f4' : ∀ t : ℝ, ‖F (t * Complex.I)‖ ≤ m := fun t => by rw [f4, V.norm]; exact hy
  rcases le_total 0 x with h0 | h0
  · exact three_lines_half f1 f2 hm hmM f3 f4' h0 ((le_abs_self x).trans hx)
  · have hneg : ∀ z : ℂ, |(-z).re| = |z.re| := fun z => by rw [Complex.neg_re, abs_neg]
    have g := three_lines_half (F := fun z => F (-z)) (f1.comp continuous_neg.continuousOn fun z hz => by
        change |(-z).re| ≤ 1; rw [hneg]; exact hz) (f2.comp differentiable_neg.differentiableOn fun z hz => by
        change |(-z).re| < 1; rw [hneg]; exact hz) hm hmM (fun z hz => f3 _ (by rw [hneg]; exact hz)) (fun t => by
        have := f4' (-t); rwa [Complex.ofReal_neg, neg_mul] at this) (x := -x) (by linarith) ((neg_le_abs x).trans hx)
    have e2 : -((-x : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
    simp only [e2] at g
    exact g

end

/-- A bound for almost all members of a sequence passes to the weak limit. -/
lemma dist_le_of_weak {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (L : X →L[ℂ] Y) (a : Y) {w : ℕ → X} {v : X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ⟪x, w (φ n)⟫_ℂ) atTop (𝓝 ⟪x, v⟫_ℂ))
    (hb : ∀ᶠ n in atTop, ‖a - L (w n)‖ ≤ C) : ‖a - L v‖ ≤ C := by
  set e := a - L v with he
  obtain ⟨φ, hφ, h1⟩ := h (ContinuousLinearMap.adjoint L e)
  simp only [ContinuousLinearMap.adjoint_inner_left] at h1
  have h2 : Tendsto (fun n => ⟪e, a - L (w (φ n))⟫_ℂ) atTop (𝓝 ⟪e, e⟫_ℂ) := by
    simp only [inner_sub_right]
    conv in 𝓝 _ => rw [show ⟪e, e⟫_ℂ = ⟪e, a⟫_ℂ - ⟪e, L v⟫_ℂ by rw [← inner_sub_right]]
    exact tendsto_const_nhds.sub h1
  have h3 : ‖⟪e, e⟫_ℂ‖ ≤ ‖e‖ * C := le_of_tendsto h2.norm ((hφ.tendsto_atTop.eventually hb).mono fun n hn =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h3
  have h4 : ‖((‖e‖ : ℝ) : ℂ)‖ = ‖e‖ := by rw [Complex.norm_real, norm_norm]
  have h5 : ‖e‖ ^ 2 ≤ ‖e‖ * C := by
    have h6 : ‖((‖e‖ : ℝ) : ℂ)‖ ^ 2 ≤ ‖e‖ * C := h3
    rwa [h4] at h6
  by_cases h0 : ‖e‖ = 0
  · rw [h0]; exact hC
  · have h6 : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end IsingCompleteness.LimB
