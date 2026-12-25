-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockTaylor

/-!
# Iterated differences bound the tail of the spectral measure

If all products of `n` differences `V(s) - 1`, `0 ≤ s ≤ 1`, are small on a vector, then the average `smo V 0` changes the vector by little. Here `|e^{isk} - 1|²` is averaged over `s`: for `|k| ≥ 1` the average is not small.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (V : UGroup X)

/-- The products of differences. -/
noncomputable def diffs : List ℝ → X → X
  | [], x => x
  | s :: l, x => diffs l (V.op s x - x)

/-- The average of `|e^{isk} - 1|²` over `0 ≤ s ≤ 1`. -/
noncomputable def varpi (k : ℝ) : ℝ := ∫ s in Set.Icc (0 : ℝ) 1, (2 - 2 * Real.cos (s * k))

theorem two_cos_nonneg (x : ℝ) : 0 ≤ 2 - 2 * Real.cos x ∧ 2 - 2 * Real.cos x ≤ 4 := by
  have h1 := Real.cos_le_one x
  have h2 := Real.neg_one_le_cos x
  constructor <;> linarith

theorem varpi_nonneg (k : ℝ) : 0 ≤ varpi k := integral_nonneg fun s => (two_cos_nonneg _).1

theorem varpi_eq (k : ℝ) : varpi k = 2 - 2 * ∫ s in (0 : ℝ)..1, Real.cos (s * k) := by
  unfold varpi
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub (by simp) (by
    apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
  simp

theorem sin_le_mul {y : ℝ} (hy : 1 ≤ y) : Real.sin y ≤ 19 / 20 * y := by
  by_cases h : y ≤ 20 / 19
  · have h1 := (abs_le.1 (Real.sin_bound (x := 1) (by norm_num))).2
    have h2 : Real.sin y - Real.sin 1 ≤ y - 1 := by
      rw [Real.sin_sub_sin]
      have h3 : Real.sin ((y - 1) / 2) ≤ (y - 1) / 2 := Real.sin_le (by linarith)
      have h4 : 0 ≤ Real.sin ((y - 1) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])
      have h5 := Real.cos_le_one ((y + 1) / 2)
      nlinarith
    norm_num at h1
    linarith
  · have := Real.sin_le_one y
    linarith

theorem varpi_ge {k : ℝ} (hk : 1 ≤ |k|) : 1 / 10 ≤ varpi k := by
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  have h1 : ∫ s in (0 : ℝ)..1, Real.cos (s * k) = Real.sin k / k := by
    rw [intervalIntegral.integral_comp_mul_right (fun x => Real.cos x) hk0, integral_cos]
    simp [div_eq_inv_mul]
  rw [varpi_eq, h1]
  have h2 : Real.sin k / k ≤ 19 / 20 := by
    rcases le_or_gt 0 k with h | h
    · rw [abs_of_nonneg h] at hk
      rw [div_le_iff₀ (by linarith)]; exact sin_le_mul hk
    · rw [abs_of_neg h] at hk
      have h3 := sin_le_mul hk
      rw [Real.sin_neg] at h3
      rw [div_le_iff_of_neg h]; linarith
  linarith

theorem varpi_continuous : Continuous varpi := by
  have h : varpi = fun k => 2 - 2 * ∫ s in (0 : ℝ)..1, Real.cos (s * k) := funext varpi_eq
  rw [h]
  refine continuous_const.sub (continuous_const.mul ?_)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

theorem varpi_le (k : ℝ) : varpi k ≤ 4 := by
  have h1 : varpi k ≤ ∫ _ in Set.Icc (0 : ℝ) 1, (4 : ℝ) := by
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)) (by simp) measurableSet_Icc fun s _ => (two_cos_nonneg _).2
  simpa using h1

variable {V}

/-- The vector `y` has the density `w` with respect to the measure `μ`. -/
def Dens (V : UGroup X) (μ : Measure ℝ) (w : ℝ → ℝ) (y : X) : Prop := ∀ t : ℝ, ⟪y, V.op t y⟫_ℂ = ∫ k, (w k : ℂ) * Complex.exp (Complex.I * (t * k : ℝ)) ∂μ

theorem op_inner (s t : ℝ) (y : X) : ⟪V.op s y, V.op t y⟫_ℂ = ⟪y, V.op (t - s) y⟫_ℂ := by
  have h1 : V.op t y = V.op s (V.op (t - s) y) := by
    rw [← ContinuousLinearMap.comp_apply, ← V.add, add_sub_cancel]
  rw [h1]
  exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (V.op s)).1 (V.norm s) _ _

theorem dens_int {μ : Measure ℝ} [IsFiniteMeasure μ] {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ} (hC : ∀ k, |w k| ≤ C) (t : ℝ) : Integrable (fun k => (w k : ℂ) * Complex.exp (Complex.I * (t * k : ℝ))) μ := by
  refine (integrable_const C).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun k => ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  exact hC k

/-- A difference multiplies the density. -/
theorem Dens.diff {μ : Measure ℝ} [IsFiniteMeasure μ] {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ} (hC : ∀ k, |w k| ≤ C) {y : X} (h : Dens V μ w y) (s : ℝ) :
    Dens V μ (fun k => w k * (2 - 2 * Real.cos (s * k))) (V.op s y - y) := fun t => by
  have h1 : ⟪V.op s y - y, V.op t (V.op s y - y)⟫_ℂ = 2 * ⟪y, V.op t y⟫_ℂ - ⟪y, V.op (t - s) y⟫_ℂ - ⟪y, V.op (t + s) y⟫_ℂ := by
    have h2 : V.op t (V.op s y) = V.op (t + s) y := by rw [← ContinuousLinearMap.comp_apply, ← V.add]
    rw [map_sub, h2, inner_sub_left, inner_sub_right, inner_sub_right, op_inner, op_inner, add_sub_cancel_right]
    ring
  have ha := (dens_int (μ := μ) hw hC t).const_mul 2
  have hb := dens_int (μ := μ) hw hC (t - s)
  have hc := dens_int (μ := μ) hw hC (t + s)
  rw [h1, h t, h (t - s), h (t + s), ← integral_const_mul, ← integral_sub ha hb]
  refine (integral_sub (ha.sub hb) hc).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [Pi.sub_apply]
  have e1 : Complex.exp (Complex.I * (((t - s) * k : ℝ) : ℂ)) = Complex.exp (Complex.I * ((t * k : ℝ) : ℂ)) * Complex.exp (-((s * k : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (Complex.I * (((t + s) * k : ℝ) : ℂ)) = Complex.exp (Complex.I * ((t * k : ℝ) : ℂ)) * Complex.exp (((s * k : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : ((Real.cos (s * k) : ℝ) : ℂ) = (Complex.exp (((s * k : ℝ) : ℂ) * Complex.I) + Complex.exp (-((s * k : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  rw [e1, e2]
  push_cast at e3 ⊢
  rw [e3]
  ring

theorem Dens.norm_sq {μ : Measure ℝ} {w : ℝ → ℝ} {y : X} (h : Dens V μ w y) : ‖y‖ ^ 2 = ∫ k, w k ∂μ := by
  have h1 := h 0
  have h2 : V.op 0 y = y := by rw [V.zero]; rfl
  have h3 : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2, h3] at h1
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

/-- The bound of the iterated differences is a bound of a weighted mass. -/
theorem diffs_mass {μ : Measure ℝ} [IsFiniteMeasure μ] (n : ℕ) : ∀ (w : ℝ → ℝ) (y : X) (e : ℝ) (C : ℝ), Continuous w → (∀ k, 0 ≤ w k) → (∀ k, w k ≤ C) → Dens V μ w y →
    (∀ l : List ℝ, l.length = n → (∀ s ∈ l, s ∈ Set.Icc (0 : ℝ) 1) → ‖diffs V l y‖ ≤ e) → ∫ k, w k * varpi k ^ n ∂μ ≤ e ^ 2 := by
  induction n with
  | zero =>
    intro w y e C _ _ _ hD h
    simp only [pow_zero, mul_one]
    rw [← hD.norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h [] rfl (by simp)) 2
  | succ n ih =>
    intro w y e C hw hw0 hwC hD h
    have hC0 : 0 ≤ C := (hw0 0).trans (hwC 0)
    have habs : ∀ k, |w k| ≤ C := fun k => by rw [abs_of_nonneg (hw0 k)]; exact hwC k
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ k, w k * (2 - 2 * Real.cos (s * k)) * varpi k ^ n ∂μ ≤ e ^ 2 := fun s hs => by
      refine ih _ (V.op s y - y) e (C * 4) (by fun_prop) (fun k => mul_nonneg (hw0 k) (two_cos_nonneg _).1)
        (fun k => mul_le_mul (hwC k) (two_cos_nonneg _).2 (two_cos_nonneg _).1 hC0) (hD.diff hw habs s) fun l hl hl' => ?_
      exact h (s :: l) (by simp [hl]) (by
        intro s' hs'
        rcases List.mem_cons.1 hs' with rfl | h2
        · exact hs
        · exact hl' s' h2)
    -- the mean over `s`
    have hvn := varpi_continuous.pow n
    have hf : Integrable (Function.uncurry fun (s : ℝ) (k : ℝ) => w k * (2 - 2 * Real.cos (s * k)) * varpi k ^ n) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) := by
      refine (integrable_const (C * 4 * 4 ^ n)).mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => ?_)
      · have := varpi_continuous
        unfold Function.uncurry
        fun_prop
      · simp only [Function.uncurry]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hw0 _) (two_cos_nonneg _).1) (pow_nonneg (varpi_nonneg _) n))]
        exact mul_le_mul (mul_le_mul (hwC _) (two_cos_nonneg _).2 (two_cos_nonneg _).1 hC0) (pow_le_pow_left₀ (varpi_nonneg _) (varpi_le _) n) (pow_nonneg (varpi_nonneg _) n) (by positivity)
    have h2 := integral_integral_swap hf
    have h3 : ∫ k, w k * varpi k ^ (n + 1) ∂μ = ∫ k, (∫ s in Set.Icc (0 : ℝ) 1, w k * (2 - 2 * Real.cos (s * k)) * varpi k ^ n) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only
      rw [integral_mul_const, integral_const_mul, pow_succ]
      change _ = w k * varpi k * varpi k ^ n
      ring
    rw [h3, ← h2]
    have h4 : ∫ s in Set.Icc (0 : ℝ) 1, ∫ k, w k * (2 - 2 * Real.cos (s * k)) * varpi k ^ n ∂μ ≤ ∫ _ in Set.Icc (0 : ℝ) 1, e ^ 2 :=
      setIntegral_mono_on hf.integral_prod_left (by simp) measurableSet_Icc h1
    simpa using h4

/-- The transform of `G_0`. -/
noncomputable def gHat (k : ℝ) : ℂ := ∫ u, gg 0 u * Complex.exp (Complex.I * (u * k : ℝ))

theorem gHat_norm (k : ℝ) : ‖gHat k‖ ≤ cG 0 := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun u => ?_)))
  simp only
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem gHat_continuous : Continuous gHat := by
  refine continuous_of_dominated (bound := fun u => ‖gg 0 u‖) (fun k => (Continuous.aestronglyMeasurable (by have := (gg 0).continuous; fun_prop))) (fun k => Eventually.of_forall fun u => ?_) (gg_int 0).norm
    (Eventually.of_forall fun u => by fun_prop)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The norm of the change by the average. -/
theorem smo_dens {μ : Measure ℝ} [IsFiniteMeasure μ] {x : X} (h : Dens V μ (fun _ => 1) x) : ‖x - smo V 0 x‖ ^ 2 = ∫ k, ‖1 - gHat k‖ ^ 2 ∂μ := by
  have hA : ∀ t, ⟪x, V.op t x⟫_ℂ = ∫ k, Complex.exp (Complex.I * (t * k : ℝ)) ∂μ := fun t => by simpa using h t
  have hgi := gg_int 0
  have hgc := (gg 0).continuous
  -- the integrals over the group and over the spectrum
  have hF : ∀ (h : ℝ → ℂ) (φ : ℝ → ℂ), Continuous h → Integrable h → Continuous φ → (∃ C, ∀ k, ‖φ k‖ ≤ C) → ∀ c : ℝ,
      ∫ u, h u * (∫ k, φ k * Complex.exp (Complex.I * (c * u * k : ℝ)) ∂μ) = ∫ k, φ k * (∫ u, h u * Complex.exp (Complex.I * (c * u * k : ℝ))) ∂μ := by
    rintro h φ hh hhi hφ ⟨C, hC⟩ c
    have hi : Integrable (Function.uncurry fun (u k : ℝ) => h u * (φ k * Complex.exp (Complex.I * (c * u * k : ℝ)))) (volume.prod μ) := by
      have h1 : Integrable (fun p : ℝ × ℝ => ‖h p.1‖ * C) (volume.prod μ) := hhi.norm.mul_prod (integrable_const C)
      refine h1.mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    have h2 := integral_integral_swap hi
    simp only [integral_const_mul] at h2
    rw [h2]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  set Y := smo V 0 x with hY
  have hi := smo_int V 0 x
  have e1 : ∀ t, ⟪V.op t x, Y⟫_ℂ = ∫ k, gHat k * Complex.exp (Complex.I * (-1 * t * k : ℝ)) ∂μ := fun t => by
    have h1 : ⟪V.op t x, Y⟫_ℂ = ∫ u, ⟪V.op t x, gg 0 u • V.op u x⟫_ℂ := (integral_inner hi _).symm
    rw [h1]
    have h2 := hF (gg 0) (fun k => Complex.exp (Complex.I * (-1 * t * k : ℝ))) hgc hgi (by fun_prop) ⟨1, fun k => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]⟩ 1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) (h2.trans (integral_congr_ae (Eventually.of_forall fun k => ?_)))
    · simp only
      rw [inner_smul_right, op_inner, hA]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    · simp only [one_mul]
      rw [mul_comm]; rfl
  have e2 : ⟪x, Y⟫_ℂ = ∫ k, gHat k ∂μ := by
    have h1 := e1 0
    have h2 : V.op 0 x = x := by rw [V.zero]; rfl
    rw [h2] at h1
    simpa using h1
  have e3 : ⟪Y, Y⟫_ℂ = ∫ k, gHat k * (starRingEnd ℂ) (gHat k) ∂μ := by
    have h1 : ⟪Y, Y⟫_ℂ = (starRingEnd ℂ) (∫ u, ⟪Y, gg 0 u • V.op u x⟫_ℂ) := by
      rw [integral_inner hi Y, inner_conj_symm]
      rfl
    rw [h1, ← integral_conj]
    have h2 := hF (fun u => (starRingEnd ℂ) (gg 0 u)) gHat (Complex.continuous_conj.comp hgc) ((LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hgi) gHat_continuous ⟨_, gHat_norm⟩ (-1)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) (h2.trans (integral_congr_ae (Eventually.of_forall fun k => ?_)))
    · simp only
      rw [inner_conj_symm, inner_smul_left, e1]
    · simp only
      congr 1
      unfold gHat
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp
  have hb : Integrable gHat μ := (integrable_const (cG 0)).mono' gHat_continuous.aestronglyMeasurable (Eventually.of_forall gHat_norm)
  have hb' : Integrable (fun k => (starRingEnd ℂ) (gHat k)) μ := (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hb
  have hb2 : Integrable (fun k => gHat k * (starRingEnd ℂ) (gHat k)) μ := by
    refine (integrable_const (cG 0 * cG 0)).mono' (gHat_continuous.mul (Complex.continuous_conj.comp gHat_continuous)).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (gHat_norm k) (gHat_norm k) (norm_nonneg _) (cG_nonneg 0)
  have h1 : ((‖x - Y‖ ^ 2 : ℝ) : ℂ) = ((∫ k, ‖1 - gHat k‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have h2 : ((‖x - Y‖ ^ 2 : ℝ) : ℂ) = ⟪x - Y, x - Y⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h3 : ⟪x, x⟫_ℂ = ∫ _, (1 : ℂ) ∂μ := by
      have h4 := hA 0
      have h5 : V.op 0 x = x := by rw [V.zero]; rfl
      rw [h5] at h4
      simpa using h4
    have h6 : ⟪Y, x⟫_ℂ = ∫ k, (starRingEnd ℂ) (gHat k) ∂μ := by rw [← inner_conj_symm, e2, integral_conj]
    rw [h2, inner_sub_left, inner_sub_right, inner_sub_right, h3, e2, h6, e3, ← integral_complex_ofReal, ← integral_sub (integrable_const _) hb, ← integral_sub hb' hb2]
    refine (integral_sub ((integrable_const (1 : ℂ)).sub hb) (hb'.sub hb2)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [Pi.sub_apply]
    have h7 : ((‖1 - gHat k‖ ^ 2 : ℝ) : ℂ) = (1 - gHat k) * (starRingEnd ℂ) (1 - gHat k) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h7, map_sub, map_one]
    ring
  exact_mod_cast h1

/-- **Iterated differences bound the tail.** -/
theorem tail_of_diffs (n : ℕ) {x : X} {e : ℝ} (h : ∀ l : List ℝ, l.length = n → (∀ s ∈ l, s ∈ Set.Icc (0 : ℝ) 1) → ‖diffs V l x‖ ≤ e) :
    ‖x - smo V 0 x‖ ≤ (1 + cG 0) * 10 ^ n * e := by
  obtain ⟨μ, hμ, hm⟩ := V.exists_spectral x
  have hD : Dens V μ (fun _ => 1) x := fun t => by rw [hm t]; simp
  have he : 0 ≤ e := (norm_nonneg _).trans (h (List.replicate n 0) (by simp) (by simp +contextual))
  have h1 := diffs_mass n (fun _ => 1) x e 1 continuous_const (fun _ => zero_le_one) (fun _ => le_rfl) hD h
  simp only [one_mul] at h1
  have hc := cG_nonneg 0
  have h2 : ‖x - smo V 0 x‖ ^ 2 ≤ ((1 + cG 0) * 10 ^ n * e) ^ 2 := by
    rw [smo_dens hD]
    have h3 : ∀ k, ‖1 - gHat k‖ ^ 2 ≤ (1 + cG 0) ^ 2 * 10 ^ n * varpi k ^ n := fun k => by
      by_cases hk : |k| ≤ 1
      · have h4 : gHat k = 1 := gg_one k hk
        rw [h4, sub_self, norm_zero, zero_pow two_ne_zero]
        have := varpi_nonneg k
        positivity
      · have h4 := varpi_ge (not_le.1 hk).le
        have h5 : ‖1 - gHat k‖ ≤ 1 + cG 0 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [gHat_norm k])
        have h6 : 1 ≤ 10 ^ n * varpi k ^ n := by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
        calc _ ≤ (1 + cG 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
          _ ≤ (1 + cG 0) ^ 2 * (10 ^ n * varpi k ^ n) := le_mul_of_one_le_right (by positivity) h6
          _ = _ := by ring
    have hvi : Integrable (fun k => varpi k ^ n) μ := by
      refine (integrable_const (4 ^ n : ℝ)).mono' (varpi_continuous.pow n).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (varpi_nonneg k) n)]
      exact pow_le_pow_left₀ (varpi_nonneg k) (varpi_le k) n
    have hli : Integrable (fun k => ‖1 - gHat k‖ ^ 2) μ := by
      refine (hvi.const_mul ((1 + cG 0) ^ 2 * 10 ^ n)).mono' ((continuous_const.sub gHat_continuous).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h3 k
    refine (integral_mono hli (hvi.const_mul _) h3).trans ?_
    rw [integral_const_mul]
    calc _ ≤ (1 + cG 0) ^ 2 * 10 ^ n * e ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 + cG 0) ^ 2 * (10 ^ n) ^ 2 * e ^ 2 := by
        have : (10 : ℝ) ^ n ≤ (10 ^ n) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        gcongr
      _ = _ := by ring
  exact le_of_abs_le (abs_le_of_sq_le_sq h2 (by positivity))

end

end Blk

end IsingCompleteness
