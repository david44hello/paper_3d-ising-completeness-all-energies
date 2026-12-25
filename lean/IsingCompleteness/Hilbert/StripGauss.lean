-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian means of an orbit, and the analytic continuation of the orbit

`U` is a continuous curve with `⟪U s, U t⟫ = ∫ e^{i(t-s)k} dμ(k)`, for example the orbit `V s u` of a vector under a unitary group with spectral measure `μ`. The Gaussian mean `mean a z` is
`e^{zK - aK²/2} u`, an entire function of `z`; for `a → 0` it gives the function `e^{zK} u` on every strip where the exponential moments of `μ` are finite.
-/

@[expose] public section

namespace IsingCompleteness.StripGauss
open scoped InnerProductSpace Topology ENNReal Real
open MeasureTheory Filter

/-- The Fourier transform with the sign of `e^{itK}`. -/
noncomputable def hat (g : ℝ → ℂ) (k : ℝ) : ℂ := ∫ t, g t * Complex.exp (Complex.I * (t * k : ℝ))

lemma norm_cis (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℝ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

lemma hat_integrand {g : ℝ → ℂ} (hg : Integrable g) (k : ℝ) : Integrable fun t => g t * Complex.exp (Complex.I * (t * k : ℝ)) :=
  hg.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => (norm_cis _).le)

lemma hat_continuous {g : ℝ → ℂ} (hg : Integrable g) : Continuous (hat g) := by
  refine continuous_of_dominated (bound := fun t => ‖g t‖) (fun k => (hat_integrand hg k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun t => ?_) hg.norm (Eventually.of_forall fun t => by fun_prop)
  rw [norm_mul, norm_cis, mul_one]

lemma hat_bound {g : ℝ → ℂ} (k : ℝ) : ‖hat g k‖ ≤ ∫ t, ‖g t‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun t => ?_)))
  simp only [norm_mul, norm_cis, mul_one]

lemma fub (μ : Measure ℝ) [IsFiniteMeasure μ] {g h : ℝ → ℂ} (hg : Integrable g) (hh : Integrable h μ) (e : ℝ → ℝ → ℂ) (he : Continuous (Function.uncurry e)) (h1 : ∀ s k, ‖e s k‖ ≤ 1) :
    ∫ s, g s * ∫ k, h k * e s k ∂μ = ∫ k, (h k * ∫ s, g s * e s k) ∂μ := by
  have h2 : Integrable (Function.uncurry fun s k => g s * h k * e s k) (volume.prod μ) :=
    (hg.mul_prod hh).mul_bdd (c := 1) he.aestronglyMeasurable (Eventually.of_forall fun p => h1 p.1 p.2)
  have h3 := integral_integral_swap h2
  calc ∫ s, g s * ∫ k, h k * e s k ∂μ = ∫ s, ∫ k, g s * h k * e s k ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [← integral_const_mul, mul_assoc]
    _ = ∫ k, (∫ s, g s * h k * e s k) ∂μ := h3
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        simp only [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s => by ring)

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- An orbit with spectral measure `μ`. -/
structure Orbit (U : ℝ → X) (μ : Measure ℝ) : Prop where
  cont : Continuous U
  fin : IsFiniteMeasure μ
  inner : ∀ s t : ℝ, ⟪U s, U t⟫_ℂ = ∫ k, Complex.exp (Complex.I * ((t - s) * k : ℝ)) ∂μ

variable {U : ℝ → X} {μ : Measure ℝ}

omit [CompleteSpace X] in
lemma Orbit.norm_sq (h : Orbit U μ) (s : ℝ) : ‖U s‖ ^ 2 = μ.real Set.univ := by
  have h1 := h.inner s s
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp only [sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const] at h1
  rw [Complex.real_smul, mul_one] at h1
  exact Complex.ofReal_injective (by push_cast; exact h1)

omit [CompleteSpace X] in
lemma Orbit.norm_eq (h : Orbit U μ) (s : ℝ) : ‖U s‖ = ‖U 0‖ := by
  have h1 := (h.norm_sq s).trans (h.norm_sq 0).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

lemma Orbit.integrable (h : Orbit U μ) {g : ℝ → ℂ} (hg : Integrable g) : Integrable fun s => g s • U s :=
  hg.smul_bdd ‖U 0‖ h.cont.aestronglyMeasurable (Eventually.of_forall fun s => (h.norm_eq s).le)

/-- `⟪V s u, g(K) u⟫`. -/
lemma Orbit.inner_mean (h : Orbit U μ) {g : ℝ → ℂ} (hg : Integrable g) (s : ℝ) :
    ⟪U s, ∫ t, g t • U t⟫_ℂ = ∫ k, hat g k * Complex.exp (-(Complex.I * (s * k : ℝ))) ∂μ := by
  have := h.fin
  rw [← integral_inner (h.integrable hg)]
  simp_rw [inner_smul_right, h.inner]
  have h1 : ∀ t k : ℝ, Complex.exp (Complex.I * ((t - s) * k : ℝ)) = Complex.exp (-(Complex.I * (s * k : ℝ))) * Complex.exp (Complex.I * (t * k : ℝ)) := fun t k => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h1]
  have h2 : Integrable (fun k : ℝ => Complex.exp (-(Complex.I * (s * k : ℝ)))) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun k => ?_)
    rw [show -(Complex.I * ((s * k : ℝ) : ℂ)) = Complex.I * ((-(s * k) : ℝ) : ℂ) by push_cast; ring, norm_cis]
  rw [fub μ hg h2 (fun t k => Complex.exp (Complex.I * (t * k : ℝ))) (by fun_prop) (fun s k => (norm_cis _).le)]
  exact integral_congr_ae (Eventually.of_forall fun k => mul_comm _ _)

/-- `⟪g₁(K) u, g₂(K) u⟫ = ∫ conj ĝ₁ ĝ₂ dμ`. -/
lemma Orbit.inner_means (h : Orbit U μ) {g₁ g₂ : ℝ → ℂ} (h1 : Integrable g₁) (h2 : Integrable g₂) :
    ⟪∫ t, g₁ t • U t, ∫ t, g₂ t • U t⟫_ℂ = ∫ k, hat g₂ k * (starRingEnd ℂ) (hat g₁ k) ∂μ := by
  have := h.fin
  rw [← inner_conj_symm (𝕜 := ℂ), ← integral_inner (𝕜 := ℂ) (h.integrable h1), ← integral_conj]
  simp_rw [inner_smul_right, map_mul, inner_conj_symm, h.inner_mean h2]
  have h3 : Integrable (hat g₂) μ := Integrable.of_bound (hat_continuous h2).aestronglyMeasurable _ (Eventually.of_forall hat_bound)
  have h4 : Integrable fun t => (starRingEnd ℂ) (g₁ t) := by
    refine h1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [RCLike.norm_conj]
  rw [fub μ h4 h3 (fun t k => Complex.exp (-(Complex.I * (t * k : ℝ)))) (by fun_prop) (fun s k => by
    rw [show -(Complex.I * ((s * k : ℝ) : ℂ)) = Complex.I * ((-(s * k) : ℝ) : ℂ) by push_cast; ring, norm_cis])]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  congr 1
  rw [hat, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, neg_mul]

lemma Orbit.norm_mean (h : Orbit U μ) {g : ℝ → ℂ} (hg : Integrable g) : ‖∫ t, g t • U t‖ ^ 2 = ∫ k, ‖hat g k‖ ^ 2 ∂μ := by
  have h1 := h.inner_means hg hg
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp_rw [Complex.mul_conj'] at h1
  have h2 : ((‖∫ t, g t • U t‖ ^ 2 : ℝ) : ℂ) = ((∫ k, ‖hat g k‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; exact h1
  exact_mod_cast h2

/-- `‖(g(K) - V t) u‖`. -/
lemma Orbit.norm_mean_sub (h : Orbit U μ) {g : ℝ → ℂ} (hg : Integrable g) (t : ℝ) :
    ‖(∫ s, g s • U s) - U t‖ ^ 2 = ∫ k, ‖hat g k - Complex.exp (Complex.I * (t * k : ℝ))‖ ^ 2 ∂μ := by
  have := h.fin
  have i1 : Integrable (hat g) μ := Integrable.of_bound (hat_continuous hg).aestronglyMeasurable _ (Eventually.of_forall hat_bound)
  have i2 : Integrable (fun k => ‖hat g k‖ ^ 2) μ :=
    Integrable.of_bound ((hat_continuous hg).norm.pow 2).aestronglyMeasurable ((∫ t, ‖g t‖) ^ 2) (Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hat_bound k) 2)
  have i3 : Integrable (fun k => hat g k * Complex.exp (-(Complex.I * (t * k : ℝ)))) μ :=
    i1.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun k => by
      rw [show -(Complex.I * ((t * k : ℝ) : ℂ)) = Complex.I * ((-(t * k) : ℝ) : ℂ) by push_cast; ring, norm_cis])
  rw [@norm_sub_sq ℂ, h.norm_mean hg, h.norm_sq t, ← inner_conj_symm, h.inner_mean hg t]
  have e1 : ∀ k : ℝ, ‖hat g k - Complex.exp (Complex.I * (t * k : ℝ))‖ ^ 2 = ‖hat g k‖ ^ 2 - 2 * (hat g k * Complex.exp (-(Complex.I * (t * k : ℝ)))).re + 1 := fun k => by
    rw [@norm_sub_sq ℂ, norm_cis, one_pow]
    congr 3
    rw [← inner_conj_symm, RCLike.conj_re, RCLike.inner_apply, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rfl
  simp_rw [e1]
  have i4 : Integrable (fun k => (hat g k * Complex.exp (-(Complex.I * (t * k : ℝ)))).re) μ := i3.re
  have i5 : Integrable (fun k => ‖hat g k‖ ^ 2 - 2 * (hat g k * Complex.exp (-(Complex.I * (t * k : ℝ)))).re) μ := i2.sub (i4.const_mul 2)
  rw [integral_add i5 (integrable_const _), integral_sub i2 (i4.const_mul 2), integral_const_mul, integral_const]
  have e2 : ∫ k, (hat g k * Complex.exp (-(Complex.I * (t * k : ℝ)))).re ∂μ = (∫ k, hat g k * Complex.exp (-(Complex.I * (t * k : ℝ))) ∂μ).re := integral_re i3
  rw [e2, RCLike.conj_re, smul_eq_mul, mul_one]
  rfl

/-! ### The Gaussian functions -/

/-- `e^{zk - ak²/2}` is the Fourier transform of this function. -/
noncomputable def gauss (a : ℝ) (z : ℂ) (s : ℝ) : ℂ := (((√(2 * π * a))⁻¹ : ℝ) : ℂ) * Complex.exp (-(s + Complex.I * z) ^ 2 / (2 * a))

lemma gauss_eq {a : ℝ} (ha : 0 < a) (z : ℂ) (s : ℝ) (c : ℂ) :
    Complex.exp (-(s + Complex.I * z) ^ 2 / (2 * a)) * Complex.exp (c * s) = Complex.exp (-(1 / (2 * a : ℂ)) * (s : ℂ) ^ 2 + (c - Complex.I * z / a) * s + z ^ 2 / (2 * a)) := by
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  rw [← Complex.exp_add]; congr 1; field_simp
  linear_combination (-z ^ 2) * Complex.I_sq

lemma re_aux {a : ℝ} (ha : 0 < a) : 0 < (1 / (2 * a : ℂ)).re := by
  have : (1 / (2 * a : ℂ)) = ((1 / (2 * a) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]; positivity

lemma gauss_integrable {a : ℝ} (ha : 0 < a) (z : ℂ) : Integrable (gauss a z) := by
  refine Integrable.const_mul ?_ _
  refine (integrable_cexp_quadratic (re_aux ha) (0 - Complex.I * z / a) (z ^ 2 / (2 * a))).congr (Eventually.of_forall fun s => ?_)
  simp only
  rw [← gauss_eq ha z s 0, zero_mul, Complex.exp_zero, mul_one]

lemma gauss_hat {a : ℝ} (ha : 0 < a) (z : ℂ) (k : ℝ) : hat (gauss a z) k = Complex.exp (z * k - a * k ^ 2 / 2) := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h1 : ∀ s : ℝ, gauss a z s * Complex.exp (Complex.I * (s * k : ℝ)) =
      (((√(2 * π * a))⁻¹ : ℝ) : ℂ) * Complex.exp (-(1 / (2 * a : ℂ)) * (s : ℂ) ^ 2 + (Complex.I * k - Complex.I * z / a) * s + z ^ 2 / (2 * a)) := fun s => by
    rw [← gauss_eq ha, gauss, mul_assoc]; congr 3; push_cast; ring
  rw [hat]
  simp_rw [h1]
  rw [integral_const_mul, integral_cexp_quadratic (by rw [Complex.neg_re, neg_lt_zero]; exact re_aux ha), neg_neg]
  have h2 : (π / (1 / (2 * a : ℂ))) ^ (1 / 2 : ℂ) = ((√(2 * π * a) : ℝ) : ℂ) := by
    have h3 : (π / (1 / (2 * a : ℂ))) = ((2 * π * a : ℝ) : ℂ) := by push_cast; field_simp
    rw [h3, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  have h4 : (√(2 * π * a) : ℝ) ≠ 0 := by positivity
  rw [h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h4, Complex.ofReal_one, one_mul]
  congr 1
  field_simp
  linear_combination (4 * (k * a - z) ^ 2) * Complex.I_sq

lemma gauss_norm {a : ℝ} (z : ℂ) (s : ℝ) : ‖gauss a z s‖ = (√(2 * π * a))⁻¹ * Real.exp (-((s - z.im) ^ 2 - z.re ^ 2) / (2 * a)) := by
  rw [gauss, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_exp]
  congr 2
  have h1 : (2 * a : ℂ) = ((2 * a : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.div_ofReal_re]
  congr 1
  simp [pow_two]
  ring

lemma gauss_zero (a : ℝ) (s : ℝ) : gauss a 0 s = (((√(2 * π * a))⁻¹ * Real.exp (-s ^ 2 / (2 * a)) : ℝ) : ℂ) := by
  rw [gauss, mul_zero, add_zero]; push_cast; rfl

lemma gauss_axis (a t s : ℝ) : gauss a (t * Complex.I) s = gauss a 0 (s - t) := by
  rw [gauss, gauss]; congr 3
  push_cast; linear_combination (-(t * Complex.I ^ 2 - t + 2 * s) * t) * Complex.I_sq

/-- The Gaussian mean of the orbit. -/
noncomputable def mean (U : ℝ → X) (a : ℝ) (z : ℂ) : X := ∫ s, gauss a z s • U s

lemma Orbit.mean_differentiable (h : Orbit U μ) {a : ℝ} (ha : 0 < a) : Differentiable ℂ (mean U a) := by
  intro z₀
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  set R : ℝ := ‖z₀‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set F' : ℂ → ℝ → X := fun z s => (gauss a z s * (-(Complex.I * (s + Complex.I * z)) / a)) • U s with hF'
  set bound : ℝ → ℝ := fun s => ((√(2 * π * a))⁻¹ * Real.exp (R ^ 2 / a) * ‖U 0‖ / a) * (|s| * Real.exp (-(1 / (4 * a)) * s ^ 2) + R * Real.exp (-(1 / (4 * a)) * s ^ 2)) with hb
  have hbi : Integrable bound := by
    refine Integrable.const_mul (Integrable.add ?_ ((integrable_exp_neg_mul_sq (by positivity)).const_mul R)) _
    refine (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * a))).norm.congr (Eventually.of_forall fun s => ?_)
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have hgc : ∀ z, Continuous (gauss a z) := fun z => by unfold gauss; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z s => gauss a z s • U s) (F' := F') (bound := bound) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => ((hgc z).smul h.cont).aestronglyMeasurable) (h.integrable (gauss_integrable ha z₀)) ?_ (Eventually.of_forall fun s z hz => ?_) hbi
    (Eventually.of_forall fun s z hz => ?_)).2.differentiableAt
  · refine Continuous.aestronglyMeasurable (Continuous.smul ((hgc z₀).mul (by fun_prop)) h.cont)
  · have hz1 : ‖z‖ ≤ R := by
      have h1 : ‖z - z₀‖ < 1 := by rwa [← dist_eq_norm]
      have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
      linarith
    have hx : z.re ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]) ((le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz1))
    have hy : z.im ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [neg_abs_le z.im, Complex.abs_im_le_norm z]) ((le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hz1))
    have e1 : ‖gauss a z s‖ ≤ (√(2 * π * a))⁻¹ * (Real.exp (R ^ 2 / a) * Real.exp (-(1 / (4 * a)) * s ^ 2)) := by
      rw [gauss_norm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [div_add' _ _ _ ha.ne', div_le_div_iff₀ (by positivity) ha]
      have h3 : -(1 / (4 * a)) * s ^ 2 * a = -(s ^ 2 / 4) := by field_simp
      rw [h3]
      nlinarith [sq_nonneg (s - 2 * z.im)]
    have e2 : ‖-(Complex.I * (s + Complex.I * z)) / (a : ℂ)‖ ≤ (|s| + R) / a := by
      rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) ha.le
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      linarith
    rw [hF', hb]; simp only
    rw [norm_smul, norm_mul, h.norm_eq]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans (le_of_eq ?_)
    ring
  · have h1 : HasDerivAt (fun z : ℂ => gauss a z s) (gauss a z s * (-(Complex.I * (s + Complex.I * z)) / a)) z := by
      have h2 : HasDerivAt (fun z : ℂ => -(s + Complex.I * z) ^ 2 / (2 * a)) (-(Complex.I * (s + Complex.I * z)) / a) z := by
        have h3 : HasDerivAt (fun z : ℂ => (s : ℂ) + Complex.I * z) Complex.I z := by
          simpa using ((hasDerivAt_id z).const_mul Complex.I).const_add (s : ℂ)
        refine ((h3.pow 2).neg.div_const (2 * a : ℂ)).congr_deriv ?_
        field_simp
        simp
        ring
      refine ((h2.cexp).const_mul _).congr_deriv ?_
      rw [gauss]; ring
    exact h1.smul_const (U s)

end

/-! ### Exponential moments -/

/-- The regularization parameters `1/(n+1)`. -/
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_anti {n m : ℕ} (h : n ≤ m) : eps m ≤ eps n := one_div_le_one_div_of_le (by positivity) (by simpa using h)
lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Fatou: bounds for the regularized moments give the moment. -/
lemma moment (μ : Measure ℝ) [IsFiniteMeasure μ] (β M : ℝ) (h : ∀ n, ∫ k, Real.exp (2 * β * k - eps n * k ^ 2) ∂μ ≤ M) :
    Integrable (fun k => Real.exp (2 * β * k)) μ ∧ ∫ k, Real.exp (2 * β * k) ∂μ ≤ M := by
  have hM : 0 ≤ M := (integral_nonneg fun k => (Real.exp_pos _).le).trans (h 0)
  have hi : ∀ n, Integrable (fun k => Real.exp (2 * β * k - eps n * k ^ 2)) μ := fun n => by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (β ^ 2 / eps n)) (Eventually.of_forall fun k => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ (eps_pos n)]
    nlinarith [sq_nonneg (eps n * k - β)]
  have h1 : ∫⁻ k, ENNReal.ofReal (Real.exp (2 * β * k)) ∂μ ≤ ENNReal.ofReal M := by
    have h2 := lintegral_liminf_le (μ := μ) (u := atTop) (f := fun (n : ℕ) k => ENNReal.ofReal (Real.exp (2 * β * k - eps n * k ^ 2))) (fun n => by fun_prop)
    have h3 : ∀ k : ℝ, liminf (fun n => ENNReal.ofReal (Real.exp (2 * β * k - eps n * k ^ 2))) atTop = ENNReal.ofReal (Real.exp (2 * β * k)) := fun k => by
      refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ?_))
      simpa using (eps_lim.mul_const (k ^ 2)).const_sub (2 * β * k)
    simp_rw [h3] at h2
    refine h2.trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun k => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (h n)
  have h4 : Integrable (fun k => Real.exp (2 * β * k)) μ := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun k => (Real.exp_pos _).le)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h4, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (Eventually.of_forall fun k => (Real.exp_pos _).le)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h1

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {U : ℝ → X} {μ : Measure ℝ}

lemma hat_norm {a : ℝ} (ha : 0 < a) (z : ℂ) (k : ℝ) : ‖hat (gauss a z) k‖ ^ 2 = Real.exp (2 * z.re * k - a * k ^ 2) := by
  rw [gauss_hat ha, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have : (z * k - a * k ^ 2 / 2 : ℂ).re = z.re * k - a * k ^ 2 / 2 := by
    have h1 : (a * k ^ 2 / 2 : ℂ) = ((a * k ^ 2 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.sub_re, Complex.re_mul_ofReal, Complex.ofReal_re]
  rw [this]; push_cast; ring

lemma Orbit.norm_gauss (h : Orbit U μ) {a : ℝ} (ha : 0 < a) (z : ℂ) : ‖mean U a z‖ ^ 2 = ∫ k, Real.exp (2 * z.re * k - a * k ^ 2) ∂μ := by
  rw [mean, h.norm_mean (gauss_integrable ha z)]
  simp_rw [hat_norm ha]

lemma Orbit.norm_mean_le (h : Orbit U μ) {a : ℝ} (ha : 0 < a) (z : ℂ) : ‖mean U a z‖ ≤ Real.exp (z.re ^ 2 / (2 * a)) * ‖U 0‖ := by
  have := h.fin
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h.norm_gauss ha, mul_pow, h.norm_sq, ← Real.exp_nat_mul]
  calc ∫ k, Real.exp (2 * z.re * k - a * k ^ 2) ∂μ ≤ ∫ _, Real.exp (((2 : ℕ) : ℝ) * (z.re ^ 2 / (2 * a))) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun k => (Real.exp_pos _).le) (integrable_const _) (Eventually.of_forall fun k => Real.exp_le_exp.2 ?_)
        have e1 : ((2 : ℕ) : ℝ) * (z.re ^ 2 / (2 * a)) = z.re ^ 2 / a := by push_cast; field_simp
        rw [e1, le_div_iff₀ ha]
        nlinarith [sq_nonneg (a * k - z.re)]
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- The function that controls all errors. -/
noncomputable def err (μ : Measure ℝ) (p q : ℝ) (n : ℕ) : ℝ := ∫ k, (Real.exp (2 * p * k) + Real.exp (2 * q * k)) * (1 - Real.exp (-(eps n * k ^ 2 / 2))) ∂μ

lemma err_lim (p q : ℝ) (Ip : Integrable (fun k => Real.exp (2 * p * k)) μ) (Iq : Integrable (fun k => Real.exp (2 * q * k)) μ) : Tendsto (err μ p q) atTop (𝓝 0) := by
  have h1 := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun (n : ℕ) k => (Real.exp (2 * p * k) + Real.exp (2 * q * k)) * (1 - Real.exp (-(eps n * k ^ 2 / 2)))) (f := fun _ => 0)
    (fun k => Real.exp (2 * p * k) + Real.exp (2 * q * k)) (fun n => Continuous.aestronglyMeasurable (by fun_prop)) (Ip.add Iq) (fun n => Eventually.of_forall fun k => by
      have h2 : Real.exp (-(eps n * k ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := eps_pos n; rw [neg_nonpos]; positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      refine mul_le_of_le_one_right (by positivity) ?_
      linarith [Real.exp_pos (-(eps n * k ^ 2 / 2))]) (Eventually.of_forall fun k => by
      have h2 : Tendsto (fun n => Real.exp (-(eps n * k ^ 2 / 2))) atTop (𝓝 1) := by
        have h3 : Tendsto (fun n => -(eps n * k ^ 2 / 2)) atTop (𝓝 0) := by
          simpa using ((eps_lim.mul_const (k ^ 2)).div_const 2).neg
        have h4 := (Real.continuous_exp.tendsto 0).comp h3
        rw [Real.exp_zero] at h4; exact h4
      simpa using (h2.const_sub 1).const_mul (Real.exp (2 * p * k) + Real.exp (2 * q * k)))
  rw [integral_zero] at h1; exact h1

lemma exp_le_sum {p q x : ℝ} (h1 : p ≤ x) (h2 : x ≤ q) (k : ℝ) : Real.exp (2 * x * k) ≤ Real.exp (2 * p * k) + Real.exp (2 * q * k) := by
  rcases le_total 0 k with hk | hk
  · have : Real.exp (2 * x * k) ≤ Real.exp (2 * q * k) := Real.exp_le_exp.2 (by nlinarith)
    linarith [Real.exp_pos (2 * p * k)]
  · have : Real.exp (2 * x * k) ≤ Real.exp (2 * p * k) := Real.exp_le_exp.2 (by nlinarith)
    linarith [Real.exp_pos (2 * q * k)]

/-- Pointwise estimate for differences: `|e^{zk}|² (A - B)²` with `D ≤ A, B ≤ 1`. -/
lemma point_err {p q : ℝ} {z : ℂ} (h1 : p ≤ z.re) (h2 : z.re ≤ q) (k : ℝ) {A B D : ℝ} (hD : 0 ≤ D) (hA : D ≤ A) (hA' : A ≤ 1) (hB : D ≤ B) (hB' : B ≤ 1) :
    ‖Complex.exp (z * k) * ((A : ℂ) - (B : ℂ))‖ ^ 2 ≤ (Real.exp (2 * p * k) + Real.exp (2 * q * k)) * (1 - D) := by
  rw [norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp, Complex.re_mul_ofReal, ← Real.exp_nat_mul]
  have e1 : ((2 : ℕ) : ℝ) * (z.re * k) = 2 * z.re * k := by push_cast; ring
  rw [e1]
  refine mul_le_mul (exp_le_sum h1 h2 k) ?_ (sq_nonneg _) (by positivity)
  nlinarith

lemma err_integrable (p q : ℝ) (Ip : Integrable (fun k => Real.exp (2 * p * k)) μ) (Iq : Integrable (fun k => Real.exp (2 * q * k)) μ) (n : ℕ) :
    Integrable (fun k => (Real.exp (2 * p * k) + Real.exp (2 * q * k)) * (1 - Real.exp (-(eps n * k ^ 2 / 2)))) μ := by
  refine (Ip.add Iq).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun k => ?_)
  have h2 : Real.exp (-(eps n * k ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := eps_pos n; rw [neg_nonpos]; positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith [Real.exp_pos (-(eps n * k ^ 2 / 2))]

lemma hat_split {a : ℝ} (ha : 0 < a) (z : ℂ) (k : ℝ) : hat (gauss a z) k = Complex.exp (z * k) * ((Real.exp (-(a * k ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [gauss_hat ha, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

lemma exp_eps_le {n N : ℕ} (h : N ≤ n) (k : ℝ) : Real.exp (-(eps N * k ^ 2 / 2)) ≤ Real.exp (-(eps n * k ^ 2 / 2)) :=
  Real.exp_le_exp.2 (by have := eps_anti h; nlinarith [sq_nonneg k])

lemma exp_eps_one (n : ℕ) (k : ℝ) : Real.exp (-(eps n * k ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := eps_pos n; rw [neg_nonpos]; positivity)

lemma Orbit.mean_cauchy (h : Orbit U μ) {p q : ℝ} (Ip : Integrable (fun k => Real.exp (2 * p * k)) μ) (Iq : Integrable (fun k => Real.exp (2 * q * k)) μ)
    {z : ℂ} (h1 : p ≤ z.re) (h2 : z.re ≤ q) {n m N : ℕ} (hn : N ≤ n) (hm : N ≤ m) : ‖mean U (eps n) z - mean U (eps m) z‖ ^ 2 ≤ err μ p q N := by
  have g1 := gauss_integrable (eps_pos n) z
  have g2 := gauss_integrable (eps_pos m) z
  have e1 : mean U (eps n) z - mean U (eps m) z = ∫ s, (gauss (eps n) z s - gauss (eps m) z s) • U s := by
    rw [mean, mean, ← integral_sub (h.integrable g1) (h.integrable g2)]
    exact integral_congr_ae (Eventually.of_forall fun s => (sub_smul _ _ _).symm)
  have e2 : ∀ k, hat (fun s => gauss (eps n) z s - gauss (eps m) z s) k = hat (gauss (eps n) z) k - hat (gauss (eps m) z) k := fun k => by
    rw [hat, hat, hat, ← integral_sub (hat_integrand g1 k) (hat_integrand g2 k)]
    exact integral_congr_ae (Eventually.of_forall fun s => sub_mul _ _ _)
  rw [e1, h.norm_mean (g1.sub g2 : Integrable fun s => gauss (eps n) z s - gauss (eps m) z s)]
  simp_rw [e2, hat_split (eps_pos n), hat_split (eps_pos m), ← mul_sub]
  exact integral_mono_of_nonneg (Eventually.of_forall fun k => sq_nonneg _) (err_integrable p q Ip Iq N) (Eventually.of_forall fun k =>
    point_err h1 h2 k (Real.exp_pos _).le (exp_eps_le hn k) (exp_eps_one n k) (exp_eps_le hm k) (exp_eps_one m k))

lemma Orbit.mean_axis (h : Orbit U μ) (t : ℝ) (n : ℕ) : ‖mean U (eps n) (t * Complex.I) - U t‖ ^ 2 ≤ err μ 0 0 n := by
  have := h.fin
  have i0 : Integrable (fun k : ℝ => Real.exp (2 * 0 * k)) μ := by simp
  have hre : (t * Complex.I : ℂ).re = 0 := by simp
  rw [mean, h.norm_mean_sub (gauss_integrable (eps_pos n) _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun k => sq_nonneg _) (err_integrable 0 0 i0 i0 n) (Eventually.of_forall fun k => ?_)
  simp only
  have e1 : hat (gauss (eps n) (t * Complex.I)) k - Complex.exp (Complex.I * (t * k : ℝ)) = Complex.exp ((t * Complex.I) * k) * (((Real.exp (-(eps n * k ^ 2 / 2)) : ℝ) : ℂ) - ((1 : ℝ) : ℂ)) := by
    rw [hat_split (eps_pos n), mul_sub, Complex.ofReal_one, mul_one]; congr 2; push_cast; ring
  rw [e1]
  exact point_err hre.ge hre.le k (Real.exp_pos _).le le_rfl (exp_eps_one n k) (exp_eps_one n k) le_rfl

lemma Orbit.mean_axis_lim (h : Orbit U μ) (t : ℝ) : Tendsto (fun n => mean U (eps n) (t * Complex.I)) atTop (𝓝 (U t)) := by
  have := h.fin
  have i0 : Integrable (fun k : ℝ => Real.exp (2 * 0 * k)) μ := by simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (Real.continuous_sqrt.tendsto 0).comp (err_lim 0 0 i0 i0)
  rw [Real.sqrt_zero] at h1
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (h.mean_axis t n)) h1

/-- The analytic continuation of the orbit to the strip `p ≤ Re z ≤ q` when the moments are finite at `p` and `q`. -/
theorem Orbit.strip (h : Orbit U μ) {p q : ℝ} (hp : p ≤ 0) (hq : 0 ≤ q) (Ip : Integrable (fun k => Real.exp (2 * p * k)) μ) (Iq : Integrable (fun k => Real.exp (2 * q * k)) μ)
    {C : ℝ} (hC : 0 ≤ C) (Cp : ∫ k, Real.exp (2 * p * k) ∂μ ≤ C ^ 2) (Cq : ∫ k, Real.exp (2 * q * k) ∂μ ≤ C ^ 2) :
    ∃ F : ℂ → X, ContinuousOn F {z | z.re ∈ Set.Icc p q} ∧ DifferentiableOn ℂ F {z | z.re ∈ Set.Ioo p q} ∧ (∀ z, z.re ∈ Set.Icc p q → ‖F z‖ ≤ C) ∧ ∀ t : ℝ, F (t * Complex.I) = U t := by
  have := h.fin
  set b : ℕ → ℝ := fun n => √(err μ p q n) with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (err_lim p q Ip Iq)
    rw [Real.sqrt_zero] at h1; exact h1
  have h1 : ∀ z : ℂ, z.re ∈ Set.Icc p q → ∀ n m N, N ≤ n → N ≤ m → dist (mean U (eps n) z) (mean U (eps m) z) ≤ b N := fun z hz n m N hn hm => by
    rw [dist_eq_norm]; exact Real.le_sqrt_of_sq_le (h.mean_cauchy Ip Iq hz.1 hz.2 hn hm)
  have h2 : ∀ z : ℂ, z.re ∈ Set.Icc p q → Tendsto (fun n => mean U (eps n) z) atTop (𝓝 (limUnder atTop fun n => mean U (eps n) z)) := fun z hz =>
    (cauchySeq_of_le_tendsto_0 b (h1 z hz) hb0).tendsto_limUnder
  set F : ℂ → X := fun z => limUnder atTop fun n => mean U (eps n) z with hF
  have h3 : ∀ z : ℂ, z.re ∈ Set.Icc p q → ∀ n, dist (F z) (mean U (eps n) z) ≤ b n := fun z hz n =>
    le_of_tendsto ((h2 z hz).dist tendsto_const_nhds) (eventually_atTop.2 ⟨n, fun m hm => h1 z hz m n n hm le_rfl⟩)
  have h4 : TendstoUniformlyOn (fun n => mean U (eps n)) F atTop {z | z.re ∈ Set.Icc p q} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hb0.eventually (gt_mem_nhds hε)] with n hn z hz
    exact (h3 z hz n).trans_lt hn
  have hsub : {z : ℂ | z.re ∈ Set.Ioo p q} ⊆ {z : ℂ | z.re ∈ Set.Icc p q} := fun z hz => Set.Ioo_subset_Icc_self hz
  refine ⟨F, h4.continuousOn (Frequently.of_forall fun n => (h.mean_differentiable (eps_pos n)).continuous.continuousOn),
    (h4.mono hsub).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n => (h.mean_differentiable (eps_pos n)).differentiableOn) (isOpen_Ioo.preimage Complex.continuous_re),
    fun z hz => ?_, fun t => ?_⟩
  · refine le_of_tendsto (h2 z hz).norm (Eventually.of_forall fun n => ?_)
    refine (sq_le_sq₀ (norm_nonneg _) hC).1 ?_
    rw [h.norm_gauss (eps_pos n)]
    obtain ⟨c, d, hc, hd, hcd, hx⟩ : z.re ∈ segment ℝ p q := by rw [segment_eq_Icc (hp.trans hq)]; exact hz
    calc ∫ k, Real.exp (2 * z.re * k - eps n * k ^ 2) ∂μ ≤ ∫ k, (c * Real.exp (2 * p * k) + d * Real.exp (2 * q * k)) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun k => (Real.exp_pos _).le) ((Ip.const_mul c).add (Iq.const_mul d)) (Eventually.of_forall fun k => ?_)
          simp only
          have e1 : Real.exp (2 * z.re * k - eps n * k ^ 2) ≤ Real.exp (2 * z.re * k) := Real.exp_le_exp.2 (by have := eps_pos n; nlinarith [sq_nonneg k])
          refine e1.trans ?_
          have e2 := convexOn_exp.2 (Set.mem_univ (2 * p * k)) (Set.mem_univ (2 * q * k)) hc hd hcd
          simp only [smul_eq_mul] at e2 hx
          have e3 : c * (2 * p * k) + d * (2 * q * k) = 2 * z.re * k := by rw [← hx]; ring
          rwa [e3] at e2
      _ = c * ∫ k, Real.exp (2 * p * k) ∂μ + d * ∫ k, Real.exp (2 * q * k) ∂μ := by
          rw [integral_add (Ip.const_mul c) (Iq.const_mul d), integral_const_mul, integral_const_mul]
      _ ≤ c * C ^ 2 + d * C ^ 2 := add_le_add (mul_le_mul_of_nonneg_left Cp hc) (mul_le_mul_of_nonneg_left Cq hd)
      _ = C ^ 2 := by rw [← add_mul, hcd, one_mul]
  · have hz : ((t : ℂ) * Complex.I).re ∈ Set.Icc p q := by
      have : ((t : ℂ) * Complex.I).re = 0 := by simp
      rw [this]; exact ⟨hp, hq⟩
    exact tendsto_nhds_unique (h2 _ hz) (h.mean_axis_lim t)

end

end IsingCompleteness.StripGauss
