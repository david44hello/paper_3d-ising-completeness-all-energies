-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsCalc

/-!
# The operators `e^{-ζH}` for complex `ζ` with positive real part

They are analytic in `ζ` in the operator norm, on one factor and on the tensor product.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section one
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The function `e^{-ζE}`. -/
noncomputable def eE (ζ : ℂ) (k : Vec3) : ℂ := Complex.exp (-(ζ * (k.2.2 : ℂ)))

lemma measurable_eE (ζ : ℂ) : Measurable (eE ζ) := by unfold eE; fun_prop

lemma norm_eE (ζ : ℂ) (k : Vec3) : ‖eE ζ k‖ = Real.exp (-(ζ.re * k.2.2)) := by
  rw [eE, Complex.norm_exp]; simp

lemma norm_eE_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) (k : Vec3) (hk : 0 ≤ k.2.2) : ‖eE ζ k‖ ≤ 1 := by
  rw [norm_eE, Real.exp_le_one_iff]
  have := mul_nonneg hζ hk
  linarith

/-- `e^{-ζH}`. -/
noncomputable def D (ζ : ℂ) : T.H →L[ℂ] T.H := (T.U (0, 0, -ζ.im)).comp (T.heat ζ.re)

lemma rep_U (a : Vec3) : Rep T (T.U a) fun k => Complex.exp (Complex.I * (mink k a : ℝ)) := fun ψ => T.spec_U ψ a

lemma rep_heat {t : ℝ} (ht : 0 ≤ t) : Rep T (T.heat t) (eE t) := fun ψ => by
  rw [T.spec_heat ψ t ht, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [eE]
  push_cast
  rfl

lemma rep_D {ζ : ℂ} (hζ : 0 ≤ ζ.re) : Rep T (D T ζ) (eE ζ) := by
  have h := (rep_U T (0, 0, -ζ.im)).comp (rep_heat T hζ) (by unfold mink; fun_prop) (measurable_eE _) 1 (fun k _ => by
    rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le) (fun k hk => norm_eE_le (by simpa using hζ) k hk)
  refine h.congr fun k _ => ?_
  rw [eE, eE, ← Complex.exp_add]
  congr 1
  conv_rhs => rw [← Complex.re_add_im ζ]
  simp only [mink]
  push_cast
  ring

lemma D_comp {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) : (D T ζ).comp (D T ζ') = D T (ζ + ζ') := by
  have h := (rep_D T hζ).comp (rep_D T hζ') (measurable_eE _) (measurable_eE _) 1 (norm_eE_le hζ) (norm_eE_le hζ')
  refine Rep.ext (h.congr fun k _ => ?_) (rep_D T (by rw [Complex.add_re]; exact add_nonneg hζ hζ'))
  rw [eE, eE, eE, ← Complex.exp_add]
  congr 1
  ring

lemma D_ofReal (t : ℝ) : D T t = T.heat t := by
  have h : T.U (0, 0, 0) = ContinuousLinearMap.id ℂ T.H := T.U_zero
  rw [D, Complex.ofReal_im, neg_zero, h, Complex.ofReal_re, ContinuousLinearMap.id_comp]

variable {T} in
lemma Rep.adjoint {B : T.H →L[ℂ] T.H} {g : Vec3 → ℂ} (h : Rep T B g) : Rep T (ContinuousLinearMap.adjoint B) fun k => (starRingEnd ℂ) (g k) := fun ψ => by
  rw [ContinuousLinearMap.adjoint_inner_right, integral_conj, ← h ψ, inner_conj_symm]

lemma heat_adjoint {t : ℝ} (ht : 0 ≤ t) : ContinuousLinearMap.adjoint (T.heat t) = T.heat t := by
  refine Rep.ext ((rep_heat T ht).adjoint.congr fun k _ => ?_) (rep_heat T ht)
  rw [eE, ← Complex.exp_conj]
  simp

lemma norm_heat_le {t : ℝ} (ht : 0 ≤ t) (ψ : T.H) : ‖T.heat t ψ‖ ≤ ‖ψ‖ := by
  have h1 := (rep_heat T ht).comp (rep_heat T ht) (measurable_eE _) (measurable_eE _) 1 (norm_eE_le (by simpa using ht)) (norm_eE_le (by simpa using ht)) ψ
  have h2 : ⟪ψ, ((T.heat t).comp (T.heat t)) ψ⟫_ℂ = ((‖T.heat t ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, heat_adjoint T ht, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 : ‖T.heat t ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    have h4 : ‖((‖T.heat t ψ‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 * ‖ψ‖ ^ 2 := by
      rw [← h2, h1, ← spec_univ]
      refine norm_integral_le_of_norm_le_const ((energy_ae T ψ).mono fun k hk => ?_)
      rw [norm_mul]
      exact mul_le_one₀ (norm_eE_le (by simpa using ht) k hk) (norm_nonneg _) (norm_eE_le (by simpa using ht) k hk)
    rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul] at h4
  exact le_of_sq_le_sq h3 (norm_nonneg _)

lemma norm_D_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖D T ζ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [D, ContinuousLinearMap.comp_apply, T.U_norm, one_mul]
    exact norm_heat_le T hζ ψ

/-- The second order term. -/
lemma eE_taylor {ζ h : ℂ} (hζ : 0 < ζ.re) (hh : ‖h‖ ≤ ζ.re / 2) (k : Vec3) (hk : 0 ≤ k.2.2) :
    ‖eE (ζ + h) k - eE ζ k - h * (-(k.2.2 : ℂ) * eE ζ k)‖ ≤ 8 / ζ.re ^ 2 * ‖h‖ ^ 2 := by
  set x := ζ.re
  set E := k.2.2
  have h1 : eE (ζ + h) k - eE ζ k - h * (-(E : ℂ) * eE ζ k) = eE ζ k * (Complex.exp (-(h * E)) - ∑ m ∈ Finset.range 2, (-(h * E)) ^ m / m.factorial) := by
    have : eE (ζ + h) k = eE ζ k * Complex.exp (-(h * E)) := by
      rw [eE, eE, ← Complex.exp_add]; congr 1; ring
    rw [this]
    simp [Finset.sum_range_succ]
    ring
  have h2 : ‖-(h * (E : ℂ))‖ = ‖h‖ * E := by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk]
  have h3 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(h * (E : ℂ))) 2
  rw [h2] at h3
  rw [h1, norm_mul, norm_eE]
  have h4 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x * E / 2 by positivity)
  have h5 : (x * E) ^ 2 ≤ 8 * Real.exp (x * E / 2) := by
    have : 0 ≤ x * E / 2 := by positivity
    nlinarith
  have h6 : Real.exp (-(x * E)) * Real.exp (‖h‖ * E) ≤ Real.exp (-(x * E / 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hh hk
    linarith
  calc Real.exp (-(x * E)) * _ ≤ Real.exp (-(x * E)) * ((‖h‖ * E) ^ 2 * Real.exp (‖h‖ * E)) := mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    _ = (‖h‖ * E) ^ 2 * (Real.exp (-(x * E)) * Real.exp (‖h‖ * E)) := by ring
    _ ≤ (‖h‖ * E) ^ 2 * Real.exp (-(x * E / 2)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = ‖h‖ ^ 2 / x ^ 2 * ((x * E) ^ 2 * Real.exp (-(x * E / 2))) := by field_simp
    _ ≤ ‖h‖ ^ 2 / x ^ 2 * (8 * Real.exp (x * E / 2) * Real.exp (-(x * E / 2))) := by gcongr
    _ = 8 / x ^ 2 * ‖h‖ ^ 2 := by
      rw [mul_assoc 8, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring

/-- **`e^{-ζH}` is analytic in the operator norm.** -/
theorem differentiableAt_D {ζ : ℂ} (hζ : 0 < ζ.re) : DifferentiableAt ℂ (D T) ζ := by
  set x := ζ.re with hx
  have hre : ∀ h : ℂ, ‖h‖ ≤ x / 2 → 0 ≤ (ζ + h).re := fun h hh => by
    have := (abs_le.1 ((Complex.abs_re_le_norm h).trans hh)).1
    rw [Complex.add_re]; linarith
  have hm₀ : Measurable fun k : Vec3 => -(k.2.2 : ℂ) * eE ζ k := (by fun_prop : Measurable fun k : Vec3 => -(k.2.2 : ℂ)).mul (measurable_eE ζ)
  have hC : ∀ k : Vec3, 0 ≤ k.2.2 → ‖-(k.2.2 : ℂ) * eE ζ k‖ ≤ 1 / x := fun k hk => by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk, norm_eE, le_div_iff₀ hζ, Real.exp_neg, mul_assoc, inv_mul_eq_div, mul_div_assoc',
      div_le_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (x * k.2.2)
    linarith
  let hh : ℕ → ℝ := fun n => x / 2 / (n + 1)
  have hh0 : ∀ n, 0 < hh n := fun n => by positivity
  have hh1 : ∀ n, ‖((hh n : ℝ) : ℂ)‖ ≤ x / 2 := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hh0 n).le]
    exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hrep : ∀ h : ℂ, ‖h‖ ≤ x / 2 → Rep T (D T (ζ + h) - D T ζ) fun k => eE (ζ + h) k - eE ζ k := fun h hh =>
    (rep_D T (hre h hh)).sub (rep_D T hζ.le) (integrable_bdd (measurable_eE _) 1 (norm_eE_le (hre h hh))) (integrable_bdd (measurable_eE _) 1 (norm_eE_le hζ.le))
  obtain ⟨B, hB⟩ := Rep.exists_lim (T := T) (B := fun n => ((hh n : ℝ) : ℂ)⁻¹ • (D T (ζ + (hh n : ℝ)) - D T ζ))
    (g := fun n k => ((hh n : ℝ) : ℂ)⁻¹ * (eE (ζ + (hh n : ℝ)) k - eE ζ k)) (g₀ := fun k => -(k.2.2 : ℂ) * eE ζ k)
    (fun n => (hrep _ (hh1 n)).smul _) (fun n => ((measurable_eE _).sub (measurable_eE _)).const_mul _) hm₀ (1 / x) hC (fun n => 8 / x ^ 2 * hh n)
    (by
      have h1 : Tendsto hh atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat (x / 2)).comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp [hh]
      simpa using h1.const_mul (8 / x ^ 2))
    (fun n k hk => by
      have h1 := eE_taylor hζ (hh1 n) k hk
      have hne : ((hh n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hh0 n).ne'
      have h2 : ((hh n : ℝ) : ℂ)⁻¹ * (eE (ζ + (hh n : ℝ)) k - eE ζ k) - -(k.2.2 : ℂ) * eE ζ k =
          ((hh n : ℝ) : ℂ)⁻¹ * (eE (ζ + (hh n : ℝ)) k - eE ζ k - (hh n : ℝ) * (-(k.2.2 : ℂ) * eE ζ k)) := by field_simp
      rw [h2, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hh0 n).le, inv_mul_le_iff₀ (hh0 n)]
      rw [Complex.norm_real, Real.norm_of_nonneg (hh0 n).le] at h1
      exact h1.trans_eq (by ring))
  refine HasDerivAt.differentiableAt (f' := B) (hasDerivAt_iff_isLittleO_nhds_zero.2 ?_)
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℂ => h ^ 2) ?_ (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (4 * (8 / x ^ 2)) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (show 0 < x / 2 by positivity)] with h hh
  rw [mem_closedBall_zero_iff] at hh
  have h1 := ((hrep h hh).sub (hB.smul h) (fun ψ => (integrable_bdd (measurable_eE _) 1 (norm_eE_le (hre h hh)) ψ).sub (integrable_bdd (measurable_eE _) 1 (norm_eE_le hζ.le) ψ))
    (fun ψ => (integrable_bdd hm₀ _ hC ψ).const_mul h)).norm_le (8 / x ^ 2 * ‖h‖ ^ 2) (by positivity) (eE_taylor hζ hh)
  rw [norm_pow]
  exact h1.trans_eq (by ring)

end one

end IsingCompleteness.LimB
