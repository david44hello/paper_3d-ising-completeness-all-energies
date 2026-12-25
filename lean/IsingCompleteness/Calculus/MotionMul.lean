-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import IsingCompleteness.HaagRuelle.Spectral

/-!
# Bounded functions of energy and momentum as operators on the space of the limit theory

`mulOp T f` is the operator with `⟪ψ, mulOp T f ψ⟫ = ∫ f d(spec ψ)`. The semigroup `e^{-ζ H}` for `Re ζ ≥ 0` is `heatC ζ`; it is analytic for `Re ζ > 0`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The operator of a function with finitely many values. -/
noncomputable def simpOp (s : SimpleFunc Vec3 ℂ) : T.H →L[ℂ] T.H := ∑ c ∈ s.range, c • T.E (s ⁻¹' {c})

theorem simpOp_apply (s : SimpleFunc Vec3 ℂ) (ψ : T.H) : simpOp T s ψ = ∑ c ∈ s.range, c • T.E (s ⁻¹' {c}) ψ := by
  unfold simpOp
  rw [ContinuousLinearMap.sum_apply]
  rfl

theorem simple_eq_sum (s : SimpleFunc Vec3 ℂ) (k : Vec3) : s k = ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ => c) k := by
  rw [Finset.sum_eq_single (s k)]
  · rw [Set.indicator_of_mem (by simp)]
  · intro c _ hc
    rw [Set.indicator_of_notMem]
    intro h
    exact hc (by simpa using h.symm)
  · intro h
    exact absurd (SimpleFunc.mem_range_self s k) h

theorem inner_simp_simp (s t : SimpleFunc Vec3 ℂ) (ψ : T.H) : ⟪simpOp T s ψ, simpOp T t ψ⟫_ℂ = ∫ k, (starRingEnd ℂ) (s k) * t k ∂(T.spec ψ) := by
  have hfin := T.spec_finite ψ
  have h1 : ∀ k, (starRingEnd ℂ) (s k) * t k = ∑ c ∈ s.range, ∑ d ∈ t.range, (s ⁻¹' {c} ∩ t ⁻¹' {d}).indicator (fun _ => (starRingEnd ℂ) c * d) k := by
    intro k
    conv_lhs => rw [simple_eq_sum s k, simple_eq_sum t k]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hc : k ∈ s ⁻¹' {c} <;> by_cases hd : k ∈ t ⁻¹' {d} <;> simp [Set.indicator, hc, hd]
  simp only [h1]
  have hint : ∀ c d, Integrable ((s ⁻¹' {c} ∩ t ⁻¹' {d}).indicator (fun _ => (starRingEnd ℂ) c * d)) (T.spec ψ) := fun c d =>
    (integrable_const _).indicator ((s.measurableSet_fiber c).inter (t.measurableSet_fiber d))
  rw [integral_finset_sum _ fun c _ => integrable_finset_sum _ fun d _ => hint c d]
  rw [simpOp_apply, simpOp_apply, sum_inner]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_sum, integral_finset_sum _ fun d _ => hint c d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [inner_smul_left, inner_smul_right, integral_indicator_const _ ((s.measurableSet_fiber c).inter (t.measurableSet_fiber d)),
    T.E_symm _ (s.measurableSet_fiber c), ← T.E_inter _ _ (s.measurableSet_fiber c) (t.measurableSet_fiber d), ← T.spec_E _ ((s.measurableSet_fiber c).inter (t.measurableSet_fiber d)),
    Complex.real_smul]
  ring

/-- Bounded measurable functions of energy and momentum. -/
def Bd (f : Vec3 → ℂ) : Prop := Measurable f ∧ ∃ c, ∀ k, ‖f k‖ ≤ c

variable {T}

theorem Bd.integrable {f : Vec3 → ℂ} (hf : Bd f) (ψ : T.H) : Integrable f (T.spec ψ) := by
  have := T.spec_finite ψ
  obtain ⟨hm, c, hc⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable c (ae_of_all _ hc)

theorem Bd.mul {f g : Vec3 → ℂ} (hf : Bd f) (hg : Bd g) : Bd fun k => f k * g k := by
  obtain ⟨hm, c, hc⟩ := hf
  obtain ⟨hm', c', hc'⟩ := hg
  exact ⟨hm.mul hm', c * c', fun k => by
    rw [norm_mul]; exact mul_le_mul (hc k) (hc' k) (norm_nonneg _) ((norm_nonneg _).trans (hc k))⟩

theorem Bd.conj {f : Vec3 → ℂ} (hf : Bd f) : Bd fun k => (starRingEnd ℂ) (f k) := by
  obtain ⟨hm, c, hc⟩ := hf
  exact ⟨Complex.continuous_conj.measurable.comp hm, c, fun k => by rw [RCLike.norm_conj]; exact hc k⟩

theorem Bd.sub {f g : Vec3 → ℂ} (hf : Bd f) (hg : Bd g) : Bd fun k => f k - g k := by
  obtain ⟨hm, c, hc⟩ := hf
  obtain ⟨hm', c', hc'⟩ := hg
  exact ⟨hm.sub hm', c + c', fun k => (norm_sub_le _ _).trans (add_le_add (hc k) (hc' k))⟩

theorem Bd.const_mul {f : Vec3 → ℂ} (hf : Bd f) (a : ℂ) : Bd fun k => a * f k :=
  Bd.mul ⟨measurable_const, ‖a‖, fun _ => le_rfl⟩ hf

theorem exists_mulOp {f : Vec3 → ℂ} (hf : Bd f) : ∃ M : T.H →L[ℂ] T.H, ∃ s : ℕ → SimpleFunc Vec3 ℂ, (∃ c, ∀ n k, ‖s n k‖ ≤ c) ∧ (∀ k, Tendsto (fun n => s n k) atTop (nhds (f k))) ∧
    ∀ ψ, Tendsto (fun n => simpOp T (s n) ψ) atTop (nhds (M ψ)) := by
  obtain ⟨hm, c, hc⟩ := hf
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  let s : ℕ → SimpleFunc Vec3 ℂ := hm.stronglyMeasurable.approxBounded c
  have hs1 : ∀ n k, ‖s n k‖ ≤ c := fun n k => hm.stronglyMeasurable.norm_approxBounded_le hc0 n k
  have hs2 : ∀ k, Tendsto (fun n => s n k) atTop (nhds (f k)) := fun k => hm.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hc k)
  have hsum : ∀ ψ : T.H, CauchySeq fun n => simpOp T (s n) ψ := by
    intro ψ
    have hfin := T.spec_finite ψ
    have hsb : ∀ n, Bd (s n) := fun n => ⟨(s n).measurable, c, hs1 n⟩
    have h1 : ∀ n m, ‖simpOp T (s n) ψ - simpOp T (s m) ψ‖ ^ 2 = ∫ k, ‖s n k - s m k‖ ^ 2 ∂(T.spec ψ) := fun n m => by
      have e : ((‖simpOp T (s n) ψ - simpOp T (s m) ψ‖ ^ 2 : ℝ) : ℂ) = ((∫ k, ‖s n k - s m k‖ ^ 2 ∂(T.spec ψ) : ℝ) : ℂ) := by
        have e1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (simpOp T (s n) ψ - simpOp T (s m) ψ)
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_simp_simp, inner_simp_simp, inner_simp_simp, inner_simp_simp] at e1
        rw [← integral_sub (((hsb n).conj.mul (hsb n)).integrable ψ) (((hsb n).conj.mul (hsb m)).integrable ψ),
          ← integral_sub (((hsb m).conj.mul (hsb n)).integrable ψ) (((hsb m).conj.mul (hsb m)).integrable ψ),
          ← integral_sub ((((hsb n).conj.mul (hsb n)).sub ((hsb n).conj.mul (hsb m))).integrable ψ) ((((hsb m).conj.mul (hsb n)).sub ((hsb m).conj.mul (hsb m))).integrable ψ)] at e1
        push_cast
        refine e1.symm.trans ?_
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (ae_of_all _ fun k => ?_)
        simp only
        rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sub]
        ring
      exact_mod_cast e
    have h2 : Tendsto (fun p : ℕ × ℕ => ∫ k, ‖s p.1 k - s p.2 k‖ ^ 2 ∂(T.spec ψ)) atTop (nhds 0) := by
      have : (0 : ℝ) = ∫ k, (0 : ℝ) ∂(T.spec ψ) := by simp
      rw [this]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * c) ^ 2) (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ae_of_all _ fun k => ?_)
        (integrable_const _) (ae_of_all _ fun k => ?_)
      · exact (((s p.1).measurable.sub (s p.2).measurable).norm.pow_const 2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hs1 p.1 k, hs1 p.2 k])) 2
      · have h3 : Tendsto (fun p : ℕ × ℕ => s p.1 k - s p.2 k) atTop (nhds (f k - f k)) := by
          rw [← prod_atTop_atTop_eq]
          exact ((hs2 k).comp tendsto_fst).sub ((hs2 k).comp tendsto_snd)
        have := h3.norm.pow 2
        simpa using this
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h4 := h2.sqrt
    rw [Real.sqrt_zero] at h4
    refine h4.congr fun p => ?_
    rw [← h1, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  choose M hM using fun ψ => cauchySeq_tendsto_of_complete (hsum ψ)
  exact ⟨continuousLinearMapOfTendsto (fun n => simpOp T (s n)) (tendsto_pi_nhds.2 hM), s, ⟨c, hs1⟩, hs2, hM⟩

variable (T) in
open Classical in
/-- The operator of a bounded measurable function of energy and momentum. -/
noncomputable def mulOp (f : Vec3 → ℂ) : T.H →L[ℂ] T.H := if h : Bd f then (exists_mulOp (T := T) h).choose else 0

theorem mulOp_spec {f : Vec3 → ℂ} (hf : Bd f) : ∃ s : ℕ → SimpleFunc Vec3 ℂ, (∃ c, ∀ n k, ‖s n k‖ ≤ c) ∧ (∀ k, Tendsto (fun n => s n k) atTop (nhds (f k))) ∧
    ∀ ψ, Tendsto (fun n => simpOp T (s n) ψ) atTop (nhds (mulOp T f ψ)) := by
  unfold mulOp
  rw [dif_pos hf]
  exact (exists_mulOp (T := T) hf).choose_spec

theorem inner_mulOp_mulOp {f g : Vec3 → ℂ} (hf : Bd f) (hg : Bd g) (ψ : T.H) : ⟪mulOp T f ψ, mulOp T g ψ⟫_ℂ = ∫ k, (starRingEnd ℂ) (f k) * g k ∂(T.spec ψ) := by
  have hfin := T.spec_finite ψ
  obtain ⟨s, ⟨c, hc⟩, hs, hsM⟩ := mulOp_spec (T := T) hf
  obtain ⟨t, ⟨d, hd⟩, ht, htM⟩ := mulOp_spec (T := T) hg
  have h1 : Tendsto (fun n => ⟪simpOp T (s n) ψ, simpOp T (t n) ψ⟫_ℂ) atTop (nhds ⟪mulOp T f ψ, mulOp T g ψ⟫_ℂ) := (hsM ψ).inner (htM ψ)
  refine tendsto_nhds_unique h1 ?_
  simp only [inner_simp_simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => c * d) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun k => ?_) (ae_of_all _ fun k => ?_)
  · exact ((Complex.continuous_conj.measurable.comp (s n).measurable).mul (t n).measurable).aestronglyMeasurable
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hc n k) (hd n k) (norm_nonneg _) ((norm_nonneg _).trans (hc n k))
  · exact ((Complex.continuous_conj.tendsto _).comp (hs k)).mul (ht k)

theorem clm_ext_self {A B : T.H →L[ℂ] T.H} (h : ∀ ψ, ⟪ψ, A ψ⟫_ℂ = ⟪ψ, B ψ⟫_ℂ) : A = B := by
  have h1 : A.toLinearMap = B.toLinearMap := (_root_.ext_inner_map A.toLinearMap B.toLinearMap).1 fun ψ => by
    have := congrArg (starRingEnd ℂ) (h ψ)
    rwa [inner_conj_symm, inner_conj_symm] at this
  exact ContinuousLinearMap.coe_injective h1

theorem inner_mulOp {f : Vec3 → ℂ} (hf : Bd f) (ψ : T.H) : ⟪ψ, mulOp T f ψ⟫_ℂ = ∫ k, f k ∂(T.spec ψ) := by
  have h1 : ∀ s : SimpleFunc Vec3 ℂ, ⟪ψ, simpOp T s ψ⟫_ℂ = ∫ k, s k ∂(T.spec ψ) := by
    intro s
    have hfin := T.spec_finite ψ
    have hint : ∀ c, Integrable ((s ⁻¹' {c}).indicator (fun _ => c)) (T.spec ψ) := fun c => (integrable_const _).indicator (s.measurableSet_fiber c)
    have e : ∫ k, s k ∂(T.spec ψ) = ∫ k, ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ => c) k ∂(T.spec ψ) :=
      integral_congr_ae (ae_of_all _ fun k => simple_eq_sum s k)
    rw [e, integral_finset_sum _ fun c _ => hint c, simpOp_apply, inner_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_smul_right, integral_indicator_const _ (s.measurableSet_fiber c), ← T.spec_E _ (s.measurableSet_fiber c), Complex.real_smul, mul_comm]
  have hfin := T.spec_finite ψ
  obtain ⟨s, ⟨c, hc⟩, hs, hsM⟩ := mulOp_spec (T := T) hf
  have h2 : Tendsto (fun n => ⟪ψ, simpOp T (s n) ψ⟫_ℂ) atTop (nhds ⟪ψ, mulOp T f ψ⟫_ℂ) := tendsto_const_nhds.inner (hsM ψ)
  refine tendsto_nhds_unique h2 ?_
  simp only [h1]
  exact tendsto_integral_of_dominated_convergence (fun _ => c) (fun n => (s n).measurable.aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hc n)) (ae_of_all _ hs)

theorem eq_mulOp {f : Vec3 → ℂ} (hf : Bd f) {B : T.H →L[ℂ] T.H} (h : ∀ ψ, ⟪ψ, B ψ⟫_ℂ = ∫ k, f k ∂(T.spec ψ)) : B = mulOp T f :=
  clm_ext_self fun ψ => (h ψ).trans (inner_mulOp hf ψ).symm

theorem mulOp_adjoint {f : Vec3 → ℂ} (hf : Bd f) (ψ φ : T.H) : ⟪mulOp T f ψ, φ⟫_ℂ = ⟪ψ, mulOp T (fun k => (starRingEnd ℂ) (f k)) φ⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (mulOp T f) = mulOp T (fun k => (starRingEnd ℂ) (f k)) := by
    refine eq_mulOp hf.conj fun ψ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_mulOp hf, ← integral_conj]
  rw [← h, ContinuousLinearMap.adjoint_inner_right]

theorem mulOp_mul {f g : Vec3 → ℂ} (hf : Bd f) (hg : Bd g) : (mulOp T f).comp (mulOp T g) = mulOp T fun k => f k * g k := by
  refine eq_mulOp (hf.mul hg) fun ψ => ?_
  have h := mulOp_adjoint (T := T) hf.conj ψ (mulOp T g ψ)
  simp only [Complex.conj_conj] at h
  rw [ContinuousLinearMap.comp_apply, ← h, inner_mulOp_mulOp hf.conj hg]
  simp only [Complex.conj_conj]

theorem mulOp_sub {f g : Vec3 → ℂ} (hf : Bd f) (hg : Bd g) : mulOp T f - mulOp T g = mulOp T fun k => f k - g k := by
  refine eq_mulOp (hf.sub hg) fun ψ => ?_
  rw [_root_.sub_apply, inner_sub_right, inner_mulOp hf, inner_mulOp hg, integral_sub (hf.integrable ψ) (hg.integrable ψ)]

theorem mulOp_smul {f : Vec3 → ℂ} (hf : Bd f) (a : ℂ) : a • mulOp T f = mulOp T fun k => a * f k := by
  refine eq_mulOp (hf.const_mul a) fun ψ => ?_
  rw [_root_.smul_apply, inner_smul_right, inner_mulOp hf, integral_const_mul]

/-- The spectrum lies in the forward cone. -/
def Cone (k : Vec3) : Prop := 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2

theorem ae_cone (ψ : T.H) : ∀ᵐ k ∂(T.spec ψ), Cone k := T.spec_cone ψ

theorem mulOp_congr {f g : Vec3 → ℂ} (hf : Bd f) (hg : Bd g) (h : ∀ k, Cone k → f k = g k) : mulOp T f = mulOp T g := by
  refine eq_mulOp hg fun ψ => ?_
  rw [inner_mulOp hf]
  refine integral_congr_ae ?_
  filter_upwards [ae_cone ψ] with k hk using h k hk

theorem norm_mulOp_sq {f : Vec3 → ℂ} (hf : Bd f) (ψ : T.H) : ‖mulOp T f ψ‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 ∂(T.spec ψ) := by
  have h : ((‖mulOp T f ψ‖ ^ 2 : ℝ) : ℂ) = ((∫ k, ‖f k‖ ^ 2 ∂(T.spec ψ) : ℝ) : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (mulOp T f ψ)
    rw [inner_mulOp_mulOp hf hf] at h1
    push_cast
    refine h1.symm.trans ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
  exact_mod_cast h

theorem norm_mulOp_le {f : Vec3 → ℂ} (hf : Bd f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, Cone k → ‖f k‖ ≤ C) : ‖mulOp T f‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ψ => ?_
  have hfin := T.spec_finite ψ
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [norm_mulOp_sq hf, mul_pow, ← HR.spec_univ T ψ]
  have h1 : ∫ k, ‖f k‖ ^ 2 ∂(T.spec ψ) ≤ ∫ _, C ^ 2 ∂(T.spec ψ) := by
    obtain ⟨hm, c, hc⟩ := hf
    refine integral_mono_ae ?_ (integrable_const _) ?_
    · refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (c ^ 2) (ae_of_all _ fun k => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc k) 2
    · filter_upwards [ae_cone ψ] with k hk using pow_le_pow_left₀ (norm_nonneg _) (h k hk) 2
  refine h1.trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]

/-! ### Translations and the semigroup -/

theorem bd_exp {f : Vec3 → ℂ} (hf : Measurable f) (h : ∀ k, (f k).re ≤ 0) : Bd fun k => Complex.exp (f k) :=
  ⟨Complex.measurable_exp.comp hf, 1, fun k => by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 (h k)⟩

theorem measurable_mink (a : Vec3) : Measurable fun k : Vec3 => mink k a := by
  unfold mink; fun_prop

theorem U_eq_mulOp (a : Vec3) : T.U a = mulOp T fun k => Complex.exp (Complex.I * (mink k a : ℝ)) := by
  refine eq_mulOp (bd_exp ((Complex.measurable_ofReal.comp (measurable_mink a)).const_mul _) fun k => by simp) fun ψ => T.spec_U ψ a

theorem heat_eq_mulOp (t : ℝ) (ht : 0 ≤ t) : T.heat t = mulOp T fun k => Complex.exp (-((t * max k.2.2 0 : ℝ) : ℂ)) := by
  refine eq_mulOp (bd_exp (by fun_prop) fun k => ?_) fun ψ => ?_
  · rw [Complex.neg_re, Complex.ofReal_re]
    have := mul_nonneg ht (le_max_right k.2.2 0)
    linarith
  · rw [T.spec_heat ψ t ht, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_cone ψ] with k hk
    rw [max_eq_left hk.1]
    push_cast
    rfl

variable (T) in
/-- `e^{-ζ H}`. -/
noncomputable def heatC (ζ : ℂ) : T.H →L[ℂ] T.H := mulOp T fun k => Complex.exp (-(ζ * (max k.2.2 0 : ℝ)))

theorem bd_heatC {ζ : ℂ} (hζ : 0 ≤ ζ.re) : Bd fun k : Vec3 => Complex.exp (-(ζ * (max k.2.2 0 : ℝ))) := by
  refine bd_exp (by fun_prop) fun k => ?_
  rw [Complex.neg_re, Complex.re_mul_ofReal]
  have := mul_nonneg hζ (le_max_right k.2.2 0)
  linarith

theorem heatC_real (t : ℝ) (ht : 0 ≤ t) : heatC T t = T.heat t := by
  rw [heat_eq_mulOp t ht]
  unfold heatC
  push_cast
  rfl

theorem heatC_add {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) : (heatC T ζ).comp (heatC T ζ') = heatC T (ζ + ζ') := by
  unfold heatC
  rw [mulOp_mul (bd_heatC hζ) (bd_heatC hζ')]
  congr 1
  funext k
  rw [← Complex.exp_add]
  congr 1
  ring

theorem norm_heatC_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖heatC T ζ‖ ≤ 1 := by
  refine norm_mulOp_le (bd_heatC hζ) zero_le_one fun k _ => ?_
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
  refine Real.exp_le_one_iff.2 ?_
  have := mul_nonneg hζ (le_max_right k.2.2 0)
  linarith

theorem heatC_im (τ : ℝ) : heatC T (τ * Complex.I) = T.U (0, 0, -τ) := by
  rw [U_eq_mulOp]
  refine mulOp_congr (bd_heatC (by simp)) (bd_exp ((Complex.measurable_ofReal.comp (measurable_mink _)).const_mul _) fun k => by simp) fun k hk => ?_
  rw [max_eq_left hk.1]
  congr 1
  unfold mink
  push_cast
  ring

theorem hasDerivAt_heatC {ζ : ℂ} (hζ : 0 < ζ.re) : ∃ D : T.H →L[ℂ] T.H, HasDerivAt (heatC T) D ζ := by
  set r := ζ.re with hr
  have hb : ∀ x : ℝ, 0 ≤ x → x ^ 2 * Real.exp (-(r / 2 * x)) ≤ 8 / r ^ 2 := by
    intro x hx
    have h1 := Real.pow_div_factorial_le_exp (r / 2 * x) (by positivity) 2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    norm_num [Nat.factorial] at h1
    nlinarith
  have hD : Bd fun k : Vec3 => -(max k.2.2 0 : ℝ) * Complex.exp (-(ζ * (max k.2.2 0 : ℝ))) := by
    refine ⟨by fun_prop, 1 / r, fun k => ?_⟩
    have hx : 0 ≤ max k.2.2 0 := le_max_right _ _
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, ← hr, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) hζ]
    have := Real.add_one_le_exp (r * max k.2.2 0)
    nlinarith
  refine ⟨mulOp T fun k => -(max k.2.2 0 : ℝ) * Complex.exp (-(ζ * (max k.2.2 0 : ℝ))), ?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℂ => h ^ 2) ?_ (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (8 / r ^ 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < r / 2 by positivity)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hre : 0 ≤ (ζ + h).re := by
    rw [Complex.add_re]
    have := (abs_le.1 (Complex.abs_re_le_norm h)).1
    linarith
  have h1 := bd_heatC hre
  have h2 := bd_heatC (ζ := ζ) hζ.le
  unfold heatC
  rw [mulOp_smul hD, mulOp_sub h1 h2, mulOp_sub (h1.sub h2) (hD.const_mul h)]
  refine norm_mulOp_le ((h1.sub h2).sub (hD.const_mul h)) (by positivity) fun k _ => ?_
  set x := max k.2.2 0 with hx
  have hx0 : 0 ≤ x := le_max_right _ _
  have e : Complex.exp (-((ζ + h) * (x : ℝ))) - Complex.exp (-(ζ * (x : ℝ))) - h * (-(x : ℝ) * Complex.exp (-(ζ * (x : ℝ)))) =
      Complex.exp (-(ζ * (x : ℝ))) * (Complex.exp (-(h * (x : ℝ))) - ∑ m ∈ Finset.range 2, (-(h * (x : ℝ))) ^ m / (m.factorial : ℂ)) := by
    rw [show -((ζ + h) * (x : ℝ)) = -(ζ * (x : ℝ)) + -(h * (x : ℝ)) by ring, Complex.exp_add]
    simp [Finset.sum_range_succ]
    ring
  rw [e, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, ← hr, norm_pow]
  have h3 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(h * (x : ℝ))) 2
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h3
  calc Real.exp (-(r * x)) * _ ≤ Real.exp (-(r * x)) * ((‖h‖ * x) ^ 2 * Real.exp (‖h‖ * x)) := by gcongr
    _ ≤ Real.exp (-(r * x)) * ((‖h‖ * x) ^ 2 * Real.exp (r / 2 * x)) := by gcongr
    _ = ‖h‖ ^ 2 * (x ^ 2 * (Real.exp (-(r * x)) * Real.exp (r / 2 * x))) := by ring
    _ = ‖h‖ ^ 2 * (x ^ 2 * Real.exp (-(r / 2 * x))) := by rw [← Real.exp_add]; congr 3; ring
    _ ≤ ‖h‖ ^ 2 * (8 / r ^ 2) := by gcongr; exact hb x hx0
    _ = _ := by ring

/-! ### Boosts change the energy by a factor -/

theorem boost_energy (i : Fin 2) (η : ℝ) (k : Vec3) (hk : Cone k) : Real.exp (-|η|) * k.2.2 ≤ (boostMap i η k).2.2 := by
  have h1 : ∀ x : ℝ, x ^ 2 ≤ k.2.2 ^ 2 → |x| ≤ k.2.2 := fun x hx => abs_le_of_sq_le_sq hx hk.1
  have h2 : Real.exp (-|η|) = Real.cosh η - |Real.sinh η| := by
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h), Real.cosh_sub_sinh]
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h), neg_neg, sub_neg_eq_add, Real.cosh_add_sinh]
  have h3 : ∀ x : ℝ, |x| ≤ k.2.2 → (Real.cosh η - |Real.sinh η|) * k.2.2 ≤ Real.sinh η * x + Real.cosh η * k.2.2 := fun x hx => by
    have h4 : -(|Real.sinh η| * k.2.2) ≤ Real.sinh η * x := by
      have := neg_abs_le (Real.sinh η * x)
      rw [abs_mul] at this
      have := mul_le_mul_of_nonneg_left hx (abs_nonneg (Real.sinh η))
      linarith
    linarith
  rw [h2]
  unfold boostMap
  split_ifs
  · exact h3 _ (h1 _ (by nlinarith [hk.2, sq_nonneg k.2.1]))
  · exact h3 _ (h1 _ (by nlinarith [hk.2, sq_nonneg k.1]))

/-- `e^{iηK} e^{-tH} = e^{-t'H} C e^{iηK}` with a contraction `C`, if `t' ≤ e^{-|η|} t`. -/
theorem boost_heat (i : Fin 2) (η t t' : ℝ) (ht : 0 ≤ t) (ht' : 0 ≤ t') (h : t' ≤ Real.exp (-|η|) * t) :
    ∃ C : T.H →L[ℂ] T.H, ‖C‖ ≤ 1 ∧ (T.boost i η).comp (T.heat t) = (T.heat t').comp (C.comp (T.boost i η)) := by
  have hm : Measurable (boostMap i (-η)) := (HR.continuous_boostMap i (-η)).measurable
  let f : Vec3 → ℂ := fun k => Complex.exp (-((t * max (boostMap i (-η) k).2.2 0 : ℝ) : ℂ))
  let g : Vec3 → ℂ := fun k => Complex.exp (-((max (t * max (boostMap i (-η) k).2.2 0 - t' * max k.2.2 0) 0 : ℝ) : ℂ))
  have hf : Bd f := bd_exp (by fun_prop) fun k => by
    rw [Complex.neg_re, Complex.ofReal_re]
    have := mul_nonneg ht (le_max_right (boostMap i (-η) k).2.2 0)
    linarith
  have hg : Bd g := bd_exp (by fun_prop) fun k => by
    rw [Complex.neg_re, Complex.ofReal_re]
    have := le_max_right (t * max (boostMap i (-η) k).2.2 0 - t' * max k.2.2 0) 0
    linarith
  have hh : Bd fun k : Vec3 => Complex.exp (-((t' * max k.2.2 0 : ℝ) : ℂ)) := bd_exp (by fun_prop) fun k => by
    rw [Complex.neg_re, Complex.ofReal_re]
    have := mul_nonneg ht' (le_max_right k.2.2 0)
    linarith
  -- the conjugated operator
  have e1 : (T.boost i η).comp ((T.heat t).comp (T.boost i (-η))) = mulOp T f := by
    refine eq_mulOp hf fun ψ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h1 := HR.boost_adjoint T i (-η) ψ (T.heat t (T.boost i (-η) ψ))
    rw [neg_neg] at h1
    rw [← h1, T.spec_heat _ t ht, HR.spec_boost, ← integral_complex_ofReal, integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae ?_
    have h2 : ∀ᵐ k ∂(T.spec ψ), Cone (boostMap i (-η) k) := by
      have := ae_cone (T := T) (T.boost i (-η) ψ)
      rw [HR.spec_boost] at this
      exact ae_of_ae_map hm.aemeasurable this
    filter_upwards [h2] with k hk
    simp only [f]
    rw [max_eq_left hk.1]
    push_cast
    rfl
  refine ⟨mulOp T g, norm_mulOp_le hg zero_le_one fun k _ => ?_, ?_⟩
  · simp only [g]
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    refine Real.exp_le_one_iff.2 ?_
    have := le_max_right (t * max (boostMap i (-η) k).2.2 0 - t' * max k.2.2 0) 0
    linarith
  · have e2 : (T.heat t').comp (mulOp T g) = mulOp T f := by
      rw [heat_eq_mulOp t' ht', mulOp_mul hh hg]
      refine mulOp_congr (hh.mul hg) hf fun k hk => ?_
      simp only [f, g]
      rw [← Complex.exp_add]
      congr 1
      have h3 := boost_energy i (-η) k hk
      rw [abs_neg] at h3
      have h4 : t' * k.2.2 ≤ t * (boostMap i (-η) k).2.2 := by
        calc t' * k.2.2 ≤ Real.exp (-|η|) * t * k.2.2 := mul_le_mul_of_nonneg_right h hk.1
          _ = t * (Real.exp (-|η|) * k.2.2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 ht
      rw [max_eq_left hk.1, max_eq_left (a := (boostMap i (-η) k).2.2) ((mul_nonneg (Real.exp_pos _).le hk.1).trans h3), max_eq_left (by linarith)]
      push_cast
      ring
    rw [← ContinuousLinearMap.comp_assoc, e2, ← e1]
    ext ψ
    simp only [ContinuousLinearMap.comp_apply]
    rw [HR.boost_neg_cancel]

end

end IsingCompleteness.Mot
