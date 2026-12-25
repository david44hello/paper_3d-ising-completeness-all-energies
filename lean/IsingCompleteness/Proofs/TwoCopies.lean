-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.Floor
public import IsingCompleteness.Defs.Screening

/-!
# Densities of noisy data, compared through two copies of the signal
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}

/-- The density of the data `φ + noise`, weighted by `f`, with respect to the law of the standard normal noise. -/
noncomputable def dataDensity (φ : Ω → Fin N → ℝ) (f : Ω → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∫ ω, f ω * Real.exp (∑ i, φ ω i * y i - (∑ i, φ ω i ^ 2) / 2) ∂μ

/-- The standard normal law on `ℝ^N`. -/
noncomputable def noise (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1

private instance noise_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (noise N) := by
  unfold noise
  infer_instance

private instance noise_sigmaFinite (N : ℕ) : SigmaFinite (noise N) := by
  infer_instance

private lemma integral_exp_mul_gaussianReal (a : ℝ) :
    ∫ x, Real.exp (a * x) ∂(ProbabilityTheory.gaussianReal 0 1) = Real.exp (a ^ 2 / 2) := by
  have h := congr_fun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))) a
  simpa [ProbabilityTheory.mgf] using h

private lemma integrable_exp_mul_gaussianReal' (a : ℝ) :
    Integrable (fun x => Real.exp (a * x)) (ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.integrable_exp_mul_gaussianReal a

private lemma integral_noise_prod {n : ℕ} (g : Fin n → ℝ → ℝ) :
    ∫ y, (∏ i, g i (y i)) ∂(noise n) =
      ∏ i, ∫ x, g i x ∂(ProbabilityTheory.gaussianReal 0 1) := by
  unfold noise
  exact integral_fintype_prod_eq_prod g

private lemma integral_exp_linear_noise {n : ℕ} (a : Fin n → ℝ) :
    ∫ y, Real.exp (∑ i, a i * y i) ∂(noise n) = Real.exp ((∑ i, a i ^ 2) / 2) := by
  have h1 : (fun y : Fin n → ℝ => Real.exp (∑ i, a i * y i)) =
      fun y => ∏ i, Real.exp (a i * y i) := by
    ext y; rw [← Real.exp_sum]
  rw [h1, integral_noise_prod (fun i x => Real.exp (a i * x))]
  simp_rw [integral_exp_mul_gaussianReal]
  rw [← Real.exp_sum, Finset.sum_div]

private lemma integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (ProbabilityTheory.gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (c * x) + Real.exp ((-c) * x))
      (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal' c).add (integrable_exp_mul_gaussianReal' (-c))
  refine h1.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos ((-c) * x)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (c * x)]

private lemma integrable_fin_pi_prod :
    ∀ (n : ℕ) (g : Fin n → ℝ → ℝ),
      (∀ i, Integrable (g i) (ProbabilityTheory.gaussianReal 0 1)) →
      Integrable (fun y : Fin n → ℝ => ∏ i, g i (y i)) (noise n)
  | 0, g, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact integrable_const 1
  | n + 1, g, hg => by
      have ih : Integrable (fun y : Fin n → ℝ => ∏ i, g i.succ (y i)) (noise n) :=
        integrable_fin_pi_prod n (fun i => g i.succ) (fun i => hg i.succ)
      have hprod : Integrable
          (fun p : ℝ × (Fin n → ℝ) => g 0 p.1 * ∏ i, g i.succ (p.2 i))
          ((ProbabilityTheory.gaussianReal 0 1).prod (noise n)) :=
        (hg 0).mul_prod ih
      have hmp : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
          (noise (n + 1))
          ((ProbabilityTheory.gaussianReal 0 1).prod (noise n)) := by
        unfold noise
        exact measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1) 0
      have hcomp := hmp.integrable_comp_of_integrable hprod
      refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply, Fin.prod_univ_succ]
      rfl

private lemma integrable_exp_abs_noise (c : ℝ) :
    Integrable (fun y : Fin N → ℝ => Real.exp (c * ∑ i, |y i|)) (noise N) := by
  have h_eq : (fun y : Fin N → ℝ => Real.exp (c * ∑ i, |y i|)) =
      fun y => ∏ i, Real.exp (c * |y i|) := by
    ext y; rw [← Real.exp_sum, Finset.mul_sum]
  rw [h_eq]
  exact integrable_fin_pi_prod N (fun _ x => Real.exp (c * |x|))
    (fun _ => integrable_exp_abs_gaussianReal c)

private lemma kernel_prod_integral (u v : Fin N → ℝ) :
    ∫ y, Real.exp (∑ i, u i * y i - (∑ i, u i ^ 2) / 2) *
        Real.exp (∑ i, v i * y i - (∑ i, v i ^ 2) / 2) ∂(noise N) =
      Real.exp (∑ i, u i * v i) := by
  have h_eq : ∀ y : Fin N → ℝ,
      Real.exp (∑ i, u i * y i - (∑ i, u i ^ 2) / 2) *
        Real.exp (∑ i, v i * y i - (∑ i, v i ^ 2) / 2) =
      Real.exp (- ((∑ i, u i ^ 2) / 2 + (∑ i, v i ^ 2) / 2)) *
        Real.exp (∑ i, (u i + v i) * y i) := by
    intro y
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsum : ∑ i : Fin N, (u i + v i) * y i =
        (∑ i, u i * y i) + ∑ i, v i * y i := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ring
  simp_rw [h_eq, integral_const_mul, integral_exp_linear_noise]
  rw [← Real.exp_add]
  congr 1
  have hsq : ∑ i : Fin N, (u i + v i) ^ 2 =
      (∑ i, u i ^ 2) + 2 * (∑ i, u i * v i) + ∑ i, v i ^ 2 := by
    calc ∑ i : Fin N, (u i + v i) ^ 2
      _ = ∑ i : Fin N, (u i ^ 2 + 2 * (u i * v i) + v i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (∑ i, u i ^ 2) + (∑ i, 2 * (u i * v i)) + ∑ i, v i ^ 2 := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ i, u i ^ 2) + 2 * (∑ i, u i * v i) + ∑ i, v i ^ 2 := by
          rw [← Finset.mul_sum]
  rw [hsq]
  ring

private lemma exp_tilt_bound (u : Fin N → ℝ) (y : Fin N → ℝ) (M : ℝ) (hM : ∀ i, |u i| ≤ M) :
    Real.exp (∑ i, u i * y i - (∑ i, u i ^ 2) / 2) ≤ Real.exp (|M| * ∑ i, |y i|) := by
  rw [Real.exp_le_exp]
  have h1 : (∑ i, u i ^ 2) / 2 ≥ 0 :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (u i)) zero_le_two
  have h2 : ∑ i, u i * y i ≤ |M| * ∑ i, |y i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc u i * y i ≤ |u i * y i| := le_abs_self _
      _ = |u i| * |y i| := abs_mul _ _
      _ ≤ |M| * |y i| := mul_le_mul_of_nonneg_right ((hM i).trans (le_abs_self M)) (abs_nonneg _)
  linarith

private lemma integrable_triple_kernel
    (φ ψ : Ω → Fin N → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M ∧ |ψ ω i| ≤ M)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable
      (fun q : (Ω × Ω) × (Fin N → ℝ) =>
        (f q.1.1 * Real.exp (∑ i, φ q.1.1 i * q.2 i - (∑ i, φ q.1.1 i ^ 2) / 2)) *
        (g q.1.2 * Real.exp (∑ i, ψ q.1.2 i * q.2 i - (∑ i, ψ q.1.2 i ^ 2) / 2)))
      ((μ.prod μ).prod (noise N)) := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hg1 : Integrable g μ := hg.integrable one_le_two
  have hfg : Integrable (fun p : Ω × Ω => |f p.1| * |g p.2|) (μ.prod μ) :=
    hf1.norm.mul_prod hg1.norm
  have hdom : Integrable
      (fun q : (Ω × Ω) × (Fin N → ℝ) =>
        (|f q.1.1| * |g q.1.2|) * Real.exp ((2 * |M|) * ∑ i, |q.2 i|))
      ((μ.prod μ).prod (noise N)) :=
    hfg.mul_prod (integrable_exp_abs_noise (2 * |M|))
  have hmeas_ker : ∀ (ξ : Ω → Fin N → ℝ), Measurable ξ →
      Measurable (fun p : Ω × (Fin N → ℝ) =>
        Real.exp (∑ i, ξ p.1 i * p.2 i - (∑ i, ξ p.1 i ^ 2) / 2)) := by
    intro ξ hξ
    refine Real.measurable_exp.comp (Measurable.sub ?_ ?_)
    · refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_pi_apply i).comp (hξ.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd)
    · refine Measurable.div_const ?_ 2
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_pi_apply i).comp (hξ.comp measurable_fst)).pow_const 2
  have hmeas : AEStronglyMeasurable
      (fun q : (Ω × Ω) × (Fin N → ℝ) =>
        (f q.1.1 * Real.exp (∑ i, φ q.1.1 i * q.2 i - (∑ i, φ q.1.1 i ^ 2) / 2)) *
        (g q.1.2 * Real.exp (∑ i, ψ q.1.2 i * q.2 i - (∑ i, ψ q.1.2 i ^ 2) / 2)))
      ((μ.prod μ).prod (noise N)) := by
    have hm1 : AEStronglyMeasurable
        (fun q : (Ω × Ω) × (Fin N → ℝ) => f q.1.1) ((μ.prod μ).prod (noise N)) :=
      hf1.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.Measure.quasiMeasurePreserving_fst.comp
          MeasureTheory.Measure.quasiMeasurePreserving_fst)
    have hm2 : AEStronglyMeasurable
        (fun q : (Ω × Ω) × (Fin N → ℝ) => g q.1.2) ((μ.prod μ).prod (noise N)) :=
      hg1.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.Measure.quasiMeasurePreserving_snd.comp
          MeasureTheory.Measure.quasiMeasurePreserving_fst)
    have hk1 : Measurable (fun q : (Ω × Ω) × (Fin N → ℝ) =>
        Real.exp (∑ i, φ q.1.1 i * q.2 i - (∑ i, φ q.1.1 i ^ 2) / 2)) :=
      (hmeas_ker φ hφ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hk2 : Measurable (fun q : (Ω × Ω) × (Fin N → ℝ) =>
        Real.exp (∑ i, ψ q.1.2 i * q.2 i - (∑ i, ψ q.1.2 i ^ 2) / 2)) :=
      (hmeas_ker ψ hψ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (hm1.mul hk1.aestronglyMeasurable).mul (hm2.mul hk2.aestronglyMeasurable)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hb1 := exp_tilt_bound (φ q.1.1) q.2 M (fun i => (hM q.1.1 i).1)
  have hb2 := exp_tilt_bound (ψ q.1.2) q.2 M (fun i => (hM q.1.2 i).2)
  calc |f q.1.1| * Real.exp (∑ i, φ q.1.1 i * q.2 i - (∑ i, φ q.1.1 i ^ 2) / 2) *
        (|g q.1.2| * Real.exp (∑ i, ψ q.1.2 i * q.2 i - (∑ i, ψ q.1.2 i ^ 2) / 2))
    _ = (|f q.1.1| * |g q.1.2|) *
        (Real.exp (∑ i, φ q.1.1 i * q.2 i - (∑ i, φ q.1.1 i ^ 2) / 2) *
         Real.exp (∑ i, ψ q.1.2 i * q.2 i - (∑ i, ψ q.1.2 i ^ 2) / 2)) := by ring
    _ ≤ (|f q.1.1| * |g q.1.2|) *
        (Real.exp (|M| * ∑ i, |q.2 i|) * Real.exp (|M| * ∑ i, |q.2 i|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        exact mul_le_mul hb1 hb2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = (|f q.1.1| * |g q.1.2|) * Real.exp ((2 * |M|) * ∑ i, |q.2 i|) := by
        rw [← Real.exp_add]; ring_nf

private lemma dataDensity_mul_eq_prod_integral
    (φ ψ : Ω → Fin N → ℝ) (f g : Ω → ℝ) (y : Fin N → ℝ) :
    dataDensity μ φ f y * dataDensity μ ψ g y =
      ∫ p : Ω × Ω,
        (f p.1 * Real.exp (∑ i, φ p.1 i * y i - (∑ i, φ p.1 i ^ 2) / 2)) *
        (g p.2 * Real.exp (∑ i, ψ p.2 i * y i - (∑ i, ψ p.2 i ^ 2) / 2)) ∂(μ.prod μ) := by
  unfold dataDensity
  rw [← integral_prod_mul]

/-- The scalar product of two weighted densities: a mean over two independent copies of the signal. -/
theorem dataDensity_inner (φ ψ : Ω → Fin N → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ) (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M ∧ |ψ ω i| ≤ M)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ y, dataDensity μ φ f y * dataDensity μ ψ g y ∂(noise N) =
      ∫ ω, ∫ ω', f ω * g ω' * Real.exp (∑ i, φ ω i * ψ ω' i) ∂μ ∂μ := by
  have htriple := integrable_triple_kernel μ φ ψ hφ hψ M hM f g hf hg
  simp_rw [dataDensity_mul_eq_prod_integral]
  rw [integral_integral_swap (f := fun (y : Fin N → ℝ) (p : Ω × Ω) =>
    (f p.1 * Real.exp (∑ i, φ p.1 i * y i - (∑ i, φ p.1 i ^ 2) / 2)) *
      (g p.2 * Real.exp (∑ i, ψ p.2 i * y i - (∑ i, ψ p.2 i ^ 2) / 2))) htriple.swap]
  have hinner : ∀ p : Ω × Ω,
      (∫ y, (f p.1 * Real.exp (∑ i, φ p.1 i * y i - (∑ i, φ p.1 i ^ 2) / 2)) *
            (g p.2 * Real.exp (∑ i, ψ p.2 i * y i - (∑ i, ψ p.2 i ^ 2) / 2)) ∂(noise N)) =
      f p.1 * g p.2 * Real.exp (∑ i, φ p.1 i * ψ p.2 i) := by
    intro p
    have hpull : (fun y : Fin N → ℝ =>
        (f p.1 * Real.exp (∑ i, φ p.1 i * y i - (∑ i, φ p.1 i ^ 2) / 2)) *
        (g p.2 * Real.exp (∑ i, ψ p.2 i * y i - (∑ i, ψ p.2 i ^ 2) / 2))) =
      fun y => (f p.1 * g p.2) *
        (Real.exp (∑ i, φ p.1 i * y i - (∑ i, φ p.1 i ^ 2) / 2) *
         Real.exp (∑ i, ψ p.2 i * y i - (∑ i, ψ p.2 i ^ 2) / 2)) := by
      ext y; ring
    rw [hpull, integral_const_mul, kernel_prod_integral]
  simp_rw [hinner]
  have hInt_p : Integrable
      (fun p : Ω × Ω => f p.1 * g p.2 * Real.exp (∑ i, φ p.1 i * ψ p.2 i)) (μ.prod μ) := by
    have hInt_left := htriple.integral_prod_left
    simpa only [hinner] using hInt_left
  rw [integral_prod _ hInt_p]

private lemma mulVec_dot_idem {N : ℕ} (Pr : Matrix (Fin N) (Fin N) ℝ)
    (hsymm : Pr.IsSymm) (hidem : Pr * Pr = Pr) (u v : Fin N → ℝ) :
    ∑ i, u i * Pr.mulVec v i = ∑ i, Pr.mulVec u i * Pr.mulVec v i := by
  change dotProduct u (Pr.mulVec v) = dotProduct (Pr.mulVec u) (Pr.mulVec v)
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
  have h1 : Pr.transpose * Pr = Pr := by
    rw [hsymm.eq, hidem]
  rw [h1]

private lemma integrable_dataDensity_mul (φ ψ : Ω → Fin N → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M ∧ |ψ ω i| ≤ M)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y => dataDensity μ φ f y * dataDensity μ ψ g y) (noise N) := by
  have htriple := integrable_triple_kernel μ φ ψ hφ hψ M hM f g hf hg
  have hright := htriple.integral_prod_right
  simpa only [dataDensity_mul_eq_prod_integral] using hright

private lemma integrable_dataDensity_sq (φ : Ω → Fin N → ℝ) (hφ : Measurable φ)
    (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    Integrable (fun y => dataDensity μ φ f y ^ 2) (noise N) := by
  have h := integrable_dataDensity_mul μ φ φ hφ hφ M (fun ω i => ⟨hM ω i, hM ω i⟩) f f hf hf
  simpa only [sq] using h

private lemma double_integral_cauchy_schwarz
    (f : Ω → ℝ) (hf : MemLp f 2 μ)
    (H : Ω → Ω → ℝ) (hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ))
    (B : ℝ) (hB : ∀ ω ω', |H ω ω'| ≤ B) :
    ∫ ω, ∫ ω', f ω * f ω' * H ω ω' ∂μ ∂μ ≤
      (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, ∫ ω', H ω ω' ^ 2 ∂μ ∂μ) := by
  have hfsq : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have hf1 : Integrable f μ := hf.integrable one_le_two
  set F : Ω × Ω → ℝ := fun p => f p.1 * f p.2
  set G : Ω × Ω → ℝ := Function.uncurry H
  have hF_sq : Integrable (fun p : Ω × Ω => F p ^ 2) (μ.prod μ) := by
    have heq : (fun p : Ω × Ω => F p ^ 2) = fun p => f p.1 ^ 2 * f p.2 ^ 2 := by
      ext p; simp only [F]; ring
    rw [heq]
    exact hfsq.mul_prod hfsq
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (hf1.aestronglyMeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
    (hf1.aestronglyMeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd)
  have hF_L2 : MemLp F (ENNReal.ofReal 2) (μ.prod μ) := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h2]
    exact memLp_two_iff_integrable_sq hF_meas |>.mpr hF_sq
  have hG_L2 : MemLp G (ENNReal.ofReal 2) (μ.prod μ) := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h2]
    refine MemLp.of_bound hH_meas (max B 0) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact (hB p.1 p.2).trans (le_max_left B 0)
  have hFG_int : Integrable (fun p : Ω × Ω => F p * G p) (μ.prod μ) := by
    have hF_int : Integrable F (μ.prod μ) := hf1.mul_prod hf1
    have hbdd : ∀ᵐ p ∂(μ.prod μ), ‖G p‖ ≤ max B 0 :=
      Filter.Eventually.of_forall fun p =>
        (Real.norm_eq_abs _).trans_le ((hB p.1 p.2).trans (le_max_left B 0))
    exact hF_int.mul_bdd hH_meas hbdd
  have hG_sq_int : Integrable (fun p : Ω × Ω => G p ^ 2) (μ.prod μ) := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    exact (h2 ▸ hG_L2).integrable_sq
  have hle1 : ∫ ω, ∫ ω', f ω * f ω' * H ω ω' ∂μ ∂μ = ∫ p, F p * G p ∂(μ.prod μ) :=
    (integral_prod (fun p : Ω × Ω => F p * G p) hFG_int).symm
  rw [hle1]
  have hle2 : ∫ p, F p * G p ∂(μ.prod μ) ≤ ∫ p, ‖F p‖ * ‖G p‖ ∂(μ.prod μ) := by
    refine integral_mono_ae hFG_int (by simpa only [norm_mul] using hFG_int.norm) (Filter.Eventually.of_forall fun p => ?_)
    calc F p * G p ≤ |F p * G p| := le_abs_self _
      _ = ‖F p‖ * ‖G p‖ := by simp [Real.norm_eq_abs, abs_mul]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hholder := integral_mul_norm_le_Lp_mul_Lq hpq hF_L2 hG_L2
  have hF_rpow : (∫ p, ‖F p‖ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ)) = ∫ ω, f ω ^ 2 ∂μ := by
    have hnorm_sq : (fun p : Ω × Ω => ‖F p‖ ^ (2 : ℝ)) = fun p => f p.1 ^ 2 * f p.2 ^ 2 := by
      ext p
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      simp only [F]; ring
    rw [hnorm_sq, integral_prod_mul (fun ω => f ω ^ 2) (fun ω => f ω ^ 2),
        ← sq, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (integral_nonneg fun ω => sq_nonneg (f ω))]
  have hG_rpow : (∫ p, ‖G p‖ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, ∫ ω', H ω ω' ^ 2 ∂μ ∂μ) := by
    have hnorm_sq : (fun p : Ω × Ω => ‖G p‖ ^ (2 : ℝ)) = fun p => G p ^ 2 := by
      ext p
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, ← Real.sqrt_eq_rpow, integral_prod (fun p : Ω × Ω => G p ^ 2) hG_sq_int]
    rfl
  rw [hF_rpow, hG_rpow] at hholder
  exact hle2.trans hholder

/-- If the signal `φ` is replaced by its projection `Pr φ`, the densities weighted by `f` change in `L²` of the noise by at most `‖f‖₂` times the square
root of the `L²` distance of `e^{⟨φ, φ'⟩}` and `e^{⟨Pr φ, Pr φ'⟩}` over two copies. -/
theorem dataDensity_projection (φ : Ω → Fin N → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M)
    (Pr : Matrix (Fin N) (Fin N) ℝ) (hsymm : Pr.IsSymm) (hidem : Pr * Pr = Pr) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    ∫ y, (dataDensity μ φ f y - dataDensity μ (fun ω => Pr.mulVec (φ ω)) f y) ^ 2 ∂(noise N) ≤
      (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, ∫ ω', (Real.exp (∑ i, φ ω i * φ ω' i) -
        Real.exp (∑ i, Pr.mulVec (φ ω) i * Pr.mulVec (φ ω') i)) ^ 2 ∂μ ∂μ) := by
  set ψ : Ω → Fin N → ℝ := fun ω => Pr.mulVec (φ ω)
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [ψ, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact measurable_const.mul ((measurable_pi_apply j).comp hφ)
  set M' : ℝ := max (|M|) ((∑ i : Fin N, ∑ j : Fin N, |Pr i j|) * |M|)
  have hM' : ∀ ω i, |φ ω i| ≤ M' ∧ |ψ ω i| ≤ M' := by
    intro ω i
    constructor
    · exact (hM ω i).trans ((le_abs_self M).trans (le_max_left _ _))
    · refine le_trans ?_ (le_max_right _ _)
      simp only [ψ, Matrix.mulVec, dotProduct]
      calc |∑ j, Pr i j * φ ω j|
        _ ≤ ∑ j, |Pr i j * φ ω j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |Pr i j| * |φ ω j| := by simp_rw [abs_mul]
        _ ≤ ∑ j, |Pr i j| * |M| := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (hM ω j).trans (le_abs_self M)
        _ = (∑ j, |Pr i j|) * |M| := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i', ∑ j, |Pr i' j|) * |M| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact Finset.single_le_sum
              (f := fun i' : Fin N => ∑ j : Fin N, |Pr i' j|)
              (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg (Pr i' j))
              (Finset.mem_univ i)
  have hint1 : Integrable (fun y => dataDensity μ φ f y ^ 2) (noise N) :=
    integrable_dataDensity_sq μ φ hφ M' (fun ω i => (hM' ω i).1) f hf
  have hint2 : Integrable (fun y => dataDensity μ φ f y * dataDensity μ ψ f y) (noise N) :=
    integrable_dataDensity_mul μ φ ψ hφ hψ_meas M' hM' f f hf hf
  have hint3 : Integrable (fun y => dataDensity μ ψ f y ^ 2) (noise N) :=
    integrable_dataDensity_sq μ ψ hψ_meas M' (fun ω i => (hM' ω i).2) f hf
  have hexpand : (fun y => (dataDensity μ φ f y - dataDensity μ ψ f y) ^ 2) =
      fun y => (dataDensity μ φ f y ^ 2 - 2 * (dataDensity μ φ f y * dataDensity μ ψ f y)) +
        dataDensity μ ψ f y ^ 2 := by ext y; ring
  rw [hexpand,
      integral_add (f := fun y => dataDensity μ φ f y ^ 2 - 2 * (dataDensity μ φ f y * dataDensity μ ψ f y))
        (g := fun y => dataDensity μ ψ f y ^ 2) (hint1.sub (hint2.const_mul 2)) hint3,
      integral_sub (f := fun y => dataDensity μ φ f y ^ 2)
        (g := fun y => 2 * (dataDensity μ φ f y * dataDensity μ ψ f y)) hint1 (hint2.const_mul 2),
      integral_const_mul]
  have hsq1 : (fun y => dataDensity μ φ f y ^ 2) =
      fun y => dataDensity μ φ f y * dataDensity μ φ f y := by ext y; ring
  have hsq3 : (fun y => dataDensity μ ψ f y ^ 2) =
      fun y => dataDensity μ ψ f y * dataDensity μ ψ f y := by ext y; ring
  rw [hsq1, hsq3]
  rw [dataDensity_inner μ φ φ hφ hφ M' (fun ω i => ⟨(hM' ω i).1, (hM' ω i).1⟩) f f hf hf,
      dataDensity_inner μ φ ψ hφ hψ_meas M' hM' f f hf hf,
      dataDensity_inner μ ψ ψ hψ_meas hψ_meas M' (fun ω i => ⟨(hM' ω i).2, (hM' ω i).2⟩) f f hf hf]
  have hdot : ∀ ω ω', ∑ i, φ ω i * ψ ω' i = ∑ i, ψ ω i * ψ ω' i := fun ω ω' =>
    mulVec_dot_idem Pr hsymm hidem (φ ω) (φ ω')
  simp_rw [hdot]
  have hring : (∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, φ ω i * φ ω' i) ∂μ ∂μ) -
      2 * (∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, ψ ω i * ψ ω' i) ∂μ ∂μ) +
      (∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, ψ ω i * ψ ω' i) ∂μ ∂μ) =
      (∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, φ ω i * φ ω' i) ∂μ ∂μ) -
      (∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, ψ ω i * ψ ω' i) ∂μ ∂μ) := by ring
  rw [hring]
  have hInt_inner : ∀ (ξ : Ω → Fin N → ℝ), Measurable ξ → (∀ ω i, |ξ ω i| ≤ M') →
      Integrable (fun p : Ω × Ω => f p.1 * f p.2 * Real.exp (∑ i, ξ p.1 i * ξ p.2 i))
        (μ.prod μ) := by
    intro ξ hξ hξM
    have hfp : Integrable (fun p : Ω × Ω => f p.1 * f p.2) (μ.prod μ) :=
      (hf.integrable one_le_two).mul_prod (hf.integrable one_le_two)
    have hexp_meas : AEStronglyMeasurable
        (fun p : Ω × Ω => Real.exp (∑ i, ξ p.1 i * ξ p.2 i)) (μ.prod μ) := by
      refine Measurable.aestronglyMeasurable ?_
      refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)
      exact ((measurable_pi_apply i).comp (hξ.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp (hξ.comp measurable_snd))
    have hbdd : ∀ᵐ p ∂(μ.prod μ), ‖Real.exp (∑ i, ξ p.1 i * ξ p.2 i)‖ ≤ Real.exp (N * M' ^ 2) := by
      refine Filter.Eventually.of_forall fun p => ?_
      simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc ∑ i : Fin N, ξ p.1 i * ξ p.2 i
        _ ≤ ∑ i : Fin N, |ξ p.1 i * ξ p.2 i| :=
            Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ _i : Fin N, M' ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, sq]
            exact mul_le_mul (hξM p.1 i) (hξM p.2 i) (abs_nonneg _)
              ((abs_nonneg _).trans (hξM p.1 i))
        _ = N * M' ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact hfp.mul_bdd hexp_meas hbdd
  have hIφ := hInt_inner φ hφ (fun ω i => (hM' ω i).1)
  have hIψ := hInt_inner ψ hψ_meas (fun ω i => (hM' ω i).2)
  have heqφ : ∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, φ ω i * φ ω' i) ∂μ ∂μ =
      ∫ p : Ω × Ω, f p.1 * f p.2 * Real.exp (∑ i, φ p.1 i * φ p.2 i) ∂(μ.prod μ) :=
    (integral_prod (fun p : Ω × Ω => f p.1 * f p.2 * Real.exp (∑ i, φ p.1 i * φ p.2 i)) hIφ).symm
  have heqψ : ∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, ψ ω i * ψ ω' i) ∂μ ∂μ =
      ∫ p : Ω × Ω, f p.1 * f p.2 * Real.exp (∑ i, ψ p.1 i * ψ p.2 i) ∂(μ.prod μ) :=
    (integral_prod (fun p : Ω × Ω => f p.1 * f p.2 * Real.exp (∑ i, ψ p.1 i * ψ p.2 i)) hIψ).symm
  rw [heqφ, heqψ,
      ← integral_sub
        (f := fun p : Ω × Ω => f p.1 * f p.2 * Real.exp (∑ i, φ p.1 i * φ p.2 i))
        (g := fun p : Ω × Ω => f p.1 * f p.2 * Real.exp (∑ i, ψ p.1 i * ψ p.2 i)) hIφ hIψ]
  have hsub_eq : (fun p : Ω × Ω =>
      f p.1 * f p.2 * Real.exp (∑ i, φ p.1 i * φ p.2 i) -
      f p.1 * f p.2 * Real.exp (∑ i, ψ p.1 i * ψ p.2 i)) =
      fun p : Ω × Ω => f p.1 * f p.2 *
        (Real.exp (∑ i, φ p.1 i * φ p.2 i) - Real.exp (∑ i, ψ p.1 i * ψ p.2 i)) := by
    ext p; ring
  have hIsub : Integrable (fun p : Ω × Ω => f p.1 * f p.2 *
      (Real.exp (∑ i, φ p.1 i * φ p.2 i) - Real.exp (∑ i, ψ p.1 i * ψ p.2 i))) (μ.prod μ) := by
    rw [← hsub_eq]; exact hIφ.sub hIψ
  rw [hsub_eq, integral_prod _ hIsub]
  refine double_integral_cauchy_schwarz μ f hf
    (fun ω ω' => Real.exp (∑ i, φ ω i * φ ω' i) - Real.exp (∑ i, ψ ω i * ψ ω' i)) ?_
    (2 * Real.exp (N * M' ^ 2)) ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine (Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)).sub
      (Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_))
    · exact ((measurable_pi_apply i).comp (hφ.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp (hφ.comp measurable_snd))
    · exact ((measurable_pi_apply i).comp (hψ_meas.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp (hψ_meas.comp measurable_snd))
  · intro ω ω'
    have hle : ∀ (ξ : Ω → Fin N → ℝ), (∀ ω i, |ξ ω i| ≤ M') →
        |Real.exp (∑ i, ξ ω i * ξ ω' i)| ≤ Real.exp (N * M' ^ 2) := by
      intro ξ hξM
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc ∑ i : Fin N, ξ ω i * ξ ω' i
        _ ≤ ∑ i : Fin N, |ξ ω i * ξ ω' i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ _i : Fin N, M' ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, sq]
            exact mul_le_mul (hξM ω i) (hξM ω' i) (abs_nonneg _)
              ((abs_nonneg _).trans (hξM ω i))
        _ = N * M' ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc |Real.exp (∑ i, φ ω i * φ ω' i) - Real.exp (∑ i, ψ ω i * ψ ω' i)|
      _ ≤ |Real.exp (∑ i, φ ω i * φ ω' i)| + |Real.exp (∑ i, ψ ω i * ψ ω' i)| :=
          abs_sub _ _
      _ ≤ Real.exp (N * M' ^ 2) + Real.exp (N * M' ^ 2) :=
          add_le_add (hle φ fun ω i => (hM' ω i).1) (hle ψ fun ω i => (hM' ω i).2)
      _ = 2 * Real.exp (N * M' ^ 2) := by ring

/-! ### Bins -/

private lemma integrable_dataDensity (φ : Ω → Fin N → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    Integrable (dataDensity μ φ f) (noise N) := by
  have h := integrable_dataDensity_mul μ φ (fun _ _ => 0) hφ measurable_const (max M 0)
    (fun ω i => ⟨(hM ω i).trans (le_max_left _ _), by simp⟩) f (fun _ => 1) hf (memLp_const 1)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [dataDensity]

private lemma integral_sq_dataDensity_le (φ : Ω → Fin N → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M) (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (hf1 : ∫ ω, f ω ^ 2 ∂μ ≤ 1) {K : ℝ} (hK : ∫ ω, ∫ ω', Real.exp (2 * ∑ i, φ ω i * φ ω' i) ∂μ ∂μ ≤ K) :
    ∫ y, dataDensity μ φ f y ^ 2 ∂(noise N) ≤ Real.sqrt K := by
  have h1 : ∫ y, dataDensity μ φ f y ^ 2 ∂(noise N) = ∫ ω, ∫ ω', f ω * f ω' * Real.exp (∑ i, φ ω i * φ ω' i) ∂μ ∂μ := by
    rw [← dataDensity_inner μ φ φ hφ hφ M (fun ω i => ⟨hM ω i, hM ω i⟩) f f hf hf]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => sq _)
  have hmeas : Measurable fun p : Ω × Ω => Real.exp (∑ i, φ p.1 i * φ p.2 i) :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (hφ.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp (hφ.comp measurable_snd)))
  have h2 := double_integral_cauchy_schwarz μ f hf (fun ω ω' => Real.exp (∑ i, φ ω i * φ ω' i)) hmeas.aestronglyMeasurable
    (Real.exp (N * M ^ 2)) (fun ω ω' => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc ∑ i, φ ω i * φ ω' i ≤ ∑ _i : Fin N, M ^ 2 := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by
            rw [abs_mul, sq]
            exact mul_le_mul (hM ω i) (hM ω' i) (abs_nonneg _) ((abs_nonneg _).trans (hM ω i)))
        _ = N * M ^ 2 := by simp)
  have h3 : ∀ ω ω', Real.exp (∑ i, φ ω i * φ ω' i) ^ 2 = Real.exp (2 * ∑ i, φ ω i * φ ω' i) := fun ω ω' => by
    rw [← Real.exp_nat_mul]
    norm_num
  simp only [h3] at h2
  rw [h1]
  refine h2.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hf1).trans (Real.sqrt_le_sqrt hK))

private lemma kernel_lipschitz (v y y' : Fin N → ℝ) {ρ : ℝ} (hy : ‖y‖ ≤ ρ) (hy' : ‖y'‖ ≤ ρ) :
    |Real.exp (∑ i, v i * y i - (∑ i, v i ^ 2) / 2) - Real.exp (∑ i, v i * y' i - (∑ i, v i ^ 2) / 2)| ≤
      Real.exp (N * (ρ + 1) ^ 2 / 2) * ‖y - y'‖ := by
  have hup {z : Fin N → ℝ} (hz : ‖z‖ ≤ ρ) : ∑ i, v i * z i ≤ ρ * ∑ i, |v i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm z i).trans hz) (abs_nonneg _)
  have hdiff : |∑ i, v i * y i - ∑ i, v i * y' i| ≤ (∑ i, |v i|) * ‖y - y'‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - y') i) (abs_nonneg _)
  have hexp (a b c : ℝ) (ha : a ≤ c) (hb : b ≤ c) : |Real.exp a - Real.exp b| ≤ Real.exp c * |a - b| := by
    have key : ∀ a b : ℝ, b ≤ a → a ≤ c → Real.exp a - Real.exp b ≤ Real.exp c * (a - b) := fun a b hab hac => by
      have h1 : Real.exp a * (b - a + 1) ≤ Real.exp b := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
        rwa [← Real.exp_add, add_sub_cancel] at this
      have h2 : Real.exp a * (a - b) ≤ Real.exp c * (a - b) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hac) (sub_nonneg.2 hab)
      nlinarith
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact key a b h ha
    · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact key b a h hb
  set s := ∑ i, |v i|
  have h1 := hexp _ _ (ρ * s - (∑ i, v i ^ 2) / 2) (sub_le_sub_right (hup hy) ((∑ i, v i ^ 2) / 2))
    (sub_le_sub_right (hup hy') ((∑ i, v i ^ 2) / 2))
  rw [sub_sub_sub_cancel_right] at h1
  refine h1.trans ?_
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs1 : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  calc Real.exp (ρ * s - (∑ i, v i ^ 2) / 2) * |∑ i, v i * y i - ∑ i, v i * y' i|
      ≤ Real.exp (ρ * s - (∑ i, v i ^ 2) / 2) * (Real.exp s * ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _))) (Real.exp_pos _).le
    _ = Real.exp (ρ * s - (∑ i, v i ^ 2) / 2 + s) * ‖y - y'‖ := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (N * (ρ + 1) ^ 2 / 2) * ‖y - y'‖ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have h2 : ∑ i, ((ρ + 1) * |v i| - v i ^ 2 / 2) ≤ ∑ _i : Fin N, (ρ + 1) ^ 2 / 2 := Finset.sum_le_sum fun i _ => by
          nlinarith [sq_nonneg (|v i| - (ρ + 1)), sq_abs (v i)]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        change (ρ + 1) * s - _ ≤ _ at h2
        linarith

private lemma dataDensity_lipschitz (φ : Ω → Fin N → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : ∀ ω i, |φ ω i| ≤ M) (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (hf1 : ∫ ω, f ω ^ 2 ∂μ ≤ 1) {ρ : ℝ} {y y' : Fin N → ℝ} (hy : ‖y‖ ≤ ρ) (hy' : ‖y'‖ ≤ ρ) :
    |dataDensity μ φ f y - dataDensity μ φ f y'| ≤ Real.exp (N * (ρ + 1) ^ 2 / 2) * ‖y - y'‖ := by
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hker (z : Fin N → ℝ) : Integrable (fun ω => f ω * Real.exp (∑ i, φ ω i * z i - (∑ i, φ ω i ^ 2) / 2)) μ := by
    refine hfi.mul_bdd (c := Real.exp (|M| * ∑ i, |z i|)) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · refine (Real.measurable_exp.comp ((Finset.measurable_sum _ fun i _ => ?_).sub
        ((Finset.measurable_sum _ fun i _ => ?_).div_const 2))).aestronglyMeasurable
      · exact ((measurable_pi_apply i).comp hφ).mul_const _
      · exact ((measurable_pi_apply i).comp hφ).pow_const 2
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_tilt_bound (φ ω) z M (hM ω)
  have habs : ∫ ω, |f ω| ∂μ ≤ 1 := by
    have h1 : ∫ ω, |f ω| ∂μ ≤ ∫ ω, (1 + f ω ^ 2) / 2 ∂μ := by
      refine integral_mono hfi.abs (((integrable_const 1).add hf.integrable_sq).div_const 2) fun ω => ?_
      change |f ω| ≤ (1 + f ω ^ 2) / 2
      nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)]
    rw [integral_div, integral_add (integrable_const 1) hf.integrable_sq] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    linarith
  unfold dataDensity
  rw [← integral_sub (hker y) (hker y')]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |f ω * Real.exp (∑ i, φ ω i * y i - (∑ i, φ ω i ^ 2) / 2) - f ω * Real.exp (∑ i, φ ω i * y' i - (∑ i, φ ω i ^ 2) / 2)| ∂μ
      ≤ ∫ ω, |f ω| * (Real.exp (N * (ρ + 1) ^ 2 / 2) * ‖y - y'‖) ∂μ := by
        refine integral_mono ((hker y).sub (hker y')).abs (hfi.abs.mul_const _) fun ω => ?_
        change |f ω * _ - f ω * _| ≤ _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (kernel_lipschitz (φ ω) y y' hy hy') (abs_nonneg _)
    _ = (∫ ω, |f ω| ∂μ) * (Real.exp (N * (ρ + 1) ^ 2 / 2) * ‖y - y'‖) := integral_mul_const _ _
    _ ≤ _ := mul_le_of_le_one_left (by positivity) habs

end

/-- The mean over the bins is at most twice as far from `p` in `L¹` as any other function of the bin. -/
private lemma mean_over_bins {Y : Type} [MeasurableSpace Y] (γ : Measure Y) [IsProbabilityMeasure γ] {q : ℕ} (bin : Y → Fin q)
    (hbin : Measurable bin) (p : Y → ℝ) (hp : Integrable p γ) (G : Fin q → ℝ) :
    ∫ y, |p y - (∫ z in bin ⁻¹' {bin y}, p z ∂γ) / γ.real (bin ⁻¹' {bin y})| ∂γ ≤ 2 * ∫ y, |p y - G (bin y)| ∂γ := by
  have hset (b : Fin q) : MeasurableSet (bin ⁻¹' {b}) := hbin (measurableSet_singleton b)
  have hsum (F : Y → ℝ) (hF : Integrable F γ) : ∫ y, F y ∂γ = ∑ b, ∫ y in bin ⁻¹' {b}, F y ∂γ := by
    rw [← integral_biUnion_finset Finset.univ (fun b _ => hset b)
      (fun b _ b' _ h => Disjoint.preimage _ (Set.disjoint_singleton.2 h)) (fun b _ => hF.integrableOn)]
    have : (⋃ b ∈ (Finset.univ : Finset (Fin q)), bin ⁻¹' {b}) = Set.univ := by ext y; simp
    rw [this, setIntegral_univ]
  have hcomp (H : Fin q → ℝ) : Integrable (fun y => H (bin y)) γ :=
    Integrable.of_bound ((measurable_of_countable H).comp hbin).aestronglyMeasurable (∑ b, |H b|)
      (Filter.Eventually.of_forall fun y => Finset.single_le_sum (f := fun b => |H b|) (fun b _ => abs_nonneg _) (Finset.mem_univ (bin y)))
  have hD : Integrable (fun y => |p y - G (bin y)|) γ := (hp.sub (hcomp G)).abs
  have hL : Integrable (fun y => |p y - (∫ z in bin ⁻¹' {bin y}, p z ∂γ) / γ.real (bin ⁻¹' {bin y})|) γ :=
    (hp.sub (hcomp fun b => (∫ z in bin ⁻¹' {b}, p z ∂γ) / γ.real (bin ⁻¹' {b}))).abs
  rw [hsum _ hL, hsum _ hD, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  set A := bin ⁻¹' {b}
  set e := (∫ z in A, p z ∂γ) / γ.real A
  have h1 : ∫ y in A, |p y - (∫ z in bin ⁻¹' {bin y}, p z ∂γ) / γ.real (bin ⁻¹' {bin y})| ∂γ = ∫ y in A, |p y - e| ∂γ :=
    setIntegral_congr_fun (hset b) fun y hy => by rw [show bin y = b from hy]
  have h2 : ∫ y in A, |p y - G (bin y)| ∂γ = ∫ y in A, |p y - G b| ∂γ :=
    setIntegral_congr_fun (hset b) fun y hy => by rw [show bin y = b from hy]
  rw [h1, h2]
  have hc (c : ℝ) : IntegrableOn (fun y => |p y - c|) A γ := (hp.sub (integrable_const c)).abs.integrableOn
  have h3 : ∫ y in A, |p y - e| ∂γ ≤ ∫ y in A, (|p y - G b| + |G b - e|) ∂γ :=
    setIntegral_mono (hc e) ((hc (G b)).add (integrable_const _)) fun y => abs_sub_le _ _ _
  rw [integral_add (hc (G b)) (integrable_const _), setIntegral_const, smul_eq_mul] at h3
  have h4 : γ.real A * |G b - e| ≤ ∫ y in A, |p y - G b| ∂γ := by
    rcases eq_or_ne (γ.real A) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact integral_nonneg fun y => abs_nonneg _
    · have h5 : γ.real A * |G b - e| = |∫ y in A, (p y - G b) ∂γ| := by
        rw [integral_sub hp.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul, ← abs_of_nonneg (measureReal_nonneg (μ := γ) (s := A)),
          ← abs_mul, abs_of_nonneg (measureReal_nonneg (μ := γ) (s := A)), mul_sub, mul_div_cancel₀ _ h0, abs_sub_comm]
      rw [h5]
      exact abs_integral_le_integral_abs
  linarith

/-- A finite measurable partition of `ℝ^r`, invariant under `y ↦ -y`: any two points of a ball in the same bin are close, and the ball is a union of bins. -/
private lemma exists_symmetric_bins (r : ℕ) (ρ s : ℝ) (hs : 0 < s) :
    ∃ (q : ℕ) (bin : (Fin r → ℝ) → Fin q) (swap : Fin q → Fin q), Measurable bin ∧ (∀ y, bin (-y) = swap (bin y)) ∧
      (∀ y y', bin y = bin y' → ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ ∧ ‖y - y'‖ ≤ s) := by
  classical
  let β : (Fin r → ℝ) → Bool × (Fin r → ℤ × ℤ) := fun y => if ‖y‖ ≤ ρ then (true, fun i => (⌊y i / s⌋, ⌈y i / s⌉)) else (false, 0)
  let ne : Bool × (Fin r → ℤ × ℤ) → Bool × (Fin r → ℤ × ℤ) := fun z => (z.1, fun i => (-(z.2 i).2, -(z.2 i).1))
  have hβ : Measurable β := by
    refine Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_const.prodMk ?_) measurable_const
    refine measurable_pi_iff.2 fun i => ?_
    have h : Measurable fun y : Fin r → ℝ => y i / s := Measurable.div_const (f := fun y : Fin r → ℝ => y i) (measurable_pi_apply i) s
    exact h.floor.prodMk h.ceil
  have hneg (y : Fin r → ℝ) : β (-y) = ne (β y) := by
    simp only [β, norm_neg]
    split_ifs with h
    · refine Prod.ext rfl (funext fun i => ?_)
      simp only [ne, Pi.neg_apply, neg_div, Int.floor_neg, Int.ceil_neg]
    · refine Prod.ext rfl (funext fun i => ?_)
      simp [ne]
      rfl
  have hfin : (Set.range β).Finite := by
    obtain ⟨J, hJ⟩ : ∃ J : ℤ, |ρ| / s + 1 ≤ J := ⟨⌈|ρ| / s + 1⌉, Int.le_ceil _⟩
    refine (Set.finite_univ.prod (Set.Finite.pi' fun _ : Fin r => (Set.finite_Icc (-J) J).prod (Set.finite_Icc (-J) J))).subset ?_
    rintro _ ⟨y, rfl⟩
    have hJ0 : (0 : ℝ) ≤ J := le_trans (by positivity) hJ
    have hJ0' : (0 : ℤ) ≤ J := by exact_mod_cast hJ0
    refine ⟨Set.mem_univ _, fun i => ?_⟩
    simp only [β]
    split_ifs with h
    · have h1 : |y i / s| ≤ |ρ| / s := by
        rw [abs_div, abs_of_pos hs]
        exact div_le_div_of_nonneg_right (((norm_le_pi_norm y i).trans h).trans (le_abs_self ρ)) hs.le
      have h2 := abs_le.1 h1
      have h3 : -(J : ℝ) ≤ ⌊y i / s⌋ := by linarith [Int.sub_one_lt_floor (y i / s)]
      have h4 : (⌊y i / s⌋ : ℝ) ≤ J := by linarith [Int.floor_le (y i / s)]
      have h5 : -(J : ℝ) ≤ ⌈y i / s⌉ := by linarith [Int.le_ceil (y i / s)]
      have h6 : (⌈y i / s⌉ : ℝ) ≤ J := by linarith [Int.ceil_lt_add_one (y i / s)]
      exact ⟨⟨by exact_mod_cast h3, by exact_mod_cast h4⟩, ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩⟩
    · exact ⟨⟨neg_nonpos.2 hJ0', hJ0'⟩, ⟨neg_nonpos.2 hJ0', hJ0'⟩⟩
  haveI : Finite (Set.range β) := hfin
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range β)
  have hmem (z : Set.range β) : ne z.1 ∈ Set.range β := by
    obtain ⟨_, y, rfl⟩ := z
    exact ⟨-y, hneg y⟩
  refine ⟨q, fun y => e ⟨β y, y, rfl⟩, fun k => e ⟨ne (e.symm k).1, hmem _⟩, ?_, fun y => ?_, fun y y' h hy => ?_⟩
  · exact (measurable_of_countable e).comp (hβ.subtype_mk)
  · simp only [Equiv.symm_apply_apply, hneg]
  · have h1 : β y = β y' := congrArg Subtype.val (e.injective h)
    simp only [β, if_pos hy] at h1
    split_ifs at h1 with hy'
    · refine ⟨hy', (pi_norm_le_iff_of_nonneg hs.le).2 fun i => ?_⟩
      have h2 : ⌊y i / s⌋ = ⌊y' i / s⌋ := congrArg Prod.fst (congrFun (congrArg Prod.snd h1) i)
      have h3 := Int.abs_sub_lt_one_of_floor_eq_floor h2
      rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h3
      exact h3.le
    · exact absurd (congrArg Prod.fst h1) (by simp)

/-- **Finitely many bins.** For every dimension `r`, bound `K` and `ε > 0` there is a finite measurable partition of `ℝ^r`, invariant under `y ↦ -y`, such that all densities
weighted by functions of second moment at most one, for all signals with `E E e^{2⟨φ, φ'⟩} ≤ K` over two copies, are constant on the bins up to `ε` in `L¹` of the noise. -/
theorem exists_bins (r : ℕ) (K ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (bin : (Fin r → ℝ) → Fin q) (swap : Fin q → Fin q), Measurable bin ∧ (∀ y, bin (-y) = swap (bin y)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin r → ℝ), Measurable φ →
        (∃ M, ∀ ω i, |φ ω i| ≤ M) → ∫ ω, ∫ ω', Real.exp (2 * ∑ i, φ ω i * φ ω' i) ∂μ ∂μ ≤ K →
        ∀ f : Ω → ℝ, MemLp f 2 μ → ∫ ω, f ω ^ 2 ∂μ ≤ 1 →
          ∫ y, |dataDensity μ φ f y - (∫ z in bin ⁻¹' {bin y}, dataDensity μ φ f z ∂(noise r)) / (noise r).real (bin ⁻¹' {bin y})| ∂(noise r) ≤ ε := by
  classical
  set t : ℝ := ε / (8 * (Real.sqrt K + 1)) with ht
  have hK0 := Real.sqrt_nonneg K
  have ht0 : 0 < t := by positivity
  obtain ⟨C, -, hC, hγ⟩ := (MeasurableSet.univ (α := Fin r → ℝ)).exists_isCompact_diff_lt (measure_ne_top (noise r) _)
    (ENNReal.ofReal_pos.2 (show 0 < ε * t / 2 by positivity)).ne'
  obtain ⟨ρ, hρ⟩ := hC.isBounded.subset_closedBall 0
  set L := Real.exp (r * (ρ + 1) ^ 2 / 2) with hL
  have hL0 : 0 < L := Real.exp_pos _
  obtain ⟨q, bin, swap, hbin, hswap, hclose⟩ := exists_symmetric_bins r ρ (ε / (4 * L)) (by positivity)
  refine ⟨q, bin, swap, hbin, hswap, fun Ω _ μ _ φ hφ hM hK f hf hf1 => ?_⟩
  obtain ⟨M, hM⟩ := hM
  set p := dataDensity μ φ f with hp
  have hpi : Integrable p (noise r) := integrable_dataDensity μ φ hφ M hM f hf
  have hp2 : Integrable (fun y => p y ^ 2) (noise r) := integrable_dataDensity_sq μ φ hφ M hM f hf
  have hsq : ∫ y, p y ^ 2 ∂(noise r) ≤ Real.sqrt K := integral_sq_dataDensity_le μ φ hφ M hM f hf hf1 hK
  let G : Fin q → ℝ := fun b => if h : ∃ y, ‖y‖ ≤ ρ ∧ bin y = b then p h.choose else 0
  set O : Set (Fin r → ℝ) := {y | ρ < ‖y‖}
  have hO : MeasurableSet O := measurableSet_lt measurable_const measurable_norm
  have hOm : (noise r).real O ≤ ε * t / 2 := by
    have hsub : O ⊆ Set.univ \ C := fun y hy => ⟨Set.mem_univ _, fun hyC => absurd (mem_closedBall_zero_iff.1 (hρ hyC)) (not_le.2 hy)⟩
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hγ.le)
  have hpt (y : Fin r → ℝ) : |p y - G (bin y)| ≤ ε / 4 + t * p y ^ 2 + O.indicator (fun _ => 1 / (4 * t)) y := by
    by_cases hy : ‖y‖ ≤ ρ
    · have hex : ∃ y', ‖y'‖ ≤ ρ ∧ bin y' = bin y := ⟨y, hy, rfl⟩
      have h1 : G (bin y) = p hex.choose := dif_pos hex
      obtain ⟨h2, h3⟩ := hclose y hex.choose hex.choose_spec.2.symm hy
      have h4 := dataDensity_lipschitz μ φ hφ M hM f hf hf1 hy h2
      have h5 : L * ‖y - hex.choose‖ ≤ ε / 4 := by
        calc L * ‖y - hex.choose‖ ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left h3 hL0.le
          _ = ε / 4 := by field_simp
      rw [h1, Set.indicator_of_notMem (show y ∉ O from not_lt.2 hy)]
      have h6 : 0 ≤ t * p y ^ 2 := by positivity
      linarith [h4.trans h5]
    · have hnex : ¬ ∃ y', ‖y'‖ ≤ ρ ∧ bin y' = bin y := fun ⟨y', h1, h2⟩ => hy (hclose y' y h2 h1).1
      have h1 : G (bin y) = 0 := dif_neg hnex
      rw [h1, sub_zero, Set.indicator_of_mem (show y ∈ O from not_le.1 hy)]
      have h2 : |p y| ≤ t * p y ^ 2 + 1 / (4 * t) := by
        have h3 : 0 ≤ t * (|p y| - 1 / (2 * t)) ^ 2 := by positivity
        have h4 : t * (|p y| - 1 / (2 * t)) ^ 2 = t * p y ^ 2 - |p y| + 1 / (4 * t) := by
          rw [← sq_abs (p y)]
          field_simp
          ring
        linarith
      linarith
  have hind : Integrable (O.indicator fun _ => 1 / (4 * t)) (noise r) := (integrable_const _).indicator hO
  have hG : Integrable (fun y => |p y - G (bin y)|) (noise r) := by
    refine (hpi.sub ?_).abs
    exact Integrable.of_bound ((measurable_of_countable G).comp hbin).aestronglyMeasurable (∑ b, |G b|)
      (Filter.Eventually.of_forall fun y => Finset.single_le_sum (f := fun b => |G b|) (fun b _ => abs_nonneg _) (Finset.mem_univ (bin y)))
  have hfinal : ∫ y, |p y - G (bin y)| ∂(noise r) ≤ ε / 2 := by
    have h1 := integral_mono hG (((integrable_const (ε / 4)).add (hp2.const_mul t)).add hind) hpt
    have h2 : ∫ y, (ε / 4 + t * p y ^ 2 + O.indicator (fun _ => 1 / (4 * t)) y) ∂(noise r) =
        ε / 4 + t * ∫ y, p y ^ 2 ∂(noise r) + (noise r).real O * (1 / (4 * t)) := by
      have h5 : Integrable (fun y => ε / 4 + t * p y ^ 2) (noise r) := (integrable_const (ε / 4)).add (hp2.const_mul t)
      rw [integral_add h5 hind, integral_add (integrable_const (ε / 4)) (hp2.const_mul t),
        integral_const_mul, integral_indicator hO, setIntegral_const]
      simp
    have h3 : t * ∫ y, p y ^ 2 ∂(noise r) ≤ ε / 8 := by
      calc t * ∫ y, p y ^ 2 ∂(noise r) ≤ t * (Real.sqrt K + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ = ε / 8 := by rw [ht]; field_simp
    have h4 : (noise r).real O * (1 / (4 * t)) ≤ ε / 8 := by
      calc (noise r).real O * (1 / (4 * t)) ≤ ε * t / 2 * (1 / (4 * t)) := mul_le_mul_of_nonneg_right hOm (by positivity)
        _ = ε / 8 := by field_simp; norm_num
    exact h1.trans (by change ∫ y, (ε / 4 + t * p y ^ 2 + O.indicator (fun _ => 1 / (4 * t)) y) ∂(noise r) ≤ _; rw [h2]; linarith)
  calc _ ≤ 2 * ∫ y, |p y - G (bin y)| ∂(noise r) := mean_over_bins (noise r) bin hbin p hpi G
    _ ≤ ε := by linarith

end IsingCompleteness
