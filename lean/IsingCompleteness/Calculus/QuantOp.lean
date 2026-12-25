-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantData

/-!
# Integrals of continuous functions against the data of a symbol

`σ.app ψ = ∫ f(p) ψ(j p) dμ(p)`. It vanishes if the symbol of `σ` is zero, and it is multiplicative for products of data.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace SchwartzMap FourierTransform Topology Convolution

/-- The bounded operators. -/
abbrev Bd (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] : Type := X →L[ℂ] X

namespace Dat

section
variable {B X : Type} [NormedAddCommGroup B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The integral of the function `ψ` against the data. -/
noncomputable def app (σ : Dat B (Bd X)) (ψ : B → X) : X := ∫ p, σ.f p (ψ (σ.j p)) ∂σ.μ

theorem meas_app (σ : Dat B (Bd X)) {ψ : B → X} (hψ : Continuous ψ) : AEStronglyMeasurable (fun p => σ.f p (ψ (σ.j p))) σ.μ :=
  (ContinuousLinearMap.id ℂ (Bd X)).aestronglyMeasurable_comp₂ σ.int_f.aestronglyMeasurable (hψ.stronglyMeasurable.comp_measurable σ.j_meas).aestronglyMeasurable

theorem int_app (σ : Dat B (Bd X)) {ψ : B → X} (hψ : Continuous ψ) {C : ℝ} {n : ℕ} (h : ∀ a, ‖ψ a‖ ≤ C * (1 + ‖a‖) ^ n) :
    Integrable (fun p => σ.f p (ψ (σ.j p))) σ.μ := by
  refine ((σ.int_norm n).const_mul C).mono' (σ.meas_app hψ) (Eventually.of_forall fun p => ?_)
  refine ((σ.f p).le_opNorm _).trans ?_
  calc ‖σ.f p‖ * ‖ψ (σ.j p)‖ ≤ ‖σ.f p‖ * (C * (1 + ‖σ.j p‖) ^ n) := by gcongr; exact h _
    _ = _ := by ring

omit [BorelSpace B] [SecondCountableTopology B] in
theorem norm_app_le (σ : Dat B (Bd X)) {ψ : B → X} {C : ℝ} {n : ℕ} (h : ∀ a, ‖ψ a‖ ≤ C * (1 + ‖a‖) ^ n) : ‖σ.app ψ‖ ≤ C * σ.momN n := by
  rw [momN, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((σ.int_norm n).const_mul C) (Eventually.of_forall fun p => ?_)
  refine ((σ.f p).le_opNorm _).trans ?_
  calc ‖σ.f p‖ * ‖ψ (σ.j p)‖ ≤ ‖σ.f p‖ * (C * (1 + ‖σ.j p‖) ^ n) := by gcongr; exact h _
    _ = _ := by ring

theorem app_sub (σ : Dat B (Bd X)) {ψ φ : B → X} (hψ : Continuous ψ) (hφ : Continuous φ) {C D : ℝ} {n m : ℕ} (h : ∀ a, ‖ψ a‖ ≤ C * (1 + ‖a‖) ^ n)
    (h' : ∀ a, ‖φ a‖ ≤ D * (1 + ‖a‖) ^ m) : σ.app (fun a => ψ a - φ a) = σ.app ψ - σ.app φ := by
  rw [app, app, app, ← integral_sub (σ.int_app hψ h) (σ.int_app hφ h')]
  simp only [map_sub]

end

section
variable {V X : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The symbol, as a function of the variables. -/
noncomputable def sym {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] (σ : Dat V M) (l : V) : M := σ.symL (innerSL ℝ l)

/-- The integral of a Schwartz function against the data depends on the symbol only. -/
theorem app_schwartz_eq (σ : Dat V (Bd X)) (g : 𝓢(V, X)) : σ.app g = ∫ v, σ.sym (-(2 * Real.pi) • v) ((𝓕⁻ g : 𝓢(V, X)) v) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  set u : 𝓢(V, X) := 𝓕⁻ g with hu
  have hg : ∀ a, g a = ∫ v, Complex.exp (Complex.I * ((innerSL ℝ (-(2 * Real.pi) • v) a : ℝ) : ℂ)) • u v := fun a => by
    have h1 : 𝓕 u = g := FourierTransform.fourier_fourierInv_eq g
    rw [← h1, SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change Complex.exp _ • u v = Complex.exp _ • u v
    congr 2
    rw [innerSL_apply_apply, inner_smul_left]
    simp
    ring
  let H : σ.P → V → X := fun p v => Complex.exp (Complex.I * ((innerSL ℝ (-(2 * Real.pi) • v) (σ.j p) : ℝ) : ℂ)) • σ.f p (u v)
  have hm : AEStronglyMeasurable (Function.uncurry H) (σ.μ.prod volume) := by
    have e1 : Measurable fun q : σ.P × V => Complex.exp (Complex.I * ((innerSL ℝ (-(2 * Real.pi) • q.2) (σ.j q.1) : ℝ) : ℂ)) := by
      refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul _)
      have : Measurable fun q : σ.P × V => ⟪-(2 * Real.pi) • q.2, σ.j q.1⟫_ℝ := (continuous_inner (𝕜 := ℝ)).measurable.comp ((measurable_snd.const_smul _).prodMk (σ.j_meas.comp measurable_fst))
      exact this
    exact e1.aestronglyMeasurable.smul ((ContinuousLinearMap.id ℂ (Bd X)).aestronglyMeasurable_comp₂ (σ.int_f.aestronglyMeasurable.comp_fst)
      (u.continuous.aestronglyMeasurable.comp_snd))
  have hi : Integrable (Function.uncurry H) (σ.μ.prod volume) := by
    have := σ.int_f.norm.mul_prod (u.integrable (μ := volume)).norm
    refine this.mono' hm (Eventually.of_forall fun q => ?_)
    change ‖Complex.exp _ • σ.f q.1 (u q.2)‖ ≤ _
    rw [norm_smul, norm_cexp, one_mul]
    exact (σ.f q.1).le_opNorm _
  have h1 : σ.app g = ∫ p, ∫ v, H p v ∂volume ∂σ.μ := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change σ.f p (g (σ.j p)) = _
    have hint : Integrable fun v => Complex.exp (Complex.I * ((innerSL ℝ (-(2 * Real.pi) • v) (σ.j p) : ℝ) : ℂ)) • u v := by
      refine (u.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun v => ?_)
      · refine Continuous.aestronglyMeasurable (Continuous.smul ?_ u.continuous)
        have : Continuous fun v : V => ⟪-(2 * Real.pi) • v, σ.j p⟫_ℝ := by fun_prop
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp this).const_mul _)
      · rw [norm_smul, norm_cexp, one_mul]
    rw [hg, ← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    exact map_smul _ _ _
  rw [h1, integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  exact (ContinuousLinearMap.integral_apply (σ.int_exp (innerSL ℝ (-(2 * Real.pi) • v))) (u v)).symm

/-- Bounded continuous functions are limits of Schwartz functions, for all data at once. -/
theorem exists_approx {ψ : V → X} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ a, ‖ψ a‖ ≤ C) :
    ∃ g : ℕ → 𝓢(V, X), (∀ n a, ‖g n a‖ ≤ C) ∧ (∀ a, Tendsto (fun n => g n a) atTop (𝓝 (ψ a))) ∧ ∀ σ : Dat V (Bd X), Tendsto (fun n => σ.app (g n)) atTop (𝓝 (σ.app ψ)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let φ : ℕ → ContDiffBump (0 : V) := fun n => ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  let χ : ℕ → ContDiffBump (0 : V) := fun n => ⟨n + 1, n + 2, by positivity, by linarith⟩
  let w : ℕ → V → X := fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hw1 : ∀ n, ContDiff ℝ ∞ (w n) := fun n =>
    HasCompactSupport.contDiff_convolution_left _ (φ n).hasCompactSupport_normed (φ n).contDiff_normed hψ.locallyIntegrable
  have hw2 : ∀ n a, ‖w n a‖ ≤ C := fun n a => by
    have h1 : ‖w n a‖ ≤ ∫ t, (φ n).normed volume t * C := by
      refine norm_integral_le_of_norm_le ((φ n).integrable_normed.mul_const C) (Eventually.of_forall fun t => ?_)
      change ‖(φ n).normed volume t • ψ (a - t)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hC _) ((φ n).nonneg_normed t)
    rwa [integral_mul_const, (φ n).integral_normed, one_mul] at h1
  have hw3 : ∀ a, Tendsto (fun n => w n a) atTop (𝓝 (ψ a)) := fun a =>
    ContDiffBump.convolution_tendsto_right_of_continuous (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hψ a
  let g : ℕ → 𝓢(V, X) := fun n => HasCompactSupport.toSchwartzMap (f := fun a => χ n a • w n a) (χ n).hasCompactSupport.smul_right ((χ n).contDiff.smul (hw1 n))
  have hg : ∀ n a, g n a = χ n a • w n a := fun n a => rfl
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hg1 : ∀ n a, ‖g n a‖ ≤ C := fun n a => by
    rw [hg, norm_smul, Real.norm_of_nonneg (χ n).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ n).le_one).trans (hw2 n _)
  have hg2 : ∀ a, Tendsto (fun n => g n a) atTop (𝓝 (ψ a)) := fun a => by
    refine (hw3 a).congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖a‖
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hg, (χ n).one_of_mem_closedBall, one_smul]
    rw [mem_closedBall_zero_iff]
    refine hN.trans ?_
    change (N : ℝ) ≤ n + 1
    exact_mod_cast hn.trans (Nat.le_succ n)
  refine ⟨g, hg1, hg2, fun σ => ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun p => ‖σ.f p‖ * C) (fun n => σ.meas_app (g n).continuous) (σ.int_f.norm.mul_const C) (fun n => Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ((σ.f p).continuous.tendsto _).comp (hg2 (σ.j p)))
  refine ((σ.f p).le_opNorm _).trans ?_
  gcongr
  exact hg1 n _

/-- **A symbol that is zero gives the operator zero.** -/
theorem app_eq_zero (σ : Dat V (Bd X)) (h0 : ∀ l, σ.sym l = 0) {ψ : V → X} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ a, ‖ψ a‖ ≤ C) : σ.app ψ = 0 := by
  obtain ⟨g, -, -, hg⟩ := exists_approx hψ hC
  refine tendsto_nhds_unique (hg σ) ?_
  have : ∀ n, σ.app (g n) = 0 := fun n => by rw [app_schwartz_eq]; simp [h0]
  simp only [this]
  exact tendsto_const_nhds

end

end Dat

end IsingCompleteness.Quant
