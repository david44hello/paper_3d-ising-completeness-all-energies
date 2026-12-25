-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symbols as Fourier integrals

A symbol is given by the data of a Fourier integral `F(λ) = ∫ e^{i λ(j p)} f(p) dμ(p)`, where the values `f(p)` are bounded operators and all moments of `f` are finite. This covers Schwartz functions (`μ` is the Lebesgue
measure and `j` is linear), functions of some of the variables or of a linear form (`j` maps a space of smaller dimension), and constants (`μ` is a point measure), and it is stable under products. The operator with the
symbol `F` is `∫ f(p) G(j p) dμ(p)`. Every integral `∫ f(p) ψ(j p) dμ(p)` with a bounded continuous `ψ` vanishes if `F = 0`.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace SchwartzMap FourierTransform Topology

/-- The data of a Fourier integral on the space `B` with values in `M`. -/
structure Dat (B M : Type) [NormedAddCommGroup B] [MeasurableSpace B] [NormedAddCommGroup M] [NormedSpace ℂ M] where
  /-- the space over which one integrates -/
  P : Type
  [ms : MeasurableSpace P]
  /-- the measure -/
  μ : Measure P
  [sf : SFinite μ]
  /-- the density -/
  f : P → M
  /-- the frequency -/
  j : P → B
  j_meas : Measurable j
  mom : ∀ n : ℕ, Integrable (fun p => (((1 + ‖j p‖) ^ n : ℝ) : ℂ) • f p) μ

attribute [instance] Dat.ms Dat.sf

namespace Dat

section
variable {B M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- The moments of the density. -/
noncomputable def momN (σ : Dat B M) (n : ℕ) : ℝ := ∫ p, (1 + ‖σ.j p‖) ^ n * ‖σ.f p‖ ∂σ.μ

omit [NormedSpace ℝ B] in
theorem norm_weight (σ : Dat B M) (n : ℕ) (p : σ.P) : ‖(((1 + ‖σ.j p‖) ^ n : ℝ) : ℂ) • σ.f p‖ = (1 + ‖σ.j p‖) ^ n * ‖σ.f p‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

omit [NormedSpace ℝ B] in
theorem int_norm (σ : Dat B M) (n : ℕ) : Integrable (fun p => (1 + ‖σ.j p‖) ^ n * ‖σ.f p‖) σ.μ :=
  (σ.mom n).norm.congr (Eventually.of_forall fun p => σ.norm_weight n p)

omit [NormedSpace ℝ B] in
theorem momN_nonneg (σ : Dat B M) (n : ℕ) : 0 ≤ σ.momN n := integral_nonneg fun p => by positivity

omit [NormedSpace ℝ B] in
theorem int_f (σ : Dat B M) : Integrable σ.f σ.μ := by simpa using σ.mom 0

omit [NormedSpace ℝ B] in
theorem momN_mono (σ : Dat B M) {m n : ℕ} (h : m ≤ n) : σ.momN m ≤ σ.momN n :=
  integral_mono (σ.int_norm m) (σ.int_norm n) fun p => by
    have : (1 : ℝ) ≤ 1 + ‖σ.j p‖ := by linarith [norm_nonneg (σ.j p)]
    change (1 + ‖σ.j p‖) ^ m * ‖σ.f p‖ ≤ (1 + ‖σ.j p‖) ^ n * ‖σ.f p‖
    gcongr

/-- The symbol, as a function on the dual space. -/
noncomputable def symL (σ : Dat B M) (l : B →L[ℝ] ℝ) : M := ∫ p, Complex.exp (Complex.I * (l (σ.j p) : ℝ)) • σ.f p ∂σ.μ

theorem norm_cexp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem meas_exp [BorelSpace B] (σ : Dat B M) (l : B →L[ℝ] ℝ) : Measurable fun p => Complex.exp (Complex.I * (l (σ.j p) : ℝ)) :=
  Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (l.continuous.measurable.comp σ.j_meas)).const_mul _)

theorem int_exp [BorelSpace B] (σ : Dat B M) (l : B →L[ℝ] ℝ) : Integrable (fun p => Complex.exp (Complex.I * (l (σ.j p) : ℝ)) • σ.f p) σ.μ := by
  refine σ.int_f.norm.mono' ((σ.meas_exp l).aestronglyMeasurable.smul σ.int_f.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  rw [norm_smul, norm_cexp, one_mul]

/-- Functions of at most polynomial growth. -/
def Poly (g : B → ℝ) : Prop := Continuous g ∧ ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ n

omit [NormedSpace ℝ B] [MeasurableSpace B] in
theorem Poly.mul {g h : B → ℝ} (hg : Poly g) (hh : Poly h) : Poly fun x => g x * h x := by
  obtain ⟨hgc, C, n, hC, hgb⟩ := hg
  obtain ⟨hhc, D, m, hD, hhb⟩ := hh
  refine ⟨hgc.mul hhc, C * D, n + m, by positivity, fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |g x| * |h x| ≤ (C * (1 + ‖x‖) ^ n) * (D * (1 + ‖x‖) ^ m) := by gcongr; exacts [hgb x, hhb x]
    _ = _ := by ring

omit [NormedSpace ℝ B] [MeasurableSpace B] in
theorem Poly.sub {g h : B → ℝ} (hg : Poly g) (hh : Poly h) : Poly fun x => g x - h x := by
  obtain ⟨hgc, C, n, hC, hgb⟩ := hg
  obtain ⟨hhc, D, m, hD, hhb⟩ := hh
  refine ⟨hgc.sub hhc, C + D, n + m, by positivity, fun x => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  calc |g x - h x| ≤ |g x| + |h x| := abs_sub _ _
    _ ≤ C * (1 + ‖x‖) ^ n + D * (1 + ‖x‖) ^ m := add_le_add (hgb x) (hhb x)
    _ ≤ C * (1 + ‖x‖) ^ (n + m) + D * (1 + ‖x‖) ^ (n + m) := by
        gcongr <;> omega
    _ = _ := by ring

omit [NormedSpace ℝ B] [MeasurableSpace B] in
theorem Poly.one : Poly fun _ : B => (1 : ℝ) := ⟨continuous_const, 1, 0, zero_le_one, fun x => by simp⟩

omit [MeasurableSpace B] in
theorem Poly.linear (l : B →L[ℝ] ℝ) : Poly fun x => l x := by
  refine ⟨l.continuous, ‖l‖, 1, norm_nonneg _, fun x => (l.le_opNorm x).trans ?_⟩
  rw [pow_one]; gcongr; linarith

omit [MeasurableSpace B] in
theorem Poly.prod {n : ℕ} (l : Fin n → B →L[ℝ] ℝ) : Poly fun x => ∏ i, l i x := by
  induction n with
  | zero => simpa using Poly.one
  | succ n ih => simpa [Fin.prod_univ_succ] using (Poly.linear (l 0)).mul (ih fun i => l i.succ)

/-- The density multiplied with a function of the frequency. -/
noncomputable def mulFn [BorelSpace B] (σ : Dat B M) (g : B → ℝ) (hg : Poly g) : Dat B M where
  P := σ.P
  μ := σ.μ
  f p := ((g (σ.j p) : ℝ) : ℂ) • σ.f p
  j := σ.j
  j_meas := σ.j_meas
  mom n := by
    obtain ⟨hgc, C, m, hC, hgb⟩ := hg
    have hm : AEStronglyMeasurable (fun p => (((1 + ‖σ.j p‖) ^ n : ℝ) : ℂ) • ((g (σ.j p) : ℝ) : ℂ) • σ.f p) σ.μ := by
      refine AEStronglyMeasurable.smul ?_ (AEStronglyMeasurable.smul ?_ σ.int_f.aestronglyMeasurable)
      · exact (Complex.measurable_ofReal.comp (((σ.j_meas.norm).const_add 1).pow_const n)).aestronglyMeasurable
      · exact (Complex.measurable_ofReal.comp (hgc.measurable.comp σ.j_meas)).aestronglyMeasurable
    refine ((σ.int_norm (n + m)).const_mul C).mono' hm (Eventually.of_forall fun p => ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc (1 + ‖σ.j p‖) ^ n * (|g (σ.j p)| * ‖σ.f p‖) ≤ (1 + ‖σ.j p‖) ^ n * ((C * (1 + ‖σ.j p‖) ^ m) * ‖σ.f p‖) := by gcongr; exact hgb _
      _ = C * ((1 + ‖σ.j p‖) ^ (n + m) * ‖σ.f p‖) := by ring

theorem symL_mulFn [BorelSpace B] (σ : Dat B M) (g : B → ℝ) (hg : Poly g) (l : B →L[ℝ] ℝ) :
    (σ.mulFn g hg).symL l = ∫ p, Complex.exp (Complex.I * (l (σ.j p) : ℝ)) • ((g (σ.j p) : ℝ) : ℂ) • σ.f p ∂σ.μ := rfl

/-- The factor `l₁` differentiates the symbol, so it gives zero where the symbol is locally constant. -/
theorem symL_mul_linear' [BorelSpace B] (σ : Dat B M) (g : B → ℝ) (hg : Poly g) (l₁ : B →L[ℝ] ℝ) {l₀ : B →L[ℝ] ℝ} {m : M}
    (h : ∀ᶠ l in 𝓝 l₀, (σ.mulFn g hg).symL l = m) : ∀ᶠ l in 𝓝 l₀, (σ.mulFn (fun x => l₁ x * g x) ((Poly.linear l₁).mul hg)).symL l = 0 := by
  filter_upwards [eventually_eventually_nhds.2 h] with l hl
  set τ := σ.mulFn g hg with hτ
  let F : ℝ → τ.P → M := fun t p => Complex.exp (Complex.I * ((l + t • l₁) (τ.j p) : ℝ)) • τ.f p
  let F' : ℝ → τ.P → M := fun t p => (Complex.exp (Complex.I * ((l + t • l₁) (τ.j p) : ℝ)) * (Complex.I * (l₁ (τ.j p) : ℝ))) • τ.f p
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := τ.μ) (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := univ)
    (bound := fun p => ‖l₁‖ * ((1 + ‖τ.j p‖) ^ 1 * ‖τ.f p‖)) univ_mem (Eventually.of_forall fun t => (τ.int_exp _).aestronglyMeasurable) (τ.int_exp _)
    (((τ.meas_exp _).mul ((Complex.measurable_ofReal.comp (l₁.continuous.measurable.comp τ.j_meas)).const_mul _)).aestronglyMeasurable.smul τ.int_f.aestronglyMeasurable)
    (Eventually.of_forall fun p t _ => by
      rw [norm_smul, norm_mul, norm_cexp, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      calc ‖l₁ (τ.j p)‖ * ‖τ.f p‖ ≤ (‖l₁‖ * (1 + ‖τ.j p‖)) * ‖τ.f p‖ := by
            gcongr
            refine (l₁.le_opNorm _).trans ?_
            gcongr
            linarith
        _ = _ := by rw [pow_one]; ring) ((τ.int_norm 1).const_mul _)
    (Eventually.of_forall fun p t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (((l + t • l₁) (τ.j p) : ℝ) : ℂ)) ((l₁ (τ.j p) : ℝ) : ℂ) t := by
        have : HasDerivAt (fun t : ℝ => (l + t • l₁) (τ.j p)) (l₁ (τ.j p)) t := by
          simpa using ((hasDerivAt_id t).mul_const (l₁ (τ.j p))).const_add (l (τ.j p))
        exact this.ofReal_comp
      exact ((h1.const_mul Complex.I).cexp).smul_const (τ.f p))
  have h0 : HasDerivAt (fun t : ℝ => ∫ p, F t p ∂τ.μ) 0 0 := by
    have hc : Tendsto (fun t : ℝ => l + t • l₁) (𝓝 0) (𝓝 l) := by
      have : ContinuousAt (fun t : ℝ => l + t • l₁) 0 := by fun_prop
      simpa [ContinuousAt] using this
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, τ.symL (l + t • l₁) = m := hc.eventually hl
    exact (hasDerivAt_const (0 : ℝ) m).congr_of_eventuallyEq h2
  have h3 := hd.2.unique h0
  have h4 : ∫ p, F' 0 p ∂τ.μ = Complex.I • (σ.mulFn (fun x => l₁ x * g x) ((Poly.linear l₁).mul hg)).symL l := by
    rw [symL_mulFn, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (Complex.exp (Complex.I * ((l + (0 : ℝ) • l₁) (σ.j p) : ℝ)) * (Complex.I * (l₁ (σ.j p) : ℝ))) • ((g (σ.j p) : ℝ) : ℂ) • σ.f p = _
    simp only [zero_smul, add_zero, smul_smul]
    congr 1
    push_cast
    ring
  rw [h4] at h3
  exact (smul_eq_zero.1 h3).resolve_left Complex.I_ne_zero

/-- The factor `l₁` does not enlarge the support of the symbol. -/
theorem symL_mul_linear [BorelSpace B] (σ : Dat B M) (g : B → ℝ) (hg : Poly g) (l₁ : B →L[ℝ] ℝ) {l₀ : B →L[ℝ] ℝ}
    (h : ∀ᶠ l in 𝓝 l₀, (σ.mulFn g hg).symL l = 0) : ∀ᶠ l in 𝓝 l₀, (σ.mulFn (fun x => l₁ x * g x) ((Poly.linear l₁).mul hg)).symL l = 0 := σ.symL_mul_linear' g hg l₁ h

theorem symL_congr [BorelSpace B] (σ : Dat B M) {g g' : B → ℝ} (hg : Poly g) (hg' : Poly g') (h : ∀ x, g x = g' x) (l : B →L[ℝ] ℝ) :
    (σ.mulFn g hg).symL l = (σ.mulFn g' hg').symL l := by
  rw [symL_mulFn, symL_mulFn]; simp only [h]

/-- Monomials do not enlarge the support. -/
theorem symL_mul_prod [BorelSpace B] (σ : Dat B M) (g : B → ℝ) (hg : Poly g) {l₀ : B →L[ℝ] ℝ} (h : ∀ᶠ l in 𝓝 l₀, (σ.mulFn g hg).symL l = 0) {n : ℕ} (l₁ : Fin n → B →L[ℝ] ℝ) :
    ∀ᶠ l in 𝓝 l₀, (σ.mulFn (fun x => (∏ i, l₁ i x) * g x) ((Poly.prod l₁).mul hg)).symL l = 0 := by
  induction n with
  | zero =>
    filter_upwards [h] with l hl
    rw [← hl]
    exact σ.symL_congr _ _ (fun x => by simp) l
  | succ n ih =>
    filter_upwards [σ.symL_mul_linear _ _ (l₁ 0) (ih fun i => l₁ i.succ)] with l hl
    rw [← hl]
    exact σ.symL_congr _ _ (fun x => by rw [Fin.prod_univ_succ]; ring) l

/-- The frequency is changed by a linear map. -/
noncomputable def push {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℝ B'] [MeasurableSpace B'] [BorelSpace B] [BorelSpace B'] (σ : Dat B M) (S : B →L[ℝ] B') : Dat B' M where
  P := σ.P
  μ := σ.μ
  f := σ.f
  j p := S (σ.j p)
  j_meas := S.continuous.measurable.comp σ.j_meas
  mom n := by
    have hm : AEStronglyMeasurable (fun p => (((1 + ‖S (σ.j p)‖) ^ n : ℝ) : ℂ) • σ.f p) σ.μ :=
      (Complex.measurable_ofReal.comp ((((S.continuous.measurable.comp σ.j_meas).norm).const_add 1).pow_const n)).aestronglyMeasurable.smul σ.int_f.aestronglyMeasurable
    refine ((σ.int_norm n).const_mul ((1 + ‖S‖) ^ n)).mono' hm (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
    gcongr
    nlinarith [S.le_opNorm (σ.j p), norm_nonneg S, norm_nonneg (σ.j p)]

theorem emb_inl {α β : Type} [MeasurableSpace α] [MeasurableSpace β] : MeasurableEmbedding (Sum.inl : α → α ⊕ β) :=
  ⟨Sum.inl_injective, measurable_inl, fun {_} hs => measurableSet_inl_image.2 hs⟩

theorem emb_inr {α β : Type} [MeasurableSpace α] [MeasurableSpace β] : MeasurableEmbedding (Sum.inr : β → α ⊕ β) :=
  ⟨Sum.inr_injective, measurable_inr, fun {_} hs => measurableSet_inr_image.2 hs⟩

theorem integral_sum_map {α β F : Type} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {ν : Measure β} {φ : α ⊕ β → F}
    (h1 : Integrable (fun p => φ (Sum.inl p)) μ) (h2 : Integrable (fun p => φ (Sum.inr p)) ν) :
    ∫ p, φ p ∂(μ.map Sum.inl + ν.map Sum.inr) = ∫ p, φ (Sum.inl p) ∂μ + ∫ p, φ (Sum.inr p) ∂ν := by
  rw [integral_add_measure (emb_inl.integrable_map_iff.2 h1) (emb_inr.integrable_map_iff.2 h2), emb_inl.integral_map, emb_inr.integral_map]

/-- The sum of two symbols. -/
noncomputable def add (σ τ : Dat B M) : Dat B M where
  P := σ.P ⊕ τ.P
  μ := σ.μ.map Sum.inl + τ.μ.map Sum.inr
  f := Sum.elim σ.f τ.f
  j := Sum.elim σ.j τ.j
  j_meas := measurable_fun_sum σ.j_meas τ.j_meas
  mom n := by
    refine integrable_add_measure.2 ⟨(emb_inl (α := σ.P) (β := τ.P)).integrable_map_iff.2 (σ.mom n), (emb_inr (α := σ.P) (β := τ.P)).integrable_map_iff.2 (τ.mom n)⟩

omit [NormedSpace ℝ B] in
theorem integral_add_data {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (σ τ : Dat B M) {φ : σ.P ⊕ τ.P → F} (h1 : Integrable (fun p => φ (Sum.inl p)) σ.μ)
    (h2 : Integrable (fun p => φ (Sum.inr p)) τ.μ) : ∫ p, φ p ∂(σ.add τ).μ = ∫ p, φ (Sum.inl p) ∂σ.μ + ∫ p, φ (Sum.inr p) ∂τ.μ :=
  integral_sum_map h1 h2

theorem symL_add [BorelSpace B] (σ τ : Dat B M) (l : B →L[ℝ] ℝ) : (σ.add τ).symL l = σ.symL l + τ.symL l :=
  integral_add_data σ τ (φ := fun p => Complex.exp (Complex.I * (l ((σ.add τ).j p) : ℝ)) • (σ.add τ).f p) (σ.int_exp l) (τ.int_exp l)

omit [NormedSpace ℝ B] in
theorem momN_add (σ τ : Dat B M) (n : ℕ) : (σ.add τ).momN n = σ.momN n + τ.momN n :=
  integral_add_data σ τ (φ := fun p => (1 + ‖(σ.add τ).j p‖) ^ n * ‖(σ.add τ).f p‖) (σ.int_norm n) (τ.int_norm n)

/-- One frequency: the symbol `e^{i l(c)} m`; for `c = 0` a constant. -/
noncomputable def pt (c : B) (m : M) : Dat B M where
  P := Unit
  μ := Measure.dirac ()
  f _ := m
  j _ := c
  j_meas := measurable_const
  mom _ := integrable_const _

theorem symL_pt (c : B) (m : M) [CompleteSpace M] (l : B →L[ℝ] ℝ) : (pt c m).symL l = Complex.exp (Complex.I * (l c : ℝ)) • m := by
  change ∫ _p : Unit, Complex.exp (Complex.I * (l c : ℝ)) • m ∂(Measure.dirac ()) = _
  simp

omit [NormedSpace ℝ B] in
theorem momN_pt (c : B) (m : M) (n : ℕ) : (pt c m).momN n = (1 + ‖c‖) ^ n * ‖m‖ := by
  change ∫ _p : Unit, (1 + ‖c‖) ^ n * ‖m‖ ∂(Measure.dirac ()) = _
  simp

/-- The symbol multiplied with a number. -/
noncomputable def smul (c : ℂ) (σ : Dat B M) : Dat B M where
  P := σ.P
  μ := σ.μ
  f p := c • σ.f p
  j := σ.j
  j_meas := σ.j_meas
  mom n := ((σ.mom n).smul c).congr (Eventually.of_forall fun _ => smul_comm _ _ _)

theorem symL_smul (c : ℂ) (σ : Dat B M) (l : B →L[ℝ] ℝ) : (smul c σ).symL l = c • σ.symL l := by
  rw [symL, symL, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun _ => smul_comm _ _ _)

omit [NormedSpace ℝ B] in
theorem momN_smul (c : ℂ) (σ : Dat B M) (n : ℕ) : (smul c σ).momN n = ‖c‖ * σ.momN n := by
  rw [momN, momN, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (1 + ‖σ.j p‖) ^ n * ‖c • σ.f p‖ = ‖c‖ * ((1 + ‖σ.j p‖) ^ n * ‖σ.f p‖)
  rw [norm_smul]; ring

end

end Dat

end IsingCompleteness.Quant
