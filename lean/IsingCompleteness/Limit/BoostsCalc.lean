-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingCompleteness.Limit.Embedding

/-!
# Functions of the energy, in particular `e^{-ζH}` for complex `ζ`

`Rep T B g` says that the operator `B` is the function `g` of energy and momentum. Products of operators belong to products of functions.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section general
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

lemma polar (A : X →L[ℂ] X) (x y : X) :
    ⟪y, A x⟫_ℂ = (⟪x + y, A (x + y)⟫_ℂ - ⟪x - y, A (x - y)⟫_ℂ + Complex.I * ⟪x + Complex.I • y, A (x + Complex.I • y)⟫_ℂ -
      Complex.I * ⟪x - Complex.I • y, A (x - Complex.I • y)⟫_ℂ) / 4 := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I]
  linear_combination ((⟪y, A x⟫_ℂ - ⟪x, A y⟫_ℂ) / 2) * Complex.I_sq

lemma opNorm_le_of_quad (A : X →L[ℂ] X) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, ‖⟪x, A x⟫_ℂ‖ ≤ ε * ‖x‖ ^ 2) : ‖A‖ ≤ 4 * ε := by
  have h2 : ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖⟪y, A x⟫_ℂ‖ ≤ 4 * ε := by
    intro x y hx hy
    have hq : ∀ z : X, ‖z‖ ≤ 2 → ‖⟪z, A z⟫_ℂ‖ ≤ 4 * ε := fun z hz => by
      refine (h z).trans ?_
      have : ‖z‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      nlinarith
    have hIy : ‖Complex.I • y‖ ≤ 1 := by rw [norm_smul, Complex.norm_I, one_mul]; exact hy
    have e1 := hq (x + y) ((norm_add_le _ _).trans (by linarith))
    have e2 := hq (x - y) ((norm_sub_le _ _).trans (by linarith))
    have e3 := hq (x + Complex.I • y) ((norm_add_le _ _).trans (by linarith))
    have e4 := hq (x - Complex.I • y) ((norm_sub_le _ _).trans (by linarith))
    rw [polar A x y, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    linarith
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  by_cases h0 : A x = 0
  · rw [h0, norm_zero]; positivity
  have hn : ‖A x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h3 := h2 x (((‖A x‖⁻¹ : ℝ) : ℂ) • A x) hx.le (by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal] at h3
  have h4 : ((‖A x‖⁻¹ : ℝ) : ℂ) * ((‖A x‖ : ℝ) : ℂ) ^ 2 = ((‖A x‖ : ℝ) : ℂ) := by
    norm_cast
    field_simp
  have h5 : ‖((‖A x‖⁻¹ : ℝ) : ℂ) * ((‖A x‖ : ℝ) : ℂ) ^ 2‖ ≤ 4 * ε := h3
  rwa [h4, Complex.norm_real, norm_norm] at h5

end general

section rep
variable {S : ScalingSequence} (T : ScalingLimit S)

instance spec_fin (ψ : T.H) : IsFiniteMeasure (T.spec ψ) := T.spec_finite ψ

/-- The operator `B` is the function `g` of energy and momentum. -/
def Rep (B : T.H →L[ℂ] T.H) (g : Vec3 → ℂ) : Prop := ∀ ψ, ⟪ψ, B ψ⟫_ℂ = ∫ k, g k ∂(T.spec ψ)

lemma energy_ae (ψ : T.H) : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 := by
  have h := T.spec_cone ψ
  have h1 : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := h
  exact h1.mono fun k hk => hk.1

lemma spec_univ (ψ : T.H) : (T.spec ψ).real Set.univ = ‖ψ‖ ^ 2 := by
  have h1 := T.spec_U ψ 0
  have h2 : ∀ k : Vec3, Complex.exp (Complex.I * (mink k 0 : ℝ)) = 1 := fun k => by simp [mink]
  simp only [h2, integral_const] at h1
  rw [T.U_zero, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h1
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ h1.symm
  simp

variable {T}

lemma Rep.congr {B : T.H →L[ℂ] T.H} {g g' : Vec3 → ℂ} (h : Rep T B g) (hg : ∀ k, 0 ≤ k.2.2 → g k = g' k) : Rep T B g' := fun ψ =>
  (h ψ).trans (integral_congr_ae ((energy_ae T ψ).mono fun k hk => hg k hk))

lemma integrable_bdd {g : Vec3 → ℂ} (hg : Measurable g) (C : ℝ) (hC : ∀ k, 0 ≤ k.2.2 → ‖g k‖ ≤ C) (ψ : T.H) : Integrable g (T.spec ψ) :=
  (integrable_const C).mono' hg.aestronglyMeasurable ((energy_ae T ψ).mono fun k hk => hC k hk)

lemma Rep.sub {B B' : T.H →L[ℂ] T.H} {g g' : Vec3 → ℂ} (h : Rep T B g) (h' : Rep T B' g') (hg : ∀ ψ, Integrable g (T.spec ψ))
    (hg' : ∀ ψ, Integrable g' (T.spec ψ)) : Rep T (B - B') fun k => g k - g' k := fun ψ => by
  rw [integral_sub (hg ψ) (hg' ψ), ← h ψ, ← h' ψ, _root_.sub_apply, inner_sub_right]

lemma Rep.smul {B : T.H →L[ℂ] T.H} {g : Vec3 → ℂ} (h : Rep T B g) (c : ℂ) : Rep T (c • B) fun k => c * g k := fun ψ => by
  rw [integral_const_mul, ← h ψ, _root_.smul_apply, inner_smul_right]

lemma Rep.sum {α : Type*} (s : Finset α) {B : α → T.H →L[ℂ] T.H} {g : α → Vec3 → ℂ} (h : ∀ a ∈ s, Rep T (B a) (g a))
    (hg : ∀ a ∈ s, ∀ ψ, Integrable (g a) (T.spec ψ)) : Rep T (∑ a ∈ s, B a) fun k => ∑ a ∈ s, g a k := fun ψ => by
  rw [integral_finsetSum _ fun a ha => hg a ha ψ, _root_.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha ψ

lemma Rep.norm_le {B : T.H →L[ℂ] T.H} {g : Vec3 → ℂ} (h : Rep T B g) (ε : ℝ) (hε : 0 ≤ ε) (hg : ∀ k, 0 ≤ k.2.2 → ‖g k‖ ≤ ε) : ‖B‖ ≤ 4 * ε := by
  refine opNorm_le_of_quad B ε hε fun ψ => ?_
  rw [h ψ]
  refine (norm_integral_le_of_norm_le_const ((energy_ae T ψ).mono fun k hk => hg k hk)).trans ?_
  rw [spec_univ]

lemma Rep.ext {B B' : T.H →L[ℂ] T.H} {g : Vec3 → ℂ} (h : Rep T B g) (h' : Rep T B' g) : B = B' := by
  have h1 : ‖B - B'‖ ≤ 4 * 0 := opNorm_le_of_quad _ 0 le_rfl fun ψ => by
    rw [_root_.sub_apply, inner_sub_right, h ψ, h' ψ, sub_self, norm_zero, zero_mul]
  rw [mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

lemma rep_E {A : Set Vec3} (hA : MeasurableSet A) : Rep T (T.E A) (A.indicator 1) := fun ψ => by
  rw [← T.spec_E A hA ψ, integral_indicator hA]
  simp [Measure.real]

/-- Quadratic forms determine the weak limits. -/
lemma weak_of_quad {B : ℕ → T.H →L[ℂ] T.H} {B₀ : T.H →L[ℂ] T.H} (h : ∀ ψ, Tendsto (fun n => ⟪ψ, B n ψ⟫_ℂ) atTop (𝓝 ⟪ψ, B₀ ψ⟫_ℂ)) (φ ψ : T.H) :
    Tendsto (fun n => ⟪φ, B n ψ⟫_ℂ) atTop (𝓝 ⟪φ, B₀ ψ⟫_ℂ) := by
  simp only [polar _ ψ φ]
  exact ((((h _).sub (h _)).add ((h _).const_mul _)).sub ((h _).const_mul _)).div_const _

lemma Rep.quad_tendsto {B : ℕ → T.H →L[ℂ] T.H} {B₀ : T.H →L[ℂ] T.H} {g : ℕ → Vec3 → ℂ} {g₀ : Vec3 → ℂ} (h : ∀ n, Rep T (B n) (g n)) (h₀ : Rep T B₀ g₀)
    (hm : ∀ n, Measurable (g n)) (C : ℝ) (hC : ∀ n k, ‖g n k‖ ≤ C) (hl : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (g₀ k))) (ψ : T.H) :
    Tendsto (fun n => ⟪ψ, B n ψ⟫_ℂ) atTop (𝓝 ⟪ψ, B₀ ψ⟫_ℂ) := by
  simp only [h _ ψ, h₀ ψ]
  exact tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hm n).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall (hC n)) (Eventually.of_forall hl)

/-- The operator of a simple function. -/
noncomputable def opS (T : ScalingLimit S) (σ : SimpleFunc Vec3 ℂ) : T.H →L[ℂ] T.H := ∑ c ∈ σ.range, c • T.E (σ ⁻¹' {c})

lemma simple_eq (σ : SimpleFunc Vec3 ℂ) (k : Vec3) : ∑ c ∈ σ.range, c * (σ ⁻¹' {c}).indicator 1 k = σ k := by
  classical
  rw [Finset.sum_eq_single (σ k)]
  · simp
  · intro c _ hc
    rw [Set.indicator_of_notMem (fun h => hc h.symm), mul_zero]
  · intro h
    exact absurd (σ.mem_range_self k) h

lemma simple_eq_mul (σ : SimpleFunc Vec3 ℂ) (g : Vec3 → ℂ) (k : Vec3) : ∑ c ∈ σ.range, c * (g k * (σ ⁻¹' {c}).indicator 1 k) = g k * σ k := by
  rw [← simple_eq σ k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma measurable_ind {A : Set Vec3} (hA : MeasurableSet A) : Measurable (A.indicator (1 : Vec3 → ℂ)) := measurable_one.indicator hA

lemma norm_ind_le (A : Set Vec3) (k : Vec3) : ‖A.indicator (1 : Vec3 → ℂ) k‖ ≤ 1 := by
  by_cases h : k ∈ A <;> simp [h]

/-- Composition with a projection. -/
lemma Rep.comp_E {B : T.H →L[ℂ] T.H} {g : Vec3 → ℂ} (h : Rep T B g) (hg : Measurable g) (C : ℝ) (hC : ∀ k, ‖g k‖ ≤ C) {A : Set Vec3} (hA : MeasurableSet A) :
    Rep T (B.comp (T.E A)) fun k => g k * A.indicator 1 k := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let σ := hg.stronglyMeasurable.approxBounded C
  have hσ : ∀ k, Tendsto (fun n => σ n k) atTop (𝓝 (g k)) := fun k => hg.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hC k)
  have hσC : ∀ n k, ‖σ n k‖ ≤ C := hg.stronglyMeasurable.norm_approxBounded_le hC0
  have hrep : ∀ n, Rep T (opS T (σ n)) (σ n) := fun n => by
    have := Rep.sum (T := T) (σ n).range (B := fun c => c • T.E ((σ n) ⁻¹' {c})) (g := fun c k => c * ((σ n) ⁻¹' {c}).indicator 1 k)
      (fun c _ => (rep_E ((σ n).measurableSet_fiber c)).smul c)
      (fun c _ ψ => (integrable_bdd (measurable_ind ((σ n).measurableSet_fiber c)) 1 (fun k _ => norm_ind_le _ k) ψ).const_mul c)
    exact this.congr fun k _ => simple_eq (σ n) k
  have hrep' : ∀ n, Rep T ((opS T (σ n)).comp (T.E A)) fun k => σ n k * A.indicator 1 k := fun n => by
    have h1 : (opS T (σ n)).comp (T.E A) = ∑ c ∈ (σ n).range, c • T.E ((σ n) ⁻¹' {c} ∩ A) := by
      ext ψ
      simp only [opS, ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [T.E_inter _ _ ((σ n).measurableSet_fiber c) hA]
    have := Rep.sum (T := T) (σ n).range (B := fun c => c • T.E ((σ n) ⁻¹' {c} ∩ A)) (g := fun c k => c * ((σ n) ⁻¹' {c} ∩ A).indicator 1 k)
      (fun c _ => (rep_E (((σ n).measurableSet_fiber c).inter hA)).smul c)
      (fun c _ ψ => (integrable_bdd (measurable_ind (((σ n).measurableSet_fiber c).inter hA)) 1 (fun k _ => norm_ind_le _ k) ψ).const_mul c)
    rw [h1]
    refine this.congr fun k _ => ?_
    rw [mul_comm (σ n k), ← simple_eq_mul (σ n) _ k]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : k ∈ A <;> by_cases h2 : k ∈ (σ n) ⁻¹' {c} <;> simp [h1, h2]
  intro ψ
  have h1 := weak_of_quad (fun ψ => Rep.quad_tendsto hrep h (fun n => (σ n).measurable) C hσC hσ ψ) ψ (T.E A ψ)
  have h2 : Tendsto (fun n => ⟪ψ, opS T (σ n) (T.E A ψ)⟫_ℂ) atTop (𝓝 (∫ k, g k * A.indicator 1 k ∂(T.spec ψ))) := by
    have h3 : ∀ n, ⟪ψ, opS T (σ n) (T.E A ψ)⟫_ℂ = ∫ k, σ n k * A.indicator 1 k ∂(T.spec ψ) := fun n => hrep' n ψ
    simp only [h3]
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ((σ n).measurable.mul (measurable_ind hA)).aestronglyMeasurable)
      (integrable_const C) (fun n => Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => (hσ k).mul_const _)
    rw [norm_mul]
    exact (mul_le_mul (hσC n k) (norm_ind_le A k) (norm_nonneg _) hC0).trans_eq (mul_one C)
  exact tendsto_nhds_unique h1 h2

lemma Rep.comp_bdd {B B' : T.H →L[ℂ] T.H} {g g' : Vec3 → ℂ} (h : Rep T B g) (h' : Rep T B' g') (hg : Measurable g) (hg' : Measurable g') (C : ℝ)
    (hC : ∀ k, ‖g k‖ ≤ C) (hC' : ∀ k, ‖g' k‖ ≤ C) : Rep T (B.comp B') fun k => g k * g' k := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let σ := hg'.stronglyMeasurable.approxBounded C
  have hσ : ∀ k, Tendsto (fun n => σ n k) atTop (𝓝 (g' k)) := fun k => hg'.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hC' k)
  have hσC : ∀ n k, ‖σ n k‖ ≤ C := hg'.stronglyMeasurable.norm_approxBounded_le hC0
  have hrep : ∀ n, Rep T (opS T (σ n)) (σ n) := fun n => by
    have := Rep.sum (T := T) (σ n).range (B := fun c => c • T.E ((σ n) ⁻¹' {c})) (g := fun c k => c * ((σ n) ⁻¹' {c}).indicator 1 k)
      (fun c _ => (rep_E ((σ n).measurableSet_fiber c)).smul c)
      (fun c _ ψ => (integrable_bdd (measurable_ind ((σ n).measurableSet_fiber c)) 1 (fun k _ => norm_ind_le _ k) ψ).const_mul c)
    exact this.congr fun k _ => simple_eq (σ n) k
  have hrep' : ∀ n, Rep T (B.comp (opS T (σ n))) fun k => g k * σ n k := fun n => by
    have h1 : B.comp (opS T (σ n)) = ∑ c ∈ (σ n).range, c • B.comp (T.E ((σ n) ⁻¹' {c})) := by
      ext ψ
      simp only [opS, ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply, map_sum, map_smul]
    have := Rep.sum (T := T) (σ n).range (B := fun c => c • B.comp (T.E ((σ n) ⁻¹' {c}))) (g := fun c k => c * (g k * ((σ n) ⁻¹' {c}).indicator 1 k))
      (fun c _ => (h.comp_E hg C hC ((σ n).measurableSet_fiber c)).smul c)
      (fun c _ ψ => (integrable_bdd (hg.mul (measurable_ind ((σ n).measurableSet_fiber c))) (C * 1) (fun k _ => by
        rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hC k) (norm_ind_le _ k) (norm_nonneg _) hC0) ψ).const_mul c)
    rw [h1]
    exact this.congr fun k _ => simple_eq_mul (σ n) g k
  intro ψ
  have h1 := weak_of_quad (fun ψ => Rep.quad_tendsto hrep h' (fun n => (σ n).measurable) C hσC hσ ψ) (ContinuousLinearMap.adjoint B ψ) ψ
  simp only [ContinuousLinearMap.adjoint_inner_left] at h1
  have h2 : Tendsto (fun n => ⟪ψ, B (opS T (σ n) ψ)⟫_ℂ) atTop (𝓝 (∫ k, g k * g' k ∂(T.spec ψ))) := by
    have h3 : ∀ n, ⟪ψ, B (opS T (σ n) ψ)⟫_ℂ = ∫ k, g k * σ n k ∂(T.spec ψ) := fun n => hrep' n ψ
    simp only [h3]
    refine tendsto_integral_of_dominated_convergence (fun _ => C * C) (fun n => (hg.mul (σ n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => (hσ k).const_mul _)
    rw [norm_mul]
    exact mul_le_mul (hC k) (hσC n k) (norm_nonneg _) hC0
  exact tendsto_nhds_unique h1 h2

/-- **Products of operators belong to products of functions.** -/
theorem Rep.comp {B B' : T.H →L[ℂ] T.H} {g g' : Vec3 → ℂ} (h : Rep T B g) (h' : Rep T B' g') (hg : Measurable g) (hg' : Measurable g') (C : ℝ)
    (hC : ∀ k, 0 ≤ k.2.2 → ‖g k‖ ≤ C) (hC' : ∀ k, 0 ≤ k.2.2 → ‖g' k‖ ≤ C) : Rep T (B.comp B') fun k => g k * g' k := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  have hP : MeasurableSet {k : Vec3 | 0 ≤ k.2.2} := measurableSet_le measurable_const (by fun_prop)
  have h1 : ∀ {g : Vec3 → ℂ}, (∀ k, 0 ≤ k.2.2 → ‖g k‖ ≤ C) → ∀ k, ‖{k : Vec3 | 0 ≤ k.2.2}.indicator g k‖ ≤ C := fun {g} hg k => by
    by_cases hk : 0 ≤ k.2.2
    · rw [Set.indicator_of_mem (show k ∈ {k : Vec3 | 0 ≤ k.2.2} from hk)]; exact hg k hk
    · rw [Set.indicator_of_notMem (show k ∉ {k : Vec3 | 0 ≤ k.2.2} from hk), norm_zero]; exact hC0
  have h2 : ∀ (g : Vec3 → ℂ) (k : Vec3), 0 ≤ k.2.2 → g k = {k : Vec3 | 0 ≤ k.2.2}.indicator g k := fun g k hk =>
    (Set.indicator_of_mem (show k ∈ {k : Vec3 | 0 ≤ k.2.2} from hk) g).symm
  have h3 := Rep.comp_bdd (h.congr (h2 g)) (h'.congr (h2 g')) (hg.indicator hP) (hg'.indicator hP) C (h1 hC) (h1 hC')
  exact h3.congr fun k hk => by rw [← h2 g k hk, ← h2 g' k hk]

/-- Uniform limits. -/
theorem Rep.exists_lim {B : ℕ → T.H →L[ℂ] T.H} {g : ℕ → Vec3 → ℂ} {g₀ : Vec3 → ℂ} (h : ∀ n, Rep T (B n) (g n)) (hm : ∀ n, Measurable (g n)) (hm₀ : Measurable g₀)
    (C : ℝ) (hC : ∀ k, 0 ≤ k.2.2 → ‖g₀ k‖ ≤ C) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hl : ∀ n k, 0 ≤ k.2.2 → ‖g n k - g₀ k‖ ≤ ε n) :
    ∃ B₀, Rep T B₀ g₀ := by
  have hε0 : ∀ n, 0 ≤ ε n := fun n => (norm_nonneg _).trans (hl n 0 le_rfl)
  have hi₀ : ∀ ψ, Integrable g₀ (T.spec ψ) := integrable_bdd hm₀ C hC
  have hi : ∀ n ψ, Integrable (g n) (T.spec ψ) := fun n => integrable_bdd (hm n) (ε n + C) fun k hk => by
    calc ‖g n k‖ = ‖(g n k - g₀ k) + g₀ k‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hl n k hk) (hC k hk))
  have h1 : ∀ n n', ‖B n - B n'‖ ≤ 4 * (ε n + ε n') := fun n n' =>
    ((h n).sub (h n') (hi n) (hi n')).norm_le _ (add_nonneg (hε0 n) (hε0 n')) fun k hk => by
      calc ‖g n k - g n' k‖ = ‖(g n k - g₀ k) - (g n' k - g₀ k)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hl n k hk) (hl n' k hk))
  have h2 : CauchySeq B := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨N, hN⟩ := (hε.eventually_lt_const (show (0 : ℝ) < δ / 8 by positivity)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (h1 n N).trans_lt (by linarith [hN n hn, hN N le_rfl])
  obtain ⟨B₀, hB₀⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨B₀, fun ψ => ?_⟩
  have h3 : Tendsto (fun n => ⟪ψ, B n ψ⟫_ℂ) atTop (𝓝 ⟪ψ, B₀ ψ⟫_ℂ) := by
    have h4 : Continuous fun A : T.H →L[ℂ] T.H => ⟪ψ, A ψ⟫_ℂ := by fun_prop
    exact (h4.tendsto B₀).comp hB₀
  refine tendsto_nhds_unique h3 ?_
  simp only [h _ ψ]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h5 : Tendsto (fun n => ε n * ‖ψ‖ ^ 2) atTop (𝓝 0) := by simpa using hε.mul_const (‖ψ‖ ^ 2)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h5
  rw [← integral_sub (hi n ψ) (hi₀ ψ)]
  refine (norm_integral_le_of_norm_le_const ((energy_ae T ψ).mono fun k hk => hl n k hk)).trans ?_
  rw [spec_univ]

end rep

end IsingCompleteness.LimB
