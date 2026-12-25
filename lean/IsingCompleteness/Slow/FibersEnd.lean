-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersLoc
public import IsingCompleteness.Slow.FibersAvg
public import IsingCompleteness.Slow.FibersPlancherel

/-!
# Lemma 6.2: the fibers of a localized cluster

Vectors of bounded energy have bounded momenta and masses in Wigner's realization. Then the fibers of `φ(H) E_B` exist by `exists_fiber`, and Plancherel's theorem gives the integral over the translations.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T)

/-- Translations in space are multiplications by phases. -/
lemma phase_space (b p : ℝ × ℝ) : X.phase (b.1, b.2, 0) p = Complex.exp (Complex.I * ((-(p.1 * b.1 + p.2 * b.2) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ X.h := clm_ext X fun φ => by
  obtain ⟨μ, h1, h2, h3⟩ := X.phase_spec (b.1, b.2, 0) p φ
  have h4 : μ = ms X φ := ms_unique X φ h1 h2
  have h5 : ∀ m : ℝ, omega m p * 0 - p.1 * b.1 - p.2 * b.2 = -(p.1 * b.1 + p.2 * b.2) := fun m => by ring
  simp only [h5] at h3
  rw [h3, h4, integral_const, ms_univ, _root_.smul_apply, inner_smul_right, ContinuousLinearMap.id_apply, inner_self_c, Complex.real_smul, mul_comm]

/-- The square integral of a wave function. -/
lemma toFun_U (b : ℝ × ℝ) (v : T.H) : ∀ᵐ p, X.toFun (T.U (b.1, b.2, 0) v) p = Complex.exp (Complex.I * ((-(p.1 * b.1 + p.2 * b.2) : ℝ) : ℂ)) • X.toFun v p := by
  filter_upwards [X.U (b.1, b.2, 0) v] with p hp
  rw [hp, phase_space]; rfl

/-- **Bounded energies have bounded momenta.** -/
lemma momentum_bound {b : ℝ} {v : T.H} (hv : Cut T b v) : ∀ᵐ p, b < ‖p‖ → X.toFun v p = 0 := by
  have hfin := T.spec_finite v
  let V : ℝ × ℝ → X.h := fun p => X.toFun v p
  have hVm : MemLp V 2 (volume : Measure (ℝ × ℝ)) := Lp.memLp (X.toFun v)
  have hVi : Integrable fun p => ‖V p‖ ^ 2 := hVm.integrable_norm_pow (by norm_num)
  let π₁ : Vec3 → Vec3 := fun k => (k.1, k.2.1, 0)
  let π₂ : ℝ × ℝ → Vec3 := fun p => (p.1, p.2, 0)
  have hπ₁ : Measurable π₁ := by fun_prop
  have hπ₂ : Measurable π₂ := by fun_prop
  let ρ : Measure (ℝ × ℝ) := volume.withDensity fun p => ENNReal.ofReal (‖V p‖ ^ 2)
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hVi.2
  have hdm : AEMeasurable (fun p => ENNReal.ofReal (‖V p‖ ^ 2)) (volume : Measure (ℝ × ℝ)) := (hVi.1.aemeasurable).ennreal_ofReal
  have hfm1 : IsFiniteMeasure ((T.spec v).map π₁) := Measure.isFiniteMeasure_map _ _
  have hfm2 : IsFiniteMeasure (ρ.map π₂) := Measure.isFiniteMeasure_map _ _
  -- both measures have the same Fourier transform
  have key : (T.spec v).map π₁ = ρ.map π₂ := by
    refine HR.measure_ext_mink fun a => ?_
    have hc : Continuous fun k => HR.ph (mink k a) := by unfold mink HR.ph; fun_prop
    rw [integral_map hπ₁.aemeasurable hc.aestronglyMeasurable, integral_map hπ₂.aemeasurable hc.aestronglyMeasurable]
    have h1 : ∀ k, HR.ph (mink (π₁ k) a) = HR.ph (mink k (a.1, a.2.1, 0)) := fun k => by simp [π₁, mink]
    simp only [h1]
    rw [← HR.spec_ph, ← inner_toFun X hv.1, L2.inner_def, integral_withDensity_eq_integral_toReal_smul₀ hdm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [toFun_U X (a.1, a.2.1) v] with p hp
    rw [hp, inner_smul_right, ENNReal.toReal_ofReal (by positivity), inner_self_c, Complex.real_smul, mul_comm]
    congr 1
    simp only [HR.ph, π₂, mink]
    congr 3; ring
  have hnm : Measurable fun k : Vec3 => ‖((k.1, k.2.1) : ℝ × ℝ)‖ := by fun_prop
  have hms : MeasurableSet {k : Vec3 | ¬ b < ‖((k.1, k.2.1) : ℝ × ℝ)‖} := (measurableSet_lt measurable_const hnm).compl
  have h2 : ∀ᵐ k ∂((T.spec v).map π₁), ¬ b < ‖((k.1, k.2.1) : ℝ × ℝ)‖ := by
    rw [ae_map_iff hπ₁.aemeasurable hms]
    have h4 : ∀ᵐ k ∂(T.spec v), ¬ b < k.2.2 := by rw [ae_iff]; simpa using hv.2
    filter_upwards [energy_ge hv.1, h4] with k h5 h6
    rw [not_lt] at h6 ⊢
    refine le_trans ?_ h6
    rw [Prod.norm_def, max_le_iff]
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.2.1, h5.2.2.1]) h5.2.2.2, abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.1, h5.2.2.1]) h5.2.2.2⟩
  rw [key, ae_map_iff hπ₂.aemeasurable hms, ae_withDensity_iff' hdm] at h2
  filter_upwards [h2] with p hp hbp
  by_contra h0
  refine hp ?_ hbp
  have : 0 < ‖V p‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  exact (ENNReal.ofReal_pos.2 this).ne'

/-- **Bounded energies have bounded masses.** -/
lemma mass_bound {b B : ℝ} (hbB : b ≤ B) {v : T.H} (hv : Cut T b v) : ∀ᵐ p, X.pr (Set.Icc T.m B) (X.toFun v p) = X.toFun v p := by
  have hm : MeasurableSet {k : Vec3 | mass k ∈ Set.Icc T.m B} := HR.continuous_mass.measurable measurableSet_Icc
  have h1 : T.E {k | mass k ∈ Set.Icc T.m B} v = v := by
    refine HR.E_fix T hm ?_
    have h4 : ∀ᵐ k ∂(T.spec v), ¬ b < k.2.2 := by rw [ae_iff]; simpa using hv.2
    have h5 : ∀ᵐ k ∂(T.spec v), k ∈ {k : Vec3 | mass k ∈ Set.Icc T.m B} := by
      filter_upwards [energy_ge hv.1, h4] with k h5 h6
      refine ⟨h5.1, le_trans ?_ ((not_lt.1 h6).trans hbB)⟩
      unfold mass
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1])).trans (Real.sqrt_sq h5.2.2.2).le
    exact h5
  filter_upwards [X.mass (Set.Icc T.m B) measurableSet_Icc v] with p hp
  rw [← hp, h1]

variable {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The matrix elements of the cluster at the position `x`. -/
lemma cluster_pair {φ : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) (ρ : ℝ) {A : S.KK ω Unit →L[ℂ] T.H}
    (hA : ∀ f, inj Em (A f) = funOf φ (KH S ω) (S.KE ω (dsk ρ) f)) (x : ℝ × ℝ) (v : T.HH Unit) (f : S.KK ω Unit) :
    ⟪f, S.KE ω (dsk ρ) (Em.emb Unit (funOf φ (T.stepH Unit) (T.moveH (fun _ => -x) v)))⟫_ℂ = ⟪A f, T.U (-x.1, -x.2, 0) (un T v)⟫_ℂ := by
  have hs : ∀ v w : S.KK ω Unit, ⟪v, funOf φ (KH S ω) w⟫_ℂ = ⟪funOf φ (KH S ω) v, w⟫_ℂ := fun v w => by
    have h : IsSelfAdjoint (funOf φ (KH S ω)) := cfc_predicate _ _
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.1 h]
  rw [← KE_symm, Em.emb_fun Unit φ _ hφ.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport φ).trans hφ.2.1)) (hφ.2.1.trans fun x hx => lt_of_lt_of_le ha hx.1)]
  change ⟪_, funOf φ (KH S ω) _⟫_ℂ = _
  rw [hs, ← hA, ← inj_un, LinearIsometry.inner_map_map]
  congr 1
  exact un_map (T.U (-x.1, -x.2, 0)) v

end

end IsingCompleteness.Fib
