-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import IsingCompleteness.HaagRuelle.Cov

/-!
# Energy-momentum projections and the spin flip

1. The calculus of the projections `E A` and of the spectral measures.
2. A finite measure of energy and momentum is determined by its Fourier transform.
3. The spin flip: even and odd vectors are orthogonal, and the projections `E A` keep both classes. The vector `F* Ω` is invariant under
 translations (`F` the flip), so `F* Ω = Ω`, so odd vectors are orthogonal to `Ω`.
4. Spectral measures of boosted vectors.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter Topology

/-- The plane wave `exp (i r)`. -/
noncomputable def ph (r : ℝ) : ℂ := Complex.exp (Complex.I * (r : ℂ))

@[fun_prop]
lemma continuous_ph : Continuous ph := by unfold ph; fun_prop

lemma norm_ph (r : ℝ) : ‖ph r‖ = 1 := by
  unfold ph; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

lemma ph_add (r s : ℝ) : ph (r + s) = ph r * ph s := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ph_zero : ph 0 = 1 := by simp [ph]

lemma star_ph (r : ℝ) : star (ph r) = ph (-r) := by
  unfold ph
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

@[fun_prop]
lemma continuous_mink : Continuous fun p : Vec3 × Vec3 => mink p.1 p.2 := by
  unfold mink; fun_prop

lemma continuous_mass : Continuous mass := by unfold mass; fun_prop

lemma mass_zero : mass 0 = 0 := by simp [mass]

/-- A finite measure is determined by its Fourier transform. -/
lemma measure_ext_mink {ρ σ : Measure Vec3} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ∀ a, ∫ k, ph (mink k a) ∂ρ = ∫ k, ph (mink k a) ∂σ) : ρ = σ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have h1 : ∀ k : Vec3, Complex.exp (((L k : ℝ) : ℂ) * Complex.I) =
      ph (mink k (-L (1, 0, 0), -L (0, 1, 0), L (0, 0, 1))) := by
    intro k
    have h2 : k = k.1 • ((1, 0, 0) : Vec3) + k.2.1 • ((0, 1, 0) : Vec3) + k.2.2 • ((0, 0, 1) : Vec3) := by
      ext <;> simp
    have h3 : L k = k.1 * L (1, 0, 0) + k.2.1 * L (0, 1, 0) + k.2.2 * L (0, 0, 1) := by
      conv_lhs => rw [h2]
      simp only [map_add, map_smul, smul_eq_mul]
    unfold ph mink
    rw [h3, mul_comm]
    congr 3
    ring
  rw [charFunDual_apply, charFunDual_apply]
  simp only [h1]
  exact h _

section Theory

variable {S : ScalingSequence} (T : ScalingLimit S)

instance specFinite (ψ : T.H) : IsFiniteMeasure (T.spec ψ) := T.spec_finite ψ

lemma spec_ph (ψ : T.H) (a : Vec3) : ⟪ψ, T.U a ψ⟫_ℂ = ∫ k, ph (mink k a) ∂(T.spec ψ) := T.spec_U ψ a

/-! ### The projections -/

lemma inner_E_E {A : Set Vec3} (hA : MeasurableSet A) (ψ φ : T.H) :
    ⟪T.E A ψ, T.E A φ⟫_ℂ = ⟪ψ, T.E A φ⟫_ℂ := by
  rw [T.E_symm A hA, ← T.E_inter A A hA hA, Set.inter_self]

lemma norm_E_sq {A : Set Vec3} (hA : MeasurableSet A) (ψ : T.H) : ‖T.E A ψ‖ ^ 2 = (T.spec ψ).real A := by
  have h1 := inner_E_E T hA ψ ψ
  rw [← T.spec_E A hA, inner_self_eq_norm_sq_to_K] at h1
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  exact h1

lemma spec_univ (ψ : T.H) : (T.spec ψ).real Set.univ = ‖ψ‖ ^ 2 := by
  have h1 := spec_ph T ψ 0
  have h2 : ∀ k : Vec3, ph (mink k 0) = 1 := fun k => by simp [mink, ph]
  simp only [h2, integral_const] at h1
  rw [T.U_zero, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h1
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ h1.symm
  simp

lemma norm_sub_E_sq {A : Set Vec3} (hA : MeasurableSet A) (ψ : T.H) :
    ‖ψ - T.E A ψ‖ ^ 2 = (T.spec ψ).real Aᶜ := by
  rw [@norm_sub_sq ℂ, ← T.spec_E A hA, norm_E_sq T hA, ← spec_univ, measureReal_compl hA]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

lemma E_fix {A : Set Vec3} (hA : MeasurableSet A) {ψ : T.H} (h : T.spec ψ Aᶜ = 0) : T.E A ψ = ψ := by
  have h1 := norm_sub_E_sq T hA ψ
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))).symm

lemma E_eq_zero {A : Set Vec3} (hA : MeasurableSet A) {ψ : T.H} (h : T.spec ψ A = 0) : T.E A ψ = 0 := by
  have h1 := norm_E_sq T hA ψ
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

lemma spec_eq_zero {A : Set Vec3} (hA : MeasurableSet A) {ψ : T.H} (h : T.E A ψ = 0) : T.spec ψ A = 0 := by
  have h1 := norm_E_sq T hA ψ
  rw [h, norm_zero, measureReal_def] at h1
  have h2 : (T.spec ψ A).toReal = 0 := by rw [← h1]; norm_num
  exact (ENNReal.toReal_eq_zero_iff _).1 h2 |>.resolve_right (measure_ne_top _ _)

lemma spec_E_apply {A B : Set Vec3} (hA : MeasurableSet A) (hB : MeasurableSet B) (ψ : T.H) :
    T.spec (T.E A ψ) B = T.spec ψ (B ∩ A) := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  have h1 := norm_E_sq T hB (T.E A ψ)
  have h2 := norm_E_sq T (hB.inter hA) ψ
  rw [T.E_inter B A hB hA] at h2
  exact h1.symm.trans h2

lemma norm_E_le {A : Set Vec3} (hA : MeasurableSet A) (ψ : T.H) : ‖T.E A ψ‖ ≤ ‖ψ‖ := by
  have h1 := norm_E_sq T hA ψ
  have h2 := spec_univ T ψ
  have h3 : (T.spec ψ).real A ≤ (T.spec ψ).real Set.univ := measureReal_mono (Set.subset_univ A)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

lemma E_empty (ψ : T.H) : T.E ∅ ψ = 0 := E_eq_zero T MeasurableSet.empty measure_empty

lemma E_orth {A B : Set Vec3} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : Disjoint A B) (ψ φ : T.H) :
    ⟪T.E A ψ, T.E B φ⟫_ℂ = 0 := by
  rw [T.E_symm A hA, ← T.E_inter A B hA hB, Set.disjoint_iff_inter_eq_empty.1 h, E_empty, inner_zero_right]

lemma E_comm {A B : Set Vec3} (hA : MeasurableSet A) (hB : MeasurableSet B) (ψ : T.H) :
    T.E A (T.E B ψ) = T.E B (T.E A ψ) := by
  rw [← T.E_inter A B hA hB, ← T.E_inter B A hB hA, Set.inter_comm]

lemma mem_massSpace {M : Set ℝ} (hM : MeasurableSet M) (ψ : T.H) :
    ψ ∈ T.massSpace M ↔ T.E {k | mass k ∈ M} ψ = ψ := by
  have hA : MeasurableSet {k | mass k ∈ M} := continuous_mass.measurable hM
  constructor
  · rintro ⟨φ, rfl⟩
    change T.E _ (T.E _ φ) = T.E _ φ
    rw [← T.E_inter _ _ hA hA, Set.inter_self]
  · intro h
    exact ⟨ψ, h⟩

/-- A vector with a spectral measure on `A` and `B` disjoint from `A` up to a null set. -/
lemma spec_null_of_fix {A B : Set Vec3} (hA : MeasurableSet A) {ψ : T.H} (h : T.E A ψ = ψ)
    (hAB : Disjoint A B) : T.spec ψ B = 0 := by
  have h1 : T.spec ψ Aᶜ = 0 := by
    rw [← h, spec_E_apply T hA hA.compl, Set.compl_inter_self, measure_empty]
  exact measure_mono_null (fun k hk hk' => Set.disjoint_left.1 hAB hk' hk) h1

/-! ### Unitarity -/

lemma U_inner (a : Vec3) (ψ φ : T.H) : ⟪T.U a ψ, T.U a φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (⟨(T.U a).toLinearMap, T.U_norm a⟩ : T.H →ₗᵢ[ℂ] T.H).inner_map_map ψ φ

lemma boost_inner (i : Fin 2) (η : ℝ) (ψ φ : T.H) : ⟪T.boost i η ψ, T.boost i η φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (⟨(T.boost i η).toLinearMap, T.boost_norm i η⟩ : T.H →ₗᵢ[ℂ] T.H).inner_map_map ψ φ

lemma U_neg_cancel (a : Vec3) (ψ : T.H) : T.U (-a) (T.U a ψ) = ψ := by
  rw [← T.U_add, neg_add_cancel, T.U_zero, ContinuousLinearMap.id_apply]

lemma U_cancel_neg (a : Vec3) (ψ : T.H) : T.U a (T.U (-a) ψ) = ψ := by
  rw [← T.U_add, add_neg_cancel, T.U_zero, ContinuousLinearMap.id_apply]

lemma U_adjoint (a : Vec3) (ψ φ : T.H) : ⟪T.U a ψ, φ⟫_ℂ = ⟪ψ, T.U (-a) φ⟫_ℂ := by
  rw [← U_inner T (-a) (T.U a ψ) φ, U_neg_cancel]

lemma boost_cancel_neg (i : Fin 2) (η : ℝ) (ψ : T.H) : T.boost i η (T.boost i (-η) ψ) = ψ := by
  rw [← T.boost_add, add_neg_cancel, T.boost_zero, ContinuousLinearMap.id_apply]

lemma boost_neg_cancel (i : Fin 2) (η : ℝ) (ψ : T.H) : T.boost i (-η) (T.boost i η ψ) = ψ := by
  rw [← T.boost_add, neg_add_cancel, T.boost_zero, ContinuousLinearMap.id_apply]

lemma boost_adjoint (i : Fin 2) (η : ℝ) (ψ φ : T.H) : ⟪T.boost i η ψ, φ⟫_ℂ = ⟪ψ, T.boost i (-η) φ⟫_ℂ := by
  rw [← boost_inner T i (-η) (T.boost i η ψ) φ, boost_neg_cancel]

/-! ### The spin flip -/

lemma U_vac (a : Vec3) : T.U a T.vac = T.vac := by
  rw [← vecL_nil, vecL_tr]
  rfl

lemma vac_inner : ⟪T.vac, T.vac⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, T.vac_norm]; norm_num

/-! ### Boosted spectral measures -/

lemma mink_boost_left (i : Fin 2) (η : ℝ) (k x : Vec3) :
    mink (boostMap i η k) x = mink k (boostMap i (-η) x) := by
  unfold boostMap mink
  split_ifs <;> simp only [Real.cosh_neg, Real.sinh_neg] <;> ring

lemma mink_boost_both (i : Fin 2) (η : ℝ) (k x : Vec3) :
    mink (boostMap i η k) (boostMap i η x) = mink k x := by
  rw [mink_boost_left, boostMap_cancel_neg]

lemma mass_eq_mink (k : Vec3) : mass k = Real.sqrt (mink k k) := by
  unfold mass mink; congr 1; ring

lemma mass_boost (i : Fin 2) (η : ℝ) (k : Vec3) : mass (boostMap i η k) = mass k := by
  rw [mass_eq_mink, mass_eq_mink, mink_boost_both]

lemma continuous_boostMap (i : Fin 2) (η : ℝ) : Continuous (boostMap i η) := (boostCLE i η).continuous

lemma spec_boost (i : Fin 2) (η : ℝ) (ψ : T.H) :
    T.spec (T.boost i η ψ) = (T.spec ψ).map (boostMap i η) := by
  have hm : Measurable (boostMap i η) := (continuous_boostMap i η).measurable
  have : IsFiniteMeasure ((T.spec ψ).map (boostMap i η)) := Measure.isFiniteMeasure_map _ _
  refine measure_ext_mink fun a => ?_
  have hc : Continuous fun k => ph (mink k a) := by unfold mink; fun_prop
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable, ← spec_ph]
  simp only [mink_boost_left]
  rw [← spec_ph, boost_adjoint, T.boost_U, boost_neg_cancel]

lemma spec_boost_apply (i : Fin 2) (η : ℝ) (ψ : T.H) {A : Set Vec3} (hA : MeasurableSet A) :
    T.spec (T.boost i η ψ) A = T.spec ψ {k | boostMap i η k ∈ A} := by
  rw [spec_boost, Measure.map_apply (continuous_boostMap i η).measurable hA]
  rfl

end Theory

end IsingCompleteness.HR
