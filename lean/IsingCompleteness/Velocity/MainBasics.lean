-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.Limits
public import IsingCompleteness.HaagRuelle.Density
public import IsingCompleteness.Proofs.PropTraceclass

/-!
# Vectors of `ℋ` as families with one factor

1. The unitary map `up` from `ℋ` to the tensor product with one factor intertwines the operators.
2. Vectors orthogonal to the vacuum are occupied, and a bound for the energies in the spectral measure is a bound in the sense of `EnergiesIn`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/- Some files of `Proofs/` import all of Mathlib, and Mathlib has another norm on the algebraic tensor product. It must not be found here. -/
attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S}

/-- A vector of `ℋ` as a vector of the tensor product with one factor. -/
noncomputable def up (T : ScalingLimit S) : T.H ≃ₗᵢ[ℂ] T.HH Unit := (HT.unique (ι := Unit) (E := fun _ => T.H)).symm

lemma up_eq (x : T.H) : up T x = HT.tp fun _ => x := by
  rw [up, LinearIsometryEquiv.symm_apply_eq, HT.unique_tp]

lemma map_up (A : T.H →L[ℂ] T.H) (x : T.H) : HT.map (fun _ : Unit => A) (up T x) = up T (A x) := by
  rw [up_eq, up_eq, HT.map_tp]

lemma famSingle_self {I : Idx} (w : I.W) (x : T.HH (I.ι w)) : (T.famSingle I w x : T.Fam I) w = x := by
  unfold ScalingLimit.famSingle
  classical exact Pi.single_eq_same _ _

lemma toFam_apply (x : T.H) : (T.toFam x : T.Fam Idx.one) () = up T x :=
  famSingle_self (I := Idx.one) () (up T x)

lemma norm_toFam (x : T.H) : ‖T.toFam x‖ = ‖x‖ := LinearIsometry.norm_map _ _

/-- Vectors orthogonal to the vacuum are occupied. -/
lemma occupied_up {x : T.H} (h : ⟪T.vac, x⟫_ℂ = 0) : T.Occupied (up T x) := by
  rw [ScalingLimit.Occupied, ScalingLimit.occ, map_up]
  congr 1
  simp [h]

/-- Functions of the energy vanish on a vector if they vanish on its spectrum. -/
lemma cfc_heat_eq_zero {y : ℝ} {x : T.H} (h : T.spec x {k | y < k.2.2} = 0) {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ E ≤ y, g (Real.exp (-E)) = 0) :
    cfc g (T.heat 1) x = 0 := by
  have hsa : IsSelfAdjoint (cfc g (T.heat 1)) := cfc_predicate _ _
  have h1 : ⟪x, cfc (fun t => g t * g t) (T.heat 1) x⟫_ℂ = 0 := by
    rw [TraceclassAux.inner_cfc_heat T (f := fun t => g t * g t) (hg.mul hg)]
    have : ∀ᵐ k ∂(T.spec x), g (Real.exp (-k.2.2)) * g (Real.exp (-k.2.2)) = 0 := by
      refine measure_mono_null (fun k hk => ?_) h
      by_contra hle
      exact hk (by simp [h0 _ (not_lt.1 hle)])
    rw [integral_congr_ae this]
    simp
  rw [cfc_mul g g (T.heat 1) hg.continuousOn hg.continuousOn] at h1
  have h2 : ⟪cfc g (T.heat 1) x, cfc g (T.heat 1) x⟫_ℂ = 0 := by
    rw [← h1]
    exact hsa.isSymmetric x _
  exact inner_self_eq_zero.1 h2

lemma stepH_unit : T.stepH Unit = (up T).conjStarAlgEquiv (T.heat 1) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (up T).surjective v
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  exact map_up _ _

/-- Functions of the energy of the factor. -/
lemma cfc_stepH {g : ℝ → ℝ} (hg : Continuous g) (x : T.H) : cfc g (T.stepH Unit) (up T x) = up T (cfc g (T.heat 1) x) := by
  have h1 : cfc g (T.stepH Unit) = (up T).conjStarAlgEquiv (cfc g (T.heat 1)) := by
    rw [stepH_unit]
    have hsa := TraceclassAux.heat_selfAdjoint T
    refine (StarAlgHomClass.map_cfc (S := ℂ) (up T).conjStarAlgEquiv g (T.heat 1) hg.continuousOn ?_ hsa ?_).symm
    · change Continuous fun A : T.H →L[ℂ] T.H => ((up T : T.H →L[ℂ] T.HH Unit)).comp (A.comp ((up T).symm : T.HH Unit →L[ℂ] T.H))
      exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro v w
      change ⟪up T (T.heat 1 ((up T).symm v)), w⟫_ℂ = ⟪v, up T (T.heat 1 ((up T).symm w))⟫_ℂ
      rw [← (up T).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, ← (up T).symm.inner_map_map v, LinearIsometryEquiv.symm_apply_apply]
      exact hsa.isSymmetric _ _
  rw [h1, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- A bound for the energies in the spectral measure is a bound for the energies of the factor. -/
lemma energiesIn_up {y : ℝ} {x : T.H} (h : T.spec x {k | y < k.2.2} = 0) : EnergiesIn (T.stepH Unit) (Set.Iic y) (up T x) := by
  intro g hg h0
  rw [cfc_stepH hg, cfc_heat_eq_zero h hg h0, map_zero]

/-- The vacuum has no energy and no momentum. -/
lemma spec_vac : T.spec T.vac = Measure.dirac 0 := HR.measure_ext_mink fun a => by
  rw [← HR.spec_ph, HR.U_vac, HR.vac_inner, integral_dirac]
  simp [mink, HR.ph]

/-! ### Operators that act in every component of a family -/

lemma norm_sq_fam {I : Idx} (v : T.Fam I) : ‖v‖ ^ 2 = ∑' w, ‖v w‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  simpa using h

lemma summable_fam {I : Idx} (v : T.Fam I) : Summable fun w => ‖v w‖ ^ 2 := by
  have h := (lp.memℓp v).summable (by norm_num)
  simpa using h

/-- A bounded family of operators defines `famMap`. -/
lemma famMap_apply {I : Idx} (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) (C : ℝ) (hA : ∀ w, ‖A w‖ ≤ C) (v : T.Fam I) (w : I.W) :
    (famMap T A v) w = A w (v w) := by
  have hle : ∀ (v : T.Fam I) w, ‖A w (v w)‖ ^ 2 ≤ |C| ^ 2 * ‖v w‖ ^ 2 := fun v w => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((A w).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hA w).trans (le_abs_self C)) (norm_nonneg _))) 2
  have hs : ∀ v : T.Fam I, Summable fun w => ‖A w (v w)‖ ^ 2 := fun v =>
    Summable.of_nonneg_of_le (fun _ => by positivity) (hle v) ((summable_fam v).mul_left _)
  have hmem : ∀ v : T.Fam I, Memℓp (fun w => A w (v w)) 2 := fun v => memℓp_gen (by simpa using hs v)
  have h : ∃ B : T.Fam I →L[ℂ] T.Fam I, ∀ v w, B v w = A w (v w) := by
    refine ⟨LinearMap.mkContinuous
      { toFun := fun v => ⟨fun w => A w (v w), hmem v⟩
        map_add' := fun v v' => by ext w; exact map_add (A w) (v w) (v' w)
        map_smul' := fun c v => by ext w; exact map_smul (A w) c (v w) } |C| fun v => ?_, fun v w => rfl⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_sq_fam, mul_pow, norm_sq_fam, ← tsum_mul_left]
    exact (hs v).tsum_le_tsum (hle v) ((summable_fam v).mul_left _)
  rw [famMap, dite_eq_left h]
  exact h.choose_spec v w

lemma norm_evol {ι : Type} [Fintype ι] (t : ℝ) (v : T.HH ι) : ‖T.evol t v‖ = ‖v‖ :=
  HT.norm_map_of_isometry _ (fun _ => T.U_norm _) v

lemma evolF_apply {I : Idx} (t : ℝ) (v : T.Fam I) (w : I.W) : (T.evolF I t v) w = T.evol t (v w) :=
  famMap_apply _ 1 (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_evol, one_mul]) v w

lemma norm_evolF {I : Idx} (t : ℝ) (v : T.Fam I) : ‖T.evolF I t v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fam, norm_sq_fam]
  exact tsum_congr fun w => by rw [evolF_apply, norm_evol]

lemma evol_up (t : ℝ) (x : T.H) : T.evol t (up T x) = up T (T.U (0, 0, -t) x) := map_up _ _

lemma evolF_toFam (t : ℝ) (x : T.H) : T.evolF Idx.one t (T.toFam x) = T.toFam (T.U (0, 0, -t) x) := by
  ext w
  obtain rfl : w = () := rfl
  refine (evolF_apply (I := Idx.one) t (T.toFam x) ()).trans ?_
  rw [toFam_apply]
  exact (evol_up t x).trans (toFam_apply _).symm

/-! ### Balls are cells -/

lemma eventually_cell (δ C : ℝ) : ∀ᶠ t : ℝ in atTop, C * t ^ (1 + δ) ≤ Real.exp (2 * t ^ (1 / 100 : ℝ)) := by
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop (100 * (1 + δ)) (b := 2) two_pos).comp_tendsto (tendsto_rpow_atTop (y := (1 / 100 : ℝ)) (by norm_num))
  have h2 := h1.bound (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h2, eventually_ge_atTop 0] with t ht h0
  simp only [Function.comp] at ht
  rw [← Real.rpow_mul h0, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at ht
  have h3 : (1 / 100 : ℝ) * (100 * (1 + δ)) = 1 + δ := by ring
  rw [h3] at ht
  have h4 : 0 ≤ t ^ (1 + δ) := by positivity
  calc C * t ^ (1 + δ) ≤ (|C| + 1) * t ^ (1 + δ) := by nlinarith [le_abs_self C]
    _ ≤ (|C| + 1) * (1 / (|C| + 1) * Real.exp (2 * t ^ (1 / 100 : ℝ))) := by gcongr
    _ = _ := by field_simp

end IsingCompleteness.VelMain
