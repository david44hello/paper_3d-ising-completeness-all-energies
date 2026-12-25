-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PT.Equi
public import IsingCompleteness.Proofs.PT.Wave
public import IsingCompleteness.Proofs.GevreyBump
public import IsingCompleteness.Proofs.Basics
public import IsingCompleteness.Proofs.Readings.Final
public import IsingCompleteness.Limit.ReconstructBoosts
public import IsingCompleteness.Proofs.SpanPropagate
public import IsingCompleteness.Proofs.SpanDense
public import IsingCompleteness.Proofs.LemCommutator

/-!
# The functional calculus of the energy, and vectors of local functionals
-/

@[expose] public section

namespace IsingCompleteness

namespace TraceclassAux

section partA
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter
open LemCommutatorAux

/-! ### Functions of the energy as bounded operators -/

section calculus
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma heat_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ψ : T.H) : T.heat s (T.heat t ψ) = T.heat (s + t) ψ := by
  let L : T.H →L[ℂ] T.H := T.heat s ∘L T.heat t - T.heat (s + t)
  have h1 : Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
      (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = T.locVec d f F} ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, f, F, hf, hF, rfl⟩
    change T.heat s (T.heat t (T.locVec d f F)) - T.heat (s + t) (T.locVec d f F) = 0
    rw [T.heat_locVec t d f F ht hf hF,
      T.heat_locVec s d _ F hs (fun i => isPosTest_translate (hf i) ht) hF,
      T.heat_locVec (s + t) d f F (add_nonneg hs ht) hf hF, sub_eq_zero]
    congr 1
    funext i x
    simp only [translate]
    congr 1
    ext
    · simp
    · simp
    · simp only [Prod.snd_sub]
      ring
  have h2 := Submodule.topologicalClosure_minimal _ h1 L.isClosed_ker
  rw [T.locVec_dense] at h2
  have h3 : ψ ∈ LinearMap.ker L.toLinearMap := h2 trivial
  rw [LinearMap.mem_ker] at h3
  exact sub_eq_zero.1 h3

lemma heat_selfAdjoint : IsSelfAdjoint (T.heat 1) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have h : ⟪v, T.heat 1 v⟫_ℂ = _ := T.spec_heat v 1 zero_le_one
  change (starRingEnd ℂ) ⟪T.heat 1 v, v⟫_ℂ = ⟪T.heat 1 v, v⟫_ℂ
  rw [← inner_conj_symm (T.heat 1 v) v, h]
  simp only [Complex.conj_ofReal]

lemma heat_pow (n : ℕ) (ψ : T.H) : (T.heat 1 ^ (n + 1)) ψ = T.heat (n + 1) ψ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change T.heat 1 ((T.heat 1 ^ (n + 1)) ψ) = _
    rw [ih, heat_add T 1 (n + 1) zero_le_one (by positivity)]
    congr 2
    push_cast
    ring

lemma inner_heat_pow (n : ℕ) (ψ : T.H) :
    ⟪ψ, (T.heat 1 ^ n) ψ⟫_ℂ = ((∫ k, (Real.exp (-k.2.2)) ^ n ∂(T.spec ψ) : ℝ) : ℂ) := by
  cases n with
  | zero =>
    have h := spec_univ T ψ
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, h]
    change ⟪ψ, ψ⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  | succ n =>
    rw [heat_pow, T.spec_heat ψ _ (by positivity)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

lemma energy_nonneg (ψ : T.H) : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 := by
  filter_upwards [ae_cone (T := T) ψ] with k hk using hk.1

lemma exp_mem (ψ : T.H) : ∀ᵐ k ∂(T.spec ψ), Real.exp (-k.2.2) ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [energy_nonneg T ψ] with k hk
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

lemma measurable_expE : Measurable fun k : Vec3 => Real.exp (-k.2.2) := by fun_prop

lemma integrable_expE {f : ℝ → ℝ} (hf : Continuous f) (ψ : T.H) :
    Integrable (fun k : Vec3 => f (Real.exp (-k.2.2))) (T.spec ψ) := by
  have := T.spec_finite ψ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp measurable_expE).aestronglyMeasurable M ?_
  filter_upwards [exp_mem T ψ] with k hk using hM _ hk

lemma inner_aeval (p : Polynomial ℝ) (ψ : T.H) :
    ⟪ψ, (Polynomial.aeval (T.heat 1) p) ψ⟫_ℂ = ((∫ k, p.eval (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add]
    rw [ContinuousLinearMap.add_apply, inner_add_right, hp, hq,
      integral_add (integrable_expE T p.continuous ψ) (integrable_expE T q.continuous ψ), Complex.ofReal_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, Complex.ofReal_mul, ← inner_heat_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change ⟪ψ, c • ((T.heat 1 ^ n) ψ)⟫_ℂ = _
    rw [← Complex.coe_smul, inner_smul_right]

/-- The functional calculus of `e^{-H}` in terms of the spectral measure. -/
lemma inner_cfc_heat {f : ℝ → ℝ} (hf : Continuous f) (ψ : T.H) :
    ⟪ψ, cfc f (T.heat 1) ψ⟫_ℂ = ((∫ k, f (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := by
  have hfin := T.spec_finite ψ
  have hsa := heat_selfAdjoint T
  set M : ℝ := max 1 (‖T.heat 1‖ * ‖(1 : T.H →L[ℂ] T.H)‖) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hsp : spectrum ℝ (T.heat 1) ⊆ Set.Icc (-M) M := by
    intro x hx
    have h := spectrum.subset_closedBall_norm_mul (𝕜 := ℝ) (T.heat 1) hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    exact abs_le.1 (h.trans (le_max_right _ _))
  refine eq_of_forall_dist_le fun ε hε => ?_
  set c : ℝ := ‖ψ‖ ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hδ : 0 < ε / (2 * c + 1) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn _ hδ
  have e1 : ‖cfc f (T.heat 1) - Polynomial.aeval (T.heat 1) p‖ ≤ ε / (2 * c + 1) := by
    rw [← cfc_polynomial p (T.heat 1) hsa, ← cfc_sub f (fun x => p.eval x) (T.heat 1) hf.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le hδ.le fun x hx => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp x (hsp hx)).le
  have e2 : ‖⟪ψ, cfc f (T.heat 1) ψ⟫_ℂ - ⟪ψ, (Polynomial.aeval (T.heat 1) p) ψ⟫_ℂ‖ ≤ ε / (2 * c + 1) * c := by
    rw [← inner_sub_right, ← sub_apply]
    calc _ ≤ ‖ψ‖ * ‖(cfc f (T.heat 1) - Polynomial.aeval (T.heat 1) p) ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (ε / (2 * c + 1) * ‖ψ‖) := by
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ e1 _
      _ = _ := by rw [hc]; ring
  have e3 : ‖((∫ k, p.eval (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) -
      ((∫ k, f (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ)‖ ≤ ε / (2 * c + 1) * c := by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← integral_sub (integrable_expE T p.continuous ψ) (integrable_expE T hf ψ)]
    refine (norm_integral_le_of_norm_le_const (C := ε / (2 * c + 1)) ?_).trans ?_
    · filter_upwards [exp_mem T ψ] with k hk
      exact (hp _ ⟨by linarith [hk.1], hk.2.trans hM1⟩).le
    · rw [spec_univ]
  rw [dist_eq_norm]
  rw [inner_aeval] at e2
  calc _ ≤ ε / (2 * c + 1) * c + ε / (2 * c + 1) * c := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e2 e3)
    _ = ε * (2 * c / (2 * c + 1)) := by ring
    _ ≤ ε * 1 := by
      gcongr
      rw [div_le_one (by positivity)]
      linarith
    _ = ε := mul_one _

end calculus

end partA

section partD
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter
open LemCommutatorAux

/-! ### Even local vectors are dense -/

section local_vectors

/-- A function of polynomial growth of finitely many smears at positive times. -/
structure LV where
  d : ℕ
  f : Fin d → Vec3 → ℝ
  F : (Fin d → ℝ) → ℂ
  pos : ∀ i, IsPosTest (f i)
  growth : PolyGrowth F

/-- The value on a configuration. -/
noncomputable def LV.val (u : LV) (S : ScalingSequence) (k : ℕ) (σ : Spins) : ℂ := u.F fun i => S.field k (u.f i) σ

/-- The value on a configuration after the reflection of the time. -/
noncomputable def LV.rval (u : LV) (S : ScalingSequence) (k : ℕ) (σ : Spins) : ℂ :=
  u.F fun i => S.field k (fun x => u.f i (reflectTime x)) σ

/-- The vector. -/
noncomputable def LV.vec {S : ScalingSequence} (T : ScalingLimit S) (u : LV) : T.H := T.locVec u.d u.f u.F

lemma field_bdd (S : ScalingSequence) (k : ℕ) (hR : 0 < S.R k) {f : Vec3 → ℝ} (hf : HasCompactSupport f) :
    Measurable (S.field k f) ∧ ∃ M, ∀ σ, |S.field k f σ| ≤ M := by
  classical
  obtain ⟨M, hM⟩ := hf.isCompact.isBounded.subset_closedBall 0
  have hR' : (0 : ℝ) < S.R k := by exact_mod_cast hR
  let N : ℤ := ⌈M * S.R k⌉
  let B : Finset Site := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  have hz : ∀ i : Site, i ∉ B → f ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0 := by
    intro i hi
    by_contra h
    have h1 := hM (subset_tsupport f h)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h1
    have h2 : ∀ n : ℤ, ‖(n : ℝ) / S.R k‖ ≤ M → n ∈ Finset.Icc (-N) N := by
      intro n hn
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hR'.le, div_le_iff₀ hR'] at hn
      have h3 : |(n : ℝ)| ≤ (N : ℝ) := hn.trans (Int.le_ceil _)
      have h4 : |n| ≤ N := by exact_mod_cast h3
      exact Finset.mem_Icc.2 (abs_le.1 h4)
    exact hi (Finset.mem_product.2 ⟨h2 _ h1.1, Finset.mem_product.2 ⟨h2 _ h1.2.1, h2 _ h1.2.2⟩⟩)
  have he : S.field k f = fun σ => (S.fieldScale k)⁻¹ * ∑ i ∈ B,
      f ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) * spin (σ i) := by
    funext σ
    unfold ScalingSequence.field
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    by_contra h
    exact hi (by simp only; rw [hz i h, zero_mul])
  rw [he]
  constructor
  · refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _) _
    exact (measurable_of_countable spin).comp (measurable_pi_apply i)
  · refine ⟨|(S.fieldScale k)⁻¹| * ∑ i ∈ B, |f ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k)|, fun σ => ?_⟩
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg _)
    rw [abs_mul]
    have : |spin (σ i)| = 1 := by
      unfold spin
      split_ifs <;> simp
    rw [this, mul_one]

lemma eval_bdd (S : ScalingSequence) (k : ℕ) (hR : 0 < S.R k) {d : ℕ} (f : Fin d → Vec3 → ℝ) (hf : ∀ i, HasCompactSupport (f i))
    (F : (Fin d → ℝ) → ℂ) (hF : Continuous F) :
    Measurable (fun σ => F fun i => S.field k (f i) σ) ∧ ∃ M, ∀ σ, ‖F fun i => S.field k (f i) σ‖ ≤ M := by
  refine ⟨hF.measurable.comp (measurable_pi_iff.2 fun i => (field_bdd S k hR (hf i)).1), ?_⟩
  choose M hM using fun i => (field_bdd S k hR (hf i)).2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (∑ i, |M i|)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun σ => hC _ ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  intro i
  exact ((hM i σ).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

lemma compact_reflect {f : Vec3 → ℝ} (hf : HasCompactSupport f) : HasCompactSupport fun x => f (reflectTime x) := by
  let e : Vec3 ≃ₜ Vec3 :=
    { toFun := reflectTime
      invFun := reflectTime
      left_inv := fun x => by simp [reflectTime]
      right_inv := fun x => by simp [reflectTime]
      continuous_toFun := by unfold reflectTime; fun_prop
      continuous_invFun := by unfold reflectTime; fun_prop }
  exact hf.comp_homeomorph e

lemma LV.val_bdd (u : LV) (S : ScalingSequence) (k : ℕ) (hR : 0 < S.R k) :
    Measurable (u.val S k) ∧ ∃ M, ∀ σ, ‖u.val S k σ‖ ≤ M :=
  eval_bdd S k hR u.f (fun i => (u.pos i).1.2) u.F u.growth.1

lemma LV.rval_bdd (u : LV) (S : ScalingSequence) (k : ℕ) (hR : 0 < S.R k) :
    Measurable (u.rval S k) ∧ ∃ M, ∀ σ, ‖u.rval S k σ‖ ≤ M :=
  eval_bdd S k hR (fun i x => u.f i (reflectTime x)) (fun i => compact_reflect (u.pos i).1.2) u.F u.growth.1

lemma integrable_pair (u v : LV) (S : ScalingSequence) (k : ℕ) (hR : 0 < S.R k) :
    Integrable (fun σ => star (u.rval S k σ) * v.val S k σ) (S.μ k) := by
  have := (S.bulk k).1
  obtain ⟨h1, M, hM⟩ := u.rval_bdd S k hR
  obtain ⟨h2, N, hN⟩ := v.val_bdd S k hR
  refine Integrable.of_bound ((continuous_star.measurable.comp h1).mul h2).aestronglyMeasurable (M * N) (ae_of_all _ fun σ => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul (hM σ) (hN σ) (norm_nonneg _) ((norm_nonneg _).trans (hM σ))

variable {S : ScalingSequence} (T : ScalingLimit S)

lemma LV.tendsto (u v : LV) :
    Tendsto (fun k => ∫ σ, star (u.rval S k σ) * v.val S k σ ∂(S.μ k)) atTop (nhds ⟪u.vec T, v.vec T⟫_ℂ) :=
  T.locVec_inner u.d v.d u.f v.f u.F v.F u.pos v.pos u.growth v.growth

include T in
lemma eventually_R : ∀ᶠ k in atTop, 0 < S.R k := T.R_tendsto.eventually_gt_atTop 0

lemma eq_zero_of_inner (z : T.H) (h : ∀ x : LV, ⟪x.vec T, z⟫_ℂ = 0) : z = 0 := by
  have h1 : Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
      (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = T.locVec d f F} ≤ (ℂ ∙ z)ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, f, F, hf, hF, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h ⟨d, f, F, hf, hF⟩)
  have h2 := Submodule.topologicalClosure_minimal _ h1 (Submodule.isClosed_orthogonal _)
  rw [T.locVec_dense] at h2
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h2 (Submodule.mem_top (x := z))))

lemma LV.vec_lin {u v w : LV} (c c' : ℂ) (h : ∀ k σ, w.val S k σ = c * u.val S k σ + c' * v.val S k σ) :
    w.vec T = c • u.vec T + c' • v.vec T := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner T _ fun x => ?_
  rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, sub_eq_zero]
  refine tendsto_nhds_unique (x.tendsto T w) ?_
  refine (((x.tendsto T u).const_mul c).add ((x.tendsto T v).const_mul c')).congr' ?_
  filter_upwards [eventually_R T] with k hk
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_pair x u S k hk).const_mul c) ((integrable_pair x v S k hk).const_mul c')]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [h]
  ring

/-- A linear combination of two functions of smears. -/
noncomputable def LV.comb (u v : LV) (c c' : ℂ) : LV where
  d := u.d + v.d
  f := Fin.append u.f v.f
  F := fun x => c * u.F (fun i => x (Fin.castAdd _ i)) + c' * v.F (fun i => x (Fin.natAdd _ i))
  pos := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact u.pos i
    · rw [Fin.append_right]
      exact v.pos i
  growth := by
    obtain ⟨h1, C1, N1, b1⟩ := u.growth
    obtain ⟨h2, C2, N2, b2⟩ := v.growth
    refine ⟨by fun_prop, ‖c‖ * |C1| + ‖c'‖ * |C2|, N1 + N2, fun x => ?_⟩
    have n1 : ‖fun i => x (Fin.castAdd v.d i)‖ ≤ ‖x‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm x _
    have n2 : ‖fun i => x (Fin.natAdd u.d i)‖ ≤ ‖x‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm x _
    have key : ∀ (C : ℝ) (N : ℕ) (y : ℝ), 0 ≤ y → y ≤ ‖x‖ → N ≤ N1 + N2 → C * (1 + y) ^ N ≤ |C| * (1 + ‖x‖) ^ (N1 + N2) := by
      intro C N y h0 hy hN
      refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hN)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((b1 _).trans (key _ _ _ (norm_nonneg _) n1 (Nat.le_add_right _ _))) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((b2 _).trans (key _ _ _ (norm_nonneg _) n2 (Nat.le_add_left _ _))) (norm_nonneg _))

lemma LV.vec_comb (u v : LV) (c c' : ℂ) : (u.comb v c c').vec T = c • u.vec T + c' • v.vec T := by
  refine LV.vec_lin T c c' fun k σ => ?_
  simp only [LV.val, LV.comb, Fin.append_left, Fin.append_right]

/-- The constant function one. -/
noncomputable def LV.one : LV where
  d := 0
  f := Fin.elim0
  F := fun _ => 1
  pos := fun i => i.elim0
  growth := ⟨continuous_const, 1, 0, fun x => by simp⟩

lemma LV.dense (v : T.H) {ε : ℝ} (hε : 0 < ε) : ∃ u : LV, ‖v - u.vec T‖ < ε := by
  let W : Submodule ℂ T.H :=
    { carrier := Set.range fun u : LV => u.vec T
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u.comb v 1 1, by simp only [LV.vec_comb, one_smul]⟩
      zero_mem' := ⟨LV.one.comb LV.one 0 0, by simp only [LV.vec_comb, zero_smul, add_zero]⟩
      smul_mem' := by
        rintro c _ ⟨u, rfl⟩
        exact ⟨u.comb u c 0, by simp only [LV.vec_comb, zero_smul, add_zero]⟩ }
  have h1 : Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
      (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = T.locVec d f F} ≤ W.topologicalClosure := by
    refine (Submodule.span_le.2 ?_).trans W.le_topologicalClosure
    rintro _ ⟨d, f, F, hf, hF, rfl⟩
    exact ⟨⟨d, f, F, hf, hF⟩, rfl⟩
  have h2 := Submodule.topologicalClosure_minimal _ h1 W.isClosed_topologicalClosure
  rw [T.locVec_dense] at h2
  have h3 : v ∈ closure (W : Set T.H) := h2 (Submodule.mem_top (x := v))
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.1 h3 ε hε
  exact ⟨u, by rwa [dist_eq_norm] at hu⟩

lemma growth_pow (d m : ℕ) : PolyGrowth fun x : Fin d → ℝ => (((1 + ‖x‖) ^ m : ℝ) : ℂ) := by
  refine ⟨by fun_prop, 1, m, fun x => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]

/-- The norm of a local vector is bounded by moments of the smears. -/
lemma norm_sq_le_moment {d : ℕ} (f : Fin d → Vec3 → ℝ) (hf : ∀ i, IsPosTest (f i)) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (F : (Fin d → ℝ) → ℂ) (ε : ℝ), PolyGrowth F → 0 ≤ ε → (∀ x, ‖F x‖ ≤ ε * (1 + ‖x‖) ^ m) →
      ‖T.locVec d f F‖ ^ 2 ≤ ε ^ 2 * K := by
  let p : LV := ⟨d, f, fun x => (((1 + ‖x‖) ^ (m * 2) : ℝ) : ℂ), hf, growth_pow d (m * 2)⟩
  refine ⟨(‖⟪LV.one.vec T, p.vec T⟫_ℂ‖ + ‖⟪p.vec T, LV.one.vec T⟫_ℂ‖) / 2, by positivity, fun F ε hF hε hb => ?_⟩
  let u : LV := ⟨d, f, F, hf, hF⟩
  have h1 := (u.tendsto T u).norm
  have h2 := (((LV.one.tendsto T p).norm.add (p.tendsto T LV.one).norm).div_const 2).const_mul (ε ^ 2)
  have h3 : ‖⟪u.vec T, u.vec T⟫_ℂ‖ = ‖T.locVec d f F‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖((‖T.locVec d f F‖ : ℝ) : ℂ) ^ 2‖ = _
    rw [norm_pow, Complex.norm_real, norm_norm]
  rw [h3] at h1
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [eventually_R T] with k hk
  have := (S.bulk k).1
  have i1 := integrable_pair LV.one p S k hk
  have i2 := integrable_pair p LV.one S k hk
  have e1 : ∫ σ, (1 + ‖fun i => S.field k (f i) σ‖) ^ (m * 2) ∂(S.μ k) ≤ ‖∫ σ, star (LV.one.rval S k σ) * p.val S k σ ∂(S.μ k)‖ := by
    have : ∫ σ, star (LV.one.rval S k σ) * p.val S k σ ∂(S.μ k) =
        ((∫ σ, (1 + ‖fun i => S.field k (f i) σ‖) ^ (m * 2) ∂(S.μ k) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp [LV.rval, LV.val, LV.one, p]
    rw [this, Complex.norm_real]
    exact le_abs_self _
  have e2 : ∫ σ, (1 + ‖fun i => S.field k (fun x => f i (reflectTime x)) σ‖) ^ (m * 2) ∂(S.μ k) ≤
      ‖∫ σ, star (p.rval S k σ) * LV.one.val S k σ ∂(S.μ k)‖ := by
    have : ∫ σ, star (p.rval S k σ) * LV.one.val S k σ ∂(S.μ k) =
        ((∫ σ, (1 + ‖fun i => S.field k (fun x => f i (reflectTime x)) σ‖) ^ (m * 2) ∂(S.μ k) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [LV.rval, LV.val, LV.one, p, mul_one, Complex.star_def, Complex.conj_ofReal]
    rw [this, Complex.norm_real]
    exact le_abs_self _
  have j1 : Integrable (fun σ => (1 + ‖fun i => S.field k (f i) σ‖) ^ (m * 2)) (S.μ k) := by
    refine i1.norm.congr (ae_of_all _ fun σ => ?_)
    simp only [LV.rval, LV.val, LV.one, p, star_one, one_mul]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have j2 : Integrable (fun σ => (1 + ‖fun i => S.field k (fun x => f i (reflectTime x)) σ‖) ^ (m * 2)) (S.μ k) := by
    refine i2.norm.congr (ae_of_all _ fun σ => ?_)
    simp only [LV.rval, LV.val, LV.one, p, mul_one, norm_star]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖∫ σ, star (u.rval S k σ) * u.val S k σ ∂(S.μ k)‖
      ≤ ∫ σ, ‖star (u.rval S k σ) * u.val S k σ‖ ∂(S.μ k) := norm_integral_le_integral_norm _
    _ ≤ ∫ σ, ε ^ 2 * (((1 + ‖fun i => S.field k (f i) σ‖) ^ (m * 2) +
          (1 + ‖fun i => S.field k (fun x => f i (reflectTime x)) σ‖) ^ (m * 2)) / 2) ∂(S.μ k) := by
        refine integral_mono (integrable_pair u u S k hk).norm (((j1.add j2).div_const 2).const_mul _) fun σ => ?_
        simp only [norm_mul, norm_star, Pi.add_apply]
        have b1 := hb fun i => S.field k (f i) σ
        have b2 := hb fun i => S.field k (fun x => f i (reflectTime x)) σ
        change ‖u.rval S k σ‖ ≤ _ at b2
        change ‖u.val S k σ‖ ≤ _ at b1
        refine (mul_le_mul b2 b1 (norm_nonneg _) (by positivity)).trans ?_
        rw [pow_mul, pow_mul]
        generalize (1 + ‖fun i => S.field k (f i) σ‖) ^ m = x
        generalize (1 + ‖fun i => S.field k (fun x => f i (reflectTime x)) σ‖) ^ m = y
        nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (x - y))]
    _ = ε ^ 2 * ((∫ σ, (1 + ‖fun i => S.field k (f i) σ‖) ^ (m * 2) ∂(S.μ k) +
          ∫ σ, (1 + ‖fun i => S.field k (fun x => f i (reflectTime x)) σ‖) ^ (m * 2) ∂(S.μ k)) / 2) := by
        rw [integral_const_mul, integral_div, ← integral_add j1 j2]
    _ ≤ _ := by gcongr

/-- A function of polynomial growth is close to a bounded Lipschitz function in a weighted norm. -/
lemma exists_lipschitz {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : PolyGrowth F) : ∃ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ K : (Fin d → ℝ) → ℂ, (∃ M, ∀ x, ‖K x‖ ≤ M) ∧ (∃ L, LipschitzWith L K) ∧ ∀ x, ‖F x - K x‖ ≤ ε * (1 + ‖x‖) ^ m := by
  obtain ⟨hc, C, N, hb⟩ := hF
  refine ⟨N + 1, fun ε hε => ?_⟩
  set M : ℝ := 2 * |C| / ε + 1 with hM
  have hM0 : 0 < M := by positivity
  let χ : ContDiffBump (0 : Fin d → ℝ) := ⟨M, M + 1, hM0, by linarith⟩
  let F₁ : (Fin d → ℝ) → ℂ := fun x => (χ x : ℂ) * F x
  have hF₁c : Continuous F₁ := (Complex.continuous_ofReal.comp χ.continuous).mul hc
  have hF₁s : HasCompactSupport F₁ := by
    have h1 : HasCompactSupport fun x => (χ x : ℂ) := χ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
    exact h1.mul_right
  obtain ⟨g, hg1, hg2, hg3⟩ := hF₁c.exists_contDiff_approx ⊤ (ε := fun _ => ε / 2) (by fun_prop) (fun _ => half_pos hε)
  have hgs : HasCompactSupport g := hF₁s.mono' (hg3.trans subset_closure)
  refine ⟨g, ?_, ?_, fun x => ?_⟩
  · obtain ⟨B, hB⟩ := hg1.continuous.bounded_above_of_compact_support hgs
    exact ⟨B, hB⟩
  · exact ContDiff.lipschitzWith_of_hasCompactSupport hgs hg1 (by simp)
  · have hx1 : 1 ≤ (1 + ‖x‖) ^ (N + 1) := one_le_pow₀ (by linarith [norm_nonneg x])
    have h1 : ‖F₁ x - g x‖ ≤ ε / 2 := by
      have := hg2 x
      rw [dist_comm, dist_eq_norm] at this
      exact this.le
    have h2 : ‖F x - F₁ x‖ ≤ ε / 2 * (1 + ‖x‖) ^ (N + 1) := by
      have e : F x - F₁ x = ((1 - χ x : ℝ) : ℂ) * F x := by
        simp only [F₁]
        push_cast
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 χ.le_one)]
      by_cases hx : ‖x‖ ≤ M
      · have : χ x = 1 := χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
        rw [this, sub_self, zero_mul]
        positivity
      · have hx' := not_le.1 hx
        have h3 : |C| ≤ ε / 2 * (1 + ‖x‖) := by
          have h4 : 2 * |C| / ε ≤ 1 + ‖x‖ := by linarith
          rw [div_le_iff₀ hε] at h4
          linarith
        calc (1 - χ x) * ‖F x‖ ≤ 1 * ‖F x‖ := mul_le_mul_of_nonneg_right (by linarith [χ.nonneg (x := x)]) (norm_nonneg _)
          _ ≤ |C| * (1 + ‖x‖) ^ N := by
            rw [one_mul]
            exact (hb x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          _ ≤ ε / 2 * (1 + ‖x‖) * (1 + ‖x‖) ^ N := by gcongr
          _ = _ := by ring
    calc ‖F x - g x‖ ≤ ‖F x - F₁ x‖ + ‖F₁ x - g x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 * (1 + ‖x‖) ^ (N + 1) + ε / 2 * (1 + ‖x‖) ^ (N + 1) := by
        refine add_le_add h2 (h1.trans ?_)
        exact le_mul_of_one_le_right (half_pos hε).le hx1
      _ = _ := by ring

lemma growth_bdd {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) (hb : ∃ M, ∀ x, ‖F x‖ ≤ M) : PolyGrowth F := by
  obtain ⟨M, hM⟩ := hb
  exact ⟨hF, M, 0, fun x => by rw [pow_zero, mul_one]; exact hM x⟩

end local_vectors

end partD

end TraceclassAux

end IsingCompleteness
