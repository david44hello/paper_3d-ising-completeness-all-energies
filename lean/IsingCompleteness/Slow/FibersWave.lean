-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersScalar

/-!
# The vectors with the wave functions `G(p, M) e`
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T)

/-! ### The realization is a partial isometry -/

lemma inner_self_c {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : E) : ⟪e, e⟫_ℂ = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

lemma inner_toFun {x : T.H} (hx : ⟪T.vac, x⟫_ℂ = 0) (z : T.H) : ⟪X.toFun x, X.toFun z⟫_ℂ = ⟪x, z⟫_ℂ := by
  have hnorm : T.vac ≠ 0 := fun h => by have := T.vac_norm; rw [h, norm_zero] at this; exact zero_ne_one this
  -- the realization is isometric on the complement of the vacuum
  let K : Submodule ℂ T.H := (ℂ ∙ T.vac)ᗮ
  have hK : ∀ z, z ∈ K ↔ ⟪T.vac, z⟫_ℂ = 0 := fun z => Submodule.mem_orthogonal_singleton_iff_inner_right
  let W : K →ₗᵢ[ℂ] Lp X.h 2 (volume : Measure (ℝ × ℝ)) := ⟨(X.toFun.comp K.subtypeL).toLinearMap, fun z => X.isometry z ((hK z).1 z.2)⟩
  let z₀ := z - ⟪T.vac, z⟫_ℂ • T.vac
  have hv : ⟪T.vac, T.vac⟫_ℂ = 1 := by rw [inner_self_c, T.vac_norm]; simp
  have hz₀ : ⟪T.vac, z₀⟫_ℂ = 0 := by rw [inner_sub_right, inner_smul_right, hv, mul_one, sub_self]
  have h1 : X.toFun z = X.toFun z₀ := by simp [z₀, X.vac]
  have h2 : ⟪x, z⟫_ℂ = ⟪x, z₀⟫_ℂ := by
    have : ⟪x, T.vac⟫_ℂ = 0 := by rw [← inner_conj_symm, hx, map_zero]
    simp [z₀, inner_sub_right, inner_smul_right, this]
  rw [h1, h2]
  exact W.inner_map_map ⟨x, (hK x).2 hx⟩ ⟨z₀, (hK z₀).2 hz₀⟩

/-- The adjoint of the realization is its inverse on the complement of the vacuum. -/
lemma adjoint_spec (g : Lp X.h 2 (volume : Measure (ℝ × ℝ))) :
    ⟪T.vac, ContinuousLinearMap.adjoint X.toFun g⟫_ℂ = 0 ∧ X.toFun (ContinuousLinearMap.adjoint X.toFun g) = g := by
  obtain ⟨x, hx, rfl⟩ := X.onto g
  have h : ContinuousLinearMap.adjoint X.toFun (X.toFun x) = x := ext_inner_right ℂ fun z => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_toFun X hx]
  rw [h]; exact ⟨hx, rfl⟩

/-! ### Constant vectors on a part of the momentum space, and the functions of the mass -/

/-- A property that holds almost everywhere for all wave functions holds for all vectors at rest. -/
lemma rest_of_ae {A B : X.h →L[ℂ] X.h} (h : ∀ x, ⟪T.vac, x⟫_ℂ = 0 → ∀ᵐ p, A (X.toFun x p) = B (X.toFun x p)) (e : X.h) : A e = B e := by
  have hs : MeasurableSet (Metric.ball (0 : ℝ × ℝ) 1) := measurableSet_ball
  have hm : volume (Metric.ball (0 : ℝ × ℝ) 1) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨x, hx, hx'⟩ := X.onto (indicatorConstLp 2 hs hm e)
  have h1 := h x hx
  rw [hx'] at h1
  by_contra hne
  have h2 : ∀ᵐ p : ℝ × ℝ, p ∉ Metric.ball (0 : ℝ × ℝ) 1 := by
    filter_upwards [h1, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := e)] with p h3 h4 hp
    rw [h4, Set.indicator_of_mem hp] at h3
    exact hne h3
  have h3 : volume (Metric.ball (0 : ℝ × ℝ) 1) = 0 := by
    rw [ae_iff] at h2; simpa only [not_not, Set.setOf_mem_eq] using h2
  exact (Metric.measure_ball_pos volume (0 : ℝ × ℝ) one_pos).ne' h3

lemma pr_univ (e : X.h) : X.pr Set.univ e = e := by
  refine rest_of_ae X (A := X.pr Set.univ) (B := ContinuousLinearMap.id ℂ X.h) (fun x _ => ?_) e
  filter_upwards [X.mass Set.univ MeasurableSet.univ x] with p hp
  rw [← hp]
  have : {k : Vec3 | mass k ∈ Set.univ} = Set.univ := by simp
  rw [this, HR.E_univ]; rfl

/-- The spectral measure of the mass in the vector `e` at rest. -/
noncomputable def ms (e : X.h) : Measure ℝ := (X.fn_spec 0 measurable_const ⟨0, by simp⟩ e).choose

instance (e : X.h) : IsFiniteMeasure (ms X e) := (X.fn_spec 0 measurable_const ⟨0, by simp⟩ e).choose_spec.1

lemma ms_real (e : X.h) {B : Set ℝ} (hB : MeasurableSet B) : ((ms X e).real B : ℂ) = ⟪e, X.pr B e⟫_ℂ :=
  (X.fn_spec 0 measurable_const ⟨0, by simp⟩ e).choose_spec.2.1 B hB

lemma ms_unique (e : X.h) {μ : Measure ℝ} (h : IsFiniteMeasure μ) (h' : ∀ B, MeasurableSet B → (μ.real B : ℂ) = ⟪e, X.pr B e⟫_ℂ) : μ = ms X e := by
  refine Measure.ext fun B hB => ?_
  have h1 : (μ.real B : ℂ) = (ms X e).real B := by rw [h' B hB, ms_real X e hB]
  have h2 : μ.real B = (ms X e).real B := by exact_mod_cast h1
  exact (measureReal_eq_measureReal_iff).1 h2

/-- Bounded measurable functions of the mass. -/
def BddMeas (F : ℝ → ℂ) : Prop := Measurable F ∧ ∃ C : ℝ, ∀ m, ‖F m‖ ≤ C

lemma fn_inner {F : ℝ → ℂ} (hF : BddMeas F) (e : X.h) : ⟪e, X.fn F e⟫_ℂ = ∫ m, F m ∂(ms X e) := by
  obtain ⟨μ, h1, h2, h3, -⟩ := X.fn_spec F hF.1 hF.2 e
  rwa [ms_unique X e h1 h2] at h3

lemma fn_norm_sq {F : ℝ → ℂ} (hF : BddMeas F) (e : X.h) : ‖X.fn F e‖ ^ 2 = ∫ m, ‖F m‖ ^ 2 ∂(ms X e) := by
  obtain ⟨μ, h1, h2, -, h3⟩ := X.fn_spec F hF.1 hF.2 e
  rwa [ms_unique X e h1 h2] at h3

lemma ms_univ (e : X.h) : (ms X e).real Set.univ = ‖e‖ ^ 2 := by
  have h := ms_real X e MeasurableSet.univ
  rw [pr_univ, inner_self_c] at h
  exact_mod_cast h

lemma fn_norm_le {F : ℝ → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ m, ‖F m‖ ≤ C) (e : X.h) : ‖X.fn F e‖ ≤ C * ‖e‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
  rw [fn_norm_sq X ⟨hF, C, hC⟩, mul_pow, ← ms_univ X e, mul_comm]
  have h := integral_mono_of_nonneg (μ := ms X e) (f := fun m => ‖F m‖ ^ 2) (g := fun _ => C ^ 2) (Eventually.of_forall fun m => by positivity)
    (integrable_const _) (Eventually.of_forall fun m => pow_le_pow_left₀ (norm_nonneg _) (hC m) 2)
  simpa [integral_const, mul_comm] using h

lemma clm_ext {A B : X.h →L[ℂ] X.h} (h : ∀ e, ⟪e, A e⟫_ℂ = ⟪e, B e⟫_ℂ) : A = B := by
  have h1 : A.toLinearMap = B.toLinearMap := (ext_inner_map _ _).1 fun x => by
    have := congrArg (starRingEnd ℂ) (h x)
    rwa [inner_conj_symm, inner_conj_symm] at this
  ext e; exact congrArg (fun L : X.h →ₗ[ℂ] X.h => L e) h1

lemma BddMeas.integrable {F : ℝ → ℂ} (hF : BddMeas F) (e : X.h) : Integrable F (ms X e) :=
  (integrable_const hF.2.choose).mono' hF.1.aestronglyMeasurable (Eventually.of_forall hF.2.choose_spec)

lemma BddMeas.add {F G : ℝ → ℂ} (hF : BddMeas F) (hG : BddMeas G) : BddMeas fun m => F m + G m :=
  ⟨hF.1.add hG.1, hF.2.choose + hG.2.choose, fun m => (norm_add_le _ _).trans (add_le_add (hF.2.choose_spec m) (hG.2.choose_spec m))⟩

lemma BddMeas.smul {F : ℝ → ℂ} (c : ℂ) (hF : BddMeas F) : BddMeas fun m => c * F m :=
  ⟨hF.1.const_mul c, ‖c‖ * hF.2.choose, fun m => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hF.2.choose_spec m) (norm_nonneg _)⟩

lemma fn_add {F G : ℝ → ℂ} (hF : BddMeas F) (hG : BddMeas G) : X.fn (fun m => F m + G m) = X.fn F + X.fn G := clm_ext X fun e => by
  rw [fn_inner X (hF.add hG), _root_.add_apply, inner_add_right, fn_inner X hF, fn_inner X hG, integral_add (hF.integrable X e) (hG.integrable X e)]

lemma fn_smul {F : ℝ → ℂ} (c : ℂ) (hF : BddMeas F) : X.fn (fun m => c * F m) = c • X.fn F := clm_ext X fun e => by
  rw [fn_inner X (hF.smul c), _root_.smul_apply, inner_smul_right, fn_inner X hF, integral_const_mul]

lemma BddMeas.sub {F G : ℝ → ℂ} (hF : BddMeas F) (hG : BddMeas G) : BddMeas fun m => F m - G m := by
  simpa [sub_eq_add_neg] using hF.add (hG.smul (-1))

lemma fn_sub {F G : ℝ → ℂ} (hF : BddMeas F) (hG : BddMeas G) : X.fn (fun m => F m - G m) = X.fn F - X.fn G := by
  have h := fn_add X hF (hG.smul (-1))
  rw [fn_smul X _ hG] at h
  simpa [sub_eq_add_neg] using h

/-- Real functions of the mass are symmetric. -/
lemma fn_symm {F : ℝ → ℂ} (hF : BddMeas F) (hr : ∀ m, (starRingEnd ℂ) (F m) = F m) (e e' : X.h) : ⟪X.fn F e, e'⟫_ℂ = ⟪e, X.fn F e'⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (X.fn F) = X.fn F := clm_ext X fun e => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, fn_inner X hF, ← integral_conj]
    simp [hr]
  rw [← ContinuousLinearMap.adjoint_inner_right, h]

/-- A function that is one on the masses of the vector `e` does not change it. -/
lemma fn_eq_self {F : ℝ → ℂ} (hF : BddMeas F) {B : Set ℝ} (hB : MeasurableSet B) (h1 : ∀ m ∈ B, F m = 1) {e : X.h} (he : X.pr B e = e) : X.fn F e = e := by
  have hu : ⟪e, X.pr Bᶜ e⟫_ℂ = 0 := by
    have h2 := ms_real X e hB
    rw [he, inner_self_c] at h2
    have h3 : (ms X e).real B = ‖e‖ ^ 2 := by exact_mod_cast h2
    have h4 := measureReal_add_measureReal_compl (μ := ms X e) hB
    rw [h3, ms_univ X e] at h4
    rw [← ms_real X e hB.compl]
    have : (ms X e).real Bᶜ = 0 := by linarith
    simp [this]
  have h0 : ms X e Bᶜ = 0 := by
    have h2 := ms_real X e hB.compl
    rw [hu] at h2
    exact (measureReal_eq_zero_iff).1 (by exact_mod_cast h2)
  have hae : ∀ᵐ m ∂(ms X e), F m = 1 := by
    have : ∀ᵐ m ∂(ms X e), m ∈ B := by rw [ae_iff]; exact h0
    filter_upwards [this] with m hm using h1 m hm
  have hone : BddMeas fun _ => (1 : ℂ) := ⟨measurable_const, 1, by simp⟩
  have hid : X.fn (fun _ => (1 : ℂ)) = ContinuousLinearMap.id ℂ X.h := clm_ext X fun e => by
    rw [fn_inner X hone, ContinuousLinearMap.id_apply, inner_self_c, ← ms_univ X e]; simp
  have h5 : ‖X.fn (fun m => F m - 1) e‖ ^ 2 = 0 := by
    rw [fn_norm_sq X (hF.sub hone)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with m hm; simp [hm]
  have h6 : X.fn (fun m => F m - 1) e = 0 := by simpa using h5
  rw [fn_sub X hF hone, hid] at h6
  exact sub_eq_zero.1 (by simpa using h6)

/-! ### The vectors `J G e` -/

/-- The wave function `p ↦ G(p, M) e`. -/
noncomputable def wv (G : (ℝ × ℝ) × ℝ → ℂ) (e : X.h) (p : ℝ × ℝ) : X.h := X.fn (fun m => G (p, m)) e

/-- The vector orthogonal to the vacuum with the wave function `G(p, M) e`. -/
noncomputable def J (G : (ℝ × ℝ) × ℝ → ℂ) (e : X.h) : T.H := by
  classical exact ContinuousLinearMap.adjoint X.toFun (if h : MemLp (wv X G e) 2 (volume : Measure (ℝ × ℝ)) then h.toLp _ else 0)

variable {G G' : (ℝ × ℝ) × ℝ → ℂ}

lemma slice (hG : IsMomTest G) (p : ℝ × ℝ) : BddMeas fun m => G (p, m) := by
  obtain ⟨C, hC⟩ := hG.compact.exists_bound_of_continuous hG.smooth.continuous
  exact ⟨(hG.smooth.continuous.comp (by fun_prop : Continuous fun m : ℝ => (p, m))).measurable, C, fun m => hC _⟩

lemma wv_continuous (hG : IsMomTest G) (e : X.h) : Continuous (wv X G e) := by
  have hu := hG.compact.uniformContinuous_of_continuous hG.smooth.continuous
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu (ε / (2 * (‖e‖ + 1))) (by positivity)
  refine ⟨δ, hδ, fun p' hp' => ?_⟩
  have h1 : wv X G e p' - wv X G e p = X.fn (fun m => G (p', m) - G (p, m)) e := by
    rw [fn_sub X (slice hG p') (slice hG p)]; rfl
  rw [dist_eq_norm, h1]
  have h2 := fn_norm_le X ((slice hG p').sub (slice hG p)).1 (C := ε / (2 * (‖e‖ + 1))) (fun m => by
    rw [← dist_eq_norm]; exact (h (by simpa [Prod.dist_eq] using hp')).le) e
  refine h2.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg e]

lemma wv_zero {p : ℝ × ℝ} (h : ∀ m, G (p, m) = 0) (e : X.h) : wv X G e p = 0 := by
  have h1 := fn_norm_le X (F := fun m => G (p, m)) (by simp [h]) (C := 0) (by simp [h]) e
  simpa [wv] using h1

lemma wv_compact (hG : IsMomTest G) (e : X.h) : HasCompactSupport (wv X G e) := by
  refine HasCompactSupport.intro (hG.compact.isCompact.image continuous_fst) fun p hp => wv_zero X (fun m => ?_) e
  exact image_eq_zero_of_notMem_tsupport fun h => hp ⟨(p, m), h, rfl⟩

lemma wv_memLp (hG : IsMomTest G) (e : X.h) : MemLp (wv X G e) 2 (volume : Measure (ℝ × ℝ)) :=
  (wv_continuous X hG e).memLp_of_hasCompactSupport (wv_compact X hG e)

lemma J_vac (G : (ℝ × ℝ) × ℝ → ℂ) (e : X.h) : ⟪T.vac, J X G e⟫_ℂ = 0 := (adjoint_spec X _).1

lemma toFun_J (hG : IsMomTest G) (e : X.h) : ∀ᵐ p, X.toFun (J X G e) p = X.fn (fun m => G (p, m)) e := by
  unfold J
  rw [(adjoint_spec X _).2, dif_pos (wv_memLp X hG e)]
  exact (wv_memLp X hG e).coeFn_toLp

lemma J_inner (hG : IsMomTest G) (e : X.h) (z : T.H) : ⟪J X G e, z⟫_ℂ = ∫ p, ⟪X.fn (fun m => G (p, m)) e, X.toFun z p⟫_ℂ := by
  rw [← inner_toFun X (J_vac X G e), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toFun_J X hG e] with p hp
  rw [hp]

lemma J_unique (hG : IsMomTest G) (e : X.h) {x : T.H} (hx : ⟪T.vac, x⟫_ℂ = 0) (h : ∀ᵐ p, X.toFun x p = X.fn (fun m => G (p, m)) e) : x = J X G e := by
  have h1 : X.toFun x = X.toFun (J X G e) := Lp.ext (by filter_upwards [h, toFun_J X hG e] with p h1 h2; rw [h1, h2])
  have h2 : ⟪T.vac, x - J X G e⟫_ℂ = 0 := by rw [inner_sub_right, hx, J_vac, sub_zero]
  have h3 := X.isometry _ h2
  rw [map_sub, h1, sub_self, norm_zero] at h3
  exact sub_eq_zero.1 (norm_eq_zero.1 h3.symm)

lemma J_sub_fun (hG : IsMomTest G) (hG' : IsMomTest G') (h : IsMomTest fun q => G q - G' q) (e : X.h) : J X (fun q => G q - G' q) e = J X G e - J X G' e := by
  refine (J_unique X h e (by rw [inner_sub_right, J_vac, J_vac, sub_zero]) ?_).symm
  rw [map_sub]
  filter_upwards [toFun_J X hG e, toFun_J X hG' e, Lp.coeFn_sub (X.toFun (J X G e)) (X.toFun (J X G' e))] with p h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2, fn_sub X (slice hG p) (slice hG' p)]; rfl

lemma J_add_fun (hG : IsMomTest G) (hG' : IsMomTest G') (e : X.h) : J X (fun q => G q + G' q) e = J X G e + J X G' e := by
  refine (J_unique X (hG.add hG') e (by rw [inner_add_right, J_vac, J_vac, add_zero]) ?_).symm
  rw [map_add]
  filter_upwards [toFun_J X hG e, toFun_J X hG' e, Lp.coeFn_add (X.toFun (J X G e)) (X.toFun (J X G' e))] with p h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2, fn_add X (slice hG p) (slice hG' p)]; rfl

lemma J_add_vec (hG : IsMomTest G) (e e' : X.h) : J X G (e + e') = J X G e + J X G e' := by
  refine (J_unique X hG _ (by rw [inner_add_right, J_vac, J_vac, add_zero]) ?_).symm
  rw [map_add]
  filter_upwards [toFun_J X hG e, toFun_J X hG e', Lp.coeFn_add (X.toFun (J X G e)) (X.toFun (J X G e'))] with p h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2, map_add]

lemma J_smul_vec (hG : IsMomTest G) (c : ℂ) (e : X.h) : J X G (c • e) = c • J X G e := by
  refine (J_unique X hG _ (by rw [inner_smul_right, J_vac, mul_zero]) ?_).symm
  rw [map_smul]
  filter_upwards [toFun_J X hG e, Lp.coeFn_smul c (X.toFun (J X G e))] with p h1 h3
  rw [h3, Pi.smul_apply, h1, map_smul]

lemma J_norm_le (hG : IsMomTest G) {b : ℝ × ℝ → ℝ} (hb : Integrable fun p => b p ^ 2) (h : ∀ q, ‖G q‖ ≤ b q.1) (e : X.h) :
    ‖J X G e‖ ≤ Real.sqrt (∫ p, b p ^ 2) * ‖e‖ := by
  rw [← X.isometry _ (J_vac X G e)]
  refine le_of_sq_le_sq (a := ‖X.toFun (J X G e)‖) ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun p => by positivity), ← integral_mul_const]
  have h1 : ‖X.toFun (J X G e)‖ ^ 2 = ∫ p, ‖X.toFun (J X G e) p‖ ^ 2 := by
    have := L2.inner_def (𝕜 := ℂ) (X.toFun (J X G e)) (X.toFun (J X G e))
    rw [inner_self_c] at this
    have h2 : (∫ p, ⟪X.toFun (J X G e) p, X.toFun (J X G e) p⟫_ℂ) = ((∫ p, ‖X.toFun (J X G e) p‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; exact integral_congr_ae (Eventually.of_forall fun p => inner_self_c _)
    rw [h2] at this; exact_mod_cast this
  rw [h1]
  refine integral_mono_of_nonneg (Eventually.of_forall fun p => by positivity) (hb.mul_const _) ?_
  filter_upwards [toFun_J X hG e] with p hp
  rw [hp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (fn_norm_le X (slice hG p).1 (fun m => h (p, m)) e) 2

/-- `e ↦ J G e` as a bounded operator. -/
noncomputable def JL (hG : IsMomTest G) : X.h →L[ℂ] T.H :=
  LinearMap.mkContinuousOfExistsBound ⟨⟨J X G, J_add_vec X hG⟩, J_smul_vec X hG⟩ (by
    have hb : ∃ b : ℝ × ℝ → ℝ, (Integrable fun p => b p ^ 2) ∧ ∀ q, ‖G q‖ ≤ b q.1 := by
      obtain ⟨C, hC⟩ := hG.compact.exists_bound_of_continuous hG.smooth.continuous
      have hK := hG.compact.isCompact.image continuous_fst
      refine ⟨(Prod.fst '' tsupport G).indicator fun _ => C, ?_, fun q => ?_⟩
      · have : (fun p => (Prod.fst '' tsupport G).indicator (fun _ => C) p ^ 2) = (Prod.fst '' tsupport G).indicator fun _ => C ^ 2 := by
          funext p; by_cases hp : p ∈ Prod.fst '' tsupport G
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; simp
        rw [this]
        exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
      · by_cases hq : q ∈ tsupport G
        · have hq' : q.1 ∈ Prod.fst '' tsupport G := ⟨q, hq, rfl⟩
          rw [Set.indicator_of_mem hq']; exact hC q
        · rw [image_eq_zero_of_notMem_tsupport hq, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (norm_nonneg _).trans (hC q)) _
    obtain ⟨b, h1, h2⟩ := hb
    exact ⟨_, fun e => J_norm_le X hG h1 h2 e⟩)

lemma JL_apply (hG : IsMomTest G) (e : X.h) : JL X hG e = J X G e := rfl

/-! ### Boosts -/

/-- `C'` is the derivative of the boosts in the direction `j` on the vectors `C f`. -/
def IsBoostDer {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (j : Fin 2) (C C' : K →L[ℂ] T.H) : Prop :=
  ∀ f, HasDerivAt (fun η => T.boost j η (C f)) (C' f) 0

lemma gen_pair {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {j : Fin 2} {C C' : K →L[ℂ] T.H} (hC : IsBoostDer j C C') (hG : IsMomTest G) {n : ℤ} {e : X.h}
    (he : e ∈ X.spin n) (f : K) : ⟪J X (boostGen j n G) e, C f⟫_ℂ = -⟪J X G e, C' f⟫_ℂ := by
  have h1 := X.boost_gen j n e he G hG (J X G e) (J X (boostGen j n G) e) (J_vac X _ e) (J_vac X _ e) (toFun_J X hG e) (toFun_J X (hG.gen j n) e)
  have h2 := h1.inner ℂ (hC f)
  have h3 : (fun η => ⟪T.boost j η (J X G e), T.boost j η (C f)⟫_ℂ) = fun _ => ⟪J X G e, C f⟫_ℂ := by
    funext η; exact HR.boost_inner T j η _ _
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const (0 : ℝ) _)
  rw [T.boost_zero] at h4
  exact eq_neg_of_add_eq_zero_right h4

end

end IsingCompleteness.Fib
