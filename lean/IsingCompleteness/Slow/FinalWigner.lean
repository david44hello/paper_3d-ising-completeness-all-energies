-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Statements
public import IsingCompleteness.Slow.FinalErgodic
public import IsingCompleteness.Defs.Challenge

/-!
# The fibers of the evolution in Wigner's realization

Only the fields `toFun`, `isometry`, `vac`, `onto`, `pr`, `mass`, `phase`, `phase_spec` and `U` of `Wigner` are used. The phases form a unitary
representation in every fiber, they are norm continuous in the momentum, and they commute with the projections of the mass. For a compact operator `C` in the
fiber the means of `⟨F W^j x, C F W^j x⟩` over the times `j` are small, where `F` is the projection to all masses except finitely many masses of particles.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Forms -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem form_ext {A B : H →L[ℂ] H} (h : ∀ e, ⟪e, A e⟫_ℂ = ⟪e, B e⟫_ℂ) : A = B := by
  have h1 : A.toLinearMap = B.toLinearMap := (ext_inner_map _ _).1 fun x => by
    have := congrArg (starRingEnd ℂ) (h x)
    rwa [inner_conj_symm, inner_conj_symm] at this
  ext e; exact congrArg (fun L : H →ₗ[ℂ] H => L e) h1

theorem inner_self_cast (e : H) : ⟪e, e⟫_ℂ = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- The norm of an operator is bounded by twice the bound of its quadratic form. -/
theorem norm_le_of_form {D : H →L[ℂ] H} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ φ, ‖⟪φ, D φ⟫_ℂ‖ ≤ c * ‖φ‖ ^ 2) : ‖D‖ ≤ 2 * c := by
  have hc' : ∀ φ, ‖⟪D φ, φ⟫_ℂ‖ ≤ c * ‖φ‖ ^ 2 := fun φ => by rw [norm_inner_symm]; exact hc φ
  have key : ∀ x y : H, ‖⟪D x, y⟫_ℂ‖ ≤ c * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have h := inner_map_polarization' D.toLinearMap x y
    simp only [ContinuousLinearMap.coe_coe] at h
    have p1 := parallelogram_law_with_norm ℂ x y
    have p2 := parallelogram_law_with_norm ℂ x (Complex.I • y)
    have p3 : ‖Complex.I • y‖ = ‖y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [p3] at p2
    rw [h, norm_div]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4, div_le_iff₀ (by norm_num)]
    calc _ ≤ ‖⟪D (x + y), x + y⟫_ℂ‖ + ‖⟪D (x - y), x - y⟫_ℂ‖ + ‖Complex.I * ⟪D (x + Complex.I • y), x + Complex.I • y⟫_ℂ‖ +
          ‖Complex.I * ⟪D (x - Complex.I • y), x - Complex.I • y⟫_ℂ‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ c * ‖x + y‖ ^ 2 + c * ‖x - y‖ ^ 2 + c * ‖x + Complex.I • y‖ ^ 2 + c * ‖x - Complex.I • y‖ ^ 2 := by
          simp only [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (add_le_add (add_le_add (hc' _) (hc' _)) (hc' _)) (hc' _)
      _ = c * (‖x‖ ^ 2 + ‖y‖ ^ 2) * 4 := by nlinarith [p1, p2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne (D x) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hD : 0 < ‖D x‖ := norm_pos_iff.2 h0
  have h := key x (((‖x‖ / ‖D x‖ : ℝ) : ℂ) • D x)
  rw [inner_smul_right, inner_self_cast, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  have e1 : ‖x‖ / ‖D x‖ * ‖D x‖ ^ 2 = ‖x‖ * ‖D x‖ := by field_simp
  have e2 : ‖x‖ / ‖D x‖ * ‖D x‖ = ‖x‖ := by field_simp
  rw [e1, e2] at h
  have : ‖x‖ * ‖D x‖ ≤ ‖x‖ * (2 * c * ‖x‖) := by nlinarith
  exact le_of_mul_le_mul_left this hx'

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T)

/-! ### The projections of the mass at rest -/

/-- Constant wave functions on a ball. -/
theorem exists_const (r : ℝ) (e : X.h) : ∃ x, ⟪T.vac, x⟫_ℂ = 0 ∧ ∀ᵐ p ∂(volume.restrict (Metric.ball (0 : ℝ × ℝ) r)), X.toFun x p = e := by
  have hs : MeasurableSet (Metric.ball (0 : ℝ × ℝ) r) := measurableSet_ball
  have hm : volume (Metric.ball (0 : ℝ × ℝ) r) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨x, hx, hx'⟩ := X.onto (indicatorConstLp 2 hs hm e)
  refine ⟨x, hx, (ae_restrict_iff' hs).2 ?_⟩
  rw [hx']
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := e)] with p h4 hp
  rw [h4, Set.indicator_of_mem hp]

/-- Two operators at rest that agree almost everywhere on all wave functions are equal. -/
theorem rest_ext {A B : X.h →L[ℂ] X.h} (h : ∀ x, ⟪T.vac, x⟫_ℂ = 0 → ∀ᵐ p, A (X.toFun x p) = B (X.toFun x p)) (e : X.h) : A e = B e := by
  obtain ⟨x, hx, hx'⟩ := exists_const X 1 e
  have h1 : ∀ᵐ p ∂(volume.restrict (Metric.ball (0 : ℝ × ℝ) 1)), A e = B e := by
    filter_upwards [hx', ae_restrict_of_ae (h x hx)] with p h2 h3
    rwa [h2] at h3
  have h2 : volume.restrict (Metric.ball (0 : ℝ × ℝ) 1) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]; exact (Metric.measure_ball_pos volume (0 : ℝ × ℝ) one_pos).ne'
  haveI : (ae (volume.restrict (Metric.ball (0 : ℝ × ℝ) 1))).NeBot := ae_neBot.2 h2
  exact h1.exists.choose_spec

theorem measurable_mass {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet {k : Vec3 | mass k ∈ B} := HR.continuous_mass.measurable hB

theorem pr_inter {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (e : X.h) : X.pr (A ∩ B) e = X.pr A (X.pr B e) := by
  refine rest_ext X (A := X.pr (A ∩ B)) (B := (X.pr A).comp (X.pr B)) (fun x _ => ?_) e
  filter_upwards [X.mass (A ∩ B) (hA.inter hB) x, X.mass A hA (T.E {k | mass k ∈ B} x), X.mass B hB x] with p h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ← h1, ← h3, ← h2]
  have : {k : Vec3 | mass k ∈ A ∩ B} = {k | mass k ∈ A} ∩ {k | mass k ∈ B} := rfl
  rw [this, T.E_inter _ _ (measurable_mass hA) (measurable_mass hB)]

theorem pr_univ (e : X.h) : X.pr Set.univ e = e := by
  refine rest_ext X (A := X.pr Set.univ) (B := ContinuousLinearMap.id ℂ X.h) (fun x _ => ?_) e
  filter_upwards [X.mass Set.univ MeasurableSet.univ x] with p hp
  rw [← hp]
  have : {k : Vec3 | mass k ∈ Set.univ} = Set.univ := by simp
  rw [this, HR.E_univ]; rfl

/-- The spectral measure of the mass in a vector at rest. -/
noncomputable def nu (e : X.h) : Measure ℝ := (X.phase_spec 0 0 e).choose

instance nu_finite (e : X.h) : IsFiniteMeasure (nu X e) := (X.phase_spec 0 0 e).choose_spec.1

theorem nu_real (e : X.h) {B : Set ℝ} (hB : MeasurableSet B) : ((nu X e).real B : ℂ) = ⟪e, X.pr B e⟫_ℂ :=
  (X.phase_spec 0 0 e).choose_spec.2.1 B hB

theorem nu_unique (e : X.h) {μ : Measure ℝ} (h : IsFiniteMeasure μ) (h' : ∀ B, MeasurableSet B → (μ.real B : ℂ) = ⟪e, X.pr B e⟫_ℂ) : μ = nu X e := by
  refine Measure.ext fun B hB => ?_
  have h1 : (μ.real B : ℂ) = (nu X e).real B := by rw [h' B hB, nu_real X e hB]
  have h2 : μ.real B = (nu X e).real B := by exact_mod_cast h1
  exact (measureReal_eq_measureReal_iff).1 h2

theorem pr_symm {B : Set ℝ} (hB : MeasurableSet B) (e e' : X.h) : ⟪X.pr B e, e'⟫_ℂ = ⟪e, X.pr B e'⟫_ℂ := by
  have h : (X.pr B).toLinearMap.IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro v
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_conj_symm, ← nu_real X v hB, ← inner_conj_symm (X.pr B v) v, ← nu_real X v hB, Complex.conj_ofReal]
  exact h e e'

theorem norm_pr_sq {B : Set ℝ} (hB : MeasurableSet B) (e : X.h) : ‖X.pr B e‖ ^ 2 = (nu X e).real B := by
  have h : ((‖X.pr B e‖ ^ 2 : ℝ) : ℂ) = ((nu X e).real B : ℂ) := by
    rw [← inner_self_cast, pr_symm X hB, ← pr_inter X hB hB, Set.inter_self, ← nu_real X e hB]
  exact_mod_cast h

theorem nu_univ (e : X.h) : (nu X e).real Set.univ = ‖e‖ ^ 2 := by rw [← norm_pr_sq X MeasurableSet.univ, pr_univ]

theorem norm_pr_le {B : Set ℝ} (hB : MeasurableSet B) (e : X.h) : ‖X.pr B e‖ ≤ ‖e‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _) |> fun h => h
  rw [norm_pr_sq X hB, ← nu_univ]
  exact measureReal_mono (Set.subset_univ _)

theorem pr_add {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : Disjoint A B) (e : X.h) : X.pr (A ∪ B) e = X.pr A e + X.pr B e := by
  have : X.pr (A ∪ B) = X.pr A + X.pr B := form_ext fun e => by
    rw [ContinuousLinearMap.add_apply, inner_add_right, ← nu_real X e (hA.union hB), ← nu_real X e hA, ← nu_real X e hB, measureReal_union h hB]
    push_cast; rfl
  rw [this]; rfl

theorem nu_pr {B : Set ℝ} (hB : MeasurableSet B) (e : X.h) : nu X (X.pr B e) = (nu X e).restrict B := by
  refine (nu_unique X _ inferInstance fun A hA => ?_).symm
  rw [measureReal_restrict_apply hA, nu_real X e (hA.inter hB), pr_symm X hB, ← pr_inter X hA hB, ← pr_inter X hB (hA.inter hB)]
  congr 3
  ext x; simp only [Set.mem_inter_iff]; tauto

/-! ### The phases -/

/-- The phase of the translation `a` at the momentum `p` and the mass `m`. -/
noncomputable def tht (a : Vec3) (p : ℝ × ℝ) (m : ℝ) : ℝ := omega m p * a.2.2 - p.1 * a.1 - p.2 * a.2.1

theorem omega_continuous (p : ℝ × ℝ) : Continuous fun m => omega m p := by unfold omega; fun_prop

theorem tht_measurable (a : Vec3) (p : ℝ × ℝ) : Measurable (tht a p) :=
  ((((omega_continuous p).mul continuous_const).sub continuous_const).sub continuous_const).measurable

theorem ee_tht_integrable (a : Vec3) (p : ℝ × ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun m => ee (tht a p m)) μ :=
  (integrable_const (1 : ℝ)).mono' (ee_continuous.measurable.comp (tht_measurable a p)).aestronglyMeasurable (Eventually.of_forall fun _ => (ee_norm _).le)

theorem phase_form (a : Vec3) (p : ℝ × ℝ) (e : X.h) : ⟪e, X.phase a p e⟫_ℂ = ∫ m, ee (tht a p m) ∂(nu X e) := by
  obtain ⟨μ, h1, h2, h3⟩ := X.phase_spec a p e
  rw [← nu_unique X e h1 h2]; exact h3

theorem phase_zero (p : ℝ × ℝ) : X.phase 0 p = ContinuousLinearMap.id ℂ X.h := form_ext fun e => by
  have : ∀ m, ee (tht 0 p m) = 1 := fun m => by simp [tht, ee]
  rw [phase_form, integral_congr_ae (Eventually.of_forall this), integral_const, nu_univ, ContinuousLinearMap.id_apply, inner_self_cast]
  simp

theorem phase_adj (a : Vec3) (p : ℝ × ℝ) (e e' : X.h) : ⟪X.phase a p e, e'⟫_ℂ = ⟪e, X.phase (-a) p e'⟫_ℂ := by
  have : ContinuousLinearMap.adjoint (X.phase a p) = X.phase (-a) p := form_ext fun e => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, phase_form, phase_form, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun m => ?_)
    simp only [ee_neg]
    congr 1; simp only [tht, Prod.snd_neg, Prod.fst_neg]; ring
  rw [← this, ContinuousLinearMap.adjoint_inner_right]

theorem omega_lip (m : ℝ) (p q : ℝ × ℝ) : |omega m p - omega m q| ≤ 2 * ‖p - q‖ := by
  have key : ∀ p q : ℝ × ℝ, omega m p ≤ omega m q + (|p.1 - q.1| + |p.2 - q.2|) := by
    intro p q
    unfold omega
    have hB : 0 ≤ m ^ 2 + q.1 ^ 2 + q.2 ^ 2 := by positivity
    have hs := Real.sq_sqrt hB
    have h0 := Real.sqrt_nonneg (m ^ 2 + q.1 ^ 2 + q.2 ^ 2)
    set s := Real.sqrt (m ^ 2 + q.1 ^ 2 + q.2 ^ 2)
    have h1 : |q.1| ≤ s := abs_le_of_sq_le_sq (by nlinarith) h0
    have h2 : |q.2| ≤ s := abs_le_of_sq_le_sq (by nlinarith) h0
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : p.1 ^ 2 ≤ q.1 ^ 2 + 2 * (s * |p.1 - q.1|) + |p.1 - q.1| ^ 2 := by
      have : q.1 * (p.1 - q.1) ≤ s * |p.1 - q.1| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      rw [sq_abs]; nlinarith
    have e2 : p.2 ^ 2 ≤ q.2 ^ 2 + 2 * (s * |p.2 - q.2|) + |p.2 - q.2| ^ 2 := by
      have : q.2 * (p.2 - q.2) ≤ s * |p.2 - q.2| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      rw [sq_abs]; nlinarith
    nlinarith [mul_nonneg (abs_nonneg (p.1 - q.1)) (abs_nonneg (p.2 - q.2))]
  have h1 : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
  have h2 : |p.2 - q.2| ≤ ‖p - q‖ := norm_snd_le (p - q)
  have a := key p q
  have b := key q p
  rw [abs_sub_comm q.1, abs_sub_comm q.2] at b
  rw [abs_le]; constructor <;> linarith

theorem tht_lip (a : Vec3) (m : ℝ) (p q : ℝ × ℝ) : |tht a p m - tht a q m| ≤ 4 * ‖a‖ * ‖p - q‖ := by
  have h1 : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
  have h2 : |p.2 - q.2| ≤ ‖p - q‖ := norm_snd_le (p - q)
  have a1 : |a.1| ≤ ‖a‖ := norm_fst_le a
  have a2 : |a.2.1| ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
  have a3 : |a.2.2| ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have e : tht a p m - tht a q m = (omega m p - omega m q) * a.2.2 - (p.1 - q.1) * a.1 - (p.2 - q.2) * a.2.1 := by unfold tht; ring
  have b0 := norm_nonneg (p - q)
  calc |tht a p m - tht a q m| ≤ |omega m p - omega m q| * |a.2.2| + |p.1 - q.1| * |a.1| + |p.2 - q.2| * |a.2.1| := by
        rw [e, ← abs_mul, ← abs_mul, ← abs_mul]
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * ‖p - q‖ * ‖a‖ + ‖p - q‖ * ‖a‖ + ‖p - q‖ * ‖a‖ := by
        have := omega_lip m p q
        gcongr
    _ = _ := by ring

theorem phase_lip (a : Vec3) (p q : ℝ × ℝ) : ‖X.phase a p - X.phase a q‖ ≤ 2 * (4 * ‖a‖ * ‖p - q‖) := by
  refine norm_le_of_form (by positivity) fun e => ?_
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, phase_form, phase_form, ← integral_sub (ee_tht_integrable _ _ _) (ee_tht_integrable _ _ _)]
  have h := norm_integral_le_of_norm_le_const (μ := nu X e) (f := fun m => ee (tht a p m) - ee (tht a q m)) (C := 4 * ‖a‖ * ‖p - q‖)
    (Eventually.of_forall fun m => (ee_sub_le _ _).trans (tht_lip a m p q))
  rwa [nu_univ] at h

theorem phase_continuous (a : Vec3) : Continuous (X.phase a) := by
  refine (LipschitzWith.of_dist_le' (K := 2 * (4 * ‖a‖)) fun p q => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact (phase_lip X a p q).trans (le_of_eq (by ring))

/-- A property of continuous functions that holds almost everywhere for wave functions holds in every fiber. -/
theorem fiber_ext {A B : ℝ × ℝ → X.h →L[ℂ] X.h} (hA : Continuous A) (hB : Continuous B) (h : ∀ x, ⟪T.vac, x⟫_ℂ = 0 → ∀ᵐ p, A p (X.toFun x p) = B p (X.toFun x p)) (p : ℝ × ℝ) : A p = B p := by
  ext e
  obtain ⟨x, hx, hx'⟩ := exists_const X (‖p‖ + 1) e
  have h1 : (fun p => A p e) =ᵐ[volume.restrict (Metric.ball (0 : ℝ × ℝ) (‖p‖ + 1))] fun p => B p e := by
    filter_upwards [hx', ae_restrict_of_ae (h x hx)] with q h2 h3
    rwa [h2] at h3
  exact Measure.eqOn_open_of_ae_eq h1 Metric.isOpen_ball (hA.clm_apply continuous_const).continuousOn (hB.clm_apply continuous_const).continuousOn
    (by simp : p ∈ Metric.ball (0 : ℝ × ℝ) (‖p‖ + 1))

theorem phase_add (a b : Vec3) (p : ℝ × ℝ) : X.phase (a + b) p = (X.phase a p).comp (X.phase b p) := by
  refine fiber_ext X (phase_continuous X (a + b)) ((phase_continuous X a).clm_comp (phase_continuous X b)) (fun x _ => ?_) p
  filter_upwards [X.U (a + b) x, X.U a (T.U b x), X.U b x] with q h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ← h1, ← h3, ← h2, T.U_add]

theorem phase_norm (a : Vec3) (p : ℝ × ℝ) (e : X.h) : ‖X.phase a p e‖ = ‖e‖ := by
  have h : ((‖X.phase a p e‖ ^ 2 : ℝ) : ℂ) = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self_cast, phase_adj, ← ContinuousLinearMap.comp_apply, ← phase_add, neg_add_cancel, phase_zero, ContinuousLinearMap.id_apply, inner_self_cast]
  have h2 : ‖X.phase a p e‖ ^ 2 = ‖e‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem phase_pr (a : Vec3) (p : ℝ × ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : X.h) : X.pr B (X.phase a p e) = X.phase a p (X.pr B e) := by
  have h := fiber_ext X (A := fun p => (X.pr B).comp (X.phase a p)) (B := fun p => (X.phase a p).comp (X.pr B))
    (continuous_const.clm_comp (phase_continuous X a)) ((phase_continuous X a).clm_comp continuous_const) (fun x _ => by
      filter_upwards [X.mass B hB (T.U a x), X.U a x, X.mass B hB x, X.U a (T.E {k | mass k ∈ B} x)] with q h1 h2 h3 h4
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← h2, ← h1, ← h3, ← h4, HR.E_U T (measurable_mass hB)]) p
  exact congrArg (fun L : X.h →L[ℂ] X.h => L e) h

/-! ### Means over the time in one fiber -/

/-- Integer times. -/
def tm (j : ℝ) : Vec3 := (0, 0, j)

theorem tht_tm (j : ℝ) (p : ℝ × ℝ) (m : ℝ) : tht (tm j) p m = j * omega m p := by simp [tht, tm, mul_comm]

theorem tm_add (i j : ℝ) : tm i + tm j = tm (i + j) := by simp [tm]

theorem tm_neg (j : ℝ) : -tm j = tm (-j) := by simp [tm]

theorem level_countable (p : ℝ × ℝ) (m' : ℝ) : {m | ee (omega m p - omega m' p) = 1}.Countable := by
  have h1 : {m | ee (omega m p - omega m' p) = 1} ⊆ ⋃ n : ℤ, {m | omega m p = omega m' p + n * (2 * Real.pi)} := by
    intro m hm
    simp only [Set.mem_setOf_eq, ee] at hm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hm
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    have h2 : ((omega m p - omega m' p : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have : Complex.I * ((omega m p - omega m' p : ℝ) : ℂ) = Complex.I * ((n * (2 * Real.pi) : ℝ) : ℂ) := by rw [hn]; push_cast; ring
      exact mul_left_cancel₀ Complex.I_ne_zero this
    have h3 : omega m p - omega m' p = n * (2 * Real.pi) := by exact_mod_cast h2
    simp only [Set.mem_setOf_eq]; linarith
  refine Set.Countable.mono h1 (Set.countable_iUnion fun n => ?_)
  set θ := omega m' p + n * (2 * Real.pi)
  refine Set.Countable.mono (s₂ := {Real.sqrt (θ ^ 2 - p.1 ^ 2 - p.2 ^ 2), -Real.sqrt (θ ^ 2 - p.1 ^ 2 - p.2 ^ 2)}) ?_ (Set.toFinite _).countable
  intro m hm
  have h2 : m ^ 2 = θ ^ 2 - p.1 ^ 2 - p.2 ^ 2 := by
    have : omega m p ^ 2 = m ^ 2 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [show omega m p = θ from hm] at this; linarith
  rw [← h2, Real.sqrt_sq_eq_abs]
  rcases abs_choice m with h | h <;> simp [h]

/-- A countable set is up to a small measure finite. -/
theorem exists_finset_diff (μ : Measure ℝ) [IsFiniteMeasure μ] {D : Set ℝ} (hD : D.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ D ∧ μ.real (D \ F) ≤ δ := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp [hδ.le]⟩
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hne
  let F : ℕ → Finset ℝ := fun n => (Finset.range n).image f
  have hF : ∀ n, MeasurableSet (Set.range f \ F n) := fun n => (Set.countable_range f).measurableSet.diff (F n).measurableSet
  have hanti : Antitone fun n => Set.range f \ (F n : Set ℝ) := fun a b hab => Set.diff_subset_diff_right
    (Finset.coe_subset.2 (Finset.image_subset_image (Finset.range_mono hab)))
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hF n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ n, (Set.range f \ (F n : Set ℝ)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨n, rfl⟩ := (Set.mem_iInter.1 hx 0).1
    exact (Set.mem_iInter.1 hx (n + 1)).2 (Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.self_mem_range_succ n)))
  rw [h2, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  refine ⟨F n, fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx); exact ⟨i, rfl⟩
  · exact ENNReal.toReal_le_of_le_ofReal hδ.le hn.le

/-- The operator `F W^j`: the evolution over the time `j` and the projection to the masses outside of `D`. -/
noncomputable def cutPhase (D : Finset ℝ) (p : ℝ × ℝ) (j : ℕ) (x : X.h) : X.h := X.pr (D : Set ℝ)ᶜ (X.phase (tm (-(j : ℝ))) p x)

theorem norm_cutPhase_le (D : Finset ℝ) (p : ℝ × ℝ) (j : ℕ) (x : X.h) : ‖cutPhase X D p j x‖ ≤ ‖x‖ :=
  (norm_pr_le X D.measurableSet.compl _).trans (phase_norm X _ p x).le

/-- **The mean over the time in one fiber.** Apart from finitely many masses of particles the mean over the time of a compact form is small. -/
theorem fiber_mean {C : X.h →L[ℂ] X.h} (hC : IsCompactOperator C) (p : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : Finset ℝ, (∀ μ ∈ D₁, X.pr {μ} ≠ 0) ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ D₂ : Finset ℝ, D₁ ⊆ D₂ → ∀ x,
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖⟪cutPhase X D₂ p j x, C (cutPhase X D₂ p j x)⟫_ℂ‖ ≤ ε * ‖x‖ ^ 2 := by
  classical
  obtain ⟨s, κ, hκ, hs⟩ := compact_form hC (half_pos hε)
  -- the atoms of the spectral measures of the vectors in `s`
  let Q : Set ℝ := ⋃ c ∈ s, {m | 0 < nu X c {m}}
  have hQ : Q.Countable := s.countable_toSet.biUnion fun c _ => by
    have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := nu X c) (As := fun m : ℝ => ({m} : Set ℝ)) (fun m => measurableSet_singleton m)
      (fun a b hab => Set.disjoint_singleton.2 hab)
    exact this
  have hQm : MeasurableSet Q := hQ.measurableSet
  -- a finite part
  let μ : Measure ℝ := ∑ c ∈ s, nu X c
  obtain ⟨F, hF, hFμ⟩ := exists_finset_diff μ hQ (δ := ε / (16 * (κ + 1))) (by positivity)
  -- the vectors without atoms
  let c' : X.h → X.h := fun c => X.pr Qᶜ c
  have hna : ∀ c ∈ s, NullSingletonClass (nu X (c' c)) := fun c hc => ⟨fun m => by
    rw [nu_pr X hQm.compl, Measure.restrict_apply (measurableSet_singleton m)]
    by_cases hm : m ∈ Q
    · have : ({m} : Set ℝ) ∩ Qᶜ = ∅ := by ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]; rintro ⟨rfl, h⟩; exact h hm
      rw [this, measure_empty]
    · refine measure_mono_null Set.inter_subset_left ?_
      by_contra h
      exact hm (Set.mem_biUnion hc (pos_iff_ne_zero.2 h))⟩
  let Γ : X.h → ℕ → ℝ := fun c N => ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖∫ m, ee (((j : ℝ) - l) * omega m p) ∂(nu X (c' c))‖ ^ 2
  have hΓ : ∀ c ∈ s, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.sqrt (Γ c N)) atTop (nhds 0) := fun c hc => by
    haveI := hna c hc
    have h := (wiener (nu X (c' c)) (omega_continuous p).measurable fun m' => (level_countable p m').measure_zero _).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun N => ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (Nat.cast_nonneg N)]
  have hsum : Tendsto (fun N : ℕ => κ * ∑ c ∈ s, 2 * ((N : ℝ)⁻¹ * Real.sqrt (Γ c N))) atTop (nhds 0) := by
    have := (tendsto_finset_sum s fun c hc => (hΓ c hc).const_mul 2).const_mul κ
    simpa using this
  obtain ⟨N, hN, hN1⟩ := ((hsum.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).and (eventually_ge_atTop 1)).exists
  refine ⟨F, fun m hm h0 => ?_, N, hN1, fun D₂ hD x => ?_⟩
  · obtain ⟨c, -, hc'⟩ := Set.mem_iUnion₂.1 (hF hm)
    have h1 := nu_real X c (measurableSet_singleton m)
    rw [h0, ContinuousLinearMap.zero_apply, inner_zero_right] at h1
    have h2 : (nu X c).real {m} = 0 := by exact_mod_cast h1
    rw [measureReal_eq_zero_iff] at h2
    exact (ne_of_gt hc') h2
  have hD₂ : MeasurableSet ((D₂ : Set ℝ)ᶜ) := D₂.measurableSet.compl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  -- one vector of `s`
  have hone : ∀ c ∈ s, ∑ j ∈ Finset.range N, ‖⟪c, cutPhase X D₂ p j x⟫_ℂ‖ ^ 2 ≤ N * (2 * ((nu X c).real (Q \ F) * ‖x‖ ^ 2)) + 2 * (Real.sqrt (Γ c N) * ‖x‖ ^ 2) := by
    intro c hc
    let x' := X.pr (D₂ : Set ℝ)ᶜ x
    have hx' : ‖x'‖ ≤ ‖x‖ := norm_pr_le X hD₂ x
    have hsplit : ∀ j : ℕ, ⟪c, cutPhase X D₂ p j x⟫_ℂ = ⟪X.pr ((D₂ : Set ℝ)ᶜ ∩ Q) c, X.phase (tm (-(j : ℝ))) p x⟫_ℂ + ⟪X.phase (tm (j : ℝ)) p (c' c), x'⟫_ℂ := fun j => by
      have e1 : (D₂ : Set ℝ)ᶜ = ((D₂ : Set ℝ)ᶜ ∩ Q) ∪ ((D₂ : Set ℝ)ᶜ ∩ Qᶜ) := by rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      have e2 : Disjoint ((D₂ : Set ℝ)ᶜ ∩ Q) ((D₂ : Set ℝ)ᶜ ∩ Qᶜ) := Set.disjoint_left.2 fun a h1 h2 => h2.2 h1.2
      have e3 : ⟪c, cutPhase X D₂ p j x⟫_ℂ = ⟪X.pr (D₂ : Set ℝ)ᶜ c, X.phase (tm (-(j : ℝ))) p x⟫_ℂ := (pr_symm X hD₂ _ _).symm
      rw [e3]
      conv_lhs => rw [e1]
      rw [pr_add X (hD₂.inter hQm) (hD₂.inter hQm.compl) e2, inner_add_left]
      congr 1
      rw [pr_inter X hD₂ hQm.compl, pr_symm X hD₂, phase_pr X _ p hD₂, phase_adj, tm_neg]
    have h1 : ∀ j : ℕ, ‖⟪c, cutPhase X D₂ p j x⟫_ℂ‖ ^ 2 ≤ 2 * ((nu X c).real (Q \ F) * ‖x‖ ^ 2) + 2 * ‖⟪X.phase (tm (j : ℝ)) p (c' c), x'⟫_ℂ‖ ^ 2 := fun j => by
      rw [hsplit j]
      have h2 : ‖⟪X.pr ((D₂ : Set ℝ)ᶜ ∩ Q) c, X.phase (tm (-(j : ℝ))) p x⟫_ℂ‖ ^ 2 ≤ (nu X c).real (Q \ F) * ‖x‖ ^ 2 := by
        have h3 : ‖X.pr ((D₂ : Set ℝ)ᶜ ∩ Q) c‖ ^ 2 ≤ (nu X c).real (Q \ F) := by
          rw [norm_pr_sq X (hD₂.inter hQm)]
          refine measureReal_mono fun m hm => ⟨hm.2, fun h => hm.1 (Finset.coe_subset.2 hD h)⟩
        calc _ ≤ (‖X.pr ((D₂ : Set ℝ)ᶜ ∩ Q) c‖ * ‖X.phase (tm (-(j : ℝ))) p x‖) ^ 2 := by gcongr; exact norm_inner_le_norm _ _
          _ = ‖X.pr ((D₂ : Set ℝ)ᶜ ∩ Q) c‖ ^ 2 * ‖x‖ ^ 2 := by rw [phase_norm, mul_pow]
          _ ≤ _ := by gcongr
      have h4 := norm_add_le (⟪X.pr ((D₂ : Set ℝ)ᶜ ∩ Q) c, X.phase (tm (-(j : ℝ))) p x⟫_ℂ) (⟪X.phase (tm (j : ℝ)) p (c' c), x'⟫_ℂ)
      set a := ‖⟪X.pr ((D₂ : Set ℝ)ᶜ ∩ Q) c, X.phase (tm (-(j : ℝ))) p x⟫_ℂ‖
      set b := ‖⟪X.phase (tm (j : ℝ)) p (c' c), x'⟫_ℂ‖
      calc _ ≤ (a + b) ^ 2 := by gcongr
        _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        _ ≤ _ := by linarith
    have h5 := sum_sq_le N (fun j => X.phase (tm (j : ℝ)) p (c' c)) x'
    have h6 : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖⟪X.phase (tm (j : ℝ)) p (c' c), X.phase (tm (l : ℝ)) p (c' c)⟫_ℂ‖ ^ 2 = Γ c N := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [phase_adj, tm_neg, ← ContinuousLinearMap.comp_apply, ← phase_add, tm_add, phase_form]
      congr 2
      refine integral_congr_ae (Eventually.of_forall fun m => ?_)
      simp only [tht_tm]; congr 1; ring
    rw [h6] at h5
    calc _ ≤ ∑ j ∈ Finset.range N, (2 * ((nu X c).real (Q \ F) * ‖x‖ ^ 2) + 2 * ‖⟪X.phase (tm (j : ℝ)) p (c' c), x'⟫_ℂ‖ ^ 2) := Finset.sum_le_sum fun j _ => h1 j
      _ = N * (2 * ((nu X c).real (Q \ F) * ‖x‖ ^ 2)) + 2 * ∑ j ∈ Finset.range N, ‖⟪X.phase (tm (j : ℝ)) p (c' c), x'⟫_ℂ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          exact h5.trans (by gcongr)
  -- the sum over `s`
  have hμ : ∑ c ∈ s, (nu X c).real (Q \ F) ≤ ε / (16 * (κ + 1)) := by
    refine le_trans (le_of_eq ?_) hFμ
    simp only [μ, measureReal_def, Measure.coe_finset_sum, Finset.sum_apply]
    rw [ENNReal.toReal_sum fun c _ => measure_ne_top _ _]
  have h7 : ∑ j ∈ Finset.range N, ‖⟪cutPhase X D₂ p j x, C (cutPhase X D₂ p j x)⟫_ℂ‖ ≤
      κ * ∑ c ∈ s, (N * (2 * ((nu X c).real (Q \ F) * ‖x‖ ^ 2)) + 2 * (Real.sqrt (Γ c N) * ‖x‖ ^ 2)) + N * (ε / 2 * ‖x‖ ^ 2) := by
    calc _ ≤ ∑ j ∈ Finset.range N, (κ * ∑ c ∈ s, ‖⟪c, cutPhase X D₂ p j x⟫_ℂ‖ ^ 2 + ε / 2 * ‖x‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => (hs _).trans ?_
          gcongr
          exact norm_cutPhase_le X D₂ p j x
      _ = κ * ∑ c ∈ s, ∑ j ∈ Finset.range N, ‖⟪c, cutPhase X D₂ p j x⟫_ℂ‖ ^ 2 + N * (ε / 2 * ‖x‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr with c hc
          exact hone c hc
  have h8 : κ * ∑ c ∈ s, (N * (2 * ((nu X c).real (Q \ F) * ‖x‖ ^ 2)) + 2 * (Real.sqrt (Γ c N) * ‖x‖ ^ 2)) =
      N * ((2 * κ * ∑ c ∈ s, (nu X c).real (Q \ F) + κ * ∑ c ∈ s, 2 * ((N : ℝ)⁻¹ * Real.sqrt (Γ c N))) * ‖x‖ ^ 2) := by
    have e : 2 * κ * ∑ c ∈ s, (nu X c).real (Q \ F) + κ * ∑ c ∈ s, 2 * ((N : ℝ)⁻¹ * Real.sqrt (Γ c N)) =
        ∑ c ∈ s, (2 * κ * (nu X c).real (Q \ F) + κ * (2 * ((N : ℝ)⁻¹ * Real.sqrt (Γ c N)))) := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [e, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp
  have h9 : 2 * κ * ∑ c ∈ s, (nu X c).real (Q \ F) ≤ ε / 8 := by
    calc _ ≤ 2 * κ * (ε / (16 * (κ + 1))) := by gcongr
      _ = ε / 8 * (κ / (κ + 1)) := by field_simp; ring
      _ ≤ ε / 8 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  rw [h8] at h7
  have h10 : (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖⟪cutPhase X D₂ p j x, C (cutPhase X D₂ p j x)⟫_ℂ‖ ≤
      (2 * κ * ∑ c ∈ s, (nu X c).real (Q \ F) + κ * ∑ c ∈ s, 2 * ((N : ℝ)⁻¹ * Real.sqrt (Γ c N))) * ‖x‖ ^ 2 + ε / 2 * ‖x‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hN0, mul_add]; exact h7
  refine h10.trans ?_
  have : 0 ≤ ‖x‖ ^ 2 := by positivity
  nlinarith

end

end IsingCompleteness.Fin6
