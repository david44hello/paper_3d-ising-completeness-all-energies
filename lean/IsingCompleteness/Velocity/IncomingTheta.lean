-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.IncomingConj
public import IsingCompleteness.Limit.BoostsKL
public import IsingCompleteness.Proofs.PropTraceclass

/-!
# The time reflection

1. `Theta T` is the conjugate linear isometry of `ℋ` with `Θ (F(φ(f)) Ω) = \bar F(φ(f)) Ω`. It is an involution.
2. `Θ e^{-sH} = e^{-sH} Θ`, so `Θ U(a) = U(a') Θ`, where `a'` is `a` with the opposite time.
3. The spectral measure of `Θ x` is the one of `x` with the opposite momenta. So `Θ` maps the particles to the particles and changes the sign of their velocities.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.Incoming
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter TraceclassAux

variable {S : ScalingSequence} (T : ScalingLimit S)

/-! ### The conjugation of functions of the row -/

lemma growth_star {d : ℕ} {F : (Fin d → ℝ) → ℂ} (h : PolyGrowth F) : PolyGrowth fun x => star (F x) := by
  obtain ⟨h1, C, N, h2⟩ := h
  exact ⟨h1.star, C, N, fun x => by rw [norm_star]; exact h2 x⟩

/-- The conjugate function of the fields. -/
noncomputable def cjLV (u : LV) : LV := ⟨u.d, u.f, fun x => star (u.F x), u.pos, growth_star u.growth⟩

lemma cjLV_cjLV (u : LV) : cjLV (cjLV u) = u := by
  unfold cjLV
  simp only [star_star]

lemma inner_cjLV (u v : LV) : ⟪(cjLV u).vec T, (cjLV v).vec T⟫_ℂ = ⟪v.vec T, u.vec T⟫_ℂ := by
  have h1 := (cjLV u).tendsto T (cjLV v)
  have h2 := (continuous_star.tendsto _).comp (u.tendsto T v)
  have h3 : star ⟪u.vec T, v.vec T⟫_ℂ = ⟪v.vec T, u.vec T⟫_ℂ := inner_conj_symm _ _
  rw [h3] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  change (starRingEnd ℂ) (∫ σ, star (u.rval S k σ) * v.val S k σ ∂(S.μ k)) = _
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change (starRingEnd ℂ) (star (u.rval S k σ) * v.val S k σ) = star (star (u.rval S k σ)) * star (v.val S k σ)
  rw [map_mul]
  rfl

lemma span_vec : (Submodule.span ℂ (Set.range fun u : LV => u.vec T)).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← T.locVec_dense]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨d, f, F, hf, hF, rfl⟩
  exact ⟨⟨d, f, F, hf, hF⟩, rfl⟩

lemma exists_Theta : ∃ Θ : T.H →ₛₗᵢ[starRingEnd ℂ] T.H, ∀ u : LV, Θ (u.vec T) = (cjLV u).vec T :=
  exists_anti_of_gram (fun u : LV => u.vec T) (fun u => (cjLV u).vec T) (span_vec T) (inner_cjLV T)

/-- The time reflection. -/
noncomputable def Theta : T.H →ₛₗᵢ[starRingEnd ℂ] T.H := (exists_Theta T).choose

lemma Theta_vec (u : LV) : Theta T (u.vec T) = (cjLV u).vec T := (exists_Theta T).choose_spec u

lemma Theta_locVec {d : ℕ} {f : Fin d → Vec3 → ℝ} {F : (Fin d → ℝ) → ℂ} (hf : ∀ i, IsPosTest (f i)) (hF : PolyGrowth F) :
    Theta T (T.locVec d f F) = T.locVec d f fun x => star (F x) := Theta_vec T ⟨d, f, F, hf, hF⟩

lemma dense_vec : DenseRange fun u : LV => u.vec T := Metric.denseRange_iff.2 fun v r hr => by
  obtain ⟨u, hu⟩ := LV.dense T v hr
  exact ⟨u, by rwa [dist_eq_norm]⟩

/-- Continuous maps are equal if they agree on the vectors of local functions. -/
lemma ext_vec {g g' : T.H → T.H} (hg : Continuous g) (hg' : Continuous g') (h : ∀ u : LV, g (u.vec T) = g' (u.vec T)) (x : T.H) : g x = g' x :=
  congrFun ((dense_vec T).equalizer hg hg' (funext h)) x

lemma Theta_Theta (x : T.H) : Theta T (Theta T x) = x :=
  ext_vec T ((Theta T).continuous.comp (Theta T).continuous) continuous_id (fun u => by
    change Theta T (Theta T _) = _
    rw [Theta_vec, Theta_vec, cjLV_cjLV]; rfl) x

lemma Theta_inner (x y : T.H) : ⟪Theta T x, Theta T y⟫_ℂ = ⟪y, x⟫_ℂ := anti_inner _ x y

lemma Theta_inner_right (x y : T.H) : ⟪x, Theta T y⟫_ℂ = ⟪y, Theta T x⟫_ℂ := by
  have h := Theta_inner T (Theta T x) y
  rwa [Theta_Theta] at h

lemma Theta_vac : Theta T T.vac = T.vac := by
  rw [← T.locVec_one (fun i : Fin 0 => i.elim0), Theta_locVec T (fun i => i.elim0) (LimB.polyGrowth_bdd continuous_const 1 fun _ => by simp)]
  simp only [star_one]

/-! ### Translations -/

lemma Theta_heat {t : ℝ} (ht : 0 ≤ t) (x : T.H) : Theta T (T.heat t x) = T.heat t (Theta T x) :=
  ext_vec T ((Theta T).continuous.comp (T.heat t).continuous) ((T.heat t).continuous.comp (Theta T).continuous) (fun u => by
    change Theta T (T.heat t _) = T.heat t (Theta T _)
    have h1 : ∀ v : LV, T.heat t (v.vec T) = T.locVec v.d (fun i => translate (0, 0, t) (v.f i)) v.F := fun v => T.heat_locVec t _ _ _ ht v.pos v.growth
    rw [Theta_vec, h1, h1, Theta_locVec T (fun i => Emb.isTest_translate (u.pos i) _ ht) u.growth]
    rfl) x

lemma Theta_space (a : ℝ × ℝ) (x : T.H) : Theta T (T.U (a.1, a.2, 0) x) = T.U (a.1, a.2, 0) (Theta T x) :=
  ext_vec T ((Theta T).continuous.comp (T.U _).continuous) ((T.U _).continuous.comp (Theta T).continuous) (fun u => by
    change Theta T (T.U _ _) = T.U _ (Theta T _)
    have h1 : ∀ v : LV, T.U (a.1, a.2, 0) (v.vec T) = T.locVec v.d (fun i => translate (a.1, a.2, 0) (v.f i)) v.F := fun v => T.U_locVec a _ _ _ v.pos v.growth
    rw [Theta_vec, h1, h1, Theta_locVec T (fun i => Emb.isTest_translate (u.pos i) _ le_rfl) u.growth]
    rfl) x

/-- `Θ e^{-ζH} = e^{-\bar ζ H} Θ`. -/
lemma Theta_D {ζ : ℂ} (hζ : 0 < ζ.re) (φ ψ : T.H) :
    ⟪φ, LimB.D T ζ (Theta T ψ)⟫_ℂ = (starRingEnd ℂ) ⟪Theta T φ, LimB.D T ((starRingEnd ℂ) ζ) ψ⟫_ℂ := by
  let g : ℂ → ℂ := fun ζ => ⟪φ, LimB.D T ζ (Theta T ψ)⟫_ℂ
  let g' : ℂ → ℂ := fun ζ => ⟪Theta T φ, LimB.D T ζ ψ⟫_ℂ
  have hd : ∀ (φ ψ : T.H) (ζ : ℂ), 0 < ζ.re → DifferentiableAt ℂ (fun ζ => ⟪φ, LimB.D T ζ ψ⟫_ℂ) ζ := fun φ ψ ζ hζ => by
    have h2 : DifferentiableAt ℂ (fun ζ => LimB.D T ζ ψ) ζ := (LimB.differentiableAt_D T hζ).clm_apply (differentiableAt_const _)
    exact (innerSL ℂ φ).differentiableAt.comp ζ h2
  have hg : DifferentiableOn ℂ g {ζ | 0 < ζ.re} := fun ζ hζ => (hd _ _ ζ hζ).differentiableWithinAt
  have hg' : DifferentiableOn ℂ (fun ζ => (starRingEnd ℂ) (g' ((starRingEnd ℂ) ζ))) {ζ | 0 < ζ.re} := fun ζ hζ => by
    have h1 : DifferentiableAt ℂ g' ((starRingEnd ℂ) ζ) := hd _ _ _ (by rw [Complex.conj_re]; exact hζ)
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableWithinAt
  have ho : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected {ζ : ℂ | 0 < ζ.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hmem : ((1 : ℝ) : ℂ) ∈ {ζ : ℂ | 0 < ζ.re} := by
    change 0 < ((1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; exact one_pos
  have hreal : ∀ r : ℝ, 0 ≤ r → g r = (starRingEnd ℂ) (g' ((starRingEnd ℂ) (r : ℂ))) := fun r hr => by
    change ⟪φ, LimB.D T r (Theta T ψ)⟫_ℂ = (starRingEnd ℂ) ⟪Theta T φ, LimB.D T ((starRingEnd ℂ) (r : ℂ)) ψ⟫_ℂ
    rw [Complex.conj_ofReal, LimB.D_ofReal, inner_conj_symm, ← Theta_heat T hr]
    exact Theta_inner_right T _ _
  have hfr : ∃ᶠ ζ in 𝓝[≠] ((1 : ℝ) : ℂ), g ζ = (starRingEnd ℂ) (g' ((starRingEnd ℂ) ζ)) := by
    have h2 : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] ((1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · refine (Complex.continuous_ofReal.tendsto _).comp ?_
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · intro h3
        have h4 : 1 + 1 / ((n : ℝ) + 1) = 1 := Complex.ofReal_injective h3
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact h2.frequently (Frequently.of_forall fun n => hreal _ (by positivity))
  exact (hg.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hg'.analyticOnNhd ho) hpc hmem hfr hζ

/-- The heat operators have a dense range, weakly. -/
lemma eq_of_heat {x y : T.H} (h : ∀ r : ℝ, 0 < r → ∀ φ, ⟪T.heat r φ, x⟫_ℂ = ⟪T.heat r φ, y⟫_ℂ) : x = y := by
  refine ext_inner_left ℂ fun φ => ?_
  have h1 : ∀ z : T.H, Tendsto (fun n : ℕ => ⟪T.heat (1 / ((n : ℝ) + 1)) φ, z⟫_ℂ) atTop (𝓝 ⟪φ, z⟫_ℂ) := fun z => by
    have h2 := (Complex.continuous_conj.tendsto _).comp (LimB.heat_tendsto (T := T) z φ)
    rw [inner_conj_symm] at h2
    exact h2.congr fun n => inner_conj_symm _ _
  exact tendsto_nhds_unique (h1 x) ((h1 y).congr fun n => (h _ (by positivity) φ).symm)

lemma Theta_time (t : ℝ) (x : T.H) : Theta T (T.U (0, 0, t) x) = T.U (0, 0, -t) (Theta T x) := by
  refine eq_of_heat T fun r hr φ => ?_
  have hD : ∀ (s : ℝ) (v : T.H), LimB.D T (r + s * Complex.I) v = T.U (0, 0, -s) (T.heat r v) := fun s v => by
    have h1 : ((r : ℂ) + s * Complex.I).re = r := by simp
    have h2 : ((r : ℂ) + s * Complex.I).im = s := by simp
    rw [LimB.D, h1, h2]; rfl
  have hc : (starRingEnd ℂ) ((r : ℂ) + (-t : ℝ) * Complex.I) = r + (t : ℝ) * Complex.I := by simp
  have key := Theta_D T (ζ := r + (-t : ℝ) * Complex.I) (by simpa using hr) (Theta T x) (Theta T φ)
  rw [hc, hD, hD, Theta_Theta, Theta_Theta, neg_neg, inner_conj_symm] at key
  -- `⟨Θ x, U(t) e^{-rH} φ⟩ = ⟨U(-t) e^{-rH} Θ φ, x⟩`
  have e0 : ∀ a : ℝ, -((0, 0, a) : Vec3) = (0, 0, -a) := fun a => by simp
  have e1 : ⟪T.heat r φ, T.U (0, 0, -t) (Theta T x)⟫_ℂ = ⟪T.U (0, 0, t) (T.heat r φ), Theta T x⟫_ℂ := by
    rw [HR.U_adjoint, e0]
  have e2 : ⟪T.heat r φ, Theta T (T.U (0, 0, t) x)⟫_ℂ = ⟪T.U (0, 0, t) x, T.heat r (Theta T φ)⟫_ℂ := by
    rw [← Theta_heat T hr.le]
    exact Theta_inner_right T _ _
  rw [e1, e2, HR.U_adjoint, e0, ← inner_conj_symm, ← key, inner_conj_symm]

/-- **The time reflection and the translations.** -/
theorem Theta_U (a : Vec3) (x : T.H) : Theta T (T.U a x) = T.U (reflectTime a) (Theta T x) := by
  have h1 : a = (a.1, a.2.1, 0) + (0, 0, a.2.2) := by ext <;> simp
  have h2 : reflectTime a = (a.1, a.2.1, 0) + (0, 0, -a.2.2) := by ext <;> simp [reflectTime]
  rw [h2, T.U_add]
  conv_lhs => rw [h1, T.U_add]
  rw [Theta_space T (a.1, a.2.1), Theta_time]

/-! ### The spectral measure -/

/-- The opposite momentum. -/
def oppMom (k : Vec3) : Vec3 := (-k.1, -k.2.1, k.2.2)

lemma continuous_oppMom : Continuous oppMom := by unfold oppMom; fun_prop

lemma mass_oppMom (k : Vec3) : mass (oppMom k) = mass k := by simp [mass, oppMom]

lemma velocityOf_oppMom (k : Vec3) : velocityOf (oppMom k) = -velocityOf k := by
  simp [velocityOf, oppMom, neg_div]

lemma spec_Theta (x : T.H) : T.spec (Theta T x) = (T.spec x).map oppMom := by
  have hm : Measurable oppMom := continuous_oppMom.measurable
  have : IsFiniteMeasure ((T.spec x).map oppMom) := Measure.isFiniteMeasure_map _ _
  refine HR.measure_ext_mink fun a => ?_
  have hc : Continuous fun k => HR.ph (mink k a) := by unfold mink; fun_prop
  have hk : ∀ k, mink (oppMom k) a = mink k (-reflectTime a) := fun k => by
    simp [mink, oppMom, reflectTime]
  have hr : reflectTime (reflectTime a) = a := by simp [reflectTime]
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable, ← HR.spec_ph]
  simp only [hk]
  rw [← HR.spec_ph, ← HR.U_adjoint, ← Theta_inner T x (T.U (reflectTime a) x), Theta_U, hr]

lemma spec_Theta_apply (x : T.H) {A : Set Vec3} (hA : MeasurableSet A) : T.spec (Theta T x) A = T.spec x (oppMom ⁻¹' A) := by
  rw [spec_Theta, Measure.map_apply continuous_oppMom.measurable hA]

lemma Theta_massSpace {M : Set ℝ} (hM : MeasurableSet M) {x : T.H} (hx : x ∈ T.massSpace M) : Theta T x ∈ T.massSpace M := by
  have hA : MeasurableSet {k | mass k ∈ M} := HR.continuous_mass.measurable hM
  rw [HR.mem_massSpace T hM] at hx ⊢
  refine HR.E_fix T hA ?_
  rw [spec_Theta_apply T x hA.compl]
  have h1 : oppMom ⁻¹' {k | mass k ∈ M}ᶜ = {k | mass k ∈ M}ᶜ := by
    ext k
    simp [mass_oppMom]
  rw [h1]
  exact HR.spec_null_of_fix T hA hx disjoint_compl_right

/-- **The time reflection maps particles to particles.** -/
theorem Theta_particles {x : T.H} (hx : x ∈ T.particles) : Theta T x ∈ T.particles := by
  let M : Submodule ℂ T.H :=
    { carrier := {x | Theta T x ∈ T.particles}
      add_mem' := fun {x y} hx hy => by
        change Theta T (x + y) ∈ T.particles
        rw [map_add]; exact add_mem hx hy
      zero_mem' := by
        change Theta T 0 ∈ T.particles
        rw [map_zero]; exact zero_mem _
      smul_mem' := fun c x hx => by
        change Theta T (c • x) ∈ T.particles
        rw [LinearIsometry.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx }
  have hc : IsClosed (M : Set T.H) := (Submodule.isClosed_topologicalClosure _ : IsClosed (T.particles : Set T.H)).preimage (Theta T).continuous
  have h1 : (⨆ μ ∈ Set.Ioi (0 : ℝ), T.massSpace {μ}) ≤ M := iSup₂_le fun μ hμ y hy => by
    change Theta T y ∈ T.particles
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ (Theta_massSpace T (measurableSet_singleton μ) hy)))
  exact Submodule.topologicalClosure_minimal _ h1 hc hx

open Pointwise in
/-- The time reflection changes the sign of the velocities. -/
theorem Theta_velocity {x : T.H} {K : Set (ℝ × ℝ)} (h : T.VelocityIn x K) : T.VelocityIn (Theta T x) (-K) := by
  obtain ⟨hK, h1, y, h2⟩ := h
  have hv : Measurable velocityOf := by unfold velocityOf; fun_prop
  refine ⟨hK.neg, ?_, y, ?_⟩
  · have hm : MeasurableSet {k : Vec3 | velocityOf k ∉ -K} := (hv hK.neg.measurableSet).compl
    rw [spec_Theta_apply T x hm]
    refine measure_mono_null (fun k hk => ?_) h1
    change velocityOf (oppMom k) ∉ -K at hk
    rwa [velocityOf_oppMom, Set.neg_mem_neg] at hk
  · have hm : MeasurableSet {k : Vec3 | y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
    rw [spec_Theta_apply T x hm]
    exact h2

/-- The time reflection on the particles. -/
noncomputable def thetaP : T.particles →ₛₗᵢ[starRingEnd ℂ] T.particles where
  toFun x := ⟨Theta T x, Theta_particles T x.2⟩
  map_add' x y := Subtype.ext (map_add (Theta T) (x : T.H) y)
  map_smul' c x := Subtype.ext ((Theta T).map_smulₛₗ c (x : T.H))
  norm_map' x := (Theta T).norm_map (x : T.H)

lemma coe_thetaP (x : T.particles) : (thetaP T x : T.H) = Theta T x := rfl

lemma thetaP_thetaP (x : T.particles) : thetaP T (thetaP T x) = x := Subtype.ext (Theta_Theta T x)

end IsingCompleteness.VelMain.Incoming
