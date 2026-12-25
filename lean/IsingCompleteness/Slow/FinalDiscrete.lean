-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalSum

/-!
# The masses are discrete (the reduction of Corollary 6.16 to the tower)

`Packet`: the vector with the constant wave function `φ / 2` on the unit ball of the momenta. For an orthonormal sequence of eigenvectors `φ n` at rest these vectors have norm one, bounded energies, the same masses, and they fade away in every operator with
compact fibers (`packets_fade`). If the masses of such a sequence converge to `μ₀`, then `μ₀` is a sum of at least two masses (`no_sequence`). This gives `MassesDiscrete`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T)

/-- The vectors `u n` fade away in every operator with compact fibers, uniformly in the time. -/
def Fading (u : ℕ → T.H) : Prop := ∀ (t : ℝ × ℝ → X.h →L[ℂ] X.h) (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C), (∀ p, IsCompactOperator (t p)) →
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ τ : ℝ, ‖⟪ev T τ (u n), fibOp X ht hb (ev T τ (u n))⟫_ℂ‖ ≤ ε

/-! ### Eigenvectors at rest -/

theorem toFun_inj {x y : T.H} (hx : ⟪T.vac, x⟫_ℂ = 0) (hy : ⟪T.vac, y⟫_ℂ = 0) (h : X.toFun x = X.toFun y) : x = y := by
  have h1 := X.isometry (x - y) (by rw [inner_sub_right, hx, hy, sub_zero])
  rw [map_sub, h, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)

theorem E_mass_vac {B : Set ℝ} (hB : MeasurableSet B) {x : T.H} (hx : ⟪T.vac, x⟫_ℂ = 0) : ⟪T.vac, T.E {k | mass k ∈ B} x⟫_ℂ = 0 := by
  have hs : T.spec T.vac = Measure.dirac 0 := by
    haveI := T.spec_finite T.vac
    refine HR.measure_ext_mink fun a => ?_
    rw [← HR.spec_ph, HR.U_vac, vac_self, integral_dirac]
    simp [mink, HR.ph]
  rw [← T.E_symm _ (measurable_mass hB)]
  by_cases h0 : (0 : Vec3) ∈ {k : Vec3 | mass k ∈ B}
  · rw [HR.E_fix T (measurable_mass hB), hx]
    rw [hs, Measure.dirac_apply' _ (measurable_mass hB).compl, Set.indicator_of_notMem (by simpa using h0)]
  · rw [HR.E_eq_zero T (measurable_mass hB), inner_zero_left]
    rw [hs, Measure.dirac_apply' _ (measurable_mass hB), Set.indicator_of_notMem h0]

/-- The evolution multiplies an eigenvector at rest by a phase. -/
theorem phase_eigen {m : ℝ} {e : X.h} (he : X.pr {m} e = e) (a : Vec3) (p : ℝ × ℝ) : X.phase a p e = ee (tht a p m) • e := by
  have h : (X.phase a p).comp (X.pr {m}) = ee (tht a p m) • X.pr {m} := form_ext fun φ => by
    rw [ContinuousLinearMap.comp_apply, ← phase_pr X a p (measurableSet_singleton m)]
    have h1 : ⟪φ, X.pr {m} (X.phase a p φ)⟫_ℂ = ⟪X.pr {m} φ, X.phase a p (X.pr {m} φ)⟫_ℂ := by
      have h2 : X.pr {m} (X.phase a p φ) = X.pr {m} (X.phase a p (X.pr {m} φ)) := by
        rw [← phase_pr X a p (measurableSet_singleton m), ← pr_inter X (measurableSet_singleton m) (measurableSet_singleton m), Set.inter_self]
      rw [h2, pr_symm X (measurableSet_singleton m)]
    rw [h1, phase_form, nu_pr X (measurableSet_singleton m), ContinuousLinearMap.smul_apply, inner_smul_right, ← nu_real X φ (measurableSet_singleton m),
      setIntegral_congr_fun (measurableSet_singleton m) (fun x hx => by rw [show x = m from hx] : Set.EqOn (fun x => ee (tht a p x)) (fun _ => ee (tht a p m)) {m}), setIntegral_const]
    rw [Complex.real_smul, mul_comm]
  have h3 := congrArg (fun L : X.h →L[ℂ] X.h => L e) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, he] at h3
  exact h3

/-- **The packet** of the vector `e` at rest: the constant wave function `e / 2` on the unit ball of the momenta. -/
theorem exists_packet (e : X.h) : ∃ x : T.H, ⟪T.vac, x⟫_ℂ = 0 ∧ (∀ᵐ p, X.toFun x p = (Metric.ball (0 : ℝ × ℝ) 1).indicator (fun _ => (2⁻¹ : ℂ) • e) p) ∧ ‖x‖ = ‖e‖ := by
  have hs : MeasurableSet (Metric.ball (0 : ℝ × ℝ) 1) := measurableSet_ball
  have hm : volume (Metric.ball (0 : ℝ × ℝ) 1) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨x, hx, hx'⟩ := X.onto (indicatorConstLp 2 hs hm ((2⁻¹ : ℂ) • e))
  refine ⟨x, hx, by rw [hx']; exact indicatorConstLp_coeFn, ?_⟩
  have hv : (volume : Measure (ℝ × ℝ)).real (Metric.ball (0 : ℝ × ℝ) 1) = 4 := by
    have h1 : Metric.ball (0 : ℝ × ℝ) 1 = Metric.ball (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℝ) 1 := (ball_prod_same 0 0 1).symm
    rw [h1, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [← X.isometry x hx, hx', norm_indicatorConstLp (by norm_num) (by norm_num), hv, norm_smul]
  have h2 : (4 : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h2]; norm_num; ring

/-- The properties of the packet of an eigenvector. -/
theorem packet_facts {m : ℝ} (hm : 0 < m) {e : X.h} (he : X.pr {m} e = e) {x : T.H} (hx : ⟪T.vac, x⟫_ℂ = 0)
    (hp : ∀ᵐ p, X.toFun x p = (Metric.ball (0 : ℝ × ℝ) 1).indicator (fun _ => (2⁻¹ : ℂ) • e) p) :
    T.E {k | mass k ∈ ({m} : Set ℝ)} x = x ∧ x ∈ T.particles ∧ T.spec x {k | m + 2 < k.2.2} = 0 := by
  have hmm := measurable_mass (measurableSet_singleton m)
  have h1 : T.E {k | mass k ∈ ({m} : Set ℝ)} x = x := by
    refine toFun_inj X (E_mass_vac (measurableSet_singleton m) hx) hx (Lp.ext ?_)
    filter_upwards [X.mass {m} (measurableSet_singleton m) x, hp] with p h2 h3
    rw [h2, h3]
    by_cases hpb : p ∈ Metric.ball (0 : ℝ × ℝ) 1
    · rw [Set.indicator_of_mem hpb, map_smul, he]
    · rw [Set.indicator_of_notMem hpb, map_zero]
  refine ⟨h1, ?_, ?_⟩
  · refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem (Set.mem_Ioi.2 hm) ?_))
    exact (HR.mem_massSpace T (measurableSet_singleton m) x).2 h1
  · -- the mass is `m` and the momentum is in the ball
    have h2 : T.spec x {k | mass k ∈ ({m} : Set ℝ)}ᶜ = 0 := by
      conv_lhs => rw [← h1]
      rw [HR.spec_E_apply T hmm hmm.compl, Set.compl_inter_self, measure_empty]
    have h3 : T.spec x {k | mom k ∈ (Metric.ball (0 : ℝ × ℝ) 1)ᶜ} = 0 := by
      have h4 := spec_mom X hx (measurableSet_ball (x := (0 : ℝ × ℝ)) (ε := 1)).compl
      have h5 : ∫ p in (Metric.ball (0 : ℝ × ℝ) 1)ᶜ, ‖X.toFun x p‖ ^ 2 = 0 := by
        refine (setIntegral_congr_ae measurableSet_ball.compl ?_).trans (integral_zero _ _)
        filter_upwards [hp] with p h6 hpb
        rw [h6, Set.indicator_of_notMem hpb]; simp
      rw [h5] at h4
      haveI := T.spec_finite x
      exact (measureReal_eq_zero_iff).1 h4
    refine measure_mono_null (fun k hk => ?_) (measure_union_null (measure_union_null h2 h3) (T.spec_cone x))
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    have hmass : mass k = m := by simpa using c1
    have hmom : mom k ∈ Metric.ball (0 : ℝ × ℝ) 1 := by simpa using c2
    have hcone : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by simpa using c3
    rw [mem_ball_zero_iff] at hmom
    have b1 : |k.1| < 1 := (norm_fst_le (mom k)).trans_lt hmom
    have b2 : |k.2.1| < 1 := (norm_snd_le (mom k)).trans_lt hmom
    have hE : k.2.2 ^ 2 = m ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 := by
      have : mass k ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := Real.sq_sqrt (by linarith [hcone.2])
      rw [hmass] at this; linarith
    have s1 : k.1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) b1.le
    have s2 : k.2.1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) b2.le
    have hk' : m + 2 < k.2.2 := hk
    nlinarith

/-- The mass of the packet is sharp. -/
theorem packet_mass {m : ℝ} {x : T.H} (h : T.E {k | mass k ∈ ({m} : Set ℝ)} x = x) (hx : ‖x‖ = 1) (g : ℝ → ℝ) : ∫ κ, g (mass κ) ∂(T.spec x) = g m := by
  haveI := T.spec_finite x
  have hmm := measurable_mass (measurableSet_singleton m)
  have h2 : ∀ᵐ κ ∂(T.spec x), g (mass κ) = g m := by
    have h3 : T.spec x {k | mass k ∈ ({m} : Set ℝ)}ᶜ = 0 := by
      conv_lhs => rw [← h]
      rw [HR.spec_E_apply T hmm hmm.compl, Set.compl_inter_self, measure_empty]
    refine ae_iff.2 (measure_mono_null (fun κ (hκ : ¬ g (mass κ) = g m) => ?_) h3)
    intro hκ'
    exact hκ (by rw [show mass κ = m from hκ'])
  rw [integral_congr_ae h2, integral_const, HR.spec_univ, hx]; simp

/-- **Packets of an orthonormal sequence of eigenvectors fade away.** -/
theorem packets_fade {φ : ℕ → X.h} (hφ : Orthonormal ℂ φ) {m : ℕ → ℝ} (hm : ∀ n, X.pr {m n} (φ n) = φ n) {u : ℕ → T.H}
    (hp : ∀ n, ∀ᵐ p, X.toFun (u n) p = (Metric.ball (0 : ℝ × ℝ) 1).indicator (fun _ => (2⁻¹ : ℂ) • φ n) p) : Fading X u := by
  intro t ht hb hc ε hε
  let F : ℕ → ℝ × ℝ → ℝ := fun n p => (Metric.ball (0 : ℝ × ℝ) 1).indicator (fun p => ‖⟪φ n, t p (φ n)⟫_ℂ‖) p
  -- the form does not depend on the time
  have h1 : ∀ n τ, ‖⟪ev T τ (u n), fibOp X ht hb (ev T τ (u n))⟫_ℂ‖ ≤ ∫ p, F n p := fun n τ => by
    rw [inner_fibOp]
    refine norm_integral_le_of_norm_le ?_ ?_
    · refine (integrable_indicator_iff measurableSet_ball).2 ?_
      have hcont : Continuous fun p => ‖⟪φ n, t p (φ n)⟫_ℂ‖ := (continuous_const.inner (ht.clm_apply continuous_const)).norm
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) 1)).mono_set Metric.ball_subset_closedBall
    · filter_upwards [X.U (tm (-τ)) (u n), hp n] with p h2 h3
      have h4 : X.toFun (ev T τ (u n)) p = X.phase (tm (-τ)) p (X.toFun (u n) p) := h2
      rw [h4, h3]
      by_cases hpb : p ∈ Metric.ball (0 : ℝ × ℝ) 1
      · simp only [F]
        rw [Set.indicator_of_mem hpb, Set.indicator_of_mem hpb, map_smul, phase_eigen X (hm n), map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, ee_norm]
        have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
        rw [this]
        nlinarith [norm_nonneg ⟪φ n, t p (φ n)⟫_ℂ]
      · simp only [F]
        rw [Set.indicator_of_notMem hpb, Set.indicator_of_notMem hpb]; simp
  -- the forms tend to zero in every fiber
  have hweak : ∀ c : X.h, Tendsto (fun n => ‖⟪c, φ n⟫_ℂ‖ ^ 2) atTop (nhds 0) := fun c => by
    have h2 := (hφ.inner_products_summable c).tendsto_atTop_zero
    refine h2.congr fun n => ?_
    rw [norm_inner_symm]
  have hpt : ∀ p, Tendsto (fun n => ‖⟪φ n, t p (φ n)⟫_ℂ‖) atTop (nhds 0) := fun p => by
    refine Metric.tendsto_atTop'.2 fun e he => ?_
    obtain ⟨s, κ, hκ, hs⟩ := compact_form (hc p) (half_pos he)
    have h2 : Tendsto (fun n => κ * ∑ c ∈ s, ‖⟪c, φ n⟫_ℂ‖ ^ 2) atTop (nhds 0) := by
      have := (tendsto_finset_sum s fun c _ => hweak c).const_mul κ
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    have h3 := hs (φ n)
    rw [hφ.norm_eq_one n] at h3
    linarith [hN n hn.le]
  obtain ⟨C, hC⟩ := hb
  have h2 : Tendsto (fun n => ∫ p, F n p) atTop (nhds (∫ _ : ℝ × ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence ((Metric.ball (0 : ℝ × ℝ) 1).indicator fun _ => C) (fun n => ?_) ?_ (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · have hcont : Continuous fun p => ‖⟪φ n, t p (φ n)⟫_ℂ‖ := (continuous_const.inner (ht.clm_apply continuous_const)).norm
      exact (hcont.measurable.indicator measurableSet_ball).aestronglyMeasurable
    · exact (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
    · simp only [F]
      by_cases hpb : p ∈ Metric.ball (0 : ℝ × ℝ) 1
      · rw [Set.indicator_of_mem hpb, Set.indicator_of_mem hpb, norm_norm]
        calc _ ≤ ‖φ n‖ * ‖t p (φ n)‖ := norm_inner_le_norm _ _
          _ ≤ ‖φ n‖ * (‖t p‖ * ‖φ n‖) := by gcongr; exact (t p).le_opNorm _
          _ ≤ C := by rw [hφ.norm_eq_one n, one_mul, mul_one]; exact hC p
      · rw [Set.indicator_of_notMem hpb, Set.indicator_of_notMem hpb, norm_zero]
    · simp only [F]
      by_cases hpb : p ∈ Metric.ball (0 : ℝ × ℝ) 1
      · simp only [Set.indicator_of_mem hpb]; exact hpt p
      · simp only [Set.indicator_of_notMem hpb]; exact tendsto_const_nhds
  rw [integral_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds hε)] with n hn τ
  exact (h1 n τ).trans hn.le

/-! ### No orthonormal sequence of eigenvectors has masses that converge to another number than a sum of at least two masses -/

/-- What the towers give for sequences of particle vectors that fade away. -/
def FadingTowers : Prop := ∀ (u : ℕ → T.H) (y : ℝ), (∀ n, ‖u n‖ ≤ 1) → (∀ n, u n ∈ T.particles) → (∀ n, T.spec (u n) {k | y < k.2.2} = 0) → Fading X u →
  ∃ (𝒰 : Ultrafilter ℕ) (Y : ℝ) (k₀ : ℕ) (C₁ : ℝ), (𝒰 : Filter ℕ) ≤ atTop ∧ 0 ≤ C₁ ∧ TowerOutput X 𝒰 u Y k₀ C₁ True

theorem no_sequence (hT : FadingTowers X) {μ₀ : ℝ} (hμ₀ : ∀ s : Multiset ℝ, 2 ≤ Multiset.card s → (∀ μ ∈ s, T.IsMass μ) → μ₀ ≠ s.sum) {φ : ℕ → X.h} (hφ : Orthonormal ℂ φ) {m : ℕ → ℝ}
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, X.pr {m n} (φ n) = φ n) (hlim : Tendsto m atTop (nhds μ₀)) : False := by
  choose u hu1 hu2 hu3 using fun n => exists_packet X (φ n)
  have hu4 := fun n => packet_facts X (hm0 n) (hm n) (hu1 n) (hu2 n)
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  have hmM : ∀ n, m n ≤ M := fun n => hM ⟨n, rfl⟩
  obtain ⟨𝒰, Y, k₀, C₁, h𝒰, hC₁, hout⟩ := hT u (M + 2) (fun n => by rw [hu3, hφ.norm_eq_one]) (fun n => (hu4 n).2.1)
    (fun n => measure_mono_null (fun k (hk : M + 2 < k.2.2) => show m n + 2 < k.2.2 by linarith [hmM n]) (hu4 n).2.2) (packets_fade X hφ hm hu2)
  obtain ⟨F, hF, hg⟩ := end_sum X 𝒰 u Y k₀ C₁ hC₁ True hout (ε := 1 / 2) (by norm_num)
  have hμF : μ₀ ∉ (F : Set ℝ) := fun h => by
    obtain ⟨s, -, h2, h3, h4⟩ := hF μ₀ (Finset.mem_coe.1 h)
    exact hμ₀ s (h2 trivial) h3 h4
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hμF)
  obtain ⟨g, V, g1, g2, g3, g4, g5, g6⟩ := exists_far_bump F (half_pos hδ)
  have hnear : ∀ᶠ n in atTop, dist (m n) μ₀ < δ / 2 := (Metric.tendsto_nhds.1 hlim) _ (half_pos hδ)
  obtain ⟨n, hn1, hn2⟩ := ((hg g V g1 g2 g3 g4 g5).and (h𝒰 hnear)).exists
  rw [packet_mass (hu4 n).1 (by rw [hu3, hφ.norm_eq_one]), g6 (m n)] at hn1
  · norm_num at hn1
  · intro h
    obtain ⟨z, hz, hz'⟩ := Metric.mem_thickening_iff.1 h
    refine hball (Metric.mem_ball.2 ?_) hz
    calc dist z μ₀ ≤ dist z (m n) + dist (m n) μ₀ := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by rwa [dist_comm]) hn2
      _ = δ := add_halves δ

/-- The mass of a particle has eigenvectors at rest. -/
theorem exists_eigen {μ : ℝ} (h : T.IsMass μ) : ∃ e : X.h, ‖e‖ = 1 ∧ X.pr {μ} e = e := by
  obtain ⟨hμ, hne⟩ := h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hE := (HR.mem_massSpace T (measurableSet_singleton μ) x).1 hx
  have hmm := measurable_mass (measurableSet_singleton μ)
  have hvac : ⟪T.vac, x⟫_ℂ = 0 := by
    rw [← hE, ← T.E_symm _ hmm]
    have : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
      have hs : T.spec T.vac = Measure.dirac 0 := by
        haveI := T.spec_finite T.vac
        refine HR.measure_ext_mink fun a => ?_
        rw [← HR.spec_ph, HR.U_vac, vac_self, integral_dirac]
        simp [mink, HR.ph]
      refine HR.E_eq_zero T hmm ?_
      rw [hs, Measure.dirac_apply' _ hmm, Set.indicator_of_notMem]
      intro h
      have : mass 0 = μ := h
      rw [HR.mass_zero] at this; linarith
    rw [this, inner_zero_left]
  have h1 : ∃ e : X.h, e ≠ 0 ∧ X.pr {μ} e = e := by
    by_contra hcon
    push Not at hcon
    have h2 : X.toFun x = 0 := by
      refine Lp.ext ?_
      filter_upwards [X.mass {μ} (measurableSet_singleton μ) x, Lp.coeFn_zero X.h 2 (volume : Measure (ℝ × ℝ))] with p h3 h4
      rw [hE] at h3
      rw [h4]
      by_contra h5
      exact hcon _ h5 h3.symm
    have h3 := X.isometry x hvac
    rw [h2, norm_zero] at h3
    exact hx0 (norm_eq_zero.1 h3.symm)
  obtain ⟨e, he, hpe⟩ := h1
  exact ⟨((‖e‖⁻¹ : ℝ) : ℂ) • e, by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he)], by rw [map_smul, hpe]⟩

/-- Eigenvectors for different masses are orthogonal. -/
theorem eigen_orth {μ ν : ℝ} (h : μ ≠ ν) {e f : X.h} (he : X.pr {μ} e = e) (hf : X.pr {ν} f = f) : ⟪e, f⟫_ℂ = 0 := by
  rw [← he, ← hf, pr_symm X (measurableSet_singleton μ), ← pr_inter X (measurableSet_singleton μ) (measurableSet_singleton ν)]
  have h1 : ({μ} : Set ℝ) ∩ {ν} = ∅ := by ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl h2; exact h h2
  rw [h1]
  have h2 : X.pr ∅ f = 0 := by
    have := norm_pr_sq X MeasurableSet.empty f
    rw [measureReal_empty] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  rw [h2, inner_zero_right]

/-- An infinite-dimensional space has an orthonormal sequence. -/
theorem exists_orthonormal_seq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (h : ¬ FiniteDimensional ℂ V) : ∃ φ : ℕ → V, Orthonormal ℂ φ := by
  let b := Module.Basis.ofVectorSpace ℂ V
  haveI : Infinite (Module.Basis.ofVectorSpaceIndex ℂ V) := by
    by_contra hfin
    haveI := not_infinite_iff_finite.1 hfin
    exact h (Module.Finite.of_basis b)
  let f : ℕ → V := fun n => b (Infinite.natEmbedding _ n)
  have hf : LinearIndependent ℂ f := b.linearIndependent.comp _ (Infinite.natEmbedding _).injective
  exact ⟨InnerProductSpace.gramSchmidtNormed ℂ f, InnerProductSpace.gramSchmidtNormed_orthonormal hf⟩

/-- Vectors with the same spectral measure whose translates are orthogonal have orthogonal wave functions of the same length. -/
theorem fibers_orth {x y : T.H} (hx : ⟪T.vac, x⟫_ℂ = 0) (hy : ⟪T.vac, y⟫_ℂ = 0) (h : ∀ a, ⟪x, T.U a y⟫_ℂ = 0) : ∀ᵐ p, ⟪X.toFun x p, X.toFun y p⟫_ℂ = 0 := by
  have h' : ∀ a, ⟪y, T.U a x⟫_ℂ = 0 := fun a => by
    have := h (-a)
    rw [← HR.U_adjoint, ← inner_conj_symm] at this
    exact (map_eq_zero _).1 this
  have hint : ∀ z : T.H, Integrable fun p => ‖X.toFun z p‖ ^ 2 := fun z => by
    have := (Lp.memLp (X.toFun z)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa using this
  -- the spectral measures of the sums
  have key : ∀ c : ℂ, ‖c‖ = 1 → ∀ᵐ p, ‖X.toFun (x + c • y) p‖ ^ 2 = ‖X.toFun x p‖ ^ 2 + ‖X.toFun y p‖ ^ 2 := fun c hc => by
    have hcc : (starRingEnd ℂ) c * c = 1 := by rw [mul_comm, RCLike.mul_conj, hc]; simp
    have hs : T.spec (x + c • y) = T.spec x + T.spec y := by
      haveI := T.spec_finite x
      haveI := T.spec_finite y
      haveI := T.spec_finite (x + c • y)
      refine HR.measure_ext_mink fun a => ?_
      have hi : ∀ z, Integrable (fun k => HR.ph (mink k a)) (T.spec z) := fun z => by
        haveI := T.spec_finite z
        exact (integrable_const (1 : ℝ)).mono' (HR.continuous_ph.comp (HR.continuous_mink.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable (Eventually.of_forall fun _ => (HR.norm_ph _).le)
      rw [integral_add_measure (hi x) (hi y), ← HR.spec_ph, ← HR.spec_ph, ← HR.spec_ph, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, h a, h' a,
        ← mul_assoc, hcc]
      ring
    have hv : ⟪T.vac, x + c • y⟫_ℂ = 0 := by rw [inner_add_right, inner_smul_right, hx, hy]; simp
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hint _) ((hint x).add (hint y)) fun A hA _ => ?_
    haveI := T.spec_finite x
    haveI := T.spec_finite y
    have e1 : ∫ p in A, (‖X.toFun x p‖ ^ 2 + ‖X.toFun y p‖ ^ 2) = (∫ p in A, ‖X.toFun x p‖ ^ 2) + (∫ p in A, ‖X.toFun y p‖ ^ 2) := integral_add (hint x).integrableOn (hint y).integrableOn
    rw [e1, ← spec_mom X hv hA, ← spec_mom X hx hA, ← spec_mom X hy hA, hs, measureReal_add_apply]
  have hadd : ∀ c : ℂ, ∀ᵐ p, X.toFun (x + c • y) p = X.toFun x p + c • X.toFun y p := fun c => by
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (X.toFun x) (c • X.toFun y), Lp.coeFn_smul c (X.toFun y)] with p h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
  filter_upwards [key 1 (by simp), key Complex.I (by simp), hadd 1, hadd Complex.I] with p h1 h2 h3 h4
  rw [h3, @norm_add_sq ℂ] at h1
  rw [h4, @norm_add_sq ℂ, norm_smul, Complex.norm_I, one_mul, inner_smul_right] at h2
  rw [one_smul] at h1
  refine Complex.ext ?_ ?_
  · have : RCLike.re ⟪X.toFun x p, X.toFun y p⟫_ℂ = 0 := by linarith
    exact this
  · have : RCLike.re (Complex.I * ⟪X.toFun x p, X.toFun y p⟫_ℂ) = 0 := by linarith
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, neg_eq_zero] at this
    exact this

/-- **The multiplicity** of a mass is at most the dimension of its eigenspace at rest. -/
theorem multiplicity_le {μ : ℝ} (hμ : 0 < μ) [FiniteDimensional ℂ (LinearMap.range (X.pr {μ}).toLinearMap)] : T.MultiplicityLE ⊤ μ (Module.finrank ℂ (LinearMap.range (X.pr {μ}).toLinearMap)) := by
  intro n ψ h1 h2 h3
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hmm := measurable_mass (measurableSet_singleton μ)
  have hE : ∀ i, T.E {k | mass k ∈ ({μ} : Set ℝ)} (ψ i) = ψ i := fun i => (HR.mem_massSpace T (measurableSet_singleton μ) _).1 (h1 i).1.1
  have hs : T.spec T.vac = Measure.dirac 0 := by
    haveI := T.spec_finite T.vac
    refine HR.measure_ext_mink fun a => ?_
    rw [← HR.spec_ph, HR.U_vac, vac_self, integral_dirac]
    simp [mink, HR.ph]
  have hvE : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
    refine HR.E_eq_zero T hmm ?_
    rw [hs, Measure.dirac_apply' _ hmm, Set.indicator_of_notMem]
    intro h
    have : mass 0 = μ := h
    rw [HR.mass_zero] at this; linarith
  have hvac : ∀ i, ⟪T.vac, ψ i⟫_ℂ = 0 := fun i => by rw [← hE i, ← T.E_symm _ hmm, hvE, inner_zero_left]
  have hint : ∀ z : T.H, Integrable fun p => ‖X.toFun z p‖ ^ 2 := fun z => by
    have := (Lp.memLp (X.toFun z)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa using this
  -- the wave functions
  have a1 : ∀ᵐ p, ∀ i, X.pr {μ} (X.toFun (ψ i) p) = X.toFun (ψ i) p := ae_all_iff.2 fun i => by
    filter_upwards [X.mass {μ} (measurableSet_singleton μ) (ψ i)] with p hp
    rw [hE] at hp; exact hp.symm
  have a2 : ∀ᵐ p, ∀ i j, ‖X.toFun (ψ i) p‖ ^ 2 = ‖X.toFun (ψ j) p‖ ^ 2 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hint _) (hint _) fun A hA _ => ?_
    rw [← spec_mom X (hvac i) hA, ← spec_mom X (hvac j) hA, h2 i j]
  have a3 : ∀ᵐ p, ∀ i j, i ≠ j → ⟪X.toFun (ψ i) p, X.toFun (ψ j) p⟫_ℂ = 0 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun p h => absurd hij h
    · filter_upwards [fibers_orth X (hvac i) (hvac j) (h3 i j hij)] with p hp _ using hp
  let i₀ : Fin n := ⟨0, hn⟩
  have a4 : ∃ᵐ p, X.toFun (ψ i₀) p ≠ 0 := by
    intro hcon
    refine (h1 i₀).2 ?_
    have h4 : X.toFun (ψ i₀) = 0 := Lp.ext (by filter_upwards [hcon, Lp.coeFn_zero X.h 2 (volume : Measure (ℝ × ℝ))] with p hp h5; rw [h5]; exact not_not.1 hp)
    have h5 := X.isometry _ (hvac i₀)
    rw [h4, norm_zero] at h5
    exact norm_eq_zero.1 h5.symm
  obtain ⟨p, hp0, hp1, hp2, hp3⟩ := (a4.and_eventually (a1.and (a2.and a3))).exists
  let v : Fin n → LinearMap.range (X.pr {μ}).toLinearMap := fun i => ⟨X.toFun (ψ i) p, ⟨X.toFun (ψ i) p, hp1 i⟩⟩
  have hv : LinearIndependent ℂ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i h => ?_) fun i j hij => hp3 i j hij
    have h4 : X.toFun (ψ i) p = 0 := congrArg Subtype.val h
    have h5 := hp2 i₀ i
    rw [h4, norm_zero] at h5
    exact hp0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h5.trans (by norm_num))))
  simpa using hv.fintype_card_le_finrank

/-- **The reduction of Corollary 6.16**: if the towers exist for fading sequences of particle vectors, the masses are discrete. -/
theorem masses_of_towers (hT : FadingTowers X) : T.MassesDiscrete := by
  intro μ₀ hμ₀
  -- near `μ₀` there is no other mass
  have h1 : ∃ δ > 0, ∀ μ, |μ - μ₀| < δ → T.IsMass μ → μ = μ₀ := by
    by_contra hcon
    push Not at hcon
    let Q := {μ : ℝ // T.IsMass μ ∧ μ ≠ μ₀}
    have hstep : ∀ δ : ℝ, 0 < δ → ∃ μ : Q, |μ.1 - μ₀| < δ := fun δ hδ => by
      obtain ⟨μ, h1, h2, h3⟩ := hcon δ hδ
      exact ⟨⟨μ, h2, h3⟩, h1⟩
    haveI : Nonempty Q := ⟨(hstep 1 one_pos).choose⟩
    choose! f hf using hstep
    let seq : ℕ → Q := fun n => Nat.rec (f 1) (fun n q => f (min |q.1 - μ₀| (1 / ((n : ℝ) + 2)))) n
    have hpos : ∀ n, 0 < min |(seq n).1 - μ₀| (1 / ((n : ℝ) + 2)) := fun n => lt_min (abs_pos.2 (sub_ne_zero.2 (seq n).2.2)) (by positivity)
    have hs : ∀ n, |(seq (n + 1)).1 - μ₀| < min |(seq n).1 - μ₀| (1 / ((n : ℝ) + 2)) := fun n => hf _ (hpos n)
    have hanti : StrictAnti fun n => |(seq n).1 - μ₀| := strictAnti_nat_of_succ_lt fun n => (hs n).trans_le (min_le_left _ _)
    have hinj : ∀ i j, i ≠ j → (seq i).1 ≠ (seq j).1 := fun i j hij h => hij (hanti.injective (by simp only [h]))
    have hlim : Tendsto (fun n => (seq n).1) atTop (nhds μ₀) := by
      rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ((hs n).trans_le (min_le_right _ _)).le) ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]; push_cast; congr 1; ring
    choose φ hφ1 hφ2 using fun n => exists_eigen X (seq n).2.1
    exact no_sequence X hT hμ₀ (φ := φ) ⟨hφ1, fun i j hij => eigen_orth X (hinj i j hij) (hφ2 i) (hφ2 j)⟩ (fun n => (seq n).2.1.1) hφ2 hlim
  obtain ⟨δ, hδ, h1⟩ := h1
  refine ⟨δ, hδ, (Set.finite_singleton μ₀).subset fun μ hμ => h1 μ hμ.1 hμ.2, fun μ hμ hmass => ?_⟩
  obtain rfl := h1 μ hμ hmass
  by_cases hfin : FiniteDimensional ℂ (LinearMap.range (X.pr {μ}).toLinearMap)
  · exact ⟨_, multiplicity_le X hmass.1⟩
  · exfalso
    obtain ⟨φ, hφ⟩ := exists_orthonormal_seq hfin
    refine no_sequence X hT hμ₀ (φ := fun n => (φ n : X.h)) (m := fun _ => μ) ⟨fun n => hφ.1 n, fun i j hij => hφ.2 hij⟩ (fun _ => hmass.1) (fun n => ?_) tendsto_const_nhds
    obtain ⟨e, he⟩ := (φ n).2
    rw [← he]
    change X.pr {μ} (X.pr {μ} e) = X.pr {μ} e
    rw [← pr_inter X (measurableSet_singleton μ) (measurableSet_singleton μ), Set.inter_self]

end

end IsingCompleteness.Fin6
