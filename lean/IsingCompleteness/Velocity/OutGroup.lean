-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ApproxDefs
public import IsingCompleteness.Velocity.MainMass

/-!
# Boosted particle states with velocities in disjoint sets

1. A boost acts on the velocities of the open unit disc by a continuous injective map.
2. Particle states of bounded energy have velocities in a compact subset of the open unit disc, because their mass is at least `T.m`.
3. So the boosted states have velocities in the images of these compact sets, and these images have small neighbourhoods with disjoint closures.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

namespace OutGroup
open HR

/-! ### The boosts on velocities -/

/-- The action of a boost on velocities. -/
noncomputable def velB (j : Fin 2) (η : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := velocityOf (boostMap j η (v.1, v.2, 1))

lemma boostMap_smul (j : Fin 2) (η c : ℝ) (k : Vec3) : boostMap j η (c • k) = c • boostMap j η k := (boostLE j η).map_smul c k

lemma velocityOf_smul {c : ℝ} (hc : c ≠ 0) (k : Vec3) : velocityOf (c • k) = velocityOf k := by
  simp only [velocityOf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_div_mul_left _ _ hc]

lemma velocityOf_boost (j : Fin 2) (η : ℝ) {k : Vec3} (hk : k.2.2 ≠ 0) : velocityOf (boostMap j η k) = velB j η (velocityOf k) := by
  have h : k = k.2.2 • (((velocityOf k).1, (velocityOf k).2, (1 : ℝ)) : Vec3) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change k.1 = k.2.2 * (k.1 / k.2.2)
      field_simp
    · change k.2.1 = k.2.2 * (k.2.1 / k.2.2)
      field_simp
    · change k.2.2 = k.2.2 * 1
      ring
  have h1 : velocityOf (boostMap j η k) = velocityOf (boostMap j η (k.2.2 • (((velocityOf k).1, (velocityOf k).2, (1 : ℝ)) : Vec3))) := congrArg (fun q => velocityOf (boostMap j η q)) h
  rw [h1, boostMap_smul, velocityOf_smul hk]
  rfl

lemma velB_den (j : Fin 2) (η : ℝ) {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 < 1) : 0 < (boostMap j η (v.1, v.2, 1)).2.2 := by
  unfold boostMap
  split_ifs
  · exact hyp_pos (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg v.2]) zero_le_one) η
  · exact hyp_pos (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg v.1]) zero_le_one) η

lemma velB_zero (j : Fin 2) (v : ℝ × ℝ) : velB j 0 v = v := by
  rw [velB, boostMap_zero]
  simp [velocityOf]

lemma velB_neg (j : Fin 2) (η : ℝ) {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 < 1) : velB j (-η) (velB j η v) = v := by
  rw [velB.eq_1 j η v, ← velocityOf_boost j (-η) (velB_den j η hv).ne', boostMap_cancel_neg]
  simp [velocityOf]

lemma continuousAt_velB (j : Fin 2) {z : ℝ × (ℝ × ℝ)} (hz : z.2.1 ^ 2 + z.2.2 ^ 2 < 1) : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => velB j z.1 z.2) z := by
  have h1 : Continuous fun z : ℝ × (ℝ × ℝ) => boostMap j z.1 (z.2.1, z.2.2, 1) := by
    unfold boostMap
    split_ifs <;> fun_prop
  have h2 := (velB_den j z.1 hz).ne'
  exact (h1.fst.continuousAt.div h1.snd.snd.continuousAt h2).prodMk (h1.snd.fst.continuousAt.div h1.snd.snd.continuousAt h2)

lemma continuousAt_velB' (j : Fin 2) (η : ℝ) {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 < 1) : ContinuousAt (velB j η) v :=
  ContinuousAt.comp (f := fun v : ℝ × ℝ => ((η, v) : ℝ × (ℝ × ℝ))) (continuousAt_velB j (z := (η, v)) hv) (by fun_prop)

lemma energy_boost (j : Fin 2) (η y : ℝ) {k : Vec3} (hk : k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2) (hk0 : 0 ≤ k.2.2) (hy : k.2.2 ≤ y) : (boostMap j η k).2.2 ≤ (|Real.sinh η| + Real.cosh η) * y := by
  have key : ∀ q : ℝ, q ^ 2 ≤ k.2.2 ^ 2 → Real.sinh η * q + Real.cosh η * k.2.2 ≤ (|Real.sinh η| + Real.cosh η) * y := fun q hq => by
    have h1 : |q| ≤ k.2.2 := abs_le_of_sq_le_sq hq hk0
    have h2 : Real.sinh η * q ≤ |Real.sinh η| * y := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1.trans hy) (abs_nonneg _))
    have h3 : Real.cosh η * k.2.2 ≤ Real.cosh η * y := mul_le_mul_of_nonneg_left hy (Real.cosh_pos η).le
    linarith
  unfold boostMap
  split_ifs
  · exact key k.1 (by nlinarith [sq_nonneg k.2.1])
  · exact key k.2.1 (by nlinarith [sq_nonneg k.1])

/-! ### Particle states -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

lemma vac_particles {x : T.H} (hx : x ∈ T.particles) : ⟪T.vac, x⟫_ℂ = 0 := by
  have h1 : T.particles ≤ (ℂ ∙ T.vac)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (Submodule.isClosed_orthogonal _)
    have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := measurable_shell μ
    have hu' := (mem_massSpace T (measurableSet_singleton μ) u).1 hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hu', ← T.E_symm _ hmeas]
    have h2 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
      refine E_eq_zero T hmeas ?_
      rw [spec_vac, Measure.dirac_apply' _ hmeas]
      have h3 : (0 : Vec3) ∉ {k | mass k ∈ ({μ} : Set ℝ)} := fun h4 => (ne_of_lt (show (0 : ℝ) < μ from hμ)) (mass_zero.symm.trans h4)
      exact Set.indicator_of_notMem h3 _
    rw [h2, inner_zero_left]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hx)

/-- Boosts map particle states to particle states. -/
lemma boost_mem (j : Fin 2) (η : ℝ) {x : T.H} (hx : x ∈ T.particles) : T.boost j η x ∈ T.particles := by
  have h1 : T.particles ≤ T.particles.comap (T.boost j η).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) ((Submodule.isClosed_topologicalClosure _).preimage (T.boost j η).continuous)
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_))
    change T.boost j η u ∈ T.massSpace {μ}
    have h2 : {k | boostMap j η k ∈ {k | mass k ∈ ({μ} : Set ℝ)}} = {k | mass k ∈ ({μ} : Set ℝ)} := Set.ext fun k => by
      change mass (boostMap j η k) ∈ ({μ} : Set ℝ) ↔ mass k ∈ ({μ} : Set ℝ)
      rw [mass_boost]
    rw [mem_massSpace T (measurableSet_singleton μ), E_boost T j η (measurable_shell μ), h2, (mem_massSpace T (measurableSet_singleton μ) u).1 hu]
  exact h1 hx

/-- The energies and momenta of particle states lie above the mass shell of `T.m`. -/
lemma ae_particle {x : T.H} (hx : x ∈ T.particles) : ∀ᵐ k ∂(T.spec x), 0 < k.2.2 ∧ T.m ^ 2 + (k.1 ^ 2 + k.2.1 ^ 2) ≤ k.2.2 ^ 2 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (T.gap x (vac_particles hx)), measure_eq_zero_iff_ae_notMem.1 (T.spec_cone x)] with k a1 a2
  have a3 : T.m ≤ mass k := not_lt.1 a1
  have a4 : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := not_not.1 a2
  have a5 : T.m ^ 2 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := (Real.le_sqrt' T.m_pos).1 a3
  have a6 : 0 < T.m ^ 2 := pow_pos T.m_pos 2
  refine ⟨a4.1.lt_of_ne fun h0 => ?_, by linarith⟩
  rw [← h0] at a5
  nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]

/-- The velocities of particle states of bounded energy lie in a compact subset of the open unit disc. -/
lemma exists_disc {x : T.H} {K : Set (ℝ × ℝ)} (hx : x ∈ T.particles) (h : T.VelocityIn x K) : ∃ K₀ ⊆ K, (∀ v ∈ K₀, v.1 ^ 2 + v.2 ^ 2 < 1) ∧ T.VelocityIn x K₀ := by
  obtain ⟨hK, hv, y, hy⟩ := h
  have hm := T.m_pos
  set y' : ℝ := max y T.m with hy'
  have hy0 : 0 < y' := hm.trans_le (le_max_right _ _)
  have hr : 0 < T.m ^ 2 / y' ^ 2 := by positivity
  refine ⟨K ∩ {v | v.1 ^ 2 + v.2 ^ 2 ≤ 1 - T.m ^ 2 / y' ^ 2}, Set.inter_subset_left, fun v hv => ?_, hK.inter_right (isClosed_le (by fun_prop) continuous_const), ?_, y, hy⟩
  · have h1 : v.1 ^ 2 + v.2 ^ 2 ≤ 1 - T.m ^ 2 / y' ^ 2 := hv.2
    linarith
  · have h1 : ∀ᵐ k ∂(T.spec x), velocityOf k ∈ K ∩ {v | v.1 ^ 2 + v.2 ^ 2 ≤ 1 - T.m ^ 2 / y' ^ 2} := by
      filter_upwards [ae_particle hx, measure_eq_zero_iff_ae_notMem.1 hv, measure_eq_zero_iff_ae_notMem.1 hy] with k a1 a2 a3
      have b2 : velocityOf k ∈ K := not_not.1 a2
      have b3 : k.2.2 ≤ y' := (not_lt.1 a3).trans (le_max_left _ _)
      refine ⟨b2, ?_⟩
      change (k.1 / k.2.2) ^ 2 + (k.2.1 / k.2.2) ^ 2 ≤ 1 - T.m ^ 2 / y' ^ 2
      have c1 : 0 < k.2.2 ^ 2 := pow_pos a1.1 2
      rw [div_pow, div_pow, ← add_div, div_le_iff₀ c1]
      have c2 : T.m ^ 2 / y' ^ 2 * k.2.2 ^ 2 ≤ T.m ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a1.1.le b3 2) (sq_nonneg _)
      linarith [a1.2]
    exact ae_iff.1 h1

lemma measurable_velocityOf : Measurable velocityOf := by unfold velocityOf; fun_prop

/-- The velocities of a boosted state. -/
lemma velocityIn_boost {x : T.H} {K : Set (ℝ × ℝ)} (hx : x ∈ T.particles) (hK : ∀ v ∈ K, v.1 ^ 2 + v.2 ^ 2 < 1) (h : T.VelocityIn x K) (j : Fin 2) (η : ℝ) :
    T.VelocityIn (T.boost j η x) (velB j η '' K) := by
  obtain ⟨hc, hv, y, hy⟩ := h
  have hc' : IsCompact (velB j η '' K) := hc.image_of_continuousOn fun v hv => (continuousAt_velB' j η (hK v hv)).continuousWithinAt
  refine ⟨hc', ?_, (|Real.sinh η| + Real.cosh η) * y, ?_⟩
  · have hm : MeasurableSet {k | velocityOf k ∉ velB j η '' K} := (measurable_velocityOf hc'.measurableSet).compl
    rw [spec_boost_apply T j η x hm]
    have h1 : ∀ᵐ k ∂(T.spec x), velocityOf (boostMap j η k) ∈ velB j η '' K := by
      filter_upwards [ae_particle hx, measure_eq_zero_iff_ae_notMem.1 hv] with k a1 a2
      rw [velocityOf_boost j η a1.1.ne']
      exact Set.mem_image_of_mem _ (not_not.1 a2)
    exact ae_iff.1 h1
  · have hm : MeasurableSet {k : Vec3 | (|Real.sinh η| + Real.cosh η) * y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
    rw [spec_boost_apply T j η x hm]
    have h1 : ∀ᵐ k ∂(T.spec x), ¬ (|Real.sinh η| + Real.cosh η) * y < (boostMap j η k).2.2 := by
      filter_upwards [ae_particle hx, measure_eq_zero_iff_ae_notMem.1 hy] with k a1 a2
      exact not_lt.2 (energy_boost j η y (by nlinarith [a1.2, sq_nonneg T.m]) a1.1.le (not_lt.1 a2))
    have h2 := ae_iff.1 h1
    simp only [not_not] at h2
    exact h2

/-! ### Neighbourhoods of finitely many disjoint compact sets -/

lemma exists_nbhds {n : ℕ} {K : Fin n → Set (ℝ × ℝ)} (hK : ∀ i, IsCompact (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ D : Fin n → Set (ℝ × ℝ), (∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ K i ⊆ D i) ∧ ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j)) := by
  have h1 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i j, i ≠ j → Disjoint (Metric.cthickening δ (K i)) (Metric.cthickening δ (K j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun δ h => absurd hij h
    · obtain ⟨δ₀, hδ₀, h2⟩ := (hd i j hij).exists_cthickenings (hK i) (hK j).isClosed
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ₀)] with δ hδ _
      exact h2.mono (Metric.cthickening_mono (le_of_lt hδ) _) (Metric.cthickening_mono (le_of_lt hδ) _)
  obtain ⟨δ, h2, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨fun i => Metric.thickening δ (K i), fun i => ⟨Metric.isOpen_thickening, (hK i).isBounded.thickening, Metric.self_subset_thickening hδ _⟩,
    fun i j hij => (h2 i j hij).mono (Metric.closure_thickening_subset_cthickening _ _) (Metric.closure_thickening_subset_cthickening _ _)⟩

end

end OutGroup

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ} {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H}

/-- Boosts map such families to such families, with other sets. -/
theorem adapted_boost (h : Adapted T D K x) (j : Fin 2) (η : ℝ) : ∃ D' K', Adapted T D' K' (fun i => T.boost j η (x i)) := by
  choose K₀ hsub hdisc hvel using fun i => OutGroup.exists_disc (h.particle i) (h.velocity i)
  have h1 := fun i => OutGroup.velocityIn_boost (h.particle i) (hdisc i) (hvel i) j η
  obtain ⟨D', h2, h3⟩ := OutGroup.exists_nbhds (fun i => (h1 i).1) fun i l hil => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, huv⟩
    have e : u = v := by
      rw [← OutGroup.velB_neg j η (hdisc l u hu), huv, OutGroup.velB_neg j η (hdisc i v hv)]
    subst e
    exact Set.disjoint_left.1 (h.disjoint i l hil) (subset_closure ((h.region i).2.2 (hsub i hv))) (subset_closure ((h.region l).2.2 (hsub l hu)))
  exact ⟨D', _, fun i => OutGroup.boost_mem j η (h.particle i), h2, h3, h1⟩

/-- Small boosts need no other open sets. -/
theorem adapted_boost_small (h : Adapted T D K x) (j : Fin 2) : ∃ b > 0, ∀ η : ℝ, |η| ≤ b → ∃ K', Adapted T D K' (fun i => T.boost j η (x i)) := by
  choose K₀ hsub hdisc hvel using fun i => OutGroup.exists_disc (h.particle i) (h.velocity i)
  have h1 : ∀ᶠ η : ℝ in nhds 0, ∀ i, ∀ v ∈ K₀ i, OutGroup.velB j η v ∈ D i := by
    refine eventually_all.2 fun i => (hvel i).1.eventually_forall_of_forall_eventually fun v hv => ?_
    refine (OutGroup.continuousAt_velB j (z := (0, v)) (hdisc i v hv)).eventually_mem ((h.region i).1.mem_nhds ?_)
    change OutGroup.velB j 0 v ∈ D i
    rw [OutGroup.velB_zero]
    exact (h.region i).2.2 (hsub i hv)
  obtain ⟨b, hb, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨b / 2, half_pos hb, fun η hη => ⟨fun i => OutGroup.velB j η '' K₀ i, fun i => OutGroup.boost_mem j η (h.particle i), fun i => ⟨(h.region i).1, (h.region i).2.1, ?_⟩, h.disjoint,
    fun i => OutGroup.velocityIn_boost (h.particle i) (hdisc i) (hvel i) j η⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  exact h2 (by rw [Real.dist_eq, sub_zero]; linarith) i v hv

end

end IsingCompleteness.VelMain
