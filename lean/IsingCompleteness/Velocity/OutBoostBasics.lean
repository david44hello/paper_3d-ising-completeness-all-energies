-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutEnergy
public import IsingCompleteness.Slow.FibersSpec

/-!
# Boosts of adapted states

For small rapidities the boosted particle states are adapted to the same sets `D i`, with other compact sets of velocities. The case without particles.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ}

lemma particles_vac {x : T.H} (hx : x ∈ T.particles) : ⟪T.vac, x⟫_ℂ = 0 := by
  have h1 : T.particles ≤ (ℂ ∙ T.vac)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (Submodule.isClosed_orthogonal _)
    have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := HR.measurable_shell μ
    have hu' := (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hu', ← T.E_symm _ hmeas]
    have h2 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
      refine HR.E_eq_zero T hmeas ?_
      rw [spec_vac, Measure.dirac_apply' _ hmeas]
      have h3 : (0 : Vec3) ∉ {k | mass k ∈ ({μ} : Set ℝ)} := fun h4 => (ne_of_lt (show (0 : ℝ) < μ from hμ)) (HR.mass_zero.symm.trans h4)
      exact Set.indicator_of_notMem h3 _
    rw [h2, inner_zero_left]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hx)

/-- A boost maps particle states to particle states. -/
lemma boost_particles (j : Fin 2) (η : ℝ) {x : T.H} (hx : x ∈ T.particles) : T.boost j η x ∈ T.particles := by
  have hcl : IsClosed (T.particles : Set T.H) := Submodule.isClosed_topologicalClosure _
  have h1 : T.particles ≤ T.particles.comap (T.boost j η).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (hcl.preimage (T.boost j η).continuous)
    have hu' := (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu
    have h2 : T.boost j η u ∈ T.massSpace {μ} := by
      refine (HR.mem_massSpace T (measurableSet_singleton μ) _).2 ?_
      rw [HR.E_boost T j η (HR.measurable_shell μ)]
      have h3 : {k | boostMap j η k ∈ {k | mass k ∈ ({μ} : Set ℝ)}} = {k | mass k ∈ ({μ} : Set ℝ)} := by
        ext k
        simp only [Set.mem_setOf_eq, HR.mass_boost]
      rw [h3, hu']
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ h2))
  exact h1 hx

/-- The velocity after a boost. -/
noncomputable def velMap (j : Fin 2) (η : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := velocityOf (boostMap j η (v.1, v.2, 1))

lemma boostMap_smul (j : Fin 2) (η c : ℝ) (k : Vec3) : boostMap j η (c • k) = c • boostMap j η k := by
  unfold boostMap
  split_ifs <;> (ext <;> simp <;> ring)

lemma velocityOf_smul {c : ℝ} (hc : c ≠ 0) (k : Vec3) : velocityOf (c • k) = velocityOf k := by
  unfold velocityOf
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]

lemma velocityOf_boost (j : Fin 2) (η : ℝ) {k : Vec3} (hk : 0 < k.2.2) : velocityOf (boostMap j η k) = velMap j η (velocityOf k) := by
  have h1 : k = k.2.2 • (((velocityOf k).1, (velocityOf k).2, 1) : Vec3) := by
    unfold velocityOf
    ext <;> simp [mul_div_cancel₀ _ hk.ne']
  unfold velMap
  conv_lhs => rw [h1, boostMap_smul, velocityOf_smul hk.ne']

lemma velMap_zero (j : Fin 2) (v : ℝ × ℝ) : velMap j 0 v = v := by
  unfold velMap velocityOf boostMap
  split_ifs <;> simp

/-- The energy of the boosted vector `(v, 1)`. -/
noncomputable def denE (j : Fin 2) (p : ℝ × (ℝ × ℝ)) : ℝ := (boostMap j p.1 (p.2.1, p.2.2, 1)).2.2

lemma continuous_boostMap_uncurry (j : Fin 2) : Continuous fun p : ℝ × (ℝ × ℝ) => boostMap j p.1 (p.2.1, p.2.2, 1) := by
  unfold boostMap
  split_ifs
  · exact ((Real.continuous_cosh.comp continuous_fst).mul (by fun_prop)).add ((Real.continuous_sinh.comp continuous_fst).mul continuous_const) |>.prodMk
      ((by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => p.2.2).prodMk (((Real.continuous_sinh.comp continuous_fst).mul (by fun_prop)).add ((Real.continuous_cosh.comp continuous_fst).mul continuous_const)))
  · exact (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => p.2.1).prodMk
      ((((Real.continuous_cosh.comp continuous_fst).mul (by fun_prop)).add ((Real.continuous_sinh.comp continuous_fst).mul continuous_const)).prodMk
        (((Real.continuous_sinh.comp continuous_fst).mul (by fun_prop)).add ((Real.continuous_cosh.comp continuous_fst).mul continuous_const)))

lemma continuous_denE (j : Fin 2) : Continuous (denE j) := (continuous_snd.comp continuous_snd).comp (continuous_boostMap_uncurry j)

lemma denE_zero (j : Fin 2) (v : ℝ × ℝ) : denE j (0, v) = 1 := by
  unfold denE boostMap
  split_ifs <;> simp

lemma continuousAt_velMap (j : Fin 2) {p : ℝ × (ℝ × ℝ)} (hp : denE j p ≠ 0) : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => velMap j p.1 p.2) p := by
  have h1 := continuous_boostMap_uncurry j
  have h2 : ContinuousAt (denE j) p := (continuous_denE j).continuousAt
  exact ((continuous_fst.comp h1).continuousAt.div h2 hp).prodMk (((continuous_fst.comp continuous_snd).comp h1).continuousAt.div h2 hp)

/-- One bound for the energies of finitely many states. -/
lemma exists_cut {x : Fin n → T.H} (h0 : ∀ i, ⟪T.vac, x i⟫_ℂ = 0) (hE : ∀ i, ∃ y : ℝ, T.spec (x i) {k | y < k.2.2} = 0) : ∃ y : ℝ, T.m ≤ y ∧ ∀ i, Fib.Cut T y (x i) := by
  choose y hy using hE
  obtain ⟨B, hB⟩ := Finite.bddAbove_range y
  refine ⟨max T.m B, le_max_left _ _, fun i => ⟨h0 i, measure_mono_null (fun k hk => ?_) (hy i)⟩⟩
  exact lt_of_le_of_lt ((hB ⟨i, rfl⟩).trans (le_max_right _ _)) hk

/-- **Small boosts of adapted states are adapted to the same sets**, with one family of compact sets of velocities. -/
theorem adapted_boost {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} (h : Adapted T D K x) (j : Fin 2) : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ K' : Fin n → Set (ℝ × ℝ), (∀ i, IsCompact (K' i) ∧ K' i ⊆ D i) ∧
    ∀ η : ℝ, |η| ≤ b → Adapted T D K' fun i => T.boost j η (x i) := by
  have h1 : ∀ i, ∀ᶠ η : ℝ in 𝓝 0, ∀ v ∈ K i, 0 < denE j (η, v) ∧ velMap j η v ∈ D i := fun i => by
    refine IsCompact.eventually_forall_of_forall_eventually (P := fun η v => 0 < denE j (η, v) ∧ velMap j η v ∈ D i) (h.velocity i).1 fun v hv => ?_
    have e1 : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0, v), 0 < denE j p := (continuous_denE j).continuousAt.eventually (lt_mem_nhds (by rw [denE_zero]; exact one_pos))
    have e2 : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0, v), velMap j p.1 p.2 ∈ D i := by
      refine (continuousAt_velMap j (p := (0, v)) (by rw [denE_zero]; exact one_ne_zero)).eventually_mem ((h.region i).1.mem_nhds ?_)
      change velMap j 0 v ∈ D i
      rw [velMap_zero]
      exact (h.region i).2.2 hv
    exact e1.and e2
  obtain ⟨b₀, hb₀, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h1)
  set b := min 1 (b₀ / 2) with hbdef
  have hb0 : 0 < b := lt_min one_pos (by positivity)
  have hbb : ∀ η : ℝ, |η| ≤ b → ∀ i, ∀ v ∈ K i, 0 < denE j (η, v) ∧ velMap j η v ∈ D i := fun η hη => by
    refine hb ?_
    rw [Real.dist_eq, sub_zero]
    have := min_le_right 1 (b₀ / 2)
    linarith
  let K' : Fin n → Set (ℝ × ℝ) := fun i => (fun p : ℝ × (ℝ × ℝ) => velMap j p.1 p.2) '' (Set.Icc (-b) b ×ˢ K i)
  have hK'c : ∀ i, IsCompact (K' i) := fun i => by
    refine (isCompact_Icc.prod (h.velocity i).1).image_of_continuousOn fun p hp => ?_
    exact (continuousAt_velMap j (hbb p.1 (abs_le.2 hp.1) i p.2 hp.2).1.ne').continuousWithinAt
  have hK'D : ∀ i, K' i ⊆ D i := fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact (hbb p.1 (abs_le.2 hp.1) i p.2 hp.2).2
  refine ⟨b, hb0, min_le_left _ _, K', fun i => ⟨hK'c i, hK'D i⟩, fun η hη => ⟨fun i => boost_particles j η (h.particle i), fun i => ⟨(h.region i).1, (h.region i).2.1, hK'D i⟩, h.disjoint, fun i => ⟨hK'c i, ?_, ?_⟩⟩⟩
  · have hmeas : MeasurableSet {k | velocityOf k ∉ K' i} := (HR.measurable_vv (hK'c i).isClosed.measurableSet).compl
    rw [HR.spec_boost_apply T j η _ hmeas]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_gap (particles_vac (h.particle i)), measure_eq_zero_iff_ae_notMem.1 (h.velocity i).2.1] with k h2 h3
    have h4 : velocityOf k ∈ K i := not_not.1 h3
    change ¬ velocityOf (boostMap j η k) ∉ K' i
    rw [not_not, velocityOf_boost j η (T.m_pos.trans_le h2)]
    exact ⟨(η, velocityOf k), ⟨abs_le.1 hη, h4⟩, rfl⟩
  · obtain ⟨y, hy⟩ := (h.velocity i).2.2
    have hmeas : MeasurableSet {k : Vec3 | (|Real.sinh η| + |Real.cosh η|) * y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
    refine ⟨(|Real.sinh η| + |Real.cosh η|) * y, ?_⟩
    rw [HR.spec_boost_apply T j η _ hmeas]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [Fib.energy_ge (particles_vac (h.particle i)), measure_eq_zero_iff_ae_notMem.1 hy] with k h2 h3
    have h4 : k.2.2 ≤ y := not_lt.1 h3
    obtain ⟨-, -, h5, h6⟩ := h2
    have e1 : |k.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.2.1]) h6
    have e2 : |k.2.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.1]) h6
    have key : ∀ q : ℝ, |q| ≤ k.2.2 → Real.sinh η * q + Real.cosh η * k.2.2 ≤ (|Real.sinh η| + |Real.cosh η|) * y := fun q hq => by
      have a1 : Real.sinh η * q ≤ |Real.sinh η| * y := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq.trans h4) (abs_nonneg _)
      have a2 : Real.cosh η * k.2.2 ≤ |Real.cosh η| * y := mul_le_mul (le_abs_self _) h4 h6 (abs_nonneg _)
      linarith
    change ¬ (|Real.sinh η| + |Real.cosh η|) * y < (boostMap j η k).2.2
    rw [not_lt]
    unfold boostMap
    split_ifs
    · exact key _ e1
    · exact key _ e2

/-! ### No particles -/

lemma locVec_const {d : ℕ} (hd : d = 0) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ) (hF : ∀ x, F x = 1) : T.locVec d f F = T.vac := by
  subst hd
  rw [show F = fun _ => 1 from funext hF, T.locVec_one]

/-- Without particles the outgoing state is the vacuum. -/
lemma isOut_zero {D : Fin 0 → Set (ℝ × ℝ)} {x : Fin 0 → T.H} {w : T.H} (h : IsOut T D x w) : w = T.vac := by
  have h1 := h (fun _ i => i.elim0) ⟨⟨0, Eventually.of_forall fun _ i => i.elim0⟩, ⟨0, Eventually.of_forall fun _ i => i.elim0⟩, fun i => i.elim0⟩
  have h2 : ∀ t : ℝ, T.U (0, 0, t) (T.vecOf (LocalFunctional.product fun i : Fin 0 => (i.elim0 : LocalFunctional))) = T.vac := fun t => by
    have h3 : T.vecOf (LocalFunctional.product fun i : Fin 0 => (i.elim0 : LocalFunctional)) = T.vac := locVec_const (by simp [LocalFunctional.product]) _ _ fun x => by simp [LocalFunctional.product]
    rw [h3, HR.U_vac]
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds |>.symm ▸ rfl

end

end IsingCompleteness.VelMain.OutBoost
