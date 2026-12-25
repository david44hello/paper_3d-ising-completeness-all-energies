-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainEnergy

/-!
# The induction on the energy

If every vector with bounded energy that is orthogonal to the range of the scattering map is a particle state, provided that the range contains all vectors with energies that are smaller by almost one gap, then the scattering map is onto.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} {l : Filter ℝ}

/-- For a closed subspace that is invariant under the translations the spectral measure is the sum of the ones of the two parts. -/
lemma spec_orth {V : Submodule ℂ T.H} (hV : ∀ (a : Vec3), ∀ x ∈ V, T.U a x ∈ V) {p q : T.H} (hp : p ∈ V) (hq : q ∈ Vᗮ) : T.spec (p + q) = T.spec p + T.spec q := by
  refine HR.measure_ext_mink fun a => ?_
  have h1 : ⟪p, T.U a q⟫_ℂ = 0 := by
    have h2 := HR.U_adjoint T (-a) p q
    rw [neg_neg] at h2
    rw [← h2]
    exact (Submodule.mem_orthogonal _ _).1 hq _ (hV _ p hp)
  have h2 : ⟪q, T.U a p⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1 hq _ (hV a p hp)
  have hi : ∀ x : T.H, Integrable (fun k => HR.ph (mink k a)) (T.spec x) := fun x =>
    Integrable.of_bound (HR.continuous_ph.comp (HR.continuous_mink.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable 1 (Eventually.of_forall fun k => (HR.norm_ph _).le)
  rw [← HR.spec_ph, integral_add_measure (hi p) (hi q), ← HR.spec_ph, ← HR.spec_ph, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, add_zero, zero_add]

/-- The range of the scattering map is invariant under the translations. -/
lemma range_translation (hW : ScalingLimit.IsScattering F l W) (a : Vec3) (f : F.space) : ∃ f', W f' = T.U a (W f) := by
  have hcl : IsClosed (LinearMap.range W.toLinearMap : Set T.H) := W.isometry.isClosedEmbedding.isClosed_range
  have h1 : (⊤ : Submodule ℂ F.space) ≤ (LinearMap.range W.toLinearMap).comap ((T.U a).toLinearMap ∘ₗ W.toLinearMap) := by
    rw [← F.dense]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (hcl.preimage ((T.U a).continuous.comp W.continuous))
    rintro _ ⟨n, x, rfl⟩
    exact ⟨F.prod n fun i => ⟨T.U a (x i), U_particles a (x i).2⟩, (hW.translation a n x _ fun i => rfl).symm⟩
  exact h1 (Submodule.mem_top (x := f))

/-- There are no energies below the gap. -/
lemma eq_zero_of_low {q : T.H} (hq0 : ⟪T.vac, q⟫_ℂ = 0) {y : ℝ} (hy : y < T.m) (hq : T.spec q {k | y < k.2.2} = 0) : q = 0 := by
  have h2 : ∀ᵐ k ∂(T.spec q), False := by
    have h3 : ∀ᵐ k ∂(T.spec q), ¬ y < k.2.2 := measure_eq_zero_iff_ae_notMem.1 hq
    filter_upwards [h3, ae_gap hq0] with k a1 a2
    exact a1 (hy.trans_le a2)
  have h4 : T.spec q Set.univ = 0 := by simpa using ae_iff.1 h2
  have h5 := HR.spec_univ T q
  rw [measureReal_def, h4, ENNReal.toReal_zero] at h5
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5.symm)

/-- **The induction on the energy.** -/
theorem surjective_of_step (hW : ScalingLimit.IsScattering F l W)
    (hstep : ∀ (u : T.H) (y y₂ : ℝ), ⟪T.vac, u⟫_ℂ = 0 → (∀ f, ⟪W f, u⟫_ℂ = 0) → T.m ≤ y → y < y₂ + T.m → T.spec u {k | y < k.2.2} = 0 → (∀ v, T.spec v {k | y₂ < k.2.2} = 0 → ∃ f, W f = v) → u ∈ T.particles) :
    Function.Surjective W := by
  have hm := T.m_pos
  let V : Submodule ℂ T.H := LinearMap.range W.toLinearMap
  have hcl : IsClosed (V : Set T.H) := W.isometry.isClosedEmbedding.isClosed_range
  have hVc : CompleteSpace V := hcl.completeSpace_coe
  have hU : ∀ (a : Vec3), ∀ x ∈ V, T.U a x ∈ V := by
    rintro a _ ⟨f, rfl⟩
    obtain ⟨f', hf'⟩ := range_translation hW a f
    exact ⟨f', hf'⟩
  have hvac : T.vac ∈ V := ⟨F.prod 0 (fun i => i.elim0), hW.vacuum _⟩
  -- the part orthogonal to the range
  have hdec : ∀ (u : T.H) (y : ℝ), T.spec u {k | y < k.2.2} = 0 → ∃ p ∈ V, ∃ q ∈ Vᗮ, u = p + q ∧ T.spec q {k | y < k.2.2} = 0 := by
    intro u y hu
    obtain ⟨p, hp, q, hq, hpq⟩ := V.exists_add_mem_mem_orthogonal u
    refine ⟨p, hp, q, hq, hpq, ?_⟩
    have h1 := congrArg (fun ρ : Measure Vec3 => ρ {k | y < k.2.2}) (spec_orth hU hp hq)
    simp only [Measure.add_apply] at h1
    rw [← hpq, hu] at h1
    exact (add_eq_zero.1 h1.symm).2
  have key : ∀ n : ℕ, ∀ u : T.H, T.spec u {k | (n : ℝ) * (T.m / 2) < k.2.2} = 0 → u ∈ V := by
    intro n
    induction n with
    | zero =>
      intro u hu
      obtain ⟨p, hp, q, hq, rfl, hqE⟩ := hdec u _ hu
      have hq0 : ⟪T.vac, q⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hq _ hvac
      have h1 : q = 0 := eq_zero_of_low hq0 (by rw [Nat.cast_zero, zero_mul]; exact hm) hqE
      rw [h1, add_zero]; exact hp
    | succ n ih =>
      intro u hu
      obtain ⟨p, hp, q, hq, rfl, hqE⟩ := hdec u _ hu
      have hq0 : ⟪T.vac, q⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hq _ hvac
      by_cases hlow : ((n + 1 : ℕ) : ℝ) * (T.m / 2) < T.m
      · rw [eq_zero_of_low hq0 hlow hqE, add_zero]; exact hp
      have h1 : q ∈ T.particles := by
        refine hstep q (((n + 1 : ℕ) : ℝ) * (T.m / 2)) (n * (T.m / 2)) hq0 (fun f => (Submodule.mem_orthogonal _ _).1 hq _ ⟨f, rfl⟩) (not_lt.1 hlow) (by push_cast; linarith) hqE fun v hv => ?_
        obtain ⟨f, hf⟩ := ih v hv
        exact ⟨f, hf⟩
      have h2 : q ∈ V := ⟨F.prod 1 fun _ => ⟨q, h1⟩, hW.one _⟩
      have h3 : q = 0 := inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hq _ h2)
      rw [h3, add_zero]; exact hp
  intro u
  have hA : ∀ n : ℕ, MeasurableSet {k : Vec3 | k.2.2 ≤ n * (T.m / 2)} := fun n => measurableSet_le (by fun_prop) measurable_const
  have h1 : Tendsto (fun n : ℕ => T.E {k | k.2.2 ≤ n * (T.m / 2)} u) atTop (nhds u) := by
    refine HR.E_tendsto T hA (fun a b hab k (hk : k.2.2 ≤ a * (T.m / 2)) => hk.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) (by positivity))) ?_
    rw [Set.compl_iUnion]
    refine measure_mono_null (t := ∅) (fun k hk => ?_) measure_empty
    obtain ⟨n, hn⟩ := exists_nat_ge (k.2.2 / (T.m / 2))
    exact (Set.mem_iInter.1 hk n ((div_le_iff₀ (half_pos hm)).1 hn)).elim
  have h2 : u ∈ V := hcl.mem_of_tendsto h1 (Eventually.of_forall fun n => key n _ (by
    rw [HR.spec_E_apply T (hA n) (measurableSet_lt measurable_const (by fun_prop))]
    have h3 : {k : Vec3 | (n : ℝ) * (T.m / 2) < k.2.2} ∩ {k : Vec3 | k.2.2 ≤ n * (T.m / 2)} = ∅ := Set.eq_empty_of_forall_notMem fun k hk => lt_irrefl _ (lt_of_lt_of_le (show _ < k.2.2 from hk.1) hk.2)
    rw [h3, measure_empty]))
  obtain ⟨f, hf⟩ := h2
  exact ⟨f, hf⟩

end IsingCompleteness.VelMain
