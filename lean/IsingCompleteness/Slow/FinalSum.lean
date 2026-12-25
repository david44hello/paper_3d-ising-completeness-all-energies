-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalEnd

/-!
# Vectors whose mass is near finitely many numbers up to every `ε`

If the mass of `u` is, up to every `ε`, near finitely many positive numbers, `u` is a sum of eigenvectors of the mass.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The law of the mass in the vector `u`. -/
noncomputable def massLaw (T : ScalingLimit S) (u : T.H) : Measure ℝ := (T.spec u).map mass

instance massLaw_finite (u : T.H) : IsFiniteMeasure (massLaw T u) := by
  haveI := T.spec_finite u
  unfold massLaw; infer_instance

/-- A smooth function that vanishes near a finite set and is one at the distance `δ`. -/
theorem exists_far_bump (F : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ (g : ℝ → ℝ) (V : Set ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ IsOpen V ∧ (F : Set ℝ) ⊆ V ∧ (∀ x ∈ V, g x = 0) ∧
    ∀ x, x ∉ Metric.thickening δ (F : Set ℝ) → g x = 1 := by
  obtain ⟨b, hb, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (Metric.isOpen_thickening (δ := δ) (E := (F : Set ℝ))) (Metric.isClosed_cthickening (δ := δ / 2) (E := (F : Set ℝ)))
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _)
  refine ⟨fun x => 1 - b x, Metric.thickening (δ / 2) (F : Set ℝ), contDiff_const.sub hb, fun x => ?_, Metric.isOpen_thickening, Metric.self_subset_thickening (half_pos hδ) _, fun x hx => ?_, fun x hx => ?_⟩
  · have := hr (Set.mem_range_self x)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · change 1 - b x = 0
    rw [(h1 x).1 (Metric.thickening_subset_cthickening _ _ hx), sub_self]
  · have : b x = 0 := by
      by_contra h
      exact hx (hs ▸ (Function.mem_support.2 h))
    change 1 - b x = 1
    rw [this, sub_zero]

/-- If the mass is near the finite set `F` up to `ε`, it is in `F` up to `ε`. -/
theorem massLaw_compl_le (u : T.H) (F : Finset ℝ) {ε : ℝ}
    (h : ∀ (g : ℝ → ℝ) (V : Set ℝ), ContDiff ℝ (⊤ : ℕ∞) g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → IsOpen V → (F : Set ℝ) ⊆ V → (∀ x ∈ V, g x = 0) → ∫ κ, g (mass κ) ∂(T.spec u) ≤ ε) :
    (massLaw T u).real (F : Set ℝ)ᶜ ≤ ε := by
  let A : ℕ → Set ℝ := fun n => (Metric.thickening (1 / ((n : ℝ) + 1)) (F : Set ℝ))ᶜ
  have hAm : ∀ n, MeasurableSet (A n) := fun n => Metric.isOpen_thickening.measurableSet.compl
  have hA : ∀ n, (massLaw T u).real (A n) ≤ ε := fun n => by
    obtain ⟨g, V, h1, h2, h3, h4, h5, h6⟩ := exists_far_bump F (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    refine le_trans ?_ (h g V h1 h2 h3 h4 h5)
    have hc : Continuous fun κ => g (mass κ) := h1.continuous.comp HR.continuous_mass
    haveI := T.spec_finite u
    have hi : Integrable (fun κ => g (mass κ)) (T.spec u) := (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun κ => by
      rw [Real.norm_of_nonneg (h2 _).1]; exact (h2 _).2)
    have e1 : (massLaw T u).real (A n) = ∫ κ, Set.indicator {κ | mass κ ∈ A n} (fun _ => (1 : ℝ)) κ ∂(T.spec u) := by
      rw [integral_indicator (measurable_mass (hAm n)), setIntegral_const, smul_eq_mul, mul_one, massLaw, measureReal_def, Measure.map_apply HR.continuous_mass.measurable (hAm n)]; rfl
    rw [e1]
    refine integral_mono_of_nonneg (Eventually.of_forall fun κ => Set.indicator_nonneg (fun _ _ => zero_le_one) κ) hi (Eventually.of_forall fun κ => ?_)
    by_cases hκ : κ ∈ {κ | mass κ ∈ A n}
    · rw [Set.indicator_of_mem hκ]; exact (h6 _ hκ).ge
    · rw [Set.indicator_of_notMem hκ]; exact (h2 _).1
  have hmono : Monotone A := fun a b hab => Set.compl_subset_compl.2 (Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)
  have hU : ⋃ n, A n = (F : Set ℝ)ᶜ := by
    ext x
    simp only [A, Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨n, hn⟩ hx
      exact hn (Metric.self_subset_thickening (by positivity) _ hx)
    · intro hx
      have h1 : 0 < Metric.infEDist x (F : Set ℝ) := by
        rw [pos_iff_ne_zero, ne_eq, ← Metric.mem_closure_iff_infEDist_zero, F.finite_toSet.isClosed.closure_eq]; exact hx
      by_contra hcon
      push Not at hcon
      have h2 : ∀ n : ℕ, Metric.infEDist x (F : Set ℝ) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => Metric.mem_thickening_iff_infEDist_lt.1 (hcon n)
      have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [ENNReal.ofReal_zero] at this
      exact absurd (ge_of_tendsto' h3 fun n => (h2 n).le) (not_le.2 h1)
  have hlim := tendsto_measure_iUnion_atTop (μ := massLaw T u) hmono
  rw [hU] at hlim
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim) hA

/-- **The conclusion.** If the mass of `u` is, up to every `ε`, near finitely many positive numbers, `u` is a sum of eigenvectors. -/
theorem mem_particles (u : T.H) (h : ∀ ε > 0, ∃ F : Finset ℝ, (∀ μ ∈ F, 0 < μ) ∧ ∀ (g : ℝ → ℝ) (V : Set ℝ), ContDiff ℝ (⊤ : ℕ∞) g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → IsOpen V → (F : Set ℝ) ⊆ V →
    (∀ x ∈ V, g x = 0) → ∫ κ, g (mass κ) ∂(T.spec u) ≤ ε) : u ∈ T.particles := by
  classical
  have hfin : ∀ (F : Finset ℝ), (∀ μ ∈ F, 0 < μ) → T.E {k | mass k ∈ (F : Set ℝ)} u ∈ ⨆ μ ∈ Set.Ioi (0 : ℝ), T.massSpace {μ} := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      have : {k : Vec3 | mass k ∈ ((∅ : Finset ℝ) : Set ℝ)} = ∅ := by ext k; simp
      rw [this, HR.E_empty]; exact Submodule.zero_mem _
    | insert μ F hμ ih =>
      intro hF
      have h1 : {k : Vec3 | mass k ∈ ((insert μ F : Finset ℝ) : Set ℝ)} = {k | mass k ∈ ({μ} : Set ℝ)} ∪ {k | mass k ∈ (F : Set ℝ)} := by
        ext k; simp
      rw [h1, HR.E_union T (measurable_mass (measurableSet_singleton μ)) (measurable_mass F.measurableSet)]
      · refine Submodule.add_mem _ ?_ (ih fun ν hν => hF ν (Finset.mem_insert_of_mem hν))
        have h2 : T.E {k | mass k ∈ ({μ} : Set ℝ)} u ∈ T.massSpace {μ} := ⟨u, rfl⟩
        exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (Set.mem_Ioi.2 (hF μ (Finset.mem_insert_self _ _))) h2)
      · refine Set.disjoint_left.2 fun k h2 h3 => hμ ?_
        have : mass k = μ := h2
        rw [← this]; exact h3
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨F, hF, hg⟩ := h (ε ^ 2 / 4) (by positivity)
  refine ⟨_, hfin F hF, ?_⟩
  have h1 := massLaw_compl_le u F hg
  have h2 : ‖u - T.E {k | mass k ∈ (F : Set ℝ)} u‖ ^ 2 ≤ ε ^ 2 / 4 := by
    rw [HR.norm_sub_E_sq T (measurable_mass F.measurableSet)]
    refine le_trans (le_of_eq ?_) h1
    rw [massLaw, measureReal_def, measureReal_def, Measure.map_apply HR.continuous_mass.measurable F.measurableSet.compl]; rfl
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u - T.E {k | mass k ∈ (F : Set ℝ)} u)]

end

end IsingCompleteness.Fin6
