-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.Defs
public import IsingCompleteness.Proofs.Graf1
public import IsingCompleteness.Proofs.Graf2

/-!
# The weights of merged configurations

If no partition of positive weight separates points with the same image under `ρ`, then the weights are those of the merged configuration. This holds for every strength of the noise.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Graf

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem same_iff (a : Part ι) (x y : ι) : Same a x y ↔ y ∈ a.part x := by
  rw [Finpartition.mem_part_iff_exists]
  exact ⟨fun ⟨C, hC, hx, hy⟩ => ⟨C, hC, hy, hx⟩, fun ⟨C, hC, hy, hx⟩ => ⟨C, hC, hx, hy⟩⟩

theorem Same.refl (a : Part ι) (x : ι) : Same a x x := (same_iff a x x).2 (a.mem_part_self.2 (Finset.mem_univ x))

theorem Same.symm {a : Part ι} {x y : ι} (h : Same a x y) : Same a y x := by
  obtain ⟨C, hC, hx, hy⟩ := h
  exact ⟨C, hC, hy, hx⟩

theorem Same.trans {a : Part ι} {x y z : ι} (h : Same a x y) (h' : Same a y z) : Same a x z := by
  obtain ⟨C, hC, hx, hy⟩ := h
  obtain ⟨D, hD, hy', hz⟩ := h'
  obtain rfl := a.eq_of_mem_parts hC hD hy hy'
  exact ⟨C, hC, hx, hz⟩

theorem mem_parts_iff (a : Part ι) (C : Finset ι) : C ∈ a.parts ↔ ∃ x, a.part x = C := by
  constructor
  · intro hC
    obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts hC
    exact ⟨x, a.part_eq_of_mem hC hx⟩
  · rintro ⟨x, rfl⟩
    exact a.part_mem.2 (Finset.mem_univ x)

theorem part_ext {a b : Part ι} (h : ∀ x y, Same a x y ↔ Same b x y) : a = b := by
  have h1 : ∀ x, a.part x = b.part x := fun x => by ext y; rw [← same_iff, ← same_iff, h]
  apply Finpartition.ext
  ext C
  rw [mem_parts_iff, mem_parts_iff]
  simp only [h1]

theorem same_pullback (ρ : ι → κ) (b : Part κ) (x y : ι) : Same (pullback ρ b) x y ↔ Same b (ρ x) (ρ y) := by
  classical
  rw [same_iff]
  unfold pullback
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact Iff.rfl

theorem same_kerPart {γ : Type} (f : ι → γ) (x y : ι) : Same (kerPart f) x y ↔ f x = f y := by
  classical
  rw [same_iff]
  unfold kerPart
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact Iff.rfl

theorem pullback_kerPart {γ : Type} (ρ : ι → κ) (f : κ → γ) : pullback ρ (kerPart f) = kerPart (f ∘ ρ) :=
  part_ext fun x y => by rw [same_pullback, same_kerPart, same_kerPart]; rfl

theorem pullback_injective {ρ : ι → κ} (hρ : Function.Surjective ρ) : Function.Injective (pullback ρ) := fun a b h => part_ext fun x y => by
  obtain ⟨x, rfl⟩ := hρ x
  obtain ⟨y, rfl⟩ := hρ y
  rw [← same_pullback, ← same_pullback, h]

/-- A partition that does not separate points with the same image is a pullback. -/
theorem exists_pullback {ρ : ι → κ} (hρ : Function.Surjective ρ) (a : Part ι) (h : ∀ x y, ρ x = ρ y → Same a x y) : ∃ b, a = pullback ρ b := by
  refine ⟨pullback (Function.surjInv hρ) a, part_ext fun x y => ?_⟩
  rw [same_pullback, same_pullback]
  have hx : ∀ x, Same a x (Function.surjInv hρ (ρ x)) := fun x => h _ _ (Function.surjInv_eq hρ _).symm
  exact ⟨fun h' => ((hx x).symm.trans h').trans (hx y), fun h' => ((hx x).trans h').trans (hx y).symm⟩

/-- The preimage of a finite set. -/
def pre (ρ : ι → κ) (D : Finset κ) : Finset ι := Finset.univ.filter fun x => ρ x ∈ D

omit [DecidableEq ι] [Fintype κ] in
theorem mem_pre (ρ : ι → κ) (D : Finset κ) (x : ι) : x ∈ pre ρ D ↔ ρ x ∈ D := by simp [pre]

omit [DecidableEq ι] [Fintype κ] in
theorem pre_injective {ρ : ι → κ} (hρ : Function.Surjective ρ) : Function.Injective (pre ρ) := fun D D' h => by
  ext y
  obtain ⟨x, rfl⟩ := hρ y
  rw [← mem_pre, ← mem_pre, h]

theorem parts_pullback {ρ : ι → κ} (hρ : Function.Surjective ρ) (b : Part κ) : (pullback ρ b).parts = b.parts.image (pre ρ) := by
  have h : ∀ x, (pullback ρ b).part x = pre ρ (b.part (ρ x)) := fun x => by
    ext y; rw [← same_iff, same_pullback, mem_pre, same_iff]
  ext C
  rw [mem_parts_iff, Finset.mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, b.part_mem.2 (Finset.mem_univ _), (h x).symm⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨y, rfl⟩ := (mem_parts_iff b D).1 hD
    obtain ⟨x, rfl⟩ := hρ y
    exact ⟨x, h x⟩

theorem sum_parts_pullback {ρ : ι → κ} (hρ : Function.Surjective ρ) (b : Part κ) (g : Finset ι → ℝ) : ∑ C ∈ (pullback ρ b).parts, g C = ∑ D ∈ b.parts, g (pre ρ D) := by
  rw [parts_pullback hρ, Finset.sum_image ((pre_injective hρ).injOn)]

omit [DecidableEq ι] [Fintype κ] in
theorem sum_pre {X : Type*} [AddCommMonoid X] (ρ : ι → κ) (D : Finset κ) (g : ι → X) : ∑ c ∈ pre ρ D, g c = ∑ d ∈ D, ∑ c with ρ c = d, g c := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := pre ρ D) (t := D) (g := ρ) (fun x hx => (mem_pre ρ D x).1 hx)]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, mem_pre, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hd, h⟩⟩

theorem noisy_pullback {ρ : ι → κ} (hρ : Function.Surjective ρ) (ε σ : ℝ) {E : ι → ℝ} {k : ι → V2} {E' : κ → ℝ} {k' : κ → V2} (hM : Merged ρ E k E' k') (h : Finset ι → ℝ) (b : Part κ) :
    noisy ε σ E k h (pullback ρ b) = noisy ε σ E' k' (fun D => h (pre ρ D)) b := by
  have h1 : ∀ D : Finset κ, part E k (pre ρ D) = part E' k' D := fun D => by
    unfold part
    rw [sum_pre, sum_pre, Finset.sum_congr rfl fun d _ => (hM.1 d).symm, Finset.sum_congr rfl fun d _ => (hM.2 d).symm]
  have h2 : (pullback ρ b).parts.card = b.parts.card := by rw [parts_pullback hρ, Finset.card_image_of_injective _ (pre_injective hρ)]
  unfold noisy val
  rw [sum_parts_pullback hρ, sum_parts_pullback hρ, h2]
  simp only [h1]

theorem Noise.isProb (θ : Noise) : IsProbabilityMeasure θ.law := by
  have hi : Integrable θ.den := by
    by_contra h
    have := θ.mass
    rw [integral_undef h] at this
    exact zero_ne_one this
  refine ⟨?_⟩
  rw [Noise.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall θ.nonneg), θ.mass, ENNReal.ofReal_one]

omit [DecidableEq ι] in
/-- The noises of the preimages are independent with the same law. -/
theorem map_pre (θ : Noise) {ρ : ι → κ} (hρ : Function.Surjective ρ) :
    (Measure.pi fun _ : Finset ι => θ.law).map (fun h D => h (pre ρ D)) = Measure.pi fun _ : Finset κ => θ.law := by
  have := θ.isProb
  have h1 : ProbabilityTheory.iIndepFun (fun (C : Finset ι) (h : Finset ι → ℝ) => h C) (Measure.pi fun _ : Finset ι => θ.law) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := h1.precomp (pre_injective hρ)
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun D => (measurable_pi_apply _).aemeasurable)] at h2
  rw [h2]
  congr 1
  ext1 D
  exact (measurePreserving_eval (fun _ : Finset ι => θ.law) (pre ρ D)).map_eq

theorem measurable_noisy (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : Measurable fun h => noisy ε σ E k h a := by
  unfold noisy
  fun_prop

theorem measurableSet_best (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : MeasurableSet {h | ∀ b, b ≠ a → noisy ε σ E k h b < noisy ε σ E k h a} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_noisy ε σ E k b) (measurable_noisy ε σ E k a)

/-- Almost surely one partition is the best one, and it has a positive weight. -/
theorem ae_exists_best (θ : Noise) (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (E : ι → ℝ) (k : ι → V2) :
    ∀ᵐ h ∂(Measure.pi fun _ : Finset ι => θ.law), ∃ a, weight θ ε σ E k a ≠ 0 ∧ ∀ b, b ≠ a → noisy ε σ E k h b < noisy ε σ E k h a := by
  have := θ.isProb
  set μ := Measure.pi fun _ : Finset ι => θ.law with hμ
  let A : Part ι → Set (Finset ι → ℝ) := fun a => {h | ∀ b, b ≠ a → noisy ε σ E k h b < noisy ε σ E k h a}
  have hA : ∀ a, MeasurableSet (A a) := measurableSet_best ε σ E k
  have hd : Pairwise (Function.onFun Disjoint A) := fun a b hab => Set.disjoint_left.2 fun h ha hb => lt_asymm (ha b hab.symm) (hb a hab)
  have h1 : μ.real (⋃ a, A a) = 1 := by
    have := measureReal_biUnion_finset (μ := μ) (s := (Finset.univ : Finset (Part ι))) (f := A) (fun a _ b _ hab => hd hab) (fun a _ => hA a)
    simp only [Finset.mem_univ, Set.iUnion_true] at this
    rw [this]
    exact weight_sum θ ε σ hε hσ E k
  have h2 : ∀ᵐ h ∂μ, h ∈ ⋃ a, A a := by
    refine (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hA)).2 ?_
    rw [← ENNReal.ofReal_one, ← h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h3 : ∀ᵐ h ∂μ, ∀ a, weight θ ε σ E k a = 0 → h ∉ A a := by
    rw [ae_all_iff]
    intro a
    by_cases ha : weight θ ε σ E k a = 0
    · have : μ (A a) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ha
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with h hh _ using hh
    · exact Eventually.of_forall fun _ h => absurd h ha
  filter_upwards [h2, h3] with h hh hh'
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hh
  exact ⟨a, fun h0 => hh' a h0 ha, ha⟩

/-- **Merging without a condition on the noise.** -/
theorem weight_pullback (θ : Noise) (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) {ρ : ι → κ} (hρ : Function.Surjective ρ) {E : ι → ℝ} {k : ι → V2} {E' : κ → ℝ} {k' : κ → V2} (hM : Merged ρ E k E' k')
    (H : ∀ a, weight θ ε σ E k a ≠ 0 → ∃ b, a = pullback ρ b) (b : Part κ) : weight θ ε σ E k (pullback ρ b) = weight θ ε σ E' k' b := by
  have h1 : weight θ ε σ E k (pullback ρ b) =
      (Measure.pi fun _ : Finset ι => θ.law).real ((fun h D => h (pre ρ D)) ⁻¹' {h | ∀ b', b' ≠ b → noisy ε σ E' k' h b' < noisy ε σ E' k' h b}) := by
    refine measureReal_congr ?_
    filter_upwards [ae_exists_best θ ε σ hε hσ E k] with h hh
    obtain ⟨a, ha0, ha⟩ := hh
    obtain ⟨b₀, rfl⟩ := H a ha0
    refine propext ⟨fun h' b' hb' => ?_, fun h' => ?_⟩
    · have := h' (pullback ρ b') fun e => hb' (pullback_injective hρ e)
      rwa [noisy_pullback hρ ε σ hM, noisy_pullback hρ ε σ hM] at this
    · by_cases hb : b₀ = b
      · subst hb; exact ha
      · have h3 := ha (pullback ρ b) fun e => hb (pullback_injective hρ e).symm
        have h4 : noisy ε σ E' k' (fun D => h (pre ρ D)) b₀ < noisy ε σ E' k' (fun D => h (pre ρ D)) b := h' b₀ hb
        rw [noisy_pullback hρ ε σ hM, noisy_pullback hρ ε σ hM] at h3
        exact absurd h3 (lt_asymm h4)
  rw [h1, ← map_measureReal_apply (by fun_prop) (measurableSet_best ε σ E' k' b), map_pre θ hρ]
  rfl

/-- A sum over partitions with values at pullbacks only. -/
theorem sum_pullback {ρ : ι → κ} (hρ : Function.Surjective ρ) (F : Part ι → ℝ) (H : ∀ a, F a ≠ 0 → ∃ b, a = pullback ρ b) : ∑ a, F a = ∑ b, F (pullback ρ b) := by
  refine (Fintype.sum_of_injective (pullback ρ) (pullback_injective hρ) _ _ (fun a ha => ?_) fun _ => rfl).symm
  by_contra h
  obtain ⟨b, rfl⟩ := H a h
  exact ha ⟨b, rfl⟩

end

end Graf

end IsingCompleteness
