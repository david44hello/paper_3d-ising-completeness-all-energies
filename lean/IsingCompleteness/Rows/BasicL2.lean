-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.PiSystem
public import IsingCompleteness.Rows.Defs

/-!
# Conditional expectations as projections, patterns of finitely many spins
-/

@[expose] public section

namespace IsingCompleteness.RowsAux
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The conditional expectation as a projection -/

section proj
variable {Ω : Type*} {m m' m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The conditional expectation as an operator. -/
noncomputable def cE (μ : Measure Ω) (hm : m ≤ m0) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (lpMeas ℂ ℂ m 2 μ).subtypeL.comp (condExpL2 ℂ ℂ (μ := μ) hm)

lemma cE_mem (hm : m ≤ m0) (f : Lp ℂ 2 μ) : cE μ hm f ∈ lpMeas ℂ ℂ m 2 μ := (condExpL2 ℂ ℂ (μ := μ) hm f).2

lemma cE_eq_iff (hm : m ≤ m0) (f : Lp ℂ 2 μ) : cE μ hm f = f ↔ f ∈ lpMeas ℂ ℂ m 2 μ := by
  have :Fact (m ≤ m0) := ⟨hm⟩
  exact Submodule.starProjection_eq_self_iff (K := lpMeas ℂ ℂ m 2 μ)

lemma cE_selfAdjoint (hm : m ≤ m0) : IsSelfAdjoint (cE μ hm) := by
  have :Fact (m ≤ m0) := ⟨hm⟩
  exact isSelfAdjoint_starProjection (lpMeas ℂ ℂ m 2 μ)

lemma cE_norm (hm : m ≤ m0) : ‖cE μ hm‖ ≤ 1 := by
  have :Fact (m ≤ m0) := ⟨hm⟩
  exact Submodule.starProjection_norm_le (lpMeas ℂ ℂ m 2 μ)

lemma cE_inner (hm : m ≤ m0) (f g : Lp ℂ 2 μ) : ⟪cE μ hm f, g⟫_ℂ = ⟪f, cE μ hm g⟫_ℂ := by
  have :Fact (m ≤ m0) := ⟨hm⟩
  exact Submodule.inner_starProjection_left_eq_right (lpMeas ℂ ℂ m 2 μ) f g

lemma lpMeas_mono (h : m ≤ m') : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ m' 2 μ := fun f hf => by
  rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg.mono h, hfg⟩

lemma cE_comp (h : m ≤ m') (hm' : m' ≤ m0) (f : Lp ℂ 2 μ) :
    cE μ (h.trans hm') (cE μ hm' f) = cE μ (h.trans hm') f ∧ cE μ hm' (cE μ (h.trans hm') f) = cE μ (h.trans hm') f := by
  refine ⟨?_, (cE_eq_iff hm' _).2 (lpMeas_mono h (cE_mem _ _))⟩
  have :Fact (m ≤ m0) := ⟨h.trans hm'⟩
  have :Fact (m' ≤ m0) := ⟨hm'⟩
  exact congrArg (fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => A f)
    (Submodule.starProjection_comp_starProjection_of_le (lpMeas_mono (μ := μ) h))

/-- The projection is characterized by its range and the orthogonality. -/
lemma cE_unique (hm : m ≤ m0) {f v : Lp ℂ 2 μ} (hv : v ∈ lpMeas ℂ ℂ m 2 μ) (ho : ∀ w ∈ lpMeas ℂ ℂ m 2 μ, ⟪f - v, w⟫_ℂ = 0) :
    cE μ hm f = v := by
  have :Fact (m ≤ m0) := ⟨hm⟩
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := lpMeas ℂ ℂ m 2 μ) hv ho

/-- Conditional expectations and maps that preserve the law. -/
lemma cE_compMP {g : Ω → Ω} (hg : MeasurePreserving g μ μ) (hm : m ≤ m0) (hc : m.comap g ≤ m0) (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving g hg (cE μ hm f) = cE μ hc (Lp.compMeasurePreserving g hg f) := by
  symm
  have hmap : ∀ u ∈ lpMeas ℂ ℂ m 2 μ, Lp.compMeasurePreserving g hg u ∈ lpMeas ℂ ℂ (m.comap g) 2 μ := by
    intro u hu
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hu ⊢
    obtain ⟨w, hw, huw⟩ := hu
    refine ⟨w ∘ g, hw.comp_measurable (comap_measurable g), ?_⟩
    exact (Lp.coeFn_compMeasurePreserving u hg).trans (hg.quasiMeasurePreserving.ae_eq_comp huw)
  refine cE_unique hc (hmap _ (cE_mem _ _)) fun w hw => ?_
  rw [mem_lpMeas_iff_aestronglyMeasurable] at hw
  obtain ⟨w₁, hw₁, hww⟩ := hw
  obtain ⟨w₂, hw₂, rfl⟩ := @StronglyMeasurable.exists_eq_measurable_comp _ _ _ m g w₁ _ _ _ hw₁
  have hL : MemLp w₂ 2 μ := by
    rw [← hg.map_eq, memLp_map_measure_iff (hw₂.mono hm).aestronglyMeasurable hg.measurable.aemeasurable]
    exact (memLp_congr_ae hww).1 (Lp.memLp w)
  have hw' : w = Lp.compMeasurePreserving g hg (hL.toLp w₂) := by
    rw [Lp.toLp_compMeasurePreserving]
    exact (Lp.toLp_coeFn w (Lp.memLp w)).symm.trans (MemLp.toLp_congr _ _ hww)
  have hmem : hL.toLp w₂ ∈ lpMeas ℂ ℂ m 2 μ := by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact ⟨w₂, hw₂, hL.coeFn_toLp⟩
  rw [hw', ← map_sub]
  have h1 := (Lp.compMeasurePreservingₗᵢ ℂ g hg).inner_map_map (f - cE μ hm f) (hL.toLp w₂)
  refine Eq.trans h1 ?_
  rw [inner_sub_left, cE_inner, (cE_eq_iff hm _).2 hmem, sub_self]

/-- The conditional expectation of a function that is seen through a map that preserves the law. -/
lemma condExp_comp_mp {Ω₁ Ω₂ : Type*} {m1 : MeasurableSpace Ω₁} {m : MeasurableSpace Ω₂} {m2 : MeasurableSpace Ω₂} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {e : Ω₁ → Ω₂} (he : MeasurePreserving e μ₁ μ₂) (hm : m ≤ m2) {h : Ω₂ → ℝ} (hh : Integrable h μ₂) :
    (μ₂[h|m]) ∘ e =ᵐ[μ₁] μ₁[h ∘ e|m.comap e] := by
  have hc : m.comap e ≤ m1 := (MeasurableSpace.comap_mono hm).trans he.measurable.comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hc (he.integrable_comp_of_integrable hh)
    (fun s _ _ => (he.integrable_comp_of_integrable integrable_condExp).integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨t, ht, rfl⟩ := hs
    have h1 : ∀ u : Ω₂ → ℝ, Integrable u μ₂ → ∫ x in e ⁻¹' t, (u ∘ e) x ∂μ₁ = ∫ y in t, u y ∂μ₂ := fun u hu => by
      rw [← he.map_eq, setIntegral_map (hm _ ht) (by rw [he.map_eq]; exact hu.aestronglyMeasurable) he.measurable.aemeasurable]
      rfl
    rw [h1 _ integrable_condExp, h1 _ hh, setIntegral_condExp hm hh ht]
  · exact (stronglyMeasurable_condExp.comp_measurable (comap_measurable e)).aestronglyMeasurable

end proj

/-! ### Patterns -/

section pat
variable {ι : Type}

/-- The configurations that have the pattern `η` on the finite set `F`. -/
def pat (F : Finset (ι × Site)) (η : ι → Spins) : Set (ι → Spins) := {σ | ∀ z ∈ F, σ z.1 z.2 = η z.1 z.2}

lemma measurable_spin (A : Set (ι × Site)) {z : ι × Site} (hz : z ∈ A) : Measurable[copyAlg A] fun σ : ι → Spins => σ z.1 z.2 := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂_of_le z hz le_rfl

lemma copyAlg_mono {A B : Set (ι × Site)} (h : A ⊆ B) : copyAlg A ≤ copyAlg B :=
  iSup₂_le fun z hz => le_iSup₂_of_le z (h hz) le_rfl

lemma measurableSet_pat_copy (A : Set (ι × Site)) (F : Finset (ι × Site)) (h : (F : Set (ι × Site)) ⊆ A) (η : ι → Spins) :
    MeasurableSet[copyAlg A] (pat F η) := by
  have h1 : pat F η = ⋂ z ∈ F, (fun σ : ι → Spins => σ z.1 z.2) ⁻¹' {η z.1 z.2} := by
    ext σ; simp [pat]
  rw [h1]
  exact Finset.measurableSet_biInter F fun z hz => measurable_spin A (h hz) (measurableSet_singleton _)

lemma measurableSet_pat (F : Finset (ι × Site)) (η : ι → Spins) : MeasurableSet (pat F η) :=
  copyAlg_le _ _ (measurableSet_pat_copy Set.univ F (Set.subset_univ _) η)

lemma pat_empty (η : ι → Spins) : pat (∅ : Finset (ι × Site)) η = Set.univ := by ext σ; simp [pat]

/-- The patterns on finite subsets of `A`. -/
def pats (A : Set (ι × Site)) : Set (Set (ι → Spins)) := {s | ∃ F : Finset (ι × Site), (F : Set (ι × Site)) ⊆ A ∧ ∃ η, s = pat F η}

lemma isPiSystem_pats (A : Set (ι × Site)) : IsPiSystem (pats A) := by
  classical
  rintro _ ⟨F, hF, η, rfl⟩ _ ⟨G, hG, ξ, rfl⟩ ⟨σ, hσ1, hσ2⟩
  refine ⟨F ∪ G, by rw [Finset.coe_union]; exact Set.union_subset hF hG, σ, ?_⟩
  ext τ
  constructor
  · rintro ⟨h1, h2⟩ z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · rw [h1 z hz, hσ1 z hz]
    · rw [h2 z hz, hσ2 z hz]
  · intro h
    exact ⟨fun z hz => by rw [h z (Finset.mem_union_left _ hz), hσ1 z hz], fun z hz => by rw [h z (Finset.mem_union_right _ hz), hσ2 z hz]⟩

lemma generateFrom_pats (A : Set (ι × Site)) : copyAlg A = MeasurableSpace.generateFrom (pats A) := by
  refine le_antisymm (iSup₂_le fun z hz => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [← measurable_iff_comap_le]
    refine @measurable_to_bool _ (MeasurableSpace.generateFrom (pats A)) _ ?_
    refine MeasurableSpace.measurableSet_generateFrom ⟨{z}, by simpa using hz, fun _ _ => true, ?_⟩
    ext σ; simp [pat]
  · rintro _ ⟨F, hF, η, rfl⟩
    exact measurableSet_pat_copy A F hF η

variable (ρ : Measure (ι → Spins)) [IsProbabilityMeasure ρ]

/-- The indicator of a pattern as a vector. -/
noncomputable def pv (F : Finset (ι × Site)) (η : ι → Spins) : Lp ℂ 2 ρ :=
  indicatorConstLp 2 (measurableSet_pat F η) (measure_ne_top _ _) 1

lemma pv_ae (F : Finset (ι × Site)) (η : ι → Spins) : pv ρ F η =ᵐ[ρ] (pat F η).indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn

lemma pv_mem {A : Set (ι × Site)} {F : Finset (ι × Site)} (h : (F : Set (ι × Site)) ⊆ A) (η : ι → Spins) :
    pv ρ F η ∈ lpMeas ℂ ℂ (copyAlg A) 2 ρ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  exact ⟨_, stronglyMeasurable_const.indicator (measurableSet_pat_copy A F h η), pv_ae ρ F η⟩

lemma inner_pv_left (F : Finset (ι × Site)) (η : ι → Spins) (f : Lp ℂ 2 ρ) : ⟪pv ρ F η, f⟫_ℂ = ∫ σ in pat F η, f σ ∂ρ :=
  L2.inner_indicatorConstLp_one (𝕜 := ℂ) (measurableSet_pat F η) (measure_ne_top _ _) f

lemma inner_pv_pv (F G : Finset (ι × Site)) (η ξ : ι → Spins) : ⟪pv ρ F η, pv ρ G ξ⟫_ℂ = (ρ.real (pat F η ∩ pat G ξ) : ℂ) := by
  rw [inner_pv_left, setIntegral_congr_ae (g := (pat G ξ).indicator fun _ => (1 : ℂ)) (measurableSet_pat F η)
    ((pv_ae ρ G ξ).mono fun σ hσ _ => hσ), integral_indicator_const _ (measurableSet_pat G ξ),
    measureReal_restrict_apply (measurableSet_pat G ξ), Set.inter_comm]
  simp

/-- **Density**: the patterns on finite subsets of `A` span the functions of the spins of `A`. -/
lemma dense_pats (A : Set (ι × Site)) : lpMeas ℂ ℂ (copyAlg A) 2 ρ ≤
    (Submodule.span ℂ {v | ∃ F : Finset (ι × Site), (F : Set (ι × Site)) ⊆ A ∧ ∃ η, v = pv ρ F η}).topologicalClosure := by
  set K := Submodule.span ℂ {v | ∃ F : Finset (ι × Site), (F : Set (ι × Site)) ⊆ A ∧ ∃ η, v = pv ρ F η} with hK
  have hKA : K.topologicalClosure ≤ lpMeas ℂ ℂ (copyAlg A) 2 ρ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨F, hF, η, rfl⟩
      exact pv_mem ρ hF η
    · have h1 : ((lpMeas ℂ ℂ (copyAlg A) 2 ρ : Submodule ℂ (Lp ℂ 2 ρ)) : Set (Lp ℂ 2 ρ)) = {f : Lp ℂ 2 ρ | AEStronglyMeasurable[copyAlg A] f ρ} := by
        ext f; exact mem_lpMeas_iff_aestronglyMeasurable
      rw [h1]
      exact isClosed_aestronglyMeasurable (copyAlg_le A)
  intro f hf
  have :CompleteSpace K.topologicalClosure := K.isClosed_topologicalClosure.completeSpace_coe
  set P := K.topologicalClosure.starProjection f with hP
  have hPm : P ∈ K.topologicalClosure := Submodule.starProjection_apply_mem _ _
  set h := f - P with hh
  have hho : h ∈ K.topologicalClosureᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have hhm : h ∈ lpMeas ℂ ℂ (copyAlg A) 2 ρ := Submodule.sub_mem _ hf (hKA hPm)
  have hint : Integrable h ρ := (Lp.memLp h).integrable one_le_two
  have hpat : ∀ s ∈ pats A, ∫ σ in s, h σ ∂ρ = 0 := by
    rintro _ ⟨F, hF, η, rfl⟩
    rw [← inner_pv_left]
    exact (Submodule.mem_orthogonal _ _).1 hho _ (K.le_topologicalClosure (Submodule.subset_span ⟨F, hF, η, rfl⟩))
  have huniv : ∫ σ, h σ ∂ρ = 0 := by
    have := hpat Set.univ ⟨∅, by simp, fun _ _ => true, (pat_empty _).symm⟩
    rwa [setIntegral_univ] at this
  have hzero : ∀ s, MeasurableSet[copyAlg A] s → ∫ σ in s, h σ ∂ρ = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter (generateFrom_pats A) (isPiSystem_pats A) with
    | empty => simp
    | basic t ht => exact hpat t ht
    | compl t htm ih => rw [setIntegral_compl (copyAlg_le A _ htm) hint, huniv, ih, sub_zero]
    | iUnion t hd hfm ih =>
      rw [integral_iUnion (fun i => copyAlg_le A _ (hfm i)) hd hint.integrableOn]
      simp [ih]
  have h0 : h = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact Lp.ae_eq_zero_of_forall_setIntegral_eq_zero' ℂ (copyAlg_le A) h (by norm_num) (by norm_num) (fun s _ _ => hint.integrableOn)
      (fun s hs _ => hzero s hs) (mem_lpMeas_iff_aestronglyMeasurable.1 hhm)
  have : f = P := sub_eq_zero.1 h0
  rw [this]; exact hPm

/-- Induction over the functions of the spins of `A`. -/
lemma pats_induction {A : Set (ι × Site)} {p : Lp ℂ 2 ρ → Prop} (hcl : IsClosed {f | p f}) (h0 : p 0) (hadd : ∀ f g, p f → p g → p (f + g))
    (hsmul : ∀ (c : ℂ) f, p f → p (c • f)) (hpv : ∀ F : Finset (ι × Site), (F : Set (ι × Site)) ⊆ A → ∀ η, p (pv ρ F η))
    {f : Lp ℂ 2 ρ} (hf : f ∈ lpMeas ℂ ℂ (copyAlg A) 2 ρ) : p f := by
  have h1 := dense_pats ρ A hf
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h1
  refine closure_minimal (fun g hg => ?_) hcl h1
  refine Submodule.span_induction (p := fun g _ => p g) ?_ h0 (fun f g _ _ => hadd f g) (fun c f _ => hsmul c f) hg
  rintro _ ⟨F, hF, η, rfl⟩
  exact hpv F hF η

end pat

section one
variable (S : ScalingSequence) {ι : Type} [Fintype ι] (k : ℕ)

lemma oneN_eq_pv_eta (η : ι → Spins) : S.oneN ι k = pv (S.lawN ι k) ∅ η := by
  unfold ScalingSequence.oneN pv
  congr 1
  exact (pat_empty _).symm

lemma oneN_eq_pv : S.oneN ι k = pv (S.lawN ι k) ∅ fun _ _ => true := oneN_eq_pv_eta S k _

lemma inner_oneN_oneN : ⟪S.oneN ι k, S.oneN ι k⟫_ℂ = 1 := by
  rw [oneN_eq_pv, inner_pv_pv, pat_empty, Set.univ_inter, probReal_univ, Complex.ofReal_one]

end one

end IsingCompleteness.RowsAux
