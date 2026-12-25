-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.BasicL2
public import IsingCompleteness.Proofs.LemPins
public import IsingCompleteness.Proofs.PinsGeneral

/-!
# Mixing with pinned spins for independent copies
-/

@[expose] public section

namespace IsingCompleteness.RowsAux
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Pinned spins inside the other two sets -/

section gen
variable {X : Type*} [DecidableEq X]

lemma fieldOn_le (A : Set X) : fieldOn A ≤ (MeasurableSpace.pi : MeasurableSpace (Row X)) :=
  iSup₂_le fun x _ => (measurable_pi_apply (X := fun _ : X => Bool) x).comap_le

lemma fieldOn_mono {A B : Set X} (h : A ⊆ B) : fieldOn A ≤ fieldOn B :=
  iSup₂_le fun x hx => le_iSup₂_of_le x (h hx) le_rfl

lemma measurable_fieldOn {A : Set X} {x : X} (hx : x ∈ A) : Measurable[fieldOn A] fun σ : Row X => σ x := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂_of_le x hx le_rfl

/-- The configuration `u` on `N`, and `σ` elsewhere. -/
def spl (N : Finset X) (u : N → Bool) (σ : Row X) : Row X := fun x => if h : x ∈ N then u ⟨x, h⟩ else σ x

lemma measurable_spl (N : Finset X) (u : N → Bool) (A : Set X) : Measurable[fieldOn (A \ N), fieldOn A] (spl N u) := by
  rw [measurable_iff_comap_le]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun x hx => ?_
  rw [← measurable_iff_comap_le]
  by_cases h : x ∈ N
  · have : (fun σ : Row X => σ x) ∘ spl N u = fun _ => u ⟨x, h⟩ := by funext σ; simp [spl, h]
    rw [this]; exact measurable_const
  · have : (fun σ : Row X => σ x) ∘ spl N u = fun σ => σ x := by funext σ; simp [spl, h]
    rw [this]; exact measurable_fieldOn ⟨hx, by simpa using h⟩

lemma spl_self (N : Finset X) (σ : Row X) : spl N (fun x => σ x.1) σ = σ := by
  funext x; simp [spl]

lemma bdd_int {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → ℝ} (hm : Measurable h)
    (hb : ∀ σ, 0 ≤ h σ ∧ h σ ≤ 1) : Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb σ).1]; exact (hb σ).2)

/-- Two functions that agree on an event of the sigma-algebra have the same conditional expectation there. -/
lemma condExp_eq_on {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m0) {h h' : Ω → ℝ}
    (hh : Integrable h μ) (hh' : Integrable h' μ) {s : Set Ω} (hs : MeasurableSet[m] s) (he : ∀ x ∈ s, h x = h' x) :
    ∀ᵐ x ∂μ, x ∈ s → (μ[h|m]) x = (μ[h'|m]) x := by
  have h1 : s.indicator h = s.indicator h' := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, he x hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have h2 := condExp_indicator hh hs
  have h3 := condExp_indicator hh' hs
  rw [h1] at h2
  filter_upwards [h2, h3] with x a1 a2 hx
  rw [a1, Set.indicator_of_mem hx, Set.indicator_of_mem hx] at a2
  exact a2

/-- Finitely many pinned spins, which may lie in `U` and `V`. -/
lemma pins_overlap_fin {μ : Measure (Row X)} [IsProbabilityMeasure μ]
    (hpos : ∀ (A : Finset X) (η : Row X), 0 < μ.real {σ | AgreeOn A η σ}) (E : ℕ → Finset X) (hE : Monotone E)
    (hE' : ∀ x, ∃ n, x ∈ E n) {δ : ℝ} {U N : Finset X} {V : Set X} (hUV : Disjoint (U : Set X) V)
    (h : ∀ U' V' N' : Finset X, U' ⊆ U → (V' : Set X) ⊆ V → N' ⊆ N → Disjoint U' V' → Disjoint U' N' → Disjoint V' N' → LogRatioLE μ δ U' V' N')
    {f g : Row X → ℝ} (hf : Measurable[fieldOn (U : Set X)] f) (hg : Measurable[fieldOn V] g)
    (hf1 : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (hg1 : ∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) :
    (μ[fun σ => f σ * g σ | fieldOn (N : Set X)] ≤ᵐ[μ] fun σ => Real.exp δ * (μ[f | fieldOn (N : Set X)] σ * μ[g | fieldOn (N : Set X)] σ)) ∧
    ((fun σ => Real.exp (-δ) * (μ[f | fieldOn (N : Set X)] σ * μ[g | fieldOn (N : Set X)] σ)) ≤ᵐ[μ]
      μ[fun σ => f σ * g σ | fieldOn (N : Set X)]) := by
  have hU' : ((U \ N : Finset X) : Set X) = (U : Set X) \ N := Finset.coe_sdiff _ _
  have key := fun u : N → Bool => pins_infinite_general hpos E hE hE' (δ := δ) (U := U \ N) (V := V \ N) (N := (N : Set X))
    (by rw [hU']; exact hUV.mono Set.diff_subset Set.diff_subset) (by rw [hU']; exact Set.disjoint_sdiff_left) Set.disjoint_sdiff_left
    (fun V' N' hV' hN' => h (U \ N) V' N' Finset.sdiff_subset (hV'.trans Set.diff_subset) (Finset.coe_subset.1 hN')
      (Finset.disjoint_coe.1 (by rw [hU']; exact hUV.mono Set.diff_subset (hV'.trans Set.diff_subset)))
      (Finset.disjoint_coe.1 (by rw [hU']; exact Set.disjoint_sdiff_left.mono_right hN'))
      (Finset.disjoint_coe.1 (Set.disjoint_sdiff_left.mono hV' hN')))
    (f := f ∘ spl N u) (g := g ∘ spl N u) (by rw [hU']; exact hf.comp (measurable_spl N u U)) (hg.comp (measurable_spl N u V))
    (fun σ => hf1 _) (fun σ => hg1 _)
  have hfm : Measurable f := hf.mono (fieldOn_le _) le_rfl
  have hgm : Measurable g := hg.mono (fieldOn_le _) le_rfl
  have hs : ∀ u : N → Bool, Measurable (spl N u) := fun u => by
    refine measurable_pi_iff.2 fun x => ?_
    by_cases hx : x ∈ N
    · simp only [spl, hx, dif_pos]; exact measurable_const
    · simp only [spl, hx, dif_neg, not_false_iff]; exact measurable_pi_apply x
  have h01 : ∀ a b : ℝ, (0 ≤ a ∧ a ≤ 1) → (0 ≤ b ∧ b ≤ 1) → 0 ≤ a * b ∧ a * b ≤ 1 := fun a b ha hb =>
    ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  let A : (N → Bool) → Set (Row X) := fun u => {σ | ∀ x : N, σ x.1 = u x}
  have hA : ∀ u, MeasurableSet[fieldOn (N : Set X)] (A u) := fun u => by
    have : A u = ⋂ x : N, (fun σ : Row X => σ x.1) ⁻¹' {u x} := by ext σ; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun x => measurable_fieldOn (Finset.mem_coe.2 x.2) (measurableSet_singleton _)
  have hspl : ∀ u, ∀ σ ∈ A u, spl N u σ = σ := fun u σ hσ => by
    have : u = fun x => σ x.1 := funext fun x => (hσ x).symm
    rw [this, spl_self]
  have e1 : ∀ᵐ σ ∂μ, ∀ u, σ ∈ A u → (μ[f | fieldOn (N : Set X)]) σ = (μ[f ∘ spl N u | fieldOn (N : Set X)]) σ :=
    ae_all_iff.2 fun u => condExp_eq_on (fieldOn_le _) (bdd_int hfm hf1) (bdd_int (hfm.comp (hs u)) fun σ => hf1 _) (hA u)
      fun σ hσ => by rw [Function.comp_apply, hspl u σ hσ]
  have e2 : ∀ᵐ σ ∂μ, ∀ u, σ ∈ A u → (μ[g | fieldOn (N : Set X)]) σ = (μ[g ∘ spl N u | fieldOn (N : Set X)]) σ :=
    ae_all_iff.2 fun u => condExp_eq_on (fieldOn_le _) (bdd_int hgm hg1) (bdd_int (hgm.comp (hs u)) fun σ => hg1 _) (hA u)
      fun σ hσ => by rw [Function.comp_apply, hspl u σ hσ]
  have e3 : ∀ᵐ σ ∂μ, ∀ u, σ ∈ A u → (μ[fun σ => f σ * g σ | fieldOn (N : Set X)]) σ =
      (μ[fun σ => (f ∘ spl N u) σ * (g ∘ spl N u) σ | fieldOn (N : Set X)]) σ :=
    ae_all_iff.2 fun u => condExp_eq_on (fieldOn_le _) (bdd_int (hfm.mul hgm) fun σ => h01 _ _ (hf1 _) (hg1 _))
      (bdd_int ((hfm.comp (hs u)).mul (hgm.comp (hs u))) fun σ => h01 _ _ (hf1 _) (hg1 _)) (hA u)
      fun σ hσ => by simp only [Pi.mul_apply, Function.comp_apply, hspl u σ hσ]
  constructor
  · filter_upwards [e1, e2, e3, ae_all_iff.2 fun u => (key u).1] with σ a1 a2 a3 a4
    have hmem : σ ∈ A fun x => σ x.1 := fun x => rfl
    rw [a1 _ hmem, a2 _ hmem, a3 _ hmem]
    exact a4 _
  · filter_upwards [e1, e2, e3, ae_all_iff.2 fun u => (key u).2] with σ a1 a2 a3 a4
    have hmem : σ ∈ A fun x => σ x.1 := fun x => rfl
    rw [a1 _ hmem, a2 _ hmem, a3 _ hmem]
    exact a4 _

/-- Any set of pinned spins, which may meet `U` and `V`. -/
lemma pins_overlap {μ : Measure (Row X)} [IsProbabilityMeasure μ]
    (hpos : ∀ (A : Finset X) (η : Row X), 0 < μ.real {σ | AgreeOn A η σ}) (E : ℕ → Finset X) (hE : Monotone E)
    (hE' : ∀ x, ∃ n, x ∈ E n) {δ : ℝ} {U : Finset X} {V N : Set X} (hUV : Disjoint (U : Set X) V)
    (h : ∀ U' V' N' : Finset X, U' ⊆ U → (V' : Set X) ⊆ V → (N' : Set X) ⊆ N →
      Disjoint U' V' → Disjoint U' N' → Disjoint V' N' → LogRatioLE μ δ U' V' N')
    {f g : Row X → ℝ} (hf : Measurable[fieldOn (U : Set X)] f) (hg : Measurable[fieldOn V] g)
    (hf1 : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (hg1 : ∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) :
    (μ[fun σ => f σ * g σ | fieldOn N] ≤ᵐ[μ] fun σ => Real.exp δ * (μ[f | fieldOn N] σ * μ[g | fieldOn N] σ)) ∧
    ((fun σ => Real.exp (-δ) * (μ[f | fieldOn N] σ * μ[g | fieldOn N] σ)) ≤ᵐ[μ] μ[fun σ => f σ * g σ | fieldOn N]) := by
  classical
  let W : ℕ → Finset X := fun n => (E n).filter fun x => x ∈ N
  have hWN : ∀ n, (W n : Set X) ⊆ N := fun n x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Row X)) :=
    { seq := fun n => fieldOn (W n : Set X)
      mono' := fun i j hij => fieldOn_mono fun x hx => by
        have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hE hij hx'.1, hx'.2⟩)
      le' := fun n => fieldOn_le _ }
  have hsup : (⨆ n, ℱ n) = fieldOn N := by
    refine le_antisymm (iSup_le fun n => fieldOn_mono (hWN n)) (iSup₂_le fun x hx => ?_)
    obtain ⟨n, hn⟩ := hE' x
    exact le_iSup_of_le n (le_iSup₂_of_le x (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hn, hx⟩)) le_rfl)
  have hstep := fun n => pins_overlap_fin hpos E hE hE' (N := W n) hUV
    (fun U' V' N' a b c => h U' V' N' a b ((Finset.coe_subset.2 c).trans (hWN n))) hf hg hf1 hg1
  have ht : ∀ u : Row X → ℝ, ∀ᵐ σ ∂μ, Tendsto (fun n => (μ[u | fieldOn (W n : Set X)]) σ) atTop (nhds ((μ[u | fieldOn N]) σ)) := fun u => by
    have h1 := MeasureTheory.tendsto_ae_condExp (μ := μ) (ℱ := ℱ) u
    rw [hsup] at h1
    exact h1
  constructor
  · filter_upwards [ae_all_iff.2 fun n => (hstep n).1, ht f, ht g, ht fun σ => f σ * g σ] with σ a1 a2 a3 a4
    exact le_of_tendsto_of_tendsto' a4 ((a2.mul a3).const_mul _) a1
  · filter_upwards [ae_all_iff.2 fun n => (hstep n).2, ht f, ht g, ht fun σ => f σ * g σ] with σ a1 a2 a3 a4
    exact le_of_tendsto_of_tendsto' ((a2.mul a3).const_mul _) a4 a1

end gen

/-! ### The product law of patterns -/

section prod
variable (S : ScalingSequence) {ι : Type} [Fintype ι] (k : ℕ)

/-- The part of `F` in the copy `i`. -/
noncomputable def slice (i : ι) (F : Finset (ι × Site)) : Finset Site := F.preimage (Prod.mk i) (Prod.mk_right_injective i).injOn

omit [Fintype ι] in
lemma mem_slice {i : ι} {F : Finset (ι × Site)} {x : Site} : x ∈ slice i F ↔ (i, x) ∈ F := Finset.mem_preimage

omit [Fintype ι] in
lemma slice_union [DecidableEq ι] (i : ι) (F G : Finset (ι × Site)) : slice i (F ∪ G) = slice i F ∪ slice i G := by
  ext x; simp [mem_slice]

/-- The probability of a pattern is the product over the copies. -/
lemma real_pat (F : Finset (ι × Site)) (η : ι → Spins) : (S.lawN ι k).real (pat F η) = ∏ i, cylProb (S.μ k) (slice i F) (η i) := by
  have h1 : pat F η = Set.univ.pi fun i => {σ : Spins | AgreeOn (slice i F) (η i) σ} := by
    ext σ
    simp only [pat, Set.mem_setOf_eq, Set.mem_univ_pi, AgreeOn, mem_slice]
    exact ⟨fun h i x hx => (h (i, x) hx).symm, fun h z hz => (h z.1 z.2 hz).symm⟩
  rw [h1, measureReal_def, ScalingSequence.lawN, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

lemma cylProb_pos (A : Finset Site) (η : Spins) : 0 < cylProb (S.μ k) A η := IsingCompleteness.cylProb_pos _ _ (S.bulk k) A η

lemma real_pat_pos (F : Finset (ι × Site)) (η : ι → Spins) : 0 < (S.lawN ι k).real (pat F η) := by
  rw [real_pat]
  exact Finset.prod_pos fun i _ => cylProb_pos S k _ _

/-- The logarithms of the ratios add over the copies. -/
lemma logratio_prod [DecidableEq ι] (U V N : Finset (ι × Site)) (η : ι → Spins) (δ : ι → ℝ)
    (h : ∀ i, |Real.log (cylProb (S.μ k) (slice i U ∪ slice i V ∪ slice i N) (η i) * cylProb (S.μ k) (slice i N) (η i) /
      (cylProb (S.μ k) (slice i U ∪ slice i N) (η i) * cylProb (S.μ k) (slice i V ∪ slice i N) (η i)))| ≤ δ i) :
    |Real.log ((S.lawN ι k).real (pat (U ∪ V ∪ N) η) * (S.lawN ι k).real (pat N η) /
      ((S.lawN ι k).real (pat (U ∪ N) η) * (S.lawN ι k).real (pat (V ∪ N) η)))| ≤ ∑ i, δ i := by
  simp only [real_pat, slice_union]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, Real.log_prod]
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
  · intro i _
    have := fun A => cylProb_pos S k A (η i)
    exact (div_pos (mul_pos (this _) (this _)) (mul_pos (this _) (this _))).ne'

end prod

/-! ### From the copies to one set of sites -/

section pins
variable {S : ScalingSequence}

/-- The configurations of all copies as spins on one set. -/
def unc {ι : Type} (σ : ι → Spins) : Row (ι × Site) := fun z => σ z.1 z.2

/-- The inverse of `unc`. -/
def cur {ι : Type} (σ : Row (ι × Site)) : ι → Spins := fun i x => σ (i, x)

lemma copyAlg_eq {ι : Type} (A : Set (ι × Site)) : copyAlg A = (fieldOn A).comap unc := by
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

lemma measurable_cur {ι : Type} (A : Set (ι × Site)) : Measurable[fieldOn A, copyAlg A] (cur : Row (ι × Site) → ι → Spins) := by
  rw [measurable_iff_comap_le, copyAlg_eq, MeasurableSpace.comap_comp]
  exact le_of_eq MeasurableSpace.comap_id

lemma measurable_unc {ι : Type} : Measurable (unc : (ι → Spins) → Row (ι × Site)) :=
  measurable_pi_iff.2 fun z => (measurable_pi_apply z.2).comp (measurable_pi_apply z.1)

/-- An exhaustion of all sites of all copies. -/
def exh (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι × Site) := Finset.univ ×ˢ cube n

lemma exh_mono (ι : Type) [Fintype ι] : Monotone (exh ι) := fun m n hmn z hz => by
  simp only [exh, Finset.mem_product, Finset.mem_univ, true_and, cube, Finset.mem_Icc] at hz ⊢
  omega

lemma exh_all (ι : Type) [Fintype ι] (z : ι × Site) : ∃ n, z ∈ exh ι n := by
  refine ⟨z.2.1.natAbs + z.2.2.1.natAbs + z.2.2.2.natAbs, ?_⟩
  simp only [exh, Finset.mem_product, Finset.mem_univ, true_and, cube, Finset.mem_Icc]
  omega

/-- **The pins for independent copies**, at one scale. -/
theorem pinsN_core {k : ℕ} {C ν d : ℝ} (hR : 0 < S.R k) (hC : 0 < C) (hd : 1 ≤ d) (hB : S.PinsBulk k d C ν) (ι : Type) [Fintype ι] (p : ℕ)
    (U V N : Set (ι × Site)) (hU : U.Finite) (hcov : ∃ z : Fin p → ι × Site, ∀ x ∈ U, ∃ j, (z j).1 = x.1 ∧ siteDist x.2 (z j).2 ≤ S.R k)
    (hdist : ∀ x ∈ U, ∀ y ∈ V, x.1 = y.1 → d * S.R k ≤ (siteDist x.2 y.2 : ℝ)) (f g : (ι → Spins) → ℝ)
    (hf : Measurable[copyAlg U] f) (hg : Measurable[copyAlg V] g) (hf1 : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (hg1 : ∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) :
    ((S.lawN ι k)[fun σ => f σ * g σ|copyAlg N] ≤ᵐ[S.lawN ι k]
      (fun σ => Real.exp (C * p * Real.exp (-(ν * d))) * ((S.lawN ι k)[f|copyAlg N] σ * (S.lawN ι k)[g|copyAlg N] σ))) ∧
    ((fun σ => Real.exp (-(C * p * Real.exp (-(ν * d)))) * ((S.lawN ι k)[f|copyAlg N] σ * (S.lawN ι k)[g|copyAlg N] σ)) ≤ᵐ[S.lawN ι k]
      (S.lawN ι k)[fun σ => f σ * g σ|copyAlg N]) := by
  classical
  set δ : ℝ := C * p * Real.exp (-(ν * d)) with hδ
  have hmp : MeasurePreserving (unc : (ι → Spins) → Row (ι × Site)) (S.lawN ι k) ((S.lawN ι k).map unc) := measurable_unc.measurePreserving _
  have hprob : IsProbabilityMeasure ((S.lawN ι k).map (unc : (ι → Spins) → Row (ι × Site))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_unc.aemeasurable).2 inferInstance
  have hreal : ∀ (A : Finset (ι × Site)) (η : Row (ι × Site)),
      ((S.lawN ι k).map unc).real {σ | AgreeOn A η σ} = (S.lawN ι k).real (pat A (cur η)) := by
    intro A η
    have hms : MeasurableSet {σ : Row (ι × Site) | AgreeOn A η σ} := by
      have : {σ : Row (ι × Site) | AgreeOn A η σ} = ⋂ x ∈ A, (fun σ : Row (ι × Site) => σ x) ⁻¹' {η x} := by
        ext σ; simp [AgreeOn, eq_comm]
      rw [this]
      exact Finset.measurableSet_biInter A fun x _ => measurable_pi_apply x (measurableSet_singleton _)
    rw [map_measureReal_apply measurable_unc hms]
    congr 1
    ext σ
    exact forall₂_congr fun z _ => eq_comm
  have hpos : ∀ (A : Finset (ι × Site)) (η : Row (ι × Site)), 0 < ((S.lawN ι k).map unc).real {σ | AgreeOn A η σ} := fun A η => by
    rw [hreal]; exact real_pat_pos S k _ _
  have hUV : Disjoint U V := Set.disjoint_left.2 fun x hx hy => by
    have h1 := hdist x hx x hy rfl
    have h2 : siteDist x.2 x.2 = 0 := by simp [siteDist]
    rw [h2, Int.cast_zero] at h1
    have h3 : (0 : ℝ) < S.R k := Nat.cast_pos.2 hR
    nlinarith
  obtain ⟨z, hz⟩ := hcov
  -- the finite bound
  have hfin : ∀ U' V' N' : Finset (ι × Site), U' ⊆ hU.toFinset → (V' : Set (ι × Site)) ⊆ V → (N' : Set (ι × Site)) ⊆ N →
      Disjoint U' V' → Disjoint U' N' → Disjoint V' N' → LogRatioLE ((S.lawN ι k).map unc) δ U' V' N' := by
    intro U' V' N' hU' hV' _ h1 h2 h3 η
    rw [hreal, hreal, hreal, hreal]
    let q : ι → ℕ := fun i => Fintype.card {j // (z j).1 = i}
    have hq : ∑ i, q i = p := by
      have h4 := Fintype.card_congr (Equiv.sigmaFiberEquiv fun j => (z j).1)
      rw [Fintype.card_sigma, Fintype.card_fin] at h4
      exact h4
    have hsum : ∑ i, C * (q i) * Real.exp (-(ν * d)) = δ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hδ, ← hq]
      push_cast
      rfl
    rw [← hsum]
    have hdisj : ∀ (i : ι) {A B : Finset (ι × Site)}, Disjoint A B → Disjoint (slice i A) (slice i B) := fun i A B hAB =>
      Finset.disjoint_left.2 fun x hx hy => Finset.disjoint_left.1 hAB (mem_slice.1 hx) (mem_slice.1 hy)
    refine logratio_prod S k U' V' N' (cur η) _ fun i => ?_
    refine hB (q i) (slice i U') (slice i V') (slice i N') (hdisj i h1) (hdisj i h2) (hdisj i h3) ?_ ?_ _
    · refine ⟨fun j => (z ((Fintype.equivFin {j // (z j).1 = i}).symm j).1).2, fun x hx => ?_⟩
      obtain ⟨j, hj1, hj2⟩ := hz (i, x) (hU.mem_toFinset.1 (hU' (mem_slice.1 (Finset.mem_coe.1 hx))))
      exact ⟨Fintype.equivFin _ ⟨j, hj1⟩, by simpa using hj2⟩
    · intro x hx y hy
      exact hdist (i, x) (hU.mem_toFinset.1 (hU' (mem_slice.1 hx))) (i, y) (hV' (mem_slice.1 hy)) rfl
  have hUc : ((hU.toFinset : Finset (ι × Site)) : Set (ι × Site)) = U := hU.coe_toFinset
  have hf' : Measurable[fieldOn ((hU.toFinset : Finset (ι × Site)) : Set (ι × Site))] (f ∘ cur) := by
    rw [hUc]; exact hf.comp (measurable_cur U)
  have hg' : Measurable[fieldOn V] (g ∘ cur) := hg.comp (measurable_cur V)
  have main := pins_overlap hpos (exh ι) (exh_mono ι) (exh_all ι) (N := N) (by rw [hUc]; exact hUV) hfin hf' hg' (fun σ => hf1 _) (fun σ => hg1 _)
  have hfm : Measurable (f ∘ cur) := hf'.mono (fieldOn_le _) le_rfl
  have hgm : Measurable (g ∘ cur) := hg'.mono (fieldOn_le _) le_rfl
  have t1 := condExp_comp_mp hmp (fieldOn_le N) (bdd_int hfm fun σ => hf1 _)
  have t2 := condExp_comp_mp hmp (fieldOn_le N) (bdd_int hgm fun σ => hg1 _)
  have t3 := condExp_comp_mp hmp (fieldOn_le N) (bdd_int (hfm.mul hgm) fun σ =>
    ⟨mul_nonneg (hf1 _).1 (hg1 _).1, mul_le_one₀ (hf1 _).2 (hg1 _).1 (hg1 _).2⟩)
  rw [← copyAlg_eq] at t1 t2 t3
  constructor
  · filter_upwards [t1, t2, t3, hmp.quasiMeasurePreserving.ae main.1] with σ a1 a2 a3 a4
    have a1' : ((S.lawN ι k)[f|copyAlg N]) σ = _ := a1.symm
    have a2' : ((S.lawN ι k)[g|copyAlg N]) σ = _ := a2.symm
    have a3' : ((S.lawN ι k)[fun σ => f σ * g σ|copyAlg N]) σ = _ := a3.symm
    rw [a1', a2', a3']
    exact a4
  · filter_upwards [t1, t2, t3, hmp.quasiMeasurePreserving.ae main.2] with σ a1 a2 a3 a4
    have a1' : ((S.lawN ι k)[f|copyAlg N]) σ = _ := a1.symm
    have a2' : ((S.lawN ι k)[g|copyAlg N]) σ = _ := a2.symm
    have a3' : ((S.lawN ι k)[fun σ => f σ * g σ|copyAlg N]) σ = _ := a3.symm
    rw [a1', a2', a3']
    exact a4

end pins

end IsingCompleteness.RowsAux
