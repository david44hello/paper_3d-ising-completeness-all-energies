-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PinsBulk
public import IsingCompleteness.Proofs.Readings.Griffiths

/-!
# Correlations in the bulk: limits of cubes, Griffiths' inequalities, translations and mirror images
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-- A row on a finite set of sites, continued by `true`. -/
def ext (Λ : Finset Site) (σ : Row Λ) : Spins := fun x => if h : x ∈ Λ then σ ⟨x, h⟩ else true

theorem ext_of_mem {Λ : Finset Site} (σ : Row Λ) {x : Site} (h : x ∈ Λ) : ext Λ σ x = σ ⟨x, h⟩ := dite_eq_left h

theorem ext_coe {Λ : Finset Site} (σ : Row Λ) (x : Λ) : ext Λ σ x.1 = σ x := dite_eq_left x.2

theorem agreeOn_ext_iff (A : Finset Site) (u : Row A) (σ : Spins) :
    AgreeOn A (ext A u) σ ↔ u = fun x : A => σ x.1 := by
  constructor
  · intro h
    funext x
    rw [← h x.1 x.2, ext_coe]
  · rintro rfl x hx
    exact ext_of_mem _ hx

/-- A function of finitely many spins as a combination of indicators of patterns. -/
theorem local_expand (A : Finset Site) (F : Spins → ℝ) (hF : ∀ σ τ, AgreeOn A σ τ → F σ = F τ) (σ : Spins) :
    F σ = ∑ u : Row A, F (ext A u) * if AgreeOn A (ext A u) σ then 1 else 0 := by
  rw [Finset.sum_eq_single (fun x : A => σ x.1)]
  · rw [ite_eq_left ((agreeOn_ext_iff A _ σ).2 rfl), mul_one]
    exact (hF _ _ ((agreeOn_ext_iff A _ σ).2 rfl)).symm
  · intro u _ hu
    rw [ite_eq_right fun h => hu ((agreeOn_ext_iff A u σ).1 h), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem measurableSet_agree (A : Finset Site) (η : Spins) : MeasurableSet {σ : Spins | AgreeOn A η σ} := by
  have : {σ : Spins | AgreeOn A η σ} = ⋂ x ∈ A, (fun σ : Spins => σ x) ⁻¹' {η x} := by
    ext σ
    simp only [AgreeOn, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
  rw [this]
  exact A.measurableSet_biInter fun x _ => measurable_pi_apply x (MeasurableSet.singleton _)

theorem local_measurable (A : Finset Site) (F : Spins → ℝ) (hF : ∀ σ τ, AgreeOn A σ τ → F σ = F τ) :
    Measurable F := by
  have : F = fun σ => ∑ u : Row A, F (ext A u) * if AgreeOn A (ext A u) σ then 1 else 0 :=
    funext fun σ => local_expand A F hF σ
  rw [this]
  exact Finset.measurable_sum _ fun u _ =>
    (Measurable.ite (measurableSet_agree A _) measurable_const measurable_const).const_mul _

theorem local_integral (μ : Measure Spins) [IsProbabilityMeasure μ] (A : Finset Site) (F : Spins → ℝ)
    (hF : ∀ σ τ, AgreeOn A σ τ → F σ = F τ) :
    ∫ σ, F σ ∂μ = ∑ u : Row A, F (ext A u) * cylProb μ A (ext A u) := by
  classical
  have h1 : ∀ u : Row A, ∫ σ, F (ext A u) * (if AgreeOn A (ext A u) σ then (1 : ℝ) else 0) ∂μ =
      F (ext A u) * cylProb μ A (ext A u) := by
    intro u
    rw [integral_const_mul]
    congr 1
    have : (fun σ : Spins => if AgreeOn A (ext A u) σ then (1 : ℝ) else 0) =
        Set.indicator {σ | AgreeOn A (ext A u) σ} fun _ => (1 : ℝ) := by
      funext σ
      simp [Set.indicator_apply]
    rw [this, integral_indicator (measurableSet_agree A _), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [integral_congr_ae (Eventually.of_forall fun σ => local_expand A F hF σ), integral_finset_sum]
  · exact Finset.sum_congr rfl fun u _ => h1 u
  · intro u _
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Measurable.ite (measurableSet_agree A _) measurable_const measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun σ => ?_)
    split_ifs <;> simp

theorem cubeWeight_eq_box (β : ℝ) (n : ℕ) (σ : cube n → Bool) : cubeWeight β n σ = boxWeight β (cube n) 0 σ := by
  unfold cubeWeight boxWeight isingWeight
  congr 1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- The mean over the cube of radius `n` with free boundary. -/
noncomputable def cubeMean (β : ℝ) (n : ℕ) (F : Spins → ℝ) : ℝ :=
  meanW (boxWeight β (cube n) 0) fun σ => F (ext (cube n) σ)

/-- **The bulk law is the limit of the cubes** on functions of finitely many spins. -/
theorem bulk_tendsto {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (A : Finset Site) (F : Spins → ℝ)
    (hF : ∀ σ τ, AgreeOn A σ τ → F σ = F τ) :
    Tendsto (fun n => cubeMean β n F) atTop (nhds (∫ σ, F σ ∂μ)) := by
  classical
  haveI := hμ.1
  rw [local_integral μ A F hF]
  have h1 : Tendsto (fun n => ∑ u : Row A, F (ext A u) * PinsAux.cubeProb β n A (ext A u)) atTop
      (nhds (∑ u : Row A, F (ext A u) * cylProb μ A (ext A u))) :=
    tendsto_finset_sum _ fun u _ => (PinsAux.cubeProb_tendsto hμ A _).const_mul _
  refine h1.congr' ?_
  filter_upwards [PinsAux.eventually_subset_cube A] with n hn
  unfold cubeMean meanW PinsAux.cubeProb margW
  simp only [← cubeWeight_eq_box]
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [local_expand A F hF (ext (cube n) σ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : AgreeOn (PinsAux.cubeSet n A) (fun x : cube n => ext A u x.1) σ ↔ AgreeOn A (ext A u) (ext (cube n) σ) := by
    constructor
    · intro h x hx
      rw [ext_of_mem σ (hn hx)]
      exact h ⟨x, hn hx⟩ (PinsAux.mem_cubeSet.2 hx)
    · intro h x hx
      have := h x.1 (PinsAux.mem_cubeSet.1 hx)
      rwa [ext_coe] at this
  by_cases h : AgreeOn A (ext A u) (ext (cube n) σ)
  · rw [ite_eq_left h, ite_eq_left (this.2 h)]; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h (this.1 h')]; ring

/-- The bonds of a finite set of sites. -/
noncomputable def bondJ (β : ℝ) (Λ : Finset Site) (x y : Λ) : ℝ := if Adj x.1 y.1 then β else 0

theorem boxWeight_eq (β : ℝ) (Λ : Finset Site) (h : Λ → ℝ) : boxWeight β Λ h = isingWeight (bondJ β Λ) h := rfl

theorem bondJ_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (x y : Λ) : 0 ≤ bondJ β Λ x y := by
  unfold bondJ; split_ifs <;> simp [hβ]

theorem adj_comm {x y : Site} : Adj x y ↔ Adj y x := by
  unfold Adj; rw [abs_sub_comm x.1, abs_sub_comm x.2.1, abs_sub_comm x.2.2]

theorem bondJ_symm (β : ℝ) (Λ : Finset Site) (x y : Λ) : bondJ β Λ x y = bondJ β Λ y x := by
  unfold bondJ; simp only [adj_comm (x := x.1)]

theorem corr_local {ι : Type} (s : Finset ι) (i : ι → Site) (σ τ : Spins) (h : AgreeOn (s.image i) σ τ) :
    ∏ l ∈ s, spin (σ (i l)) = ∏ l ∈ s, spin (τ (i l)) :=
  Finset.prod_congr rfl fun l hl => by rw [h _ (Finset.mem_image_of_mem i hl)]

/-- Every finite ferromagnet inside of the lattice has smaller correlations than the bulk. -/
theorem corr_le_bulk {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) {V : Type} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (e : V → Site) (he : Function.Injective e)
    (hle : ∀ x y, J x y ≤ if Adj (e x) (e y) then β else 0) {ι : Type} (s : Finset ι) (i : ι → V) :
    meanW (isingWeight J 0) (fun σ => ∏ l ∈ s, spin (σ (i l))) ≤ ∫ σ, ∏ l ∈ s, spin (σ (e (i l))) ∂μ := by
  refine ge_of_tendsto (bulk_tendsto hμ (s.image fun l => e (i l)) _ (corr_local s fun l => e (i l))) ?_
  filter_upwards [PinsAux.eventually_subset_cube (Finset.univ.image e)] with n hn
  have hm : ∀ x, e x ∈ cube n := fun x => hn (Finset.mem_image_of_mem e (Finset.mem_univ x))
  refine (griffiths_embed (fun x => (⟨e x, hm x⟩ : cube n)) (fun x y h => he (congrArg Subtype.val h)) J
    (bondJ β (cube n)) hJ (bondJ_nonneg hβ _) hle s i).trans_eq ?_
  unfold cubeMean
  rw [boxWeight_eq]
  congr 1
  funext σ
  exact Finset.prod_congr rfl fun l _ => by rw [ext_of_mem σ (hm _)]

/-- A bound that holds for the correlations of all large cubes holds in the bulk. -/
theorem bulk_corr_le {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) {ι : Type} (s : Finset ι) (i : ι → Site) (c : ℝ)
    (h : ∀ n, ∀ hi : ∀ l : s, i l ∈ cube n,
      meanW (isingWeight (bondJ β (cube n)) 0) (fun σ => ∏ l : s, spin (σ ⟨i l, hi l⟩)) ≤ c) :
    ∫ σ, ∏ l ∈ s, spin (σ (i l)) ∂μ ≤ c := by
  refine le_of_tendsto (bulk_tendsto hμ (s.image i) _ (corr_local s i)) ?_
  filter_upwards [PinsAux.eventually_subset_cube (s.image i)] with n hn
  have hi : ∀ l : s, i l ∈ cube n := fun l => hn (Finset.mem_image_of_mem i l.2)
  refine Eq.trans_le ?_ (h n hi)
  unfold cubeMean
  rw [boxWeight_eq]
  congr 1
  funext σ
  change ∏ l ∈ s, spin (ext (cube n) σ (i l)) = _
  rw [← Finset.prod_coe_sort s fun l => spin (ext (cube n) σ (i l))]
  exact Finset.prod_congr rfl fun l _ => congrArg spin (ext_of_mem σ (hi l))

/-- The correlations increase with the inverse temperature, and under maps of the lattice that keep the bonds. -/
theorem bulk_corr_mono {β β' : ℝ} (hβ : 0 ≤ β) (hββ : β ≤ β') {μ μ' : Measure Spins} (hμ : IsBulkLaw β μ)
    (hμ' : IsBulkLaw β' μ') (e : Site → Site) (he : Function.Injective e) (hadj : ∀ x y, Adj x y → Adj (e x) (e y))
    {ι : Type} (s : Finset ι) (i : ι → Site) :
    ∫ σ, ∏ l ∈ s, spin (σ (i l)) ∂μ ≤ ∫ σ, ∏ l ∈ s, spin (σ (e (i l))) ∂μ' := by
  refine bulk_corr_le hμ s i _ fun n hi => ?_
  refine (corr_le_bulk (hβ.trans hββ) hμ' (bondJ β (cube n)) (bondJ_nonneg hβ _) (fun x => e x.1)
    (fun x y h => Subtype.ext (he h)) (fun x y => ?_) Finset.univ fun l : s => ⟨i l, hi l⟩).trans_eq ?_
  · unfold bondJ
    split_ifs with h1 h2 h2
    · exact hββ
    · exact absurd (hadj _ _ h1) h2
    · exact hβ.trans hββ
    · exact le_rfl
  · congr 1
    funext σ
    exact Finset.prod_coe_sort s fun l => spin (σ (e (i l)))

theorem cube_corr_le {β β' : ℝ} (hβ : 0 ≤ β) (hββ : β ≤ β') {μ' : Measure Spins}
    (hμ' : IsBulkLaw β' μ') (n : ℕ) {ι : Type} (s : Finset ι) (i : ι → cube n) :
    meanW (boxWeight β (cube n) 0) (fun σ => ∏ l ∈ s, spin (σ (i l))) ≤ ∫ σ, ∏ l ∈ s, spin (σ (i l).1) ∂μ' :=
  corr_le_bulk (hβ.trans hββ) hμ' (bondJ β (cube n)) (bondJ_nonneg hβ _) (fun x => x.1) Subtype.val_injective
    (fun x y => by unfold bondJ; split_ifs <;> simp [hββ]) s i

/-- The correlation of two spins. -/
noncomputable def corr₂ (μ : Measure Spins) (y x : Site) : ℝ := ∫ σ, spin (σ y) * spin (σ x) ∂μ

theorem corr₂_eq (μ : Measure Spins) (y x : Site) :
    corr₂ μ y x = ∫ σ, ∏ l : Fin 2, spin (σ (![y, x] l)) ∂μ := by
  unfold corr₂; simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem corr₂_nonneg {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (y x : Site) : 0 ≤ corr₂ μ y x := by
  rw [corr₂_eq]
  refine (griffiths_nonneg (bondJ β {y, x}) (bondJ_nonneg hβ _) Finset.univ
    fun l : Fin 2 => (![⟨y, by simp⟩, ⟨x, by simp⟩] : Fin 2 → ({y, x} : Finset Site)) l).trans ?_
  refine (corr_le_bulk hβ hμ (bondJ β {y, x}) (bondJ_nonneg hβ _) (fun z => z.1) Subtype.val_injective
    (fun _ _ => le_rfl) _ _).trans_eq ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem corr₂_mono {β β' : ℝ} (hβ : 0 ≤ β) (hββ : β ≤ β') {μ μ' : Measure Spins} (hμ : IsBulkLaw β μ)
    (hμ' : IsBulkLaw β' μ') (y x : Site) : corr₂ μ y x ≤ corr₂ μ' y x := by
  rw [corr₂_eq, corr₂_eq]
  exact bulk_corr_mono hβ hββ hμ hμ' id Function.injective_id (fun _ _ h => h) _ _

theorem adj_add (z x y : Site) (h : Adj x y) : Adj (x + z) (y + z) := by
  unfold Adj at *
  simpa only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using h

theorem corr₂_add_le {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (y x z : Site) :
    corr₂ μ y x ≤ corr₂ μ (y + z) (x + z) := by
  rw [corr₂_eq, corr₂_eq]
  refine (bulk_corr_mono hβ le_rfl hμ hμ (fun u => u + z) (add_left_injective z) (adj_add z) _ _).trans_eq ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The bulk law is invariant under translations. -/
theorem corr₂_eq_pairCorr {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (y x : Site) :
    corr₂ μ y x = pairCorr μ (x - y) := by
  change corr₂ μ y x = corr₂ μ 0 (x - y)
  refine le_antisymm ?_ ?_
  · have := corr₂_add_le hβ hμ y x (-y)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this
  · have := corr₂_add_le hβ hμ 0 (x - y) y
    rwa [zero_add, sub_add_cancel] at this

theorem prod_univ_two' (g : {x // x ∈ (Finset.univ : Finset (Fin 2))} → ℝ) :
    ∏ l, g l = g ⟨0, Finset.mem_univ _⟩ * g ⟨1, Finset.mem_univ _⟩ := by
  rw [Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x) g
    (fun l => g ⟨l, Finset.mem_univ l⟩) fun l => rfl, Fin.prod_univ_two]

/-- The mirror inequality in the bulk, for a mirror image `θ` with the side `H`. -/
theorem corr₂_mirror {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (θ : Site → Site) (H : Site → Prop)
    (hθ : ∀ x, θ (θ x) = x) (hadj : ∀ x y, Adj x y → Adj (θ x) (θ y)) (hH : ∀ x, H (θ x) ↔ ¬ H x)
    (hcross : ∀ x w, H x → ¬ H w → Adj x w → θ w = x) (y x : Site) (hy : H y) (hx : H x) :
    corr₂ μ y (θ x) ≤ corr₂ μ y x := by
  classical
  have hinj : Function.Injective θ := fun a b h => by rw [← hθ a, h, hθ]
  rw [corr₂_eq]
  refine bulk_corr_le hμ _ _ _ fun n hi => ?_
  let P : Finset Site := (cube n ∪ (cube n).image θ).filter H
  have hP1 : ∀ z ∈ cube n, H z → z ∈ P := fun z hz h =>
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ hz, h⟩
  have hP2 : ∀ z ∈ cube n, ¬ H z → θ z ∈ P := fun z hz h =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem θ hz), (hH z).2 h⟩
  have hPH : ∀ z : P, H z.1 := fun z => (Finset.mem_filter.1 z.2).2
  let ψ : cube n → P ⊕ P := fun z => if h : H z.1 then .inl ⟨z.1, hP1 z.1 z.2 h⟩ else .inr ⟨θ z.1, hP2 z.1 z.2 h⟩
  let b : P → ℝ := fun z => if Adj z.1 (θ z.1) then β else 0
  have hb : ∀ z, 0 ≤ b z := fun z => by dsimp only [b]; split_ifs <;> simp [hβ]
  have hM : ∀ u v, 0 ≤ mirrorJ (bondJ β P) b u v := by
    rintro (u | u) (v | v)
    · exact bondJ_nonneg hβ _ _ _
    · dsimp only [mirrorJ]; split_ifs <;> simp [hb]
    · dsimp only [mirrorJ]; split_ifs <;> simp [hb]
    · exact bondJ_nonneg hβ _ _ _
  have hy' : y ∈ cube n := hi ⟨0, Finset.mem_univ _⟩
  have hx' : θ x ∈ cube n := hi ⟨1, Finset.mem_univ _⟩
  have hxP : x ∈ P := by
    have := hP2 (θ x) hx' (fun h => (hH x).1 h hx)
    rwa [hθ] at this
  have hψi : Function.Injective ψ := by
    intro u v h
    dsimp only [ψ] at h
    split_ifs at h with h1 h2 h2
    · exact Subtype.ext (congrArg (fun q : P => q.1) (Sum.inl.inj h))
    · exact Subtype.ext (hinj (congrArg (fun q : P => q.1) (Sum.inr.inj h)))
  have hψJ : ∀ u v, bondJ β (cube n) u v ≤ mirrorJ (bondJ β P) b (ψ u) (ψ v) := by
    intro u v
    by_cases ha : Adj u.1 v.1
    swap
    · unfold bondJ
      rw [ite_eq_right ha]
      exact hM _ _
    have h0 : bondJ β (cube n) u v = β := ite_eq_left ha
    rw [h0]
    by_cases h1 : H u.1 <;> by_cases h2 : H v.1
    · have e1 : ψ u = .inl ⟨u.1, hP1 u.1 u.2 h1⟩ := dite_eq_left h1
      have e2 : ψ v = .inl ⟨v.1, hP1 v.1 v.2 h2⟩ := dite_eq_left h2
      rw [e1, e2]
      exact (ite_eq_left ha).ge
    · have e1 : ψ u = .inl ⟨u.1, hP1 u.1 u.2 h1⟩ := dite_eq_left h1
      have e2 : ψ v = .inr ⟨θ v.1, hP2 v.1 v.2 h2⟩ := dite_eq_right h2
      have h3 := hcross u.1 v.1 h1 h2 ha
      have h4 : θ u.1 = v.1 := by rw [← h3, hθ]
      rw [e1, e2]
      dsimp only [mirrorJ]
      rw [ite_eq_left (Subtype.ext h3.symm)]
      dsimp only [b]
      rw [ite_eq_left (by rw [h4]; exact ha)]
    · have e1 : ψ u = .inr ⟨θ u.1, hP2 u.1 u.2 h1⟩ := dite_eq_right h1
      have e2 : ψ v = .inl ⟨v.1, hP1 v.1 v.2 h2⟩ := dite_eq_left h2
      have h3 := hcross v.1 u.1 h2 h1 (adj_comm.1 ha)
      rw [e1, e2]
      dsimp only [mirrorJ]
      rw [ite_eq_left (Subtype.ext h3)]
      dsimp only [b]
      rw [ite_eq_left (by rw [hθ, h3]; exact adj_comm.1 ha)]
    · have e1 : ψ u = .inr ⟨θ u.1, hP2 u.1 u.2 h1⟩ := dite_eq_right h1
      have e2 : ψ v = .inr ⟨θ v.1, hP2 v.1 v.2 h2⟩ := dite_eq_right h2
      rw [e1, e2]
      exact (ite_eq_left (hadj _ _ ha)).ge
  have s1 := griffiths_embed ψ hψi (bondJ β (cube n)) (mirrorJ (bondJ β P) b) (bondJ_nonneg hβ _) hM hψJ
    (Finset.univ : Finset (Fin 2)) ![⟨y, hy'⟩, ⟨θ x, hx'⟩]
  have s2 := mirror_le (bondJ β P) b (bondJ_nonneg hβ _) ⟨x, hxP⟩ ⟨y, hP1 y hy' hy⟩
  have s3 := corr_le_bulk hβ hμ (mirrorJ (bondJ β P) b) hM (Sum.elim (fun z => z.1) fun z => θ z.1) (by
      rintro (u | u) (v | v) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (hPH u) (by rw [show u.1 = θ v.1 from h]; exact fun h' => (hH _).1 h' (hPH v))
      · exact absurd (hPH v) (by rw [show v.1 = θ u.1 from h.symm]; exact fun h' => (hH _).1 h' (hPH u))
      · exact congrArg Sum.inr (Subtype.ext (hinj h))) (by
      rintro (u | u) (v | v)
      · exact le_rfl
      · dsimp only [mirrorJ, Sum.elim_inl, Sum.elim_inr, b]
        by_cases huv : u = v
        · subst huv
          by_cases ha : Adj u.1 (θ u.1) <;> simp [ha]
        · rw [ite_eq_right huv]
          by_cases ha : Adj u.1 (θ v.1) <;> simp [ha, hβ]
      · dsimp only [mirrorJ, Sum.elim_inl, Sum.elim_inr, b]
        by_cases huv : u = v
        · subst huv
          have hc : Adj (θ u.1) u.1 ↔ Adj u.1 (θ u.1) := adj_comm
          by_cases ha : Adj u.1 (θ u.1) <;> simp [ha, hc]
        · rw [ite_eq_right huv]
          by_cases ha : Adj (θ u.1) v.1 <;> simp [ha, hβ]
      · dsimp only [mirrorJ, Sum.elim_inr]
        unfold bondJ
        by_cases h : Adj u.1 v.1
        · simp [h, hadj _ _ h]
        · by_cases ha : Adj (θ u.1) (θ v.1) <;> simp [ha, h, hβ])
    (Finset.univ : Finset (Fin 2)) ![.inl ⟨y, hP1 y hy' hy⟩, .inl ⟨x, hxP⟩]
  have ey : ψ ⟨y, hy'⟩ = .inl ⟨y, hP1 y hy' hy⟩ := dite_eq_left hy
  have ex : ψ ⟨θ x, hx'⟩ = .inr ⟨x, hxP⟩ := by
    have h1 : ¬ H (θ x) := fun h => (hH x).1 h hx
    have : ψ ⟨θ x, hx'⟩ = .inr ⟨θ (θ x), hP2 (θ x) hx' h1⟩ := dite_eq_right h1
    rw [this]
    exact congrArg Sum.inr (Subtype.ext (hθ x))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl, ey, ex] at s1 s3
  refine Eq.trans_le ?_ (s1.trans (s2.trans s3))
  congr 1
  funext σ
  exact prod_univ_two' fun l => spin (σ ⟨![y, θ x] l.1, hi l⟩)

end ReadingsAux
end IsingCompleteness
