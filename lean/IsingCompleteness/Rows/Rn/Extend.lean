-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.Defs
public import IsingCompleteness.Proofs.Readings.Extend
public import IsingCompleteness.Proofs.Readings.Riesz

/-!
# From patterns on finite sets to integrable functions, for independent copies

This is `Readings/Extend.lean` for the spins of several copies.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-! ### The defect of independence on a general space -/

section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (Q : Fin q → Ω → ℝ) (hQm : ∀ x, Measurable (Q x))
  (hQ0 : ∀ x σ, 0 ≤ Q x σ) (hQ1 : ∀ x σ, Q x σ ≤ 1)

/-- `E[f g] - ∑_x E[f Q_x] E[g Q_x] / E[Q_x]`. -/
noncomputable def defectG (f g : Ω → ℝ) : ℝ :=
  ∫ σ, f σ * g σ ∂μ - ∑ x, (∫ σ, f σ * Q x σ ∂μ) * (∫ σ, g σ * Q x σ ∂μ) / ∫ σ, Q x σ ∂μ

omit [IsProbabilityMeasure μ] in
theorem defectG_comm (f g : Ω → ℝ) : defectG μ Q f g = defectG μ Q g f := by
  unfold defectG
  simp only [mul_comm (f _) (g _), mul_comm (∫ σ, f σ * Q _ σ ∂μ)]

include hQm hQ0 hQ1 in
theorem integrable_mul_QG (g : Ω → ℝ) (hg : Integrable g μ) (x : Fin q) : Integrable (fun σ => g σ * Q x σ) μ :=
  hg.mul_bdd (c := 1) (hQm x).aestronglyMeasurable (Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hQ0 x σ)]; exact hQ1 x σ)

include hQm hQ0 hQ1 in
theorem defectG_sum {ι : Type*} (s : Finset ι) (f : Ω → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ σ, |f σ| ≤ M) (c : ι → ℝ)
    (g : ι → Ω → ℝ) (hg : ∀ i, Integrable (g i) μ) :
    defectG μ Q f (fun σ => ∑ i ∈ s, c i * g i σ) = ∑ i ∈ s, c i * defectG μ Q f (g i) := by
  have e1 : ∫ σ, f σ * ∑ i ∈ s, c i * g i σ ∂μ = ∑ i ∈ s, c i * ∫ σ, f σ * g i σ ∂μ := by
    simp only [Finset.mul_sum]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
    · intro i _
      exact ((hg i).const_mul (c i)).bdd_mul (c := M) hf.aestronglyMeasurable (Eventually.of_forall hM)
  have e2 : ∀ x, ∫ σ, (∑ i ∈ s, c i * g i σ) * Q x σ ∂μ = ∑ i ∈ s, c i * ∫ σ, g i σ * Q x σ ∂μ := by
    intro x
    simp only [Finset.sum_mul]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
    · intro i _
      exact integrable_mul_QG μ Q hQm hQ0 hQ1 _ ((hg i).const_mul (c i)) x
  unfold defectG
  rw [e1]
  simp only [e2, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

include hQm hQ0 hQ1 in
/-- The defect changes little if one function changes little in the mean. -/
theorem defectG_diff (f : Ω → ℝ) (hfm : Measurable f) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ σ, |f σ| ≤ M) (g g' : Ω → ℝ)
    (hgi : Integrable g μ) (hg' : Integrable g' μ) :
    |defectG μ Q f g - defectG μ Q f g'| ≤ (M + q * M) * ∫ σ, |g σ - g' σ| ∂μ := by
  have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable M (Eventually.of_forall hM)
  have hd : Integrable (fun σ => g σ - g' σ) μ := hgi.sub hg'
  have e : defectG μ Q f g - defectG μ Q f g' = defectG μ Q f fun σ => g σ - g' σ := by
    have := defectG_sum μ Q hQm hQ0 hQ1 (Finset.univ : Finset (Fin 2)) f hfm M hM ![1, -1] ![g, g'] (fun i => by
      fin_cases i; exacts [hgi, hg'])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul] at this
    simp only [← sub_eq_add_neg] at this
    exact this.symm
  rw [e]
  unfold defectG
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hd.bdd_mul (c := M) hfm.aestronglyMeasurable
      (Eventually.of_forall hM)).abs (hd.abs.const_mul M) fun σ => ?_)
    change |f σ * (g σ - g' σ)| ≤ M * |g σ - g' σ|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM σ) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hx : ∀ x ∈ (Finset.univ : Finset (Fin q)), |(∫ σ, f σ * Q x σ ∂μ) * (∫ σ, (g σ - g' σ) * Q x σ ∂μ) / ∫ σ, Q x σ ∂μ| ≤
        M * ∫ σ, |g σ - g' σ| ∂μ := by
      intro x _
      have hQi : Integrable (Q x) μ := by
        have := integrable_mul_QG μ Q hQm hQ0 hQ1 (fun _ => 1) (integrable_const _) x
        simpa only [one_mul] using this
      have hQnn : 0 ≤ ∫ σ, Q x σ ∂μ := integral_nonneg (hQ0 x)
      have h1 : |∫ σ, f σ * Q x σ ∂μ| ≤ M * ∫ σ, Q x σ ∂μ := by
        rw [← integral_const_mul]
        refine abs_integral_le_integral_abs.trans (integral_mono (integrable_mul_QG μ Q hQm hQ0 hQ1 f hfi x).abs
          (hQi.const_mul M) fun σ => ?_)
        change |f σ * Q x σ| ≤ M * Q x σ
        rw [abs_mul, abs_of_nonneg (hQ0 x σ)]
        exact mul_le_mul_of_nonneg_right (hM σ) (hQ0 x σ)
      have h2 : |∫ σ, (g σ - g' σ) * Q x σ ∂μ| ≤ ∫ σ, |g σ - g' σ| ∂μ := by
        refine abs_integral_le_integral_abs.trans (integral_mono (integrable_mul_QG μ Q hQm hQ0 hQ1 _ hd x).abs
          hd.abs fun σ => ?_)
        change |(g σ - g' σ) * Q x σ| ≤ |g σ - g' σ|
        rw [abs_mul, abs_of_nonneg (hQ0 x σ)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hQ1 x σ)
      rw [abs_div, abs_mul, abs_of_nonneg hQnn]
      have h3 : 0 ≤ ∫ σ, |g σ - g' σ| ∂μ := integral_nonneg fun σ => abs_nonneg _
      refine div_le_of_le_mul₀ hQnn (mul_nonneg hM0 h3) ?_
      refine (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hM0 hQnn)).trans_eq (by ring)
    refine (Finset.sum_le_sum hx).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring

end

/-! ### Functions of finitely many spins -/

section
variable {κ : Type}

/-- The configurations agree on the set `A j` in every copy `j`. -/
def AgreeN (A : κ → Finset Site) (σ τ : κ → Spins) : Prop := ∀ j, AgreeOn (A j) (σ j) (τ j)

/-- Rows on finite sets, continued by `true`. -/
def extN (A : κ → Finset Site) (u : ∀ j, Row (A j)) : κ → Spins := fun j => ext (A j) (u j)

theorem agreeN_ext_iff (A : κ → Finset Site) (u : ∀ j, Row (A j)) (σ : κ → Spins) :
    AgreeN A (extN A u) σ ↔ u = fun j => fun x : A j => σ j x.1 := by
  unfold AgreeN extN
  simp only [agreeOn_ext_iff, funext_iff]

open Classical in
/-- The indicator of a pattern. -/
noncomputable def patN (A : κ → Finset Site) (η σ : κ → Spins) : ℝ := if AgreeN A η σ then 1 else 0

theorem patN_bdd (A : κ → Finset Site) (η σ : κ → Spins) : 0 ≤ patN A η σ ∧ patN A η σ ≤ 1 := by
  unfold patN; split_ifs <;> norm_num

theorem patN_local (A : κ → Finset Site) (η : κ → Spins) (σ τ : κ → Spins) (h : AgreeN A σ τ) : patN A η σ = patN A η τ := by
  unfold patN
  by_cases h1 : AgreeN A η σ
  · have h2 : AgreeN A η τ := fun j x hx => (h1 j x hx).trans (h j x hx)
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ AgreeN A η τ := fun h2 => h1 fun j x hx => (h2 j x hx).trans (h j x hx).symm
    rw [ite_eq_right h1, ite_eq_right h2]

variable [Fintype κ]

theorem patN_eq_prod (A : κ → Finset Site) (η σ : κ → Spins) : patN A η σ = ∏ j, patS (A j) (η j) (σ j) := by
  by_cases h : AgreeN A η σ
  · unfold patN
    rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun j _ => ite_eq_left (h j)).symm
  · have h' : ∃ j, ¬ AgreeOn (A j) (η j) (σ j) := by
      by_contra hcon
      push Not at hcon
      exact h hcon
    obtain ⟨j, hj⟩ := h'
    unfold patN
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

theorem patN_measurable (A : κ → Finset Site) (η : κ → Spins) : Measurable (patN A η) := by
  have : patN A η = fun σ => ∏ j, patS (A j) (η j) (σ j) := funext fun σ => patN_eq_prod A η σ
  rw [this]
  exact Finset.measurable_prod _ fun j _ => (patS_measurable (A j) (η j)).comp (measurable_pi_apply j)

variable [DecidableEq κ]

theorem local_expandN (A : κ → Finset Site) (F : (κ → Spins) → ℝ) (hF : ∀ σ τ, AgreeN A σ τ → F σ = F τ) (σ : κ → Spins) :
    F σ = ∑ u : (∀ j, Row (A j)), F (extN A u) * patN A (extN A u) σ := by
  rw [Finset.sum_eq_single (fun j => fun x : A j => σ j x.1)]
  · have h := (agreeN_ext_iff A _ σ).2 rfl
    unfold patN
    rw [ite_eq_left h, mul_one]
    exact (hF _ _ h).symm
  · intro u _ hu
    unfold patN
    rw [ite_eq_right fun h => hu ((agreeN_ext_iff A u σ).1 h), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem local_measurableN (A : κ → Finset Site) (F : (κ → Spins) → ℝ) (hF : ∀ σ τ, AgreeN A σ τ → F σ = F τ) : Measurable F := by
  have : F = fun σ => ∑ u : (∀ j, Row (A j)), F (extN A u) * patN A (extN A u) σ := funext fun σ => local_expandN A F hF σ
  rw [this]
  exact Finset.measurable_sum _ fun u _ => (patN_measurable A _).const_mul _

theorem local_bddN (A : κ → Finset Site) (F : (κ → Spins) → ℝ) (hF : ∀ σ τ, AgreeN A σ τ → F σ = F τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ, |F σ| ≤ M := by
  refine ⟨∑ u : (∀ j, Row (A j)), |F (extN A u)|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
  rw [hF σ (extN A fun j => fun x => σ j x.1) fun j x hx => (ext_of_mem (fun x : A j => σ j x.1) hx).symm]
  exact Finset.single_le_sum (f := fun u : (∀ j, Row (A j)) => |F (extN A u)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

variable (μ : Measure (κ → Spins)) [IsProbabilityMeasure μ]

omit [DecidableEq κ] in
theorem patN_integrable (A : κ → Finset Site) (η : κ → Spins) : Integrable (patN A η) μ :=
  Integrable.of_bound (patN_measurable A η).aestronglyMeasurable 1 (Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (patN_bdd A η σ).1]; exact (patN_bdd A η σ).2)

theorem local_integrableN (A : κ → Finset Site) (F : (κ → Spins) → ℝ) (hF : ∀ σ τ, AgreeN A σ τ → F σ = F τ) : Integrable F μ := by
  obtain ⟨M, -, hM⟩ := local_bddN A F hF
  exact Integrable.of_bound (local_measurableN A F hF).aestronglyMeasurable M (Eventually.of_forall hM)

theorem local_integralN (A : κ → Finset Site) (F : (κ → Spins) → ℝ) (hF : ∀ σ τ, AgreeN A σ τ → F σ = F τ) :
    ∫ σ, F σ ∂μ = ∑ u : (∀ j, Row (A j)), F (extN A u) * ∫ σ, patN A (extN A u) σ ∂μ := by
  rw [integral_congr_ae (Eventually.of_forall fun σ => local_expandN A F hF σ), integral_finset_sum]
  · exact Finset.sum_congr rfl fun u _ => integral_const_mul _ _
  · exact fun u _ => (patN_integrable μ A _).const_mul _

/-! ### The sigma-algebras -/

omit [Fintype κ] [DecidableEq κ] in
theorem copyAlg_mono {A B : Set (κ × Site)} (h : A ⊆ B) : copyAlg A ≤ copyAlg B :=
  iSup₂_le fun z hz => le_iSup₂_of_le z (h hz) le_rfl

omit [Fintype κ] [DecidableEq κ] in
theorem copyAlg_iUnion (A : ℕ → Set (κ × Site)) : copyAlg (⋃ n, A n) = ⨆ n, copyAlg (A n) := by
  refine le_antisymm ?_ (iSup_le fun n => copyAlg_mono (Set.subset_iUnion A n))
  refine iSup₂_le fun z hz => ?_
  rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
  exact le_iSup_of_le n (le_iSup₂_of_le z hn le_rfl)

omit [Fintype κ] [DecidableEq κ] in
theorem copyAlg_le_restrict (A : Set (κ × Site)) :
    copyAlg A ≤ MeasurableSpace.comap (fun σ : κ → Spins => fun z : A => σ z.1.1 z.1.2) ⊤ := by
  refine iSup₂_le fun z hz => ?_
  intro s hs
  rcases hs with ⟨t, -, rfl⟩
  exact ⟨{p : A → Bool | p ⟨z, hz⟩ ∈ t}, trivial, rfl⟩

omit [Fintype κ] [DecidableEq κ] in
/-- A function that is measurable for the spins on `A` depends only on these spins. -/
theorem eq_of_copyAlg {A : Set (κ × Site)} {f : (κ → Spins) → ℝ} (hf : Measurable[copyAlg A] f) {σ τ : κ → Spins}
    (h : ∀ z ∈ A, σ z.1 z.2 = τ z.1 z.2) : f σ = f τ := by
  have hs := hf (measurableSet_singleton (f σ))
  rcases copyAlg_le_restrict A _ hs with ⟨t, -, ht⟩
  have hreq : (fun z : A => σ z.1.1 z.1.2) = (fun z : A => τ z.1.1 z.1.2) := funext fun z => h z.1 z.2
  have h1 : σ ∈ f ⁻¹' {f σ} := rfl
  rw [← ht] at h1
  have h2 : τ ∈ f ⁻¹' {f σ} := by
    rw [← ht, Set.mem_preimage, ← hreq]; exact h1
  exact (Set.mem_singleton_iff.1 h2).symm

/-- The part of a set of sites of the copies in a cube. -/
noncomputable def cutN (A : Set (κ × Site)) (n : ℕ) (j : κ) : Finset Site := cutSet {x | (j, x) ∈ A} n

omit [Fintype κ] [DecidableEq κ] in
theorem mem_cutN {A : Set (κ × Site)} {n : ℕ} {j : κ} {x : Site} : x ∈ cutN A n j ↔ x ∈ cube n ∧ (j, x) ∈ A := mem_cutSet

/-- The filtration of the parts of a set. -/
noncomputable def cutFiltrationN (A : Set (κ × Site)) : Filtration ℕ (inferInstance : MeasurableSpace (κ → Spins)) where
  seq n := copyAlg {z | z.2 ∈ cutN A n z.1}
  mono' m n hmn := copyAlg_mono fun z hz => by
    rw [Set.mem_setOf_eq, mem_cutN] at *
    exact ⟨cube_subset hmn hz.1, hz.2⟩
  le' n := copyAlg_le _

omit [Fintype κ] [DecidableEq κ] in
theorem iSup_cutFiltrationN (A : Set (κ × Site)) : (⨆ n, cutFiltrationN A n) = copyAlg A := by
  change (⨆ n, copyAlg {z | z.2 ∈ cutN A n z.1}) = copyAlg A
  rw [← copyAlg_iUnion]
  congr 1
  ext ⟨j, x⟩
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, mem_cutN]
  refine ⟨fun ⟨n, h⟩ => h.2, fun h => ⟨x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs, ?_, h⟩⟩
  rw [mem_cube]
  omega

omit [Fintype κ] [DecidableEq κ] in
/-- An integrable function of the spins on `A` is close to a function of finitely many of them. -/
theorem exists_localN (A : Set (κ × Site)) (g : (κ → Spins) → ℝ) (hg : Measurable[copyAlg A] g)
    (hgi : Integrable g μ) (δ : ℝ) (hδ : 0 < δ) : ∃ (B : κ → Finset Site) (g' : (κ → Spins) → ℝ), (∀ j, ∀ x ∈ B j, (j, x) ∈ A) ∧
      (∀ σ τ, AgreeN B σ τ → g' σ = g' τ) ∧ ∫ σ, |g σ - g' σ| ∂μ ≤ δ := by
  have h1 := hgi.tendsto_eLpNorm_condExp (ℱ := cutFiltrationN A) (by
    rw [iSup_cutFiltrationN]; exact hg.stronglyMeasurable)
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  refine ⟨cutN A n, μ[g | cutFiltrationN A n], fun j x hx => (mem_cutN.1 hx).2, fun σ τ h => ?_, ?_⟩
  · exact eq_of_copyAlg (stronglyMeasurable_condExp (m := cutFiltrationN A n)).measurable fun z hz => h z.1 z.2 hz
  · have hi : Integrable (μ[g | cutFiltrationN A n] - g) μ := integrable_condExp.sub hgi
    have h2 : ENNReal.ofReal (∫ σ, |g σ - μ[g | cutFiltrationN A n] σ| ∂μ) = eLpNorm (μ[g | cutFiltrationN A n] - g) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
      refine Eq.trans ?_ (ofReal_integral_norm_eq_lintegral_enorm hi)
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change |g σ - _| = ‖_ - g σ‖
      rw [Real.norm_eq_abs, abs_sub_comm]
    rw [← h2, ENNReal.ofReal_lt_ofReal_iff hδ] at hn
    exact hn.le

/-! ### The bounds -/

variable {q : ℕ} (Q : Fin q → (κ → Spins) → ℝ) (hQm : ∀ x, Measurable (Q x))
  (hQ0 : ∀ x σ, 0 ≤ Q x σ) (hQ1 : ∀ x σ, Q x σ ≤ 1)

include hQm hQ0 hQ1 in
/-- The bound for functions of finitely many spins. -/
theorem defect_localN (A B : κ → Finset Site) (ε : ℝ)
    (h : ∀ η η' : κ → Spins, |defectG μ Q (patN A η) (patN B η')| ≤ ε * ((∫ σ, patN A η σ ∂μ) * ∫ σ, patN B η' σ ∂μ))
    (f g : (κ → Spins) → ℝ) (hf : ∀ σ τ, AgreeN A σ τ → f σ = f τ) (hg : ∀ σ τ, AgreeN B σ τ → g σ = g τ) :
    |defectG μ Q f g| ≤ ε * ((∫ σ, |f σ| ∂μ) * ∫ σ, |g σ| ∂μ) := by
  obtain ⟨M, -, hM⟩ := local_bddN A f hf
  have ef : f = fun σ => ∑ u : (∀ j, Row (A j)), f (extN A u) * patN A (extN A u) σ := funext fun σ => local_expandN A f hf σ
  have eg : g = fun σ => ∑ w : (∀ j, Row (B j)), g (extN B w) * patN B (extN B w) σ := funext fun σ => local_expandN B g hg σ
  have e1 : defectG μ Q f g = ∑ w : (∀ j, Row (B j)), g (extN B w) * ∑ u : (∀ j, Row (A j)), f (extN A u) *
      defectG μ Q (patN A (extN A u)) (patN B (extN B w)) := by
    conv_lhs => rw [eg]
    rw [defectG_sum μ Q hQm hQ0 hQ1 _ f (local_measurableN A f hf) M hM _ _ fun w => patN_integrable μ B _]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [defectG_comm]
    conv_lhs => rw [ef]
    rw [defectG_sum μ Q hQm hQ0 hQ1 _ _ (patN_measurable B _) 1 (fun σ => by
      rw [abs_of_nonneg (patN_bdd B _ σ).1]; exact (patN_bdd B _ σ).2) _ _ fun u => patN_integrable μ A _]
    exact Finset.sum_congr rfl fun u _ => by rw [defectG_comm]
  have e2 := local_integralN μ A (fun σ => |f σ|) fun σ τ h => by rw [hf σ τ h]
  have e3 := local_integralN μ B (fun σ => |g σ|) fun σ τ h => by rw [hg σ τ h]
  rw [e1, e2, e3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e4 : ε * ((∑ u : (∀ j, Row (A j)), |f (extN A u)| * ∫ σ, patN A (extN A u) σ ∂μ) *
      ∑ w : (∀ j, Row (B j)), |g (extN B w)| * ∫ σ, patN B (extN B w) σ ∂μ) =
      ∑ w : (∀ j, Row (B j)), |g (extN B w)| * ∑ u : (∀ j, Row (A j)), |f (extN A u)| *
        (ε * ((∫ σ, patN A (extN A u) σ ∂μ) * ∫ σ, patN B (extN B w) σ ∂μ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [e4]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)) (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

include hQm hQ0 hQ1 in
/-- **The bound for integrable functions.** -/
theorem defect_leN (A : κ → Finset Site) (Nn Out : Set (κ × Site)) (hN : ∀ z ∈ Nn, z.2 ∈ A z.1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ B : κ → Finset Site, (∀ j, ∀ x ∈ B j, (j, x) ∈ Out) → ∀ η η' : κ → Spins,
      |defectG μ Q (patN A η) (patN B η')| ≤ ε * ((∫ σ, patN A η σ ∂μ) * ∫ σ, patN B η' σ ∂μ))
    (f g : (κ → Spins) → ℝ) (hf : Measurable[copyAlg Nn] f) (hg : Measurable[copyAlg Out] g) (hgi : Integrable g μ) :
    |defectG μ Q f g| ≤ ε * (∫ σ, |f σ| ∂μ) * ∫ σ, |g σ| ∂μ := by
  have hfl : ∀ σ τ, AgreeN A σ τ → f σ = f τ := fun σ τ h => eq_of_copyAlg hf fun z hz => h z.1 z.2 (hN z hz)
  obtain ⟨M, hM0, hM⟩ := local_bddN A f hfl
  have hfm := local_measurableN A f hfl
  have hF0 : 0 ≤ ∫ σ, |f σ| ∂μ := integral_nonneg fun σ => abs_nonneg _
  set C : ℝ := M + q * M + ε * ∫ σ, |f σ| ∂μ with hC
  have hC0 : 0 ≤ C := by positivity
  have hall : ∀ δ > 0, |defectG μ Q f g| ≤ ε * (∫ σ, |f σ| ∂μ) * (∫ σ, |g σ| ∂μ) + C * δ := by
    intro δ hδ
    obtain ⟨B, g', hB, hg', hδ'⟩ := exists_localN μ Out g hg hgi δ hδ
    have hgi' := local_integrableN μ B g' hg'
    have h1 := defect_localN μ Q hQm hQ0 hQ1 A B ε (h B hB) f g' hfl hg'
    have h2 := defectG_diff μ Q hQm hQ0 hQ1 f hfm M hM0 hM g g' hgi hgi'
    have h3 : ∫ σ, |g' σ| ∂μ ≤ ∫ σ, |g σ| ∂μ + δ := by
      refine le_trans ?_ (add_le_add le_rfl hδ')
      refine le_trans ?_ (integral_add hgi.abs (hgi.sub hgi').abs).le
      refine integral_mono hgi'.abs (hgi.abs.add (hgi.sub hgi').abs) fun σ => ?_
      change |g' σ| ≤ |g σ| + |g σ - g' σ|
      have : g' σ = g σ - (g σ - g' σ) := by ring
      calc |g' σ| = |g σ - (g σ - g' σ)| := by rw [← this]
        _ ≤ _ := abs_sub _ _
    have h4 : |defectG μ Q f g| ≤ |defectG μ Q f g'| + |defectG μ Q f g - defectG μ Q f g'| := by
      have : defectG μ Q f g = defectG μ Q f g' + (defectG μ Q f g - defectG μ Q f g') := by ring
      calc |defectG μ Q f g| = |defectG μ Q f g' + (defectG μ Q f g - defectG μ Q f g')| := by rw [← this]
        _ ≤ _ := abs_add_le _ _
    have h5 : (M + q * M) * ∫ σ, |g σ - g' σ| ∂μ ≤ (M + q * M) * δ := mul_le_mul_of_nonneg_left hδ' (by positivity)
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hF0) hε
    rw [hC]
    linarith
  refine le_of_forall_pos_le_add fun e he => ?_
  refine (hall (e / (C + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end

end ReadingsAux
end IsingCompleteness
