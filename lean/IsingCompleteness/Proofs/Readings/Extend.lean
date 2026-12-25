-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Martingale.Convergence
public import IsingCompleteness.Proofs.Readings.Bulk

/-!
# From patterns on finite sets to integrable functions
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-! ### The sigma-algebras of sets of sites -/

theorem spinsOn_le' (A : Set Site) : spinsOn A ≤ (inferInstance : MeasurableSpace Spins) := by
  refine iSup₂_le fun x _ => ?_
  exact le_iSup_of_le x (MeasurableSpace.comap_mono fun _ _ => MeasurableSet.of_discrete)

theorem spinsOn_mono' {A B : Set Site} (h : A ⊆ B) : spinsOn A ≤ spinsOn B :=
  iSup₂_le fun x hx => le_iSup₂_of_le x (h hx) le_rfl

theorem spinsOn_iUnion' (A : ℕ → Set Site) : spinsOn (⋃ n, A n) = ⨆ n, spinsOn (A n) := by
  refine le_antisymm ?_ (iSup_le fun n => spinsOn_mono' (Set.subset_iUnion A n))
  refine iSup₂_le fun x hx => ?_
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  exact le_iSup_of_le n (le_iSup₂_of_le x hn le_rfl)

theorem spinsOn_le_restrict (A : Set Site) :
    spinsOn A ≤ MeasurableSpace.comap (fun σ : Spins => fun x : A => σ x.1) ⊤ := by
  refine iSup₂_le fun x hx => ?_
  intro s hs
  rcases hs with ⟨t, -, rfl⟩
  exact ⟨{p : A → Bool | p ⟨x, hx⟩ ∈ t}, trivial, rfl⟩

/-- A function that is measurable for the spins on `A` depends only on these spins. -/
theorem eq_of_spinsOn {A : Set Site} {f : Spins → ℝ} (hf : Measurable[spinsOn A] f) {σ τ : Spins}
    (h : ∀ x ∈ A, σ x = τ x) : f σ = f τ := by
  have hs := hf (measurableSet_singleton (f σ))
  rcases spinsOn_le_restrict A _ hs with ⟨t, -, ht⟩
  have hreq : (fun x : A => σ x.1) = (fun x : A => τ x.1) := funext fun x => h x.1 x.2
  have h1 : σ ∈ f ⁻¹' {f σ} := rfl
  rw [← ht] at h1
  have h2 : τ ∈ f ⁻¹' {f σ} := by
    rw [← ht, Set.mem_preimage, ← hreq]; exact h1
  exact (Set.mem_singleton_iff.1 h2).symm

open Classical in
/-- The part of a set in a cube. -/
noncomputable def cutSet (A : Set Site) (n : ℕ) : Finset Site := (cube n).filter fun x => x ∈ A

theorem mem_cutSet {A : Set Site} {n : ℕ} {x : Site} : x ∈ cutSet A n ↔ x ∈ cube n ∧ x ∈ A := by
  classical
  simp only [cutSet, Finset.mem_filter]

/-- The filtration of the parts of a set. -/
noncomputable def cutFiltration (A : Set Site) : Filtration ℕ (inferInstance : MeasurableSpace Spins) where
  seq n := spinsOn (cutSet A n : Set Site)
  mono' m n hmn := spinsOn_mono' fun x hx => by
    rw [Finset.mem_coe, mem_cutSet] at *
    refine ⟨?_, hx.2⟩
    have := hx.1
    simp only [cube, Finset.mem_product, Finset.mem_Icc] at this ⊢
    have h : (m : ℤ) ≤ n := Int.ofNat_le.mpr hmn
    omega
  le' n := spinsOn_le' _

theorem iSup_cutFiltration (A : Set Site) : (⨆ n, cutFiltration A n) = spinsOn A := by
  change (⨆ n, spinsOn (cutSet A n : Set Site)) = spinsOn A
  rw [← spinsOn_iUnion']
  congr 1
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_cutSet]
  refine ⟨fun ⟨n, h⟩ => h.2, fun h => ⟨x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs, ?_, h⟩⟩
  simp only [cube, Finset.mem_product, Finset.mem_Icc]
  omega

/-- An integrable function of the spins on `A` is close to a function of finitely many of them. -/
theorem exists_local (μ : Measure Spins) [IsProbabilityMeasure μ] (A : Set Site) (g : Spins → ℝ) (hg : Measurable[spinsOn A] g)
    (hgi : Integrable g μ) (δ : ℝ) (hδ : 0 < δ) : ∃ (B : Finset Site) (g' : Spins → ℝ), (B : Set Site) ⊆ A ∧
      (∀ σ τ, AgreeOn B σ τ → g' σ = g' τ) ∧ ∫ σ, |g σ - g' σ| ∂μ ≤ δ := by
  have h1 := hgi.tendsto_eLpNorm_condExp (ℱ := cutFiltration A) (by
    rw [iSup_cutFiltration]; exact hg.stronglyMeasurable)
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  refine ⟨cutSet A n, μ[g | cutFiltration A n], fun x hx => (mem_cutSet.1 (Finset.mem_coe.1 hx)).2, fun σ τ h => ?_, ?_⟩
  · exact eq_of_spinsOn (stronglyMeasurable_condExp (m := cutFiltration A n)).measurable fun x hx => h x (Finset.mem_coe.1 hx)
  · have hi : Integrable (μ[g | cutFiltration A n] - g) μ := integrable_condExp.sub hgi
    have h2 : ENNReal.ofReal (∫ σ, |g σ - μ[g | cutFiltration A n] σ| ∂μ) = eLpNorm (μ[g | cutFiltration A n] - g) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
      refine Eq.trans ?_ (ofReal_integral_norm_eq_lintegral_enorm hi)
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change |g σ - _| = ‖_ - g σ‖
      rw [Real.norm_eq_abs, abs_sub_comm]
    rw [← h2, ENNReal.ofReal_lt_ofReal_iff hδ] at hn
    exact hn.le

/-! ### The defect of independence -/

section
variable (μ : Measure Spins) [IsProbabilityMeasure μ]

/-- The indicator of a pattern. -/
noncomputable def patS (A : Finset Site) (η σ : Spins) : ℝ := if AgreeOn A η σ then 1 else 0

theorem patS_measurable (A : Finset Site) (η : Spins) : Measurable (patS A η) :=
  Measurable.ite (measurableSet_agree A η) measurable_const measurable_const

theorem patS_bdd (A : Finset Site) (η σ : Spins) : 0 ≤ patS A η σ ∧ patS A η σ ≤ 1 := by
  unfold patS; split_ifs <;> norm_num

theorem patS_integrable (A : Finset Site) (η : Spins) : Integrable (patS A η) μ :=
  Integrable.of_bound (patS_measurable A η).aestronglyMeasurable 1 (Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (patS_bdd A η σ).1]; exact (patS_bdd A η σ).2)

theorem local_bdd (A : Finset Site) (F : Spins → ℝ) (hF : ∀ σ τ, AgreeOn A σ τ → F σ = F τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ, |F σ| ≤ M := by
  refine ⟨∑ u : Row A, |F (ext A u)|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
  rw [hF σ (ext A fun x => σ x.1) fun x hx => (ext_of_mem (fun x : A => σ x.1) hx).symm]
  exact Finset.single_le_sum (f := fun u : Row A => |F (ext A u)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

theorem local_integrable (A : Finset Site) (F : Spins → ℝ) (hF : ∀ σ τ, AgreeOn A σ τ → F σ = F τ) : Integrable F μ := by
  obtain ⟨M, -, hM⟩ := local_bdd A F hF
  exact Integrable.of_bound (local_measurable A F hF).aestronglyMeasurable M (Eventually.of_forall hM)

end

end ReadingsAux
end IsingCompleteness
