-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersSites

/-!
# Clusters: locality (Lemma 3.1)
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- Locality: `E_X` may be replaced by `E_{X'}` on functions over `A`, if `X \ X'` has distance at least `s` from `A`. The second bound is for the time evolution. -/
theorem ql (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀, 0 < S.R k ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)), d₀ ≤ s → Covered p A →
      (∀ X X' : Set (ι × Plane), X' ⊆ X → (∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y) →
        ∀ f : S.L2 ι k, S.EB k A f = f → ‖S.EB k X f - S.EB k X' f‖ ≤ C * p * Real.exp (-(ν * s)) * ‖f‖) ∧
      ∀ (t : ι → ℕ) (X X' : Set (ι × Plane)), X' ⊆ X → (∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y) →
        ∀ f : S.L2 ι k, S.EB k A f = f →
          ‖S.EB k X (S.compL2 k (shiftTime t) f) - S.EB k X' (S.compL2 k (shiftTime t) f)‖ ≤ C * p * Real.exp (-(ν * s)) * ‖f‖ := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := ce_sites T hIn ν hν hνm
  refine ⟨C, d₀, k₀, hC, hd₀, fun k hk => ⟨(h k hk).1, ?_⟩⟩
  intro ι _ p s A hs hA
  have hR := (h k hk).1
  have core : ∀ (t : ι → ℕ) (X X' : Set (ι × Plane)), X' ⊆ X → (∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y) →
      ∀ g : S.L2 ι k, SE S k (shiftSites t (onRow (S.R k) A)) g = g → ‖S.EB k X g - S.EB k X' g‖ ≤ C * p * Real.exp (-(ν * s)) * ‖g‖ := by
    intro t X X' hXX hd g hg
    set U := shiftSites t (onRow (S.R k) A) with hU
    set N := onRow (S.R k) X' with hN
    set V := onRow (S.R k) X \ N with hV
    have hap : Apart (S.R k) s U V := by
      refine apart_of_dist hR fun x hx y hy hxy => ?_
      have hyX : (y.1, pos (S.R k) y.2) ∈ X := hy.1.2
      have hyX' : (y.1, pos (S.R k) y.2) ∉ X' := fun hc => hy.2 ⟨hy.1.1, hc⟩
      rw [dist_comm]
      exact hd _ hyX hyX' _ (by have := shiftSites_pos hx; rwa [hxy] at this)
    have hk1 := ((h k hk).2 ι p s U V N hs (Covered.patched hR hA t) hap).1
    have hVN : V ∪ N = onRow (S.R k) X := Set.sdiff_union_of_subset (onRow_mono hXX)
    have e : S.EB k X g - S.EB k X' g = ((SE S k (V ∪ N)).comp (SE S k (U ∪ N)) - SE S k N) g := by
      rw [sub_apply, ContinuousLinearMap.comp_apply, SE_fix_mono S k Set.subset_union_left hg, hVN]; rfl
    rw [e]
    exact ContinuousLinearMap.le_of_opNorm_le _ hk1 g
  refine ⟨fun X X' hXX hd f hf => ?_, fun t X X' hXX hd f hf => ?_⟩
  · refine core (fun _ => 0) X X' hXX hd f ?_
    rw [shiftSites_zero]; exact hf
  · refine (core t X X' hXX hd _ (SE_shift S k t _ hf)).trans ?_
    exact mul_le_mul_of_nonneg_left (compL2_norm_le S k _ f) (by positivity)

theorem one_sub_ap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (A : X →L[ℂ] X) (f : X) : (1 - A) f = f - A f := rfl

theorem not_mem_nbhd {ι : Type} {s : ℝ} {A : Set (ι × Plane)} {x : ι × Plane} (hx : x ∉ nbhd s A) : ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y := by
  intro y hy
  by_contra hc
  exact hx ⟨y, hy, (not_le.1 hc).le⟩

theorem lem_ql' (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀,
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)), d₀ ≤ s → Covered p A →
      (∀ t : ι → ℕ, ‖(1 - S.EB k (nbhd s A)).comp ((S.heatN k t).comp (S.EB k A))‖ ≤ C * p * Real.exp (-(ν * s))) ∧
      ∀ X : Set (ι × Plane), ‖(1 - S.EB k (nbhd s A)).comp ((S.EB k X).comp (S.EB k A))‖ ≤ C * p * Real.exp (-(ν * s)) := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := ql T hIn ν hν hνm
  refine ⟨C, d₀, k₀, hC, hd₀, fun k hk ι _ p s A hs hA => ?_⟩
  obtain ⟨h1, h2⟩ := (h k hk).2 ι p s A hs hA
  have hK : 0 ≤ C * p * Real.exp (-(ν * s)) := by positivity
  constructor
  · intro t
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun f => ?_
    have e : ((1 - S.EB k (nbhd s A)).comp ((S.heatN k t).comp (S.EB k A))) f =
        S.EB k Set.univ (S.compL2 k (shiftTime t) (S.EB k A f)) - S.EB k (nbhd s A) (S.compL2 k (shiftTime t) (S.EB k A f)) := by
      simp only [ScalingSequence.heatN, ContinuousLinearMap.comp_apply, one_sub_ap]
      rw [EB_mono S k (Set.subset_univ A), EB_mono' S k (Set.subset_univ (nbhd s A))]
    rw [e]
    refine (h2 t Set.univ (nbhd s A) (Set.subset_univ _) (fun x _ hx => not_mem_nbhd hx) _ (EB_idem S k A f)).trans ?_
    exact mul_le_mul_of_nonneg_left (EB_apply_norm_le S k A f) hK
  · intro X
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun f => ?_
    set g := S.EB k A f with hg
    have e : ((1 - S.EB k (nbhd s A)).comp ((S.EB k X).comp (S.EB k A))) f =
        (S.EB k X g - S.EB k (X ∩ nbhd s A) g) - S.EB k (nbhd s A) (S.EB k X g - S.EB k (X ∩ nbhd s A) g) := by
      simp only [ContinuousLinearMap.comp_apply, one_sub_ap, map_sub, ← hg]
      rw [EB_mono S k (Set.inter_subset_right : X ∩ nbhd s A ⊆ nbhd s A)]; abel
    rw [e]
    refine (EB_sub_norm_le S k _ _).trans ((h1 X (X ∩ nbhd s A) Set.inter_subset_left (fun x hx hx' => not_mem_nbhd fun hc => hx' ⟨hx, hc⟩) g
      (EB_idem S k A f)).trans ?_)
    exact mul_le_mul_of_nonneg_left (EB_apply_norm_le S k A f) hK

end

end Clus

end IsingCompleteness
