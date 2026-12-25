-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainDefs

/-!
# Smooth functions around disjoint compact sets
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-- A smooth function that is one on a closed set and zero outside of an open set. -/
lemma exists_smooth_between {A U : Set Graf.V2} (hA : IsClosed A) (hU : IsOpen U) (h : A ⊆ U) : ∃ f : Graf.V2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ A, f x = 1) ∧ ∀ x, f x ≠ 0 → x ∈ U := by
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU hA h
  exact ⟨f, h1, fun x => h2 ⟨x, rfl⟩, fun x hx => (h4 x).1 hx, fun x hx => by rw [← h3]; exact hx⟩

/-- A smooth function that is one on the closed neighborhood of radius `a` of a set and vanishes outside of the open one of radius `b`. -/
lemma exists_bump_around (K : Set Graf.V2) {a b : ℝ} (hb : 0 < b) (hab : a < b) : ∃ g : Graf.V2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x, g x ≠ 0 → ∃ z ∈ K, ‖x - z‖ < b) ∧ ∀ x z, z ∈ K → ‖x - z‖ ≤ a → g x = 1 := by
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (Metric.isOpen_thickening (δ := b) (E := K)) (Metric.isClosed_cthickening (δ := a) (E := K)) (Metric.cthickening_subset_thickening' hb hab K)
  refine ⟨g, h1, fun x => h2 ⟨x, rfl⟩, fun x hx => ?_, fun x z hz hxz => (h4 x).1 (Metric.mem_cthickening_of_dist_le x z a K hz (by rwa [dist_eq_norm]))⟩
  have h5 : x ∈ Metric.thickening b K := by rw [← h3]; exact hx
  obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 h5
  exact ⟨z, hz, by rwa [dist_eq_norm] at hd⟩

/-- (a) Functions around disjoint compact sets. -/
theorem exists_shell {N : ℕ} {K O : Fin N → Set (ℝ × ℝ)} (hK : ∀ j, IsCompact (K j)) (hO : ∀ j, IsOpen (O j)) (hKO : ∀ j, K j ⊆ O j) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ (D : Fin N → Set (ℝ × ℝ)) (μ R : ℝ) (g g' : Fin N → Graf.V2 → ℝ), Shell K D μ R g g' ∧ ∀ j, D j ⊆ O j := by
  -- the distances
  obtain ⟨d, hd0, hd1⟩ := exists_dist (D := K) (fun i => (hK i).isBounded) fun i j hij => by rw [(hK i).isClosed.closure_eq, (hK j).isClosed.closure_eq]; exact hd i j hij
  choose r hr hrO using fun j => (hK j).exists_cthickening_subset_open (hO j) (hKO j)
  obtain ⟨e, he, he'⟩ := ReadingsAux.exists_le_all r hr
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ j, ∀ x ∈ K j, ‖x‖ ≤ R₀ := by
    choose b hb using fun j => (hK j).isBounded.exists_norm_le
    exact ⟨∑ j, |b j|, fun j x hx => (hb j x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))⟩
  let μ : ℝ := min d e / 20
  have hμ : 0 < μ := by positivity
  have hμd : 20 * μ ≤ d := by have := min_le_left d e; simp only [μ]; linarith
  have hμe : 20 * μ ≤ e := by have := min_le_right d e; simp only [μ]; linarith
  -- the functions
  choose g g1 g2 g3 g4 using fun j => exists_bump_around {x | toPlane x ∈ K j} (a := μ) (b := 2 * μ) (by linarith) (by linarith)
  choose g' g1' g2' g3' g4' using fun j => exists_bump_around {x | toPlane x ∈ K j} (a := 3 * μ) (b := 4 * μ) (by linarith) (by linarith)
  have hsub : ∀ j, closure (Metric.thickening (8 * μ) (K j)) ⊆ Metric.cthickening (8 * μ) (K j) := fun j => Metric.closure_thickening_subset_cthickening _ _
  refine ⟨fun j => Metric.thickening (8 * μ) (K j), μ, max 0 (3 / 2 * (R₀ + 4 * μ)), g, g', ⟨hμ, le_max_left _ _, fun j => ⟨g1 j, g1' j⟩, fun j x => ⟨(g2 j x).1, (g2 j x).2, (g2' j x).1, (g2' j x).2⟩, fun j y z hz h => g4 j y z hz h, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j => ?_⟩
  · intro j y z hz hyz
    obtain ⟨x, hx, h1⟩ := g3 j z hz
    exact g4' j y x hx ((norm_sub_le_norm_sub_add_norm_sub y z x).trans (by linarith))
  · intro j y z hz hyz
    obtain ⟨x, hx, h1⟩ := g3' j z hz
    exact Metric.mem_thickening_iff.2 ⟨toPlane x, hx, (dist_toPlane_le y x).trans_lt ((norm_sub_le_norm_sub_add_norm_sub y z x).trans_lt (by linarith))⟩
  · intro j z hz
    obtain ⟨x, hx, h1⟩ := g3' j z hz
    have h2 := norm_le_toPlane z
    have h3 := (dist_toPlane_le z x).trans h1.le
    have h4 := dist_triangle (toPlane z) (toPlane x) 0
    rw [dist_zero_right, dist_zero_right] at h4
    have h5 := hR₀ j _ hx
    exact le_max_of_le_right (h2.trans (by linarith))
  · intro i j z z' hij hz hz'
    obtain ⟨x, hx, h1⟩ := g3' i z hz
    obtain ⟨x', hx', h2⟩ := g3' j z' hz'
    have h3 := hd1 i j hij _ hx _ hx'
    have h4 := dist_toPlane_le x x'
    have h5 : x - x' = (z - z') - (z - x) + (z' - x') := by abel
    have h6 : ‖x - x'‖ ≤ ‖z - z'‖ + ‖z - x‖ + ‖z' - x'‖ := by rw [h5]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  · exact fun j => ⟨Metric.isOpen_thickening, (hK j).isBounded.thickening, Metric.self_subset_thickening (by linarith) _⟩
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨z, hz, h1⟩ := Metric.mem_thickening_iff.1 (Metric.cthickening_subset_thickening' (by linarith) (by linarith : 8 * μ < 9 * μ) _ (hsub i hx))
    obtain ⟨z', hz', h2⟩ := Metric.mem_thickening_iff.1 (Metric.cthickening_subset_thickening' (by linarith) (by linarith : 8 * μ < 9 * μ) _ (hsub j hx'))
    have h3 := hd1 i j hij _ hz _ hz'
    have h4 := dist_triangle_left z z' x
    linarith
  · exact ((Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono (by linarith [he' j]) _)).trans (hrO j)

end IsingCompleteness.VelMain
