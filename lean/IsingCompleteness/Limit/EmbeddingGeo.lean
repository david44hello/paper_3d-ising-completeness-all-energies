-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ReadingsN

/-!
# A geometry around a bounded region at a positive time
-/

@[expose] public section

namespace IsingCompleteness.Emb
open Metric

theorem mem_box_ball {e x : Vec3} {ρ : ℝ} : x ∈ box (e.1 - ρ, e.2.1 - ρ, e.2.2 - ρ) (e.1 + ρ, e.2.1 + ρ, e.2.2 + ρ) ↔ dist x e ≤ ρ := by
  simp only [box, Set.mem_Icc, Prod.le_def, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- The geometry in one copy: finitely many boxes around the region `D` at the time `s`. -/
theorem exists_geo_one (s : ℝ) (hs : 0 < s) (D : Set Plane) (hD : Bornology.IsBounded D) :
    ∃ (n : ℕ) (lo hi : Fin n → Vec3) (N C O : Set Vec3) (ρ : ℝ), 0 < ρ ∧ IsCompact N ∧ N ⊆ interior (⋃ j, box (lo j) (hi j)) ∧ IsCompact C ∧
      C ∈ nhdsSet (frontier (⋃ j, box (lo j) (hi j))) ∧ Disjoint C N ∧ IsOpen O ∧ (⋃ j, box (lo j) (hi j)) ∪ C ⊆ O ∧
      (∀ y ∈ D, ∀ τ : ℝ, |τ - s| ≤ ρ → ((y.1, y.2, τ) : Vec3) ∈ N) ∧
      ∀ x ∈ O, (∃ y ∈ D, dist (x.1, x.2.1) y ≤ min s 1 / 4) ∧ x.2.2 ∈ Set.Ioo (s / 2) (3 * s / 2) := by
  classical
  set ρ := min s 1 / 16 with hρ
  have hm : 0 < min s 1 := lt_min hs one_pos
  have hρ0 : 0 < ρ := by positivity
  have hρs : 16 * ρ ≤ s := by rw [hρ]; linarith [min_le_left s 1]
  let ι₀ : Plane → Vec3 := fun y => (y.1, y.2, s)
  set E := closure (ι₀ '' D) with hE
  have hEb : Bornology.IsBounded (ι₀ '' D) := by
    obtain ⟨r, hr⟩ := hD.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨max r |s|, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hr y hy
    refine norm_prod_le_iff.2 ⟨(norm_fst_le y).trans (this.trans (le_max_left _ _)), norm_prod_le_iff.2 ⟨(norm_snd_le y).trans (this.trans (le_max_left _ _)), ?_⟩⟩
    exact (Real.norm_eq_abs s).le.trans (le_max_right _ _)
  have hEc : IsCompact E := hEb.isCompact_closure
  obtain ⟨t, htE, ht, hcov⟩ := hEc.finite_cover_balls (half_pos hρ0)
  let e : Fin ht.toFinset.card → Vec3 := fun j => (ht.toFinset.equivFin.symm j).1
  have heE : ∀ j, e j ∈ E := fun j => htE (ht.mem_toFinset.1 (ht.toFinset.equivFin.symm j).2)
  have hnet : ∀ x ∈ E, ∃ j, dist x (e j) < ρ / 2 := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
    refine ⟨ht.toFinset.equivFin ⟨y, ht.mem_toFinset.2 hy⟩, ?_⟩
    simp only [e, Equiv.symm_apply_apply]
    exact hxy
  let lo : Fin ht.toFinset.card → Vec3 := fun j => ((e j).1 - 2 * ρ, (e j).2.1 - 2 * ρ, (e j).2.2 - 2 * ρ)
  let hi : Fin ht.toFinset.card → Vec3 := fun j => ((e j).1 + 2 * ρ, (e j).2.1 + 2 * ρ, (e j).2.2 + 2 * ρ)
  have hbox : ∀ j, box (lo j) (hi j) = closedBall (e j) (2 * ρ) := fun j => Set.ext fun x => mem_box_ball
  set body := ⋃ j, box (lo j) (hi j) with hbody
  have hbm : ∀ x, x ∈ body ↔ ∃ j, dist x (e j) ≤ 2 * ρ := fun x => by simp only [hbody, hbox, Set.mem_iUnion, mem_closedBall]
  have hbc : IsCompact body := by
    simp only [hbody, hbox]
    exact isCompact_iUnion fun j => isCompact_closedBall _ _
  have hint : ∀ x j, dist x (e j) < 2 * ρ → x ∈ interior body := fun x j hx => by
    refine mem_interior.2 ⟨ball (e j) (2 * ρ), fun y hy => (hbm y).2 ⟨j, (mem_ball.1 hy).le⟩, isOpen_ball, hx⟩
  have hfr : ∀ x ∈ frontier body, x ∈ body ∧ ∀ j, 2 * ρ ≤ dist x (e j) := fun x hx => by
    refine ⟨hbc.isClosed.frontier_subset hx, fun j => not_lt.1 fun h => hx.2 (hint x j h)⟩
  have hfc : IsCompact (frontier body) := hbc.of_isClosed_subset isClosed_frontier hbc.isClosed.frontier_subset
  have hN : ∀ x ∈ cthickening ρ E, ∃ j, dist x (e j) < 3 * ρ / 2 := fun x hx => by
    rw [hEc.cthickening_eq_biUnion_closedBall hρ0.le] at hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨j, hj⟩ := hnet z hz
    exact ⟨j, by have := dist_triangle x z (e j); rw [mem_closedBall] at hxz; linarith⟩
  have hC : ∀ x ∈ cthickening (ρ / 4) (frontier body), ∃ z ∈ frontier body, dist x z ≤ ρ / 4 := fun x hx => by
    rw [hfc.cthickening_eq_biUnion_closedBall (by positivity)] at hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨z, hz, hxz⟩
  refine ⟨_, lo, hi, cthickening ρ E, cthickening (ρ / 4) (frontier body), thickening (3 * ρ) E, ρ, hρ0, hEc.cthickening, fun x hx => ?_, hfc.cthickening,
    cthickening_mem_nhdsSet _ (by positivity), Set.disjoint_left.2 fun x hx hx' => ?_, isOpen_thickening, ?_, fun y hy τ hτ => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := hN x hx
    exact hint x j (by linarith)
  · obtain ⟨z, hz, hxz⟩ := hC x hx
    obtain ⟨j, hj⟩ := hN x hx'
    have := (hfr z hz).2 j
    have := dist_triangle z x (e j)
    rw [dist_comm z x] at this
    linarith
  · rintro x (hx | hx)
    · obtain ⟨j, hj⟩ := (hbm x).1 hx
      exact mem_thickening_iff.2 ⟨e j, heE j, by linarith⟩
    · obtain ⟨z, hz, hxz⟩ := hC x hx
      obtain ⟨j, hj⟩ := (hbm z).1 (hfr z hz).1
      exact mem_thickening_iff.2 ⟨e j, heE j, by have := dist_triangle x z (e j); linarith⟩
  · refine mem_cthickening_of_dist_le _ (ι₀ y) ρ E (subset_closure ⟨y, hy, rfl⟩) ?_
    simp only [ι₀, Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_le hρ0.le (max_le hρ0.le hτ)
  · obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ := Metric.mem_closure_iff.1 hz ρ hρ0
    have h1 : dist x (ι₀ y) < 4 * ρ := by have := dist_triangle x z (ι₀ y); linarith
    simp only [ι₀, Prod.dist_eq, max_lt_iff, Real.dist_eq] at h1
    refine ⟨⟨y, hy, ?_⟩, ?_⟩
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_ <;> rw [hρ] at h1 <;> linarith [h1.1, h1.2.1]
    · have := abs_lt.1 h1.2.2
      constructor <;> linarith [this.1, this.2]

/-- **The geometry** around the region `B` at the time `s`. -/
theorem exists_geometry {ι : Type} [Fintype ι] (s : ℝ) (hs : 0 < s) (B : Set (ι × Plane)) (hB : Bornology.IsBounded (Prod.snd '' B)) :
    ∃ (G : Geometry ι) (O : ι → Set Vec3) (ρ : ℝ), 0 < ρ ∧ (∀ i, IsOpen (O i)) ∧ (∀ i, G.body i ∪ G.Cc i ⊆ O i) ∧
      (∀ i y, (i, y) ∈ B → ∀ τ : ℝ, |τ - s| ≤ ρ → ((y.1, y.2, τ) : Vec3) ∈ G.Nn i) ∧
      ∀ i, ∀ x ∈ O i, (i, (x.1, x.2.1)) ∈ nbhd (min s 1 / 4) B ∧ x.2.2 ∈ Set.Ioo (s / 2) (3 * s / 2) := by
  have h : ∀ i, Bornology.IsBounded {y | (i, y) ∈ B} := fun i => hB.subset fun y hy => ⟨(i, y), hy, rfl⟩
  choose n lo hi N C O ρ hρ hN hNi hC hCf hd hO hsub hmem hreg using fun i => exists_geo_one s hs _ (h i)
  obtain ⟨ρ₀, hρ₀, hle⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ i, ρ₀ ≤ ρ i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min ρ
      exact ⟨ρ i, hρ i, hi⟩
  exact ⟨⟨n, lo, hi, N, C, hN, hNi, hC, hCf, hd⟩, O, ρ₀, hρ₀, hO, hsub, fun i y hy τ hτ => hmem i y hy τ (hτ.trans (hle i)), fun i x hx =>
    ⟨(hreg i x hx).1, (hreg i x hx).2⟩⟩

end IsingCompleteness.Emb
