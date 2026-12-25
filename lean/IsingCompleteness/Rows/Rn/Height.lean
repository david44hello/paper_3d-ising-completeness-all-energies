-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import IsingCompleteness.Rows.Rn.Grid

/-!
# The signed distance to a compact set that contains the boundary of a body
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators

open Classical in
/-- The distance to the set `Z`, with the sign `+` in `K` and `-` outside of `K`; very negative if `Z` is empty. -/
noncomputable def signedDist (K Z : Set Vec3) (x : Vec3) : ℝ :=
  if Z = ∅ then -100 else if x ∈ K then Metric.infDist x Z else -Metric.infDist x Z

section
variable {K Z : Set Vec3}

theorem signedDist_in (hZ : Z.Nonempty) {x : Vec3} (hx : x ∈ K) : signedDist K Z x = Metric.infDist x Z := by
  unfold signedDist; rw [ite_eq_right hZ.ne_empty, ite_eq_left hx]

theorem signedDist_out (hZ : Z.Nonempty) {x : Vec3} (hx : x ∉ K) : signedDist K Z x = -Metric.infDist x Z := by
  unfold signedDist; rw [ite_eq_right hZ.ne_empty, ite_eq_right hx]

theorem signedDist_empty (x : Vec3) : signedDist K ∅ x = -100 := by unfold signedDist; rw [ite_eq_left rfl]

theorem abs_signedDist (hZ : Z.Nonempty) (x : Vec3) : |signedDist K Z x| = Metric.infDist x Z := by
  by_cases hx : x ∈ K
  · rw [signedDist_in hZ hx, abs_of_nonneg Metric.infDist_nonneg]
  · rw [signedDist_out hZ hx, abs_neg, abs_of_nonneg Metric.infDist_nonneg]

/-- Between a point of `K` and a point outside there is a point of the boundary. -/
theorem infDist_add_le (hK : frontier K ⊆ Z) {x y : Vec3} (hx : x ∈ K) (hy : y ∉ K) :
    Metric.infDist x Z + Metric.infDist y Z ≤ dist x y := by
  obtain ⟨p, hp, hpK⟩ : ∃ p ∈ segment ℝ x y, p ∈ frontier K := by
    by_contra hcon
    push Not at hcon
    have hin : ∀ p ∈ segment ℝ x y, p ∈ closure K → p ∈ interior K := fun p hp hpc => by
      by_contra h; exact hcon p hp ⟨hpc, h⟩
    obtain ⟨p, -, hp1, hp2⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected (interior K) (closure K)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl (fun p hp => by
        by_cases h : p ∈ closure K
        · exact Or.inl (hin p hp h)
        · exact Or.inr h) ⟨x, left_mem_segment ℝ x y, hin x (left_mem_segment ℝ x y) (subset_closure hx)⟩
      ⟨y, right_mem_segment ℝ x y, fun h => hy (interior_subset (hin y (right_mem_segment ℝ x y) h))⟩
    exact hp2 (interior_subset_closure hp1)
  have h1 := Metric.infDist_le_dist_of_mem (x := x) (hK hpK)
  have h2 := Metric.infDist_le_dist_of_mem (x := y) (hK hpK)
  have h3 := dist_add_dist_of_mem_segment hp
  rw [dist_comm y p] at h2
  linarith

theorem signedDist_lip (hK : frontier K ⊆ Z) : Lip1 (signedDist K Z) := by
  intro x y e h1 h2 h3
  have hd : dist x y ≤ e := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le h1 (max_le h2 h3)
  refine le_trans ?_ hd
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · rw [signedDist_empty, signedDist_empty, sub_self, abs_zero]; exact dist_nonneg
  have k1 := Metric.infDist_le_infDist_add_dist (s := Z) (x := x) (y := y)
  have k2 := Metric.infDist_le_infDist_add_dist (s := Z) (x := y) (y := x)
  rw [dist_comm y x] at k2
  have k3 := Metric.infDist_nonneg (x := x) (s := Z)
  have k4 := Metric.infDist_nonneg (x := y) (s := Z)
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · rw [signedDist_in hZ hx, signedDist_in hZ hy, abs_le]; constructor <;> linarith
  · have := infDist_add_le hK hx hy
    rw [signedDist_in hZ hx, signedDist_out hZ hy, abs_le]; constructor <;> linarith
  · have := infDist_add_le hK hy hx
    rw [dist_comm y x] at this
    rw [signedDist_out hZ hx, signedDist_in hZ hy, abs_le]; constructor <;> linarith
  · rw [signedDist_out hZ hx, signedDist_out hZ hy, abs_le]; constructor <;> linarith

/-- The points that are not far outside lie in a bounded set. -/
theorem signedDist_bdd (hK : IsCompact K) (hZ : IsCompact Z) : ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ x, -9 ≤ signedDist K Z x → InCube a x := by
  have hb : Bornology.IsBounded (K ∪ Metric.cthickening 10 Z) := hK.isBounded.union hZ.isBounded.cthickening
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  obtain ⟨a₀, ha₀⟩ := exists_nat_ge r
  refine ⟨a₀, fun a ha x hx => ?_⟩
  have hm : x ∈ K ∪ Metric.cthickening 10 Z := by
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · right
      rcases Z.eq_empty_or_nonempty with rfl | hZn
      · rw [signedDist_empty] at hx; norm_num at hx
      · rw [signedDist_out hZn hxK] at hx
        obtain ⟨p, hp, hpd⟩ := hZ.exists_infDist_eq_dist hZn x
        exact Metric.mem_cthickening_of_dist_le x p 10 Z hp (by rw [← hpd]; linarith)
  have h1 : dist x 0 ≤ a := (Metric.mem_closedBall.1 (hr hm)).trans (ha₀.trans (by exact_mod_cast ha))
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq] at h1
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_le] at h1
  exact h1

theorem signedDist_near {F : Set Vec3} (hF : F ⊆ Z) {r : ℝ} (hr : 0 ≤ r) {x : Vec3} (hx : x ∈ Metric.cthickening r F) :
    |signedDist K Z x| ≤ r := by
  have h1 : Metric.infEDist x Z ≤ ENNReal.ofReal r := (Metric.infEDist_anti hF).trans (Metric.mem_cthickening_iff.1 hx)
  have hZ : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [Metric.infEDist_empty, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1
  rw [abs_signedDist hZ]
  exact ENNReal.toReal_le_of_le_ofReal hr h1

theorem signedDist_of_near (hZ : IsCompact Z) {r : ℝ} (hr : r < 100) {x : Vec3} (hx : |signedDist K Z x| ≤ r) :
    ∃ p ∈ Z, dist x p ≤ r := by
  rcases Z.eq_empty_or_nonempty with rfl | hZn
  · rw [signedDist_empty] at hx; norm_num at hx; linarith
  · obtain ⟨p, hp, hpd⟩ := hZ.exists_infDist_eq_dist hZn x
    exact ⟨p, hp, by rw [← hpd, ← abs_signedDist (K := K) hZn]; exact hx⟩

/-- A nonempty compact set has a boundary. -/
theorem frontier_nonempty (hK : IsCompact K) (hKn : K.Nonempty) : (frontier K).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 := isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h)
  rcases h1 with h1 | h1
  · exact hKn.ne_empty h1
  · rw [h1] at hK
    exact noncompact_univ Vec3 hK

theorem far_of_not_mem (hZ : IsCompact Z) (hZn : Z.Nonempty) {ρ : ℝ} {x : Vec3} (hx : x ∉ Metric.cthickening ρ Z) :
    ρ < Metric.infDist x Z := by
  by_contra h
  obtain ⟨p, hp, hpd⟩ := hZ.exists_infDist_eq_dist hZn x
  exact hx (Metric.mem_cthickening_of_dist_le x p ρ Z hp (by rw [← hpd]; exact not_lt.1 h))

theorem signedDist_deep (hK : IsCompact K) (hKZ : frontier K ⊆ Z) (hZ : IsCompact Z) {ρ : ℝ} {x : Vec3} (hxK : x ∈ K)
    (hx : x ∉ Metric.cthickening ρ Z) : ρ < signedDist K Z x := by
  have hZn : Z.Nonempty := (frontier_nonempty hK ⟨x, hxK⟩).mono hKZ
  rw [signedDist_in hZn hxK]
  exact far_of_not_mem hZ hZn hx

theorem signedDist_outside (hZ : IsCompact Z) {ρ : ℝ} (hρ : ρ < 100) {x : Vec3} (hxK : x ∉ K)
    (hx : x ∉ Metric.cthickening ρ Z) : signedDist K Z x < -ρ := by
  rcases Z.eq_empty_or_nonempty with rfl | hZn
  · rw [signedDist_empty]; linarith
  · rw [signedDist_out hZn hxK]
    linarith [far_of_not_mem hZ hZn hx]

end

/-! ### Systems of copies -/

section
variable {ι κ : Type} [Fintype ι] {F : ι → Set Vec3} {γ : ι → κ}

/-- The sets `F i` that are put into the copy `j`. -/
def pushed (F : ι → Set Vec3) (γ : ι → κ) (j : κ) : Set Vec3 := ⋃ i ∈ {i | γ i = j}, F i

theorem mem_pushed {j : κ} {x : Vec3} : x ∈ pushed F γ j ↔ ∃ i, γ i = j ∧ x ∈ F i := by
  simp [pushed]

theorem pushed_compact (hF : ∀ i, IsCompact (F i)) (j : κ) : IsCompact (pushed F γ j) :=
  (Set.toFinite _).isCompact_biUnion fun i _ => hF i

/-- The signed distances are height functions. -/
theorem heights_signedDist [Finite κ] (hF : ∀ i, IsCompact (F i)) (K : κ → Set Vec3) (hK : ∀ j, IsCompact (K j))
    (hKF : ∀ j, frontier (K j) ⊆ pushed F γ j) (Cc : ι → Set Vec3) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hC : ∀ i, Metric.cthickening (4 * u) (F i) ⊆ Cc i) (hd : ∀ i i', i ≠ i' → γ i = γ i' → Disjoint (Cc i) (Cc i')) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, Heights F γ (fun j => signedDist (K j) (pushed F γ j)) u a := by
  have := Fintype.ofFinite κ
  choose a₁ ha₁ using fun j => signedDist_bdd (hK j) (pushed_compact (γ := γ) hF j)
  refine ⟨∑ j, a₁ j, fun a ha => ⟨fun j => signedDist_lip (hKF j), fun j x hx => ?_, fun i x hx => ?_, fun j x hx => ?_, fun i i' h h' => ?_⟩⟩
  · exact ha₁ j a ((Finset.single_le_sum (f := a₁) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ha) x (by linarith)
  · exact signedDist_near (fun y hy => mem_pushed.2 ⟨i, rfl, hy⟩) (by linarith) hx
  · obtain ⟨p, hp, hpd⟩ := signedDist_of_near (pushed_compact (γ := γ) hF j) (by linarith) hx
    obtain ⟨i, hi, hpi⟩ := mem_pushed.1 hp
    exact ⟨i, hi, Metric.mem_cthickening_of_dist_le x p _ _ hpi hpd⟩
  · exact (hd i i' h h').mono (hC i) (hC i')

end

end ReadingsAux
end IsingCompleteness
