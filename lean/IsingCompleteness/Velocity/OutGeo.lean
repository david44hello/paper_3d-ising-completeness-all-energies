-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ApproxDefs

/-!
# Geometry of the regions and of the configurations
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### The plane with two norms -/

lemma toPlane_sub (x y : Graf.V2) : toPlane (x - y) = toPlane x - toPlane y := rfl

lemma toPlane_smul (s : ℝ) (x : Graf.V2) : toPlane (s • x) = s • toPlane x := rfl

lemma continuous_toPlane : Continuous toPlane := by unfold toPlane; fun_prop

lemma contDiff_toPlane : ContDiff ℝ (⊤ : ℕ∞) toPlane := by unfold toPlane; fun_prop

lemma norm_toPlane_le (x : Graf.V2) : ‖toPlane x‖ ≤ ‖x‖ := by
  rw [toPlane, Prod.norm_def]
  exact max_le (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)

lemma dist_toPlane_le (x y : Graf.V2) : dist (toPlane x) (toPlane y) ≤ ‖x - y‖ := by
  rw [dist_eq_norm, ← toPlane_sub]; exact norm_toPlane_le _

lemma norm_le_toPlane (x : Graf.V2) : ‖x‖ ≤ 3 / 2 * ‖toPlane x‖ := by
  have h1 := norm_le_dist x 0 (s := ‖toPlane x‖) (by rw [dist_eq_norm, ← toPlane_sub, sub_zero])
  rwa [sub_zero] at h1

/-! ### Regions with positive distances -/

section regions
variable {n : ℕ}

/-- The regions `D i` have positive distances. -/
lemma exists_dist {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) (hd : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y := by
  classical
  have h1 : ∀ p : Fin n × Fin n, ∃ r : ℝ, 0 < r ∧ (p.1 ≠ p.2 → ∀ x ∈ D p.1, ∀ y ∈ D p.2, r ≤ dist x y) := fun p => by
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist (hb p.1).isCompact_closure isClosed_closure (hd p.1 p.2 hp)
      refine ⟨r, by exact_mod_cast hr, fun _ x hx y hy => ?_⟩
      have h2 := h x (subset_closure hx) y (subset_closure hy)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h2
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.2).1 h2 |>.le
  choose r hr h using h1
  obtain ⟨e, he, he'⟩ := ReadingsAux.exists_le_all r hr
  exact ⟨e, he, fun i j hij x hx y hy => (he' (i, j)).trans (h (i, j) hij x hx y hy)⟩

/-- One radius of neighborhoods of the compact sets `K i` inside of the open sets `D i`. -/
lemma exists_radius {D K : Fin n → Set (ℝ × ℝ)} (hD : ∀ i, IsOpen (D i)) (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ D i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, Metric.cthickening δ (K i) ⊆ D i := by
  choose r hr h using fun i => (hK i).1.exists_cthickening_subset_open (hD i) (hK i).2
  obtain ⟨e, he, he'⟩ := ReadingsAux.exists_le_all r hr
  exact ⟨e, he, fun i => (Metric.cthickening_mono (he' i) _).trans (h i)⟩

lemma exists_bound_all {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) : ∃ R : ℝ, 0 < R ∧ ∀ i, ∀ x ∈ D i, ‖x‖ ≤ R := by
  choose R hR using fun i => (hb i).exists_norm_le
  refine ⟨∑ i, |R i| + 1, by positivity, fun i x hx => (hR i x hx).trans ?_⟩
  have h1 := Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (R i)]

end regions

/-! ### Merged configurations -/

/-- The merged configuration has room if this is so for the configuration. -/
lemma room_merged {m Y : ℝ} (hm : 0 < m) {k k' : ℕ} {π : Fin k → Fin k'} (hπ : Function.Surjective π) {l : Fin k → Pt} {l' : Fin k' → Pt} (hM : MergedPts π l l') (hl : Room m Y (1 / 6) l) : Room m Y (1 / 6) l' := by
  classical
  have hE : ∀ c, 0 < (l c).1 := fun c => by have := (hl.1 c).1; linarith
  have hne : ∀ j, (Finset.univ.filter fun c => π c = j).Nonempty := fun j => by
    obtain ⟨c, hc⟩ := hπ j
    exact ⟨c, by simp [hc]⟩
  refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := hne j
    rw [(hM j).1]
    exact (hl.1 c).1.trans_le (Finset.single_le_sum (f := fun c => (l c).1) (fun c _ => (hE c).le) hc)
  · rw [(hM j).1, (hM j).2.1, Finset.mul_sum]
    exact (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty (hne j) fun c _ => (hl.1 c).2)
  · have h1 : ∑ j, (l' j).1 = ∑ c, (l c).1 := by
      rw [← Finset.sum_fiberwise Finset.univ π]
      exact Finset.sum_congr rfl fun j _ => (hM j).1
    rw [h1]
    exact hl.2

/-- Every configuration can be merged along a surjective map if the energies are positive. -/
lemma exists_merged {k k' : ℕ} {π : Fin k → Fin k'} (hπ : Function.Surjective π) {l : Fin k → Pt} (hE : ∀ c, 0 < (l c).1) :
    ∃ l' : Fin k' → Pt, MergedPts π l l' ∧ ∀ j, (l' j).2.2 = (∑ c with π c = j, (l c).1)⁻¹ • ∑ c with π c = j, (l c).1 • (l c).2.2 := by
  classical
  refine ⟨fun j => (∑ c with π c = j, (l c).1, ∑ c with π c = j, (l c).2.1, (∑ c with π c = j, (l c).1)⁻¹ • ∑ c with π c = j, (l c).1 • (l c).2.2), fun j => ⟨rfl, rfl, ?_⟩, fun j => rfl⟩
  obtain ⟨c, hc⟩ := hπ j
  have hpos : 0 < ∑ c with π c = j, (l c).1 := Finset.sum_pos (fun c _ => hE c) ⟨c, by simp [hc]⟩
  simp only
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- The centre of points in a ball lies in the ball. -/
lemma centre_mem {k : ℕ} {l : Fin k → Pt} (hE : ∀ c, 0 < (l c).1) {A : Finset (Fin k)} (hA : A.Nonempty) {z : ℝ × ℝ} {s : ℝ} (h : ∀ c ∈ A, dist (toPlane (l c).2.2) z ≤ s) :
    dist (toPlane ((∑ c ∈ A, (l c).1)⁻¹ • ∑ c ∈ A, (l c).1 • (l c).2.2)) z ≤ s := by
  classical
  have hpos : 0 < ∑ c ∈ A, (l c).1 := Finset.sum_pos (fun c _ => hE c) hA
  have h1 : toPlane ((∑ c ∈ A, (l c).1)⁻¹ • ∑ c ∈ A, (l c).1 • (l c).2.2) - z = (∑ c ∈ A, (l c).1)⁻¹ • ∑ c ∈ A, (l c).1 • (toPlane (l c).2.2 - z) := by
    have h2 : toPlane (∑ c ∈ A, (l c).1 • (l c).2.2) = ∑ c ∈ A, (l c).1 • toPlane (l c).2.2 := by
      let L : Graf.V2 →ₗ[ℝ] ℝ × ℝ := { toFun := toPlane, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      change L (∑ c ∈ A, (l c).1 • (l c).2.2) = ∑ c ∈ A, (l c).1 • L (l c).2.2
      rw [map_sum]
      exact Finset.sum_congr rfl fun c _ => map_smul L _ _
    rw [toPlane_smul, h2]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [dist_eq_norm, h1, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hE c).le]
  refine mul_le_mul_of_nonneg_left ?_ (hE c).le
  rw [← dist_eq_norm]; exact h c hc

/-! ### Positions in units of the time -/

/-- The configuration with the positions divided by `t`. -/
noncomputable def sclPts (t : ℝ) {k : ℕ} (l : Fin k → Pt) : Fin k → Pt := fun c => ((l c).1, (l c).2.1, t⁻¹ • (l c).2.2)

lemma room_scl {m Y r : ℝ} (t : ℝ) {k : ℕ} {l : Fin k → Pt} (h : Room m Y r l) : Room m Y r (sclPts t l) := h

lemma merged_scl (t : ℝ) {k k' : ℕ} {π : Fin k → Fin k'} {l : Fin k → Pt} {l' : Fin k' → Pt} (h : MergedPts π l l') : MergedPts π (sclPts t l) (sclPts t l') := fun j => by
  refine ⟨(h j).1, (h j).2.1, ?_⟩
  change (l' j).1 • t⁻¹ • (l' j).2.2 = ∑ c with π c = j, (l c).1 • t⁻¹ • (l c).2.2
  rw [smul_comm, (h j).2.2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

lemma out_scaled_apply {I J : Idx} (F : Sym I J) (t : ℝ) (w : I.W) (z : J.W) (k : ℕ) (o : Fin k → I.ι w) (u : Fin k → J.ι z) (l : Fin k → Pt) : F.scaled t w z k o u l = F w z k o u (sclPts t l) := rfl

lemma scl_movePts {t : ℝ} (ht : t ≠ 0) {k : ℕ} (l v : Fin k → Pt) : sclPts t (movePts t l v) = movePts 1 (sclPts t l) v := by
  funext c
  simp only [sclPts, movePts, smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]

lemma symDeriv_scaled {I J : Idx} (F : Sym I J) {t : ℝ} (ht : t ≠ 0) (N : ℕ) (w : I.W) (z : J.W) (k : ℕ) (o : Fin k → I.ι w) (u : Fin k → J.ι z) (l : Fin k → Pt) :
    symDeriv t N (F.scaled t w z k o u) l = symDeriv 1 N (F w z k o u) (sclPts t l) := by
  unfold symDeriv
  simp only [out_scaled_apply, scl_movePts ht]

end IsingCompleteness.VelMain
