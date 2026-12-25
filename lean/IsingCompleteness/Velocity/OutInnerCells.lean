-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutInnerLin

/-!
# Scalar products of outgoing states whose velocities lie in cells

The velocities of every particle lie in one of finitely many disjoint compact cells, with different cells for the particles of one state. Then the scalar product of the outgoing states is the
product over the cells, with the vacuum in the cells without a particle.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutInner
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter Emb

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {n n' : ℕ}

/-! ### Neighborhoods of the cells -/

lemma exists_lower {ι : Type} [Finite ι] (e : ι → ℝ) (he : ∀ i, 0 < e i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ e i := by
  have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, δ ≤ e i := eventually_all.2 fun i => (eventually_le_nhds (he i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, h2⟩

/-- Small neighborhoods of disjoint compact cells have positive distances, and they lie in given open sets. -/
lemma exists_sep {κ α : Type} [Finite κ] [Finite α] (Q : κ → Set (ℝ × ℝ)) (hQ : ∀ c, IsCompact (Q c)) (hdis : ∀ c c', c ≠ c' → Disjoint (Q c) (Q c'))
    (g : α → κ) (O : α → Set (ℝ × ℝ)) (hO : ∀ a, IsOpen (O a) ∧ Q (g a) ⊆ O a) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ c c', c ≠ c' → ∀ a ∈ Metric.thickening δ (Q c), ∀ b ∈ Metric.thickening δ (Q c'), δ ≤ dist a b) ∧ ∀ a, Metric.thickening δ (Q (g a)) ⊆ O a := by
  have h1 : ∀ p : κ × κ, ∃ e : ℝ, 0 < e ∧ (p.1 ≠ p.2 → ∀ x ∈ Q p.1, ∀ y ∈ Q p.2, 3 * e ≤ dist x y) := fun p => by
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · obtain ⟨ρ, hρ, h⟩ := Metric.exists_pos_forall_lt_edist (hQ p.1) (hQ p.2).isClosed (hdis _ _ hp)
      refine ⟨ρ / 3, by positivity, fun _ x hx y hy => ?_⟩
      have h2 := h x hx y hy
      rw [edist_nndist, ENNReal.coe_lt_coe] at h2
      have h3 : (ρ : ℝ) < dist x y := by rw [← coe_nndist]; exact_mod_cast h2
      linarith
  have h2 : ∀ a, ∃ e : ℝ, 0 < e ∧ Metric.thickening e (Q (g a)) ⊆ O a := fun a => (hQ (g a)).exists_thickening_subset_open (hO a).1 (hO a).2
  choose e he h1 using h1
  choose e' he' h2 using h2
  obtain ⟨δ, hδ, hle⟩ := exists_lower (Sum.elim e e') (by rintro (p | a); exacts [he p, he' a])
  refine ⟨δ, hδ, fun c c' hc a ha b hb => ?_, fun a => (Metric.thickening_mono (hle (Sum.inr a)) _).trans (h2 a)⟩
  obtain ⟨x, hx, hax⟩ := Metric.mem_thickening_iff.1 ha
  obtain ⟨y, hy, hby⟩ := Metric.mem_thickening_iff.1 hb
  have h3 := h1 (c, c') hc x hx y hy
  have h4 : δ ≤ e (c, c') := hle (Sum.inl (c, c'))
  have h5 := dist_triangle4 x a b y
  rw [dist_comm x a] at h5
  linarith

/-! ### Constant functionals in the empty cells -/

/-- The approximations with the functional one in the cells without a particle. -/
lemma extend_side {κ : Type} [Fintype κ] {r : Fin n → κ} (hr : Function.Injective r) {V : κ → Set (ℝ × ℝ)} {x : Fin n → T.H} {A : ℝ → Fin n → LocalFunctional}
    (hA : T.Localizes atTop (fun i => V (r i)) x A) : ∃ (A' : ℝ → κ → LocalFunctional) (h M : ℝ),
      (∀ᶠ t in atTop, ∀ c, Within (A' t c) (t • V c) h ∧ (A' t c).MomentLE S M) ∧
      (∀ t k σ, (lv (LocalFunctional.product (A t))).val S k σ = ∏ c, (lv (A' t c)).val S k σ) ∧
      ∀ c, Tendsto (fun t => T.U (0, 0, t) (T.vecOf (A' t c))) atTop (nhds (Function.extend r x (fun _ => T.vac) c)) := by
  obtain ⟨⟨h, M, h1⟩, h2⟩ := localizes_iff.1 hA
  refine ⟨fun t => Function.extend r (A t) fun _ => oneL, h, max M 1, ?_, fun t k σ => ?_, fun c => ?_⟩
  · filter_upwards [h1] with t ht c
    by_cases hc : ∃ i, r i = c
    · obtain ⟨i, rfl⟩ := hc
      rw [hr.extend_apply]
      exact ⟨(ht i).1, moment_mono (ht i).2 (le_max_left _ _)⟩
    · rw [Function.extend_apply' _ _ _ hc]
      exact ⟨within_one _ _, moment_mono moment_one (le_max_right _ _)⟩
  · rw [val_product]
    refine Fintype.prod_of_injective r hr _ _ (fun c hc => ?_) fun i => ?_
    · beta_reduce
      rw [Function.extend_apply' _ _ _ hc]
      exact val_one k σ
    · beta_reduce
      rw [hr.extend_apply]
  · by_cases hc : ∃ i, r i = c
    · obtain ⟨i, rfl⟩ := hc
      simp only [hr.extend_apply]
      refine tendsto_iff_norm_sub_tendsto_zero.2 ((h2 i).congr fun t => ?_)
      rw [← T.U_norm (0, 0, t), map_sub, ← T.U_add]
      have h3 : ((0, 0, t) : Vec3) + (0, 0, -t) = 0 := by ext <;> simp
      rw [h3, T.U_zero]
      rfl
    · simp only [Function.extend_apply' _ _ _ hc, vecOf_one, HR.U_vac]
      exact tendsto_const_nhds

/-! ### The combinatorics -/

/-- The product over the cells is the sum over all ways to match the particles. -/
lemma cells_comb {κ : Type} [Fintype κ] {r : Fin n → κ} {s : Fin n' → κ} (hr : Function.Injective r) (hs : Function.Injective s) {x : Fin n → T.H} {y : Fin n' → T.H}
    (hx0 : ∀ i, ⟪T.vac, x i⟫_ℂ = 0) (hy0 : ∀ j, ⟪T.vac, y j⟫_ℂ = 0) (h0 : ∀ i j, r i ≠ s j → ⟪x i, y j⟫_ℂ = 0) :
    ∏ c, ⟪Function.extend r x (fun _ => T.vac) c, Function.extend s y (fun _ => T.vac) c⟫_ℂ = ∑ π : Fin n ≃ Fin n', ∏ i, ⟪x i, y (π i)⟫_ℂ := by
  classical
  by_cases hR : Set.range r = Set.range s
  · let π₀ : Fin n ≃ Fin n' := (Equiv.ofInjective r hr).trans ((Set.equivOfEq hR).trans (Equiv.ofInjective s hs).symm)
    have hπ : ∀ i, s (π₀ i) = r i := fun i => Equiv.apply_ofInjective_symm hs ⟨r i, hR ▸ Set.mem_range_self i⟩
    rw [Finset.sum_eq_single π₀]
    · symm
      refine Fintype.prod_of_injective r hr _ _ (fun c hc => ?_) fun i => ?_
      · rw [Function.extend_apply' _ _ _ hc, Function.extend_apply' _ _ _ (show ¬ ∃ j, s j = c from fun h => hc (hR ▸ h))]
        exact HR.vac_inner T
      · rw [hr.extend_apply, ← hπ i, hs.extend_apply]
    · intro π _ hne
      obtain ⟨i, hi⟩ : ∃ i, π i ≠ π₀ i := by
        by_contra h
        push Not at h
        exact hne (Equiv.ext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 _ _ fun h => hi (hs (by rw [hπ, h])))
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hz : ∀ π : Fin n ≃ Fin n', ∃ i, r i ≠ s (π i) := fun π => by
      by_contra h
      push Not at h
      refine hR (Set.ext fun c => ⟨?_, ?_⟩)
      · rintro ⟨i, rfl⟩; exact ⟨π i, (h i).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨π.symm j, by rw [h, π.apply_symm_apply]⟩
    rw [Finset.sum_eq_zero fun π _ => (hz π).elim fun i hi => Finset.prod_eq_zero (Finset.mem_univ i) (h0 _ _ hi)]
    have h1 : ∃ c, ((∃ i, r i = c) ∧ ¬ ∃ j, s j = c) ∨ ((¬ ∃ i, r i = c) ∧ ∃ j, s j = c) := by
      by_contra h
      push Not at h
      refine hR (Set.ext fun c => ⟨fun hc => (h c).1 hc, ?_⟩)
      rintro ⟨j, hj⟩
      by_contra h'
      exact (h c).2 (fun i hi => h' ⟨i, hi⟩) j hj
    obtain ⟨c, ⟨⟨i, rfl⟩, hc⟩ | ⟨hc, ⟨j, rfl⟩⟩⟩ := h1
    · refine Finset.prod_eq_zero (Finset.mem_univ (r i)) ?_
      rw [hr.extend_apply, Function.extend_apply' _ _ _ hc, ← inner_conj_symm, hx0, map_zero]
    · refine Finset.prod_eq_zero (Finset.mem_univ (s j)) ?_
      rw [Function.extend_apply' _ _ _ hc, hs.extend_apply, hy0]

/-! ### Outgoing states in cells -/

/-- **The scalar products of outgoing states with velocities in cells.** -/
theorem out_cells (hIn : LimitInputs T) {κ : Type} [Fintype κ] {Q : κ → Set (ℝ × ℝ)} (hQ : ∀ c, IsCompact (Q c)) (hdis : ∀ c c', c ≠ c' → Disjoint (Q c) (Q c'))
    {r : Fin n → κ} {s : Fin n' → κ} (hr : Function.Injective r) (hs : Function.Injective s) {D : Fin n → Set (ℝ × ℝ)} {D' : Fin n' → Set (ℝ × ℝ)}
    (hD : ∀ i, IsOpen (D i) ∧ Q (r i) ⊆ D i) (hD' : ∀ i, IsOpen (D' i) ∧ Q (s i) ⊆ D' i)
    (hDd : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) (hDd' : ∀ i j, i ≠ j → Disjoint (closure (D' i)) (closure (D' j)))
    {x : Fin n → T.H} {y : Fin n' → T.H} (hx : ∀ i, x i ∈ velP T (Q (r i))) (hy : ∀ i, y i ∈ velP T (Q (s i))) {w w' : T.H} (hw : IsOut T D x w) (hw' : IsOut T D' y w') :
    ⟪w, w'⟫_ℂ = ∑ π : Fin n ≃ Fin n', ∏ i, ⟪x i, y (π i)⟫_ℂ := by
  obtain ⟨δ, hδ, hsep, hsub⟩ := exists_sep Q hQ hdis (Sum.elim r s) (Sum.elim D D') (by rintro (i | i); exacts [hD i, hD' i])
  have hsub1 : ∀ i, Metric.thickening δ (Q (r i)) ⊆ D i := fun i => hsub (Sum.inl i)
  have hsub2 : ∀ i, Metric.thickening δ (Q (s i)) ⊆ D' i := fun i => hsub (Sum.inr i)
  have hV : ∀ c, Bornology.IsBounded (Metric.thickening δ (Q c)) := fun c => (hQ c).isBounded.thickening
  have adx : Adapted T (fun i => Metric.thickening δ (Q (r i))) (fun i => Q (r i)) x :=
    adapted_velP (fun i => ⟨Metric.isOpen_thickening, hV _, Metric.self_subset_thickening hδ _⟩)
      (fun i j hij => (hDd i j hij).mono (closure_mono (hsub1 i)) (closure_mono (hsub1 j))) (fun i => hQ _) hx
  have ady : Adapted T (fun i => Metric.thickening δ (Q (s i))) (fun i => Q (s i)) y :=
    adapted_velP (fun i => ⟨Metric.isOpen_thickening, hV _, Metric.self_subset_thickening hδ _⟩)
      (fun i j hij => (hDd' i j hij).mono (closure_mono (hsub2 i)) (closure_mono (hsub2 j))) (fun i => hQ _) hy
  obtain ⟨A, hA⟩ := exists_localizes hIn adx
  obtain ⟨B, hB⟩ := exists_localizes hIn ady
  have lim1 : Tendsto (fun t => ⟪T.vecOf (LocalFunctional.product (A t)), T.vecOf (LocalFunctional.product (B t))⟫_ℂ) atTop (nhds ⟪w, w'⟫_ℂ) :=
    ((hw A (localizes_mono hA hsub1)).inner (hw' B (localizes_mono hB hsub2))).congr fun t => HR.U_inner T _ _ _
  obtain ⟨A', h, M, a1, a2, a3⟩ := extend_side (V := fun c => Metric.thickening δ (Q c)) hr hA
  obtain ⟨B', h', M', b1, b2, b3⟩ := extend_side (V := fun c => Metric.thickening δ (Q c)) hs hB
  have lim2 := cluster_tendsto (T := T) hIn.lattice (fun c => Metric.thickening δ (Q c)) hV hδ hsep A' B' (h := max h h') (M := max M M')
    (a1.mono fun t ht c => ⟨within_mono (ht c).1 subset_rfl (le_max_left _ _), moment_mono (ht c).2 (le_max_left _ _)⟩)
    (b1.mono fun t ht c => ⟨within_mono (ht c).1 subset_rfl (le_max_right _ _), moment_mono (ht c).2 (le_max_right _ _)⟩)
    (fun t => LocalFunctional.product (A t)) (fun t => LocalFunctional.product (B t)) a2 b2
  have lim3 : Tendsto (fun t => ∏ c, ⟪T.vecOf (A' t c), T.vecOf (B' t c)⟫_ℂ) atTop
      (nhds (∏ c, ⟪Function.extend r x (fun _ => T.vac) c, Function.extend s y (fun _ => T.vac) c⟫_ℂ)) :=
    tendsto_finsetProd _ fun c _ => ((a3 c).inner (b3 c)).congr fun t => HR.U_inner T _ _ _
  have h1 : ⟪w, w'⟫_ℂ = ∏ c, ⟪Function.extend r x (fun _ => T.vac) c, Function.extend s y (fun _ => T.vac) c⟫_ℂ :=
    sub_eq_zero.1 (tendsto_nhds_unique (lim1.sub lim3) lim2)
  rw [h1]
  exact cells_comb hr hs (fun i => vac_particles (hx i).1) (fun j => vac_particles (hy j).1) fun i j hij =>
    velP_orth (hQ _).measurableSet (hQ _).measurableSet (hdis _ _ hij) (hx i) (hy j)

end IsingCompleteness.VelMain.OutInner
