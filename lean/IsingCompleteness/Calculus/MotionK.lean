-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Statements

/-!
# Locality and product maps on the ultraproduct

The statements of `Rows/Clusters.lean` for the operators `KE`, `Kheat`, `Kread` on the ultraproduct, with the rate `ν = m / 2`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Operators of the rows are bounded -/

section
variable (S : ScalingSequence) {ι : Type} [Fintype ι] (k : ℕ)

theorem norm_compL2_le (g : (ι → Spins) → ι → Spins) : ‖S.compL2 (ι := ι) k g‖ ≤ 1 := by
  unfold ScalingSequence.compL2
  split_ifs with h
  · exact LinearIsometry.norm_toContinuousLinearMap_le _
  · simp

theorem norm_heatN_le (s : ι → ℕ) : ‖S.heatN k s‖ ≤ 1 := by
  unfold ScalingSequence.heatN
  have h1 := norm_EB_le S k (Set.univ : Set (ι × Plane))
  have h2 := norm_compL2_le S k (shiftTime s)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_one₀ h1 (norm_nonneg _) ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀ h2 (norm_nonneg _) h1)

end

section
variable {E F : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
  [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)] {ω : Ultrafilter ℕ}

theorem opBdd_of_ge {A : ∀ k, E k →L[ℂ] F k} (C : ℝ) (k₀ : ℕ) (h : ∀ k ≥ k₀, ‖A k‖ ≤ C) : Ultra.OpBdd A := by
  refine ⟨|C| + ∑ k ∈ Finset.range k₀, ‖A k‖, fun k => ?_⟩
  have h0 : 0 ≤ ∑ k ∈ Finset.range k₀, ‖A k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hk : k₀ ≤ k
  · exact (h k hk).trans ((le_abs_self C).trans (by linarith))
  · have h1 : ‖A k‖ ≤ ∑ k ∈ Finset.range k₀, ‖A k‖ :=
      Finset.single_le_sum (f := fun k => ‖A k‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (not_le.1 hk))
    linarith [abs_nonneg C]

theorem ev_ge (hω : (ω : Filter ℕ) ≤ atTop) (k₀ : ℕ) : ∀ᶠ k in (ω : Filter ℕ), k₀ ≤ k := hω (eventually_ge_atTop k₀)

theorem map_congr_ev {A B : ∀ k, E k →L[ℂ] F k} (hA : Ultra.OpBdd A) (hB : Ultra.OpBdd B) (h : ∀ᶠ k in (ω : Filter ℕ), A k = B k) :
    Ultra.map ω A = Ultra.map ω B := by
  refine Ultra.map_congr A B hA hB (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with k hk
  rw [hk, sub_self, norm_zero]

theorem norm_map_apply_le {A : ∀ k, E k →L[ℂ] F k} (hA : Ultra.OpBdd A) (C : ℝ) (h : ∀ᶠ k in (ω : Filter ℕ), ‖A k‖ ≤ C) (f : Ultra E ω) :
    ‖Ultra.map ω A f‖ ≤ C * ‖f‖ := ContinuousLinearMap.le_of_opNorm_le _ (Ultra.norm_map_le A hA C h) f

theorem map_one_sub {A : ∀ k, E k →L[ℂ] E k} (hA : Ultra.OpBdd A) :
    Ultra.map ω (fun k => 1 - A k) = 1 - Ultra.map ω A := by
  have h := Ultra.map_sub (ω := ω) (fun k => ContinuousLinearMap.id ℂ (E k)) A Ultra.opBdd_id hA
  rw [Ultra.map_id] at h
  exact h

end

/-! ### The operators on the ultraproduct -/

section
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem opBdd_EB (B : Set (ι × Plane)) : Ultra.OpBdd fun k => S.EB k B := ⟨1, fun k => norm_EB_le S k B⟩

theorem opBdd_heatN (s : ℕ → ι → ℕ) : Ultra.OpBdd fun k => S.heatN k (s k) := ⟨1, fun k => norm_heatN_le S k (s k)⟩

theorem norm_KE_le (B : Set (ι × Plane)) (f : S.KK ω ι) : ‖S.KE ω B f‖ ≤ ‖f‖ :=
  (norm_map_apply_le (opBdd_EB B) 1 (Eventually.of_forall fun k => norm_EB_le S k B) f).trans_eq (one_mul _)

theorem norm_Kheat_le (t : ι → ℝ) (f : S.KK ω ι) : ‖S.Kheat ω t f‖ ≤ ‖f‖ :=
  (norm_map_apply_le (opBdd_heatN fun k i => ⌈t i * S.R k⌉₊) 1 (Eventually.of_forall fun k => norm_heatN_le S k _) f).trans_eq (one_mul _)

theorem KE_KE_of_subset {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) :
    S.KE ω A (S.KE ω B f) = S.KE ω A f ∧ S.KE ω B (S.KE ω A f) = S.KE ω A f := by
  have h1 : (S.KE ω A).comp (S.KE ω B) = S.KE ω A :=
    (Ultra.map_comp _ _ (opBdd_EB A) (opBdd_EB B)).trans (congrArg (Ultra.map ω) (funext fun k => (EB_comp_of_subset S k A B h).1))
  have h2 : (S.KE ω B).comp (S.KE ω A) = S.KE ω A :=
    (Ultra.map_comp _ _ (opBdd_EB B) (opBdd_EB A)).trans (congrArg (Ultra.map ω) (funext fun k => (EB_comp_of_subset S k A B h).2))
  exact ⟨congrArg (fun L => L f) h1, congrArg (fun L => L f) h2⟩

theorem KE_idem (B : Set (ι × Plane)) (f : S.KK ω ι) : S.KE ω B (S.KE ω B f) = S.KE ω B f := (KE_KE_of_subset subset_rfl f).1

theorem KE_symm (B : Set (ι × Plane)) (f g : S.KK ω ι) : ⟪S.KE ω B f, g⟫_ℂ = ⟪f, S.KE ω B g⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (S.KE ω B) = S.KE ω B := by
    refine (Ultra.adjoint_map _ (opBdd_EB B)).trans (congrArg (Ultra.map ω) (funext fun k => ?_))
    exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (EB_isSelfAdjoint S k B)
  rw [← ContinuousLinearMap.adjoint_inner_left, h]

theorem norm_sq_KE (B : Set (ι × Plane)) (f : S.KK ω ι) : ‖f‖ ^ 2 = ‖S.KE ω B f‖ ^ 2 + ‖f - S.KE ω B f‖ ^ 2 := by
  have h : ⟪S.KE ω B f, f - S.KE ω B f⟫_ℂ = 0 := by rw [KE_symm, map_sub, KE_idem, sub_self, inner_zero_right]
  have h1 := @norm_add_sq ℂ _ _ _ _ (S.KE ω B f) (f - S.KE ω B f)
  rw [add_sub_cancel, h, map_zero, mul_zero, add_zero] at h1
  exact h1

theorem norm_sub_KE_le (B : Set (ι × Plane)) (f : S.KK ω ι) : ‖f - S.KE ω B f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have := norm_sq_KE B f
  nlinarith [sq_nonneg ‖S.KE ω B f‖]

/-- The conditional expectation is the best approximation by functions on `B`. -/
theorem KE_dist {B : Set (ι × Plane)} {f g : S.KK ω ι} (hg : S.KE ω B g = g) : ‖f - S.KE ω B f‖ ≤ ‖f - g‖ := by
  have h : f - S.KE ω B f = (f - g) - S.KE ω B (f - g) := by rw [map_sub, hg]; abel
  rw [h]
  exact norm_sub_KE_le B _

theorem KE_tail_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : ‖f - S.KE ω B f‖ ≤ ‖f - S.KE ω A f‖ :=
  KE_dist (KE_KE_of_subset h f).2

/-- Two vectors that are close have close tails. -/
theorem KE_tail_le (B : Set (ι × Plane)) (f g : S.KK ω ι) : ‖f - S.KE ω B f‖ ≤ ‖f - g‖ + ‖g - S.KE ω B g‖ := by
  have h : f - S.KE ω B f = ((f - g) - S.KE ω B (f - g)) + (g - S.KE ω B g) := by rw [map_sub]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_KE_le B _) le_rfl)

variable (ω) in
/-- The vacuum on the ultraproduct. -/
noncomputable def Kone (S : ScalingSequence) (ι : Type) [Fintype ι] : S.KK ω ι := Ultra.mk ω (S.oneN ι)

theorem norm_oneN_le (k : ℕ) : ‖S.oneN ι k‖ ≤ 1 := by
  unfold ScalingSequence.oneN
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp

theorem bdd_oneN : Ultra.Bdd (S.oneN ι) := ⟨1, fun k => norm_oneN_le k⟩

theorem KE_one (B : Set (ι × Plane)) : S.KE ω B (Kone ω S ι) = Kone ω S ι := by
  unfold Kone ScalingSequence.KE
  rw [Ultra.map_mk _ (opBdd_EB B) _ bdd_oneN]
  exact congrArg (Ultra.mk ω) (funext fun k => EB_one S k B)

end

/-! ### Covered regions -/

section
variable {ι κ : Type}

/-- The region is covered by at most `P` balls of radius one; the number is real and at least one. -/
def Cov (P : ℝ) (A : Set (ι × Plane)) : Prop := 1 ≤ P ∧ ∃ p : ℕ, (p : ℝ) ≤ P ∧ Covered p A

theorem Cov.mono {P P' : ℝ} {A A' : Set (ι × Plane)} (h : Cov P A) (hP : P ≤ P') (hA : A' ⊆ A) : Cov P' A' := by
  obtain ⟨h1, p, hp, z, hz⟩ := h
  exact ⟨h1.trans hP, p, hp.trans hP, z, fun x hx => hz x (hA hx)⟩

theorem subset_nbhd {s : ℝ} (hs : 0 ≤ s) (A : Set (ι × Plane)) : A ⊆ nbhd s A := fun x hx => ⟨x.2, hx, by simpa using hs⟩

theorem nbhd_mono {s s' : ℝ} (hs : s ≤ s') {A A' : Set (ι × Plane)} (hA : A ⊆ A') : nbhd s A ⊆ nbhd s' A' :=
  fun _ ⟨y, hy, hd⟩ => ⟨y, hA hy, hd.trans hs⟩

theorem nbhd_nbhd (s s' : ℝ) (A : Set (ι × Plane)) : nbhd s (nbhd s' A) ⊆ nbhd (s + s') A := by
  rintro x ⟨y, ⟨y', hy', hd'⟩, hd⟩
  exact ⟨y', hy', (dist_triangle _ _ _).trans (add_le_add hd hd')⟩

/-- An interval of length `2 r` is covered by few intervals of radius one. -/
theorem exists_near (r : ℝ) (hr : 0 ≤ r) (x a : ℝ) (h : |x - a| ≤ r) : ∃ i : Fin (2 * ⌈r⌉₊ + 1), |x - (a + ((i : ℕ) : ℝ) - ⌈r⌉₊)| ≤ 1 := by
  have h1 := Nat.le_ceil r
  have h2 := abs_le.1 h
  have h0 : 0 ≤ x - a + ⌈r⌉₊ := by linarith
  have h3 := Nat.floor_le h0
  have h4 := Nat.lt_floor_add_one (x - a + ⌈r⌉₊)
  have h5 : ⌊x - a + ⌈r⌉₊⌋₊ < 2 * ⌈r⌉₊ + 1 := by
    rw [Nat.floor_lt h0]
    push_cast
    linarith
  exact ⟨⟨_, h5⟩, abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩⟩

theorem covered_nbhd {p : ℕ} {A : Set (ι × Plane)} (h : Covered p A) (s : ℝ) (hs : 0 ≤ s) :
    Covered (p * ((2 * ⌈s + 1⌉₊ + 1) * (2 * ⌈s + 1⌉₊ + 1))) (nbhd s A) := by
  obtain ⟨z, hz⟩ := h
  let e := (finProdFinEquiv (m := p) (n := (2 * ⌈s + 1⌉₊ + 1) * (2 * ⌈s + 1⌉₊ + 1)))
  let e' := (finProdFinEquiv (m := 2 * ⌈s + 1⌉₊ + 1) (n := 2 * ⌈s + 1⌉₊ + 1))
  refine ⟨fun j => ((z (e.symm j).1).1, ((z (e.symm j).1).2.1 + (((e'.symm (e.symm j).2).1 : ℕ) : ℝ) - ⌈s + 1⌉₊,
    (z (e.symm j).1).2.2 + (((e'.symm (e.symm j).2).2 : ℕ) : ℝ) - ⌈s + 1⌉₊)), ?_⟩
  rintro x ⟨y, hy, hd⟩
  obtain ⟨j, hj, hjd⟩ := hz _ hy
  have hd2 : dist x.2 (z j).2 ≤ s + 1 := (dist_triangle _ _ _).trans (add_le_add hd hjd)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd2
  obtain ⟨a, ha⟩ := exists_near (s + 1) (by linarith) _ _ hd2.1
  obtain ⟨b, hb⟩ := exists_near (s + 1) (by linarith) _ _ hd2.2
  refine ⟨e (j, e' (a, b)), ?_, ?_⟩
  · simpa using hj
  · simp only [Equiv.symm_apply_apply]
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨ha, hb⟩

theorem Cov.nbhd {P : ℝ} {A : Set (ι × Plane)} (h : Cov P A) (s : ℝ) (hs : 0 ≤ s) : Cov (49 * (1 + s) ^ 2 * P) (nbhd s A) := by
  obtain ⟨h1, p, hp, hc⟩ := h
  refine ⟨?_, _, ?_, covered_nbhd hc s hs⟩
  · nlinarith [mul_nonneg hs hs]
  · have h2 := (Nat.ceil_lt_add_one (show 0 ≤ s + 1 by linarith)).le
    have h3 : (2 * (⌈s + 1⌉₊ : ℝ) + 1) ≤ 7 * (1 + s) := by linarith
    have h4 : (0 : ℝ) ≤ 2 * (⌈s + 1⌉₊ : ℝ) + 1 := by positivity
    push_cast
    calc (p : ℝ) * ((2 * (⌈s + 1⌉₊ : ℝ) + 1) * (2 * (⌈s + 1⌉₊ : ℝ) + 1)) ≤ P * ((7 * (1 + s)) * (7 * (1 + s))) := by gcongr
      _ = _ := by ring

theorem Covered.bounded [Finite ι] {p : ℕ} {A : Set (ι × Plane)} (h : Covered p A) : Bornology.IsBounded (Prod.snd '' A) := by
  obtain ⟨z, hz⟩ := h
  refine (Bornology.isBounded_iUnion.2 fun j : Fin p => Metric.isBounded_closedBall (x := (z j).2) (r := 1)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, _, hj⟩ := hz x hx
  exact Set.mem_iUnion.2 ⟨j, hj⟩

end

end IsingCompleteness.Mot
