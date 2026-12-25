-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# Section 3 in the ultraproduct

The conditional expectations `KE B` on the ultraproduct, and the locality estimates of Section 3 as bounds for operators on the ultraproduct.
-/

@[expose] public section

namespace IsingCompleteness.ScA
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section proj
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem KE_self (B : Set (ι × Plane)) : ContinuousLinearMap.adjoint (S.KE ω B) = S.KE ω B := by
  unfold ScalingSequence.KE
  refine (Ultra.adjoint_map _ (Emb.opBdd_EB B)).trans ?_
  congr 1
  funext k
  exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (EB_isSelfAdjoint S k B)

theorem KE_inner (B : Set (ι × Plane)) (f g : S.KK ω ι) : ⟪S.KE ω B f, g⟫_ℂ = ⟪f, S.KE ω B g⟫_ℂ := by
  conv_lhs => rw [← KE_self B]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem KE_norm_le (B : Set (ι × Plane)) : ‖S.KE ω B‖ ≤ 1 :=
  Ultra.norm_map_le _ (Emb.opBdd_EB B) 1 (Eventually.of_forall fun k => norm_EB_le S k B)

theorem KE_apply_le (B : Set (ι × Plane)) (f : S.KK ω ι) : ‖S.KE ω B f‖ ≤ ‖f‖ := by
  simpa using (S.KE ω B).le_of_opNorm_le (KE_norm_le B) f

theorem KE_comp_of_subset {A B : Set (ι × Plane)} (h : A ⊆ B) :
    (S.KE ω A).comp (S.KE ω B) = S.KE ω A ∧ (S.KE ω B).comp (S.KE ω A) = S.KE ω A := by
  unfold ScalingSequence.KE
  constructor
  · rw [Ultra.map_comp _ _ (Emb.opBdd_EB A) (Emb.opBdd_EB B)]
    congr 1; funext k; exact (EB_comp_of_subset S k A B h).1
  · rw [Ultra.map_comp _ _ (Emb.opBdd_EB B) (Emb.opBdd_EB A)]
    congr 1; funext k; exact (EB_comp_of_subset S k A B h).2

theorem KE_left {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : S.KE ω A (S.KE ω B f) = S.KE ω A f :=
  congrArg (fun E => E f) (KE_comp_of_subset (ω := ω) h).1

theorem KE_right {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : S.KE ω B (S.KE ω A f) = S.KE ω A f :=
  congrArg (fun E => E f) (KE_comp_of_subset (ω := ω) h).2

theorem KE_idem (B : Set (ι × Plane)) (f : S.KK ω ι) : S.KE ω B (S.KE ω B f) = S.KE ω B f := KE_left subset_rfl f

/-- The part outside of a larger region is smaller. -/
theorem sub_KE_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : ‖f - S.KE ω B f‖ ≤ ‖f - S.KE ω A f‖ := by
  have e : f - S.KE ω B f = (f - S.KE ω A f) - S.KE ω B (f - S.KE ω A f) := by rw [map_sub, KE_right h]; abel
  have h1 : ∀ g : S.KK ω ι, ‖g - S.KE ω B g‖ ≤ ‖g‖ := fun g => by
    have h2 : ⟪S.KE ω B g, g - S.KE ω B g⟫_ℂ = 0 := by rw [KE_inner, map_sub, KE_idem, sub_self, inner_zero_right]
    have h3 := norm_add_sq (𝕜 := ℂ) (S.KE ω B g) (g - S.KE ω B g)
    rw [h2, add_sub_cancel] at h3
    simp only [map_zero, mul_zero, add_zero] at h3
    nlinarith [norm_nonneg g, norm_nonneg (g - S.KE ω B g), sq_nonneg ‖S.KE ω B g‖, abs_le_of_sq_le_sq' (a := ‖g - S.KE ω B g‖) (b := ‖g‖) (by nlinarith [sq_nonneg ‖S.KE ω B g‖]) (norm_nonneg g)]
  rw [e]; exact h1 _

/-- A vector that is close to a function of the spins of `B` is close to its conditional expectation. -/
theorem sub_KE_le {B : Set (ι × Plane)} (f g : S.KK ω ι) (hg : S.KE ω B g = g) : ‖f - S.KE ω B f‖ ≤ 2 * ‖f - g‖ := by
  have e : f - S.KE ω B f = (f - g) - S.KE ω B (f - g) := by rw [map_sub, hg]; abel
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add_right (KE_apply_le B _) _)

end proj

section ql
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

/-- **Locality in the ultraproduct**: `E_X` may be replaced by `E_{X'}` on functions over `A`, if `X \ X'` has distance at least `s` from `A`. -/
theorem ql_KK (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A X X' : Set (ι × Plane)), d₀ ≤ s → Covered p A →
    X' ⊆ X → (∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y) → ‖(S.KE ω X - S.KE ω X').comp (S.KE ω A)‖ ≤ C * p * Real.exp (-(T.m / 2 * s)) := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := Clus.ql T hIn (T.m / 2) (Clus.m_half T).1 (Clus.m_half T).2
  refine ⟨C, d₀, hC, hd₀, fun ι _ p s A X X' hs hA hX hd => ?_⟩
  unfold ScalingSequence.KE
  rw [← Ultra.map_sub _ _ (Emb.opBdd_EB X) (Emb.opBdd_EB X'), Ultra.map_comp _ _ ((Emb.opBdd_EB X).sub (Emb.opBdd_EB X')) (Emb.opBdd_EB A)]
  refine Ultra.norm_map_le _ (((Emb.opBdd_EB X).sub (Emb.opBdd_EB X')).comp (Emb.opBdd_EB A)) _ (hω ?_)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have h1 := ((h k hk).2 ι p s A hs hA).1 X X' hX hd (S.EB k A f) (congrArg (fun E => E f) (EB_comp_of_subset S k A A subset_rfl).1)
  refine h1.trans ?_
  gcongr
  exact Emb.norm_EB_apply A f

/-- The energy cutoff on the ultraproduct. -/
noncomputable def PhiK (S : ScalingSequence) (ω : Ultrafilter ℕ) (F : ℝ → ℝ) (ι : Type) [Fintype ι] : S.KK ω ι →L[ℂ] S.KK ω ι := funOf F (S.Kheat ω fun _ : ι => 1)

theorem ceil_one (S : ScalingSequence) (ι : Type) [Fintype ι] (k : ℕ) : (S.heatN (ι := ι) k fun _ => ⌈(1 : ℝ) * S.R k⌉₊) = S.step1 ι k := by
  unfold ScalingSequence.step1
  simp only [one_mul, Nat.ceil_natCast]

theorem opBdd_step (S : ScalingSequence) (ι : Type) [Fintype ι] : Ultra.OpBdd fun k => S.step1 ι k := Emb.opBdd_heat fun k _ => S.R k

theorem opBdd_funOf (S : ScalingSequence) (ι : Type) [Fintype ι] {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) : Ultra.OpBdd fun k => funOf F (S.step1 ι k) := by
  obtain ⟨C, hC⟩ := opBdd_step S ι
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le _ hF C
  exact ⟨D, fun k => hD _ _ (hC k)⟩

/-- The energy cutoff is the limit of the energy cutoffs on the lattice. -/
theorem PhiK_eq (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ι : Type) [Fintype ι] {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) :
    PhiK S ω F ι = Ultra.map ω fun k => funOf F (S.step1 ι k) := by
  classical
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  set A' : ∀ k, S.L2 ι k →L[ℂ] S.L2 ι k := fun k => if k₀ ≤ k then S.step1 ι k else 0 with hA'
  have he : ∀ᶠ k in (ω : Filter ℕ), A' k = S.step1 ι k := hω ((eventually_ge_atTop k₀).mono fun k hk => ite_eq_left hk)
  have hs : ∀ k, IsSelfAdjoint (A' k) := fun k => by
    by_cases hk : k₀ ≤ k
    · simp only [hA', if_pos hk]; exact ((hk₀ k hk ι).heat_pos _).isSelfAdjoint
    · simp only [hA', if_neg hk]; exact IsSelfAdjoint.zero (S.L2 ι k →L[ℂ] S.L2 ι k)
  have hn : ∀ k, ‖A' k‖ ≤ 1 := fun k => by
    by_cases hk : k₀ ≤ k
    · simp only [hA', if_pos hk]; exact (hk₀ k hk ι).heat_norm _
    · simp only [hA', if_neg hk, norm_zero, zero_le_one]
  have hB : Ultra.OpBdd A' := ⟨1, hn⟩
  have h1 : S.Kheat ω (fun _ : ι => 1) = Ultra.map ω A' := by
    unfold ScalingSequence.Kheat
    refine Ultra.map_congr _ _ (Emb.opBdd_heat fun k _ => ⌈(1 : ℝ) * S.R k⌉₊) hB ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with k hk
    rw [hk, ceil_one, sub_self, norm_zero]
  unfold PhiK
  rw [h1]
  unfold funOf
  rw [Ultra.map_cfc A' hB hs 1 hn _ hF]
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le _ hF 1
  refine Ultra.map_congr _ _ ⟨D, fun k => hD _ _ (hn k)⟩ (opBdd_funOf S ι hF) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with k hk
  rw [hk, sub_self, norm_zero]

/-- **Locality of the energy cutoffs in the ultraproduct.** -/
theorem ql_fun_KK (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s Λ : ℝ) (F : ℝ → ℝ) (A : Set (ι × Plane)), d₀ ≤ s → 1 ≤ Λ → F ∈ Gevrey Λ a b → Covered p A →
      ‖(1 - S.KE ω (nbhd s A)).comp ((PhiK S ω F ι).comp (S.KE ω A))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := Clus.lem_ql_fun' T hIn a b ha hab
  refine ⟨C, c, d₀, hC, hc, fun ι _ p s Λ F A hs hΛ hF hA => ?_⟩
  have hFc := Clus.continuous_ofEnergy ha hF
  have h1 : (1 : S.KK ω ι →L[ℂ] S.KK ω ι) = Ultra.map ω fun k => ContinuousLinearMap.id ℂ (S.L2 ι k) := Ultra.map_id.symm
  rw [PhiK_eq T hIn hω ι hFc, h1]
  unfold ScalingSequence.KE
  rw [← Ultra.map_sub _ _ Ultra.opBdd_id (Emb.opBdd_EB _), Ultra.map_comp _ _ (opBdd_funOf S ι hFc) (Emb.opBdd_EB A),
    Ultra.map_comp _ _ (Ultra.opBdd_id.sub (Emb.opBdd_EB _)) ((opBdd_funOf S ι hFc).comp (Emb.opBdd_EB A))]
  refine Ultra.norm_map_le _ ((Ultra.opBdd_id.sub (Emb.opBdd_EB _)).comp ((opBdd_funOf S ι hFc).comp (Emb.opBdd_EB A))) _ (hω ?_)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  exact h k hk ι p s Λ F A hs hΛ hF hA

end ql

end IsingCompleteness.ScA
