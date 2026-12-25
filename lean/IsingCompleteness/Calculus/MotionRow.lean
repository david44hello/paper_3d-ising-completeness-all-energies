-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionKql

/-!
# Facts about the rows that the product maps need

Projections to the spins of some of the copies, and readings: agreement, images, surjectivity, translations.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

/-! ### Conditional expectation on some of the copies -/

/-- All points of the copies in `K`. -/
def copyReg {ι : Type} (K : Set ι) : Set (ι × Plane) := {x | x.1 ∈ K}

section
variable (S : ScalingSequence) {ι : Type} [Fintype ι] (k : ℕ)

theorem real_pat_inter (F G : Finset (ι × Site)) (η ξ : ι → Spins) :
    (S.lawN ι k).real (pat F η ∩ pat G ξ) = ∏ i, (S.μ k).real ({σ | AgreeOn (slice i F) (η i) σ} ∩ {σ | AgreeOn (slice i G) (ξ i) σ}) := by
  have h1 : pat F η ∩ pat G ξ = Set.univ.pi fun i => {σ : Spins | AgreeOn (slice i F) (η i) σ} ∩ {σ | AgreeOn (slice i G) (ξ i) σ} := by
    ext σ
    simp only [pat, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, AgreeOn, mem_slice]
    constructor
    · rintro ⟨h, h'⟩ i
      exact ⟨fun x hx => (h (i, x) hx).symm, fun x hx => (h' (i, x) hx).symm⟩
    · intro h
      exact ⟨fun z hz => ((h z.1).1 z.2 hz).symm, fun z hz => ((h z.1).2 z.2 hz).symm⟩
  rw [h1, measureReal_def, ScalingSequence.lawN, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem EB_def (B : Set (ι × Plane)) (f : S.L2 ι k) : S.EB k B f = cE (S.lawN ι k) (copyAlg_le (onRow (S.R k) B)) f := rfl

theorem EB_fix_iff (B : Set (ι × Plane)) (f : S.L2 ι k) : S.EB k B f = f ↔ f ∈ lpMeas ℂ ℂ (copyAlg (onRow (S.R k) B)) 2 (S.lawN ι k) := cE_eq_iff _ f

open Classical in
/-- The conditional expectation of a pattern on some of the copies. -/
theorem EB_copy_pv (K : Set ι) (F : Finset (ι × Site)) (hF : (F : Set (ι × Site)) ⊆ rowS ι) (η : ι → Spins) :
    ∃ c : ℂ, S.EB k (copyReg K) (pv (S.lawN ι k) F η) = c • pv (S.lawN ι k) (F.filter fun z => z.1 ∈ K) η := by
  refine ⟨((∏ i, if i ∈ K then 1 else (S.μ k).real {σ | AgreeOn (slice i F) (η i) σ} : ℝ) : ℂ), ?_⟩
  set c : ℝ := ∏ i, if i ∈ K then 1 else (S.μ k).real {σ | AgreeOn (slice i F) (η i) σ} with hc
  rw [EB_def]
  refine cE_unique _ (Submodule.smul_mem _ _ (pv_mem _ ?_ η)) ?_
  · intro z hz
    have hz' := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    exact ⟨hF hz'.1, hz'.2⟩
  · intro w hw
    refine pats_induction (p := fun w => ⟪pv (S.lawN ι k) F η - (c : ℂ) • pv (S.lawN ι k) (F.filter fun z => z.1 ∈ K) η, w⟫_ℂ = 0) (S.lawN ι k) ?_ ?_ ?_ ?_ ?_ hw
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact inner_zero_right _
    · intro f g hf hg
      rw [inner_add_right, hf, hg, add_zero]
    · intro a f hf
      rw [inner_smul_right, hf, mul_zero]
    · intro G hG ξ
      rw [inner_sub_left, inner_smul_left, inner_pv_pv, inner_pv_pv, real_pat_inter, real_pat_inter, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hc, ← Finset.prod_mul_distrib,
        Complex.ofReal_eq_zero, sub_eq_zero]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ K
      · have e : slice i (F.filter fun z => z.1 ∈ K) = slice i F := by
          ext x
          simp [mem_slice, hi]
        rw [if_pos hi, one_mul, e]
      · have e1 : slice i (F.filter fun z => z.1 ∈ K) = ∅ := by
          ext x
          simp [mem_slice, hi]
        have e2 : slice i G = ∅ := by
          ext x
          simp only [mem_slice, Finset.notMem_empty, iff_false]
          intro hx
          exact hi (hG hx).2
        have e3 : ∀ ζ : Spins, {σ : Spins | AgreeOn (∅ : Finset Site) ζ σ} = Set.univ := fun ζ => by ext σ; simp [AgreeOn]
        rw [if_neg hi, e1, e2, e3, e3, Set.inter_univ, Set.inter_univ, probReal_univ, mul_one]

/-- Conditional expectations and projections to some of the copies commute. -/
theorem EB_copy (K : Set ι) (B : Set (ι × Plane)) (f : S.L2 ι k) :
    S.EB k (copyReg K) (S.EB k B f) = S.EB k (B ∩ copyReg K) f ∧ S.EB k B (S.EB k (copyReg K) f) = S.EB k (B ∩ copyReg K) f := by
  classical
  have key : ∀ g ∈ lpMeas ℂ ℂ (copyAlg (onRow (S.R k) B)) 2 (S.lawN ι k), S.EB k (B ∩ copyReg K) (S.EB k (copyReg K) g) = S.EB k (copyReg K) g := by
    intro g hg
    refine pats_induction (p := fun g => S.EB k (B ∩ copyReg K) (S.EB k (copyReg K) g) = S.EB k (copyReg K) g) (S.lawN ι k) ?_ ?_ ?_ ?_ ?_ hg
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp
    · intro f g hf hg
      rw [map_add, map_add, hf, hg]
    · intro a f hf
      rw [map_smul, map_smul, hf]
    · intro F hF η
      obtain ⟨c, hc⟩ := EB_copy_pv S k K F (fun z hz => (hF hz).1) η
      rw [hc, map_smul]
      congr 1
      refine (EB_fix_iff S k _ _).2 (pv_mem _ ?_ η)
      intro z hz
      have hz' := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
      exact ⟨(hF hz'.1).1, (hF hz'.1).2, hz'.2⟩
  have h1 : ∀ f, S.EB k (copyReg K) (S.EB k B f) = S.EB k (B ∩ copyReg K) f := fun f => by
    have hmem : S.EB k B f ∈ lpMeas ℂ ℂ (copyAlg (onRow (S.R k) B)) 2 (S.lawN ι k) := cE_mem _ f
    rw [← key _ hmem]
    exact (congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L (S.EB k B f)) (EB_comp_of_subset S k _ _ Set.inter_subset_right).1).trans
      (congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L f) (EB_comp_of_subset S k _ _ Set.inter_subset_left).1)
  refine ⟨h1 f, ext_inner_left ℂ fun g => ?_⟩
  have hs : ∀ (A : Set (ι × Plane)) (x y : S.L2 ι k), ⟪x, S.EB k A y⟫_ℂ = ⟪S.EB k A x, y⟫_ℂ := fun A x y => ((EB_isSelfAdjoint S k A).isSymmetric x y).symm
  rw [hs, hs, h1, hs]

/-- Functions of the copies `K` do not see the time in the other copies. -/
theorem heatN_copy (K : Set ι) (s : ι → ℕ) (hs : ∀ i ∈ K, s i = 0) (f : S.L2 ι k) : S.heatN k s (S.EB k (copyReg K) f) = S.EB k (copyReg K) f := by
  have h1 : S.EB k Set.univ (S.EB k (copyReg K) f) = S.EB k (copyReg K) f :=
    congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L f) (EB_comp_of_subset S k (copyReg K) Set.univ (Set.subset_univ _)).2
  have h2 : S.compL2 k (shiftTime s) (S.EB k (copyReg K) f) = S.EB k (copyReg K) f := by
    have h3 := compL2_congr (S := S) (k := k) (g := shiftTime s) (g' := fun σ => σ) (mp_time S k s) (MeasurePreserving.id _) (A := onRow (S.R k) (copyReg K)) (fun σ z hz => ?_)
      (cE_mem (copyAlg_le _) f)
    · exact h3.trans (compL2_id _)
    · have h4 : s z.1 = 0 := hs _ hz.2
      simp [shiftTime, h4]
  change S.EB k Set.univ (S.compL2 k (shiftTime s) (S.EB k Set.univ (S.EB k (copyReg K) f))) = _
  rw [h1, h2, h1]

end

/-! ### Readings -/

section
variable {S : ScalingSequence} {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A reading of a larger region agrees with the reading of the smaller one. -/
theorem read_agree {β : ι → κ} {B B' : Set (ι × Plane)} {J J' : S.L2 ι k →L[ℂ] S.L2 κ k} (h : S.IsReading k β B J) (h' : S.IsReading k β B' J') (hB : B ⊆ B') :
    J'.comp (S.EB k B) = J := by
  refine Clus.eq_of_bdd fun f M hM => ?_
  obtain ⟨g, g1, g2, g3⟩ := Clus.bdd_rep (onRow (S.R k) B) f hM
  have h1 : J (S.EB k B f) = J f := congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 κ k => L f) h.1
  rw [← h1]
  exact Lp.ext ((h'.2 g (g1.mono (copyAlg_mono (Clus.onRow_mono hB))).measurable g2 _ g3).trans (h.2 g g1.measurable g2 _ g3).symm)

/-- The image of a reading consists of functions on the image of the region. -/
theorem read_img {β : ι → κ} {B : Set (ι × Plane)} {J : S.L2 ι k →L[ℂ] S.L2 κ k} (h : S.IsReading k β B J) {X : Set (κ × Plane)} (hX : Clus.imgReg β B ⊆ X) :
    (S.EB k X).comp J = J := by
  refine Clus.eq_of_bdd fun f M hM => ?_
  obtain ⟨g, g1, g2, g3⟩ := Clus.bdd_rep (onRow (S.R k) B) f hM
  have h1 : J (S.EB k B f) = J f := congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 κ k => L f) h.1
  rw [ContinuousLinearMap.comp_apply, ← h1]
  refine (EB_eq_self_iff S k X _).2 ⟨fun σ => g (Clus.pull β σ), ?_, h.2 g g1.measurable g2 _ g3⟩
  refine (g1.measurable.comp (Clus.measurable_pull_sites β (onRow (S.R k) B))).mono (copyAlg_mono ?_) le_rfl
  rw [Clus.imgSites_onRow]
  exact Clus.onRow_mono hX

/-- Readings and translations. -/
theorem read_move {β : ι → κ} {B B' : Set (ι × Plane)} {J J' : S.L2 ι k →L[ℂ] S.L2 κ k} (h : S.IsReading k β B J) (h' : S.IsReading k β B' J') (hR : 0 < S.R k) (b : κ → ℤ × ℤ)
    (hB : {x : ι × Plane | (x.1, x.2 - (((b (β x.1)).1 : ℝ) / S.R k, ((b (β x.1)).2 : ℝ) / S.R k)) ∈ B} ⊆ B') :
    (S.moveN k b).comp J = J'.comp ((S.moveN k (b ∘ β)).comp (S.EB k B)) := by
  refine Clus.eq_of_bdd fun f M hM => ?_
  obtain ⟨g, g1, ⟨C, g2⟩, g3⟩ := Clus.bdd_rep (onRow (S.R k) B) f hM
  have h1 : J (S.EB k B f) = J f := congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 κ k => L f) h.1
  simp only [ContinuousLinearMap.comp_apply]
  rw [← h1]
  have e1 : S.moveN k b (J (S.EB k B f)) =ᵐ[S.lawN κ k] fun σ => g (Clus.pull β (shiftSpace b σ)) := by
    refine (compL2_ae (mp_space S k b) _).trans ?_
    exact (mp_space S k b).quasiMeasurePreserving.ae_eq_comp (h.2 g g1.measurable ⟨C, g2⟩ _ g3)
  have e2 : S.moveN k (b ∘ β) (S.EB k B f) =ᵐ[S.lawN ι k] fun σ => g (shiftSpace (b ∘ β) σ) := by
    refine (compL2_ae (mp_space S k (b ∘ β)) _).trans ?_
    exact (mp_space S k (b ∘ β)).quasiMeasurePreserving.ae_eq_comp g3
  have hm : Measurable[copyAlg (onRow (S.R k) B')] fun σ : ι → Spins => g (shiftSpace (b ∘ β) σ) := by
    have hR' : (0 : ℝ) < S.R k := Nat.cast_pos.2 hR
    have hs : Measurable[copyAlg (onRow (S.R k) B'), copyAlg (onRow (S.R k) B)] (shiftSpace (b ∘ β) : (ι → Spins) → ι → Spins) := by
      refine Clus.measurable_copyAlg_of fun z hz => ⟨(z.1, (z.2.1 + (b (β z.1)).1, z.2.2.1 + (b (β z.1)).2, z.2.2.2)), ⟨hz.1, hB ?_⟩, fun σ => rfl⟩
      have h3 := hz.2
      simp only [Set.mem_ofPred_eq, Prod.mk_sub_mk]
      have e3 : (((z.2.1 + (b (β z.1)).1 : ℤ) : ℝ) / S.R k - ((b (β z.1)).1 : ℝ) / S.R k) = (z.2.1 : ℝ) / S.R k := by push_cast; ring
      have e4 : (((z.2.2.1 + (b (β z.1)).2 : ℤ) : ℝ) / S.R k - ((b (β z.1)).2 : ℝ) / S.R k) = (z.2.2.1 : ℝ) / S.R k := by push_cast; ring
      rw [e3, e4]
      exact h3
    exact g1.measurable.comp hs
  exact Lp.ext (e1.trans (h'.2 _ hm ⟨C, fun σ => g2 _⟩ _ e2).symm)

end

end IsingCompleteness.Mot
