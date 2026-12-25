-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Graf2Base

/-!
# Tools for `Graf2`: other names of the points

A bijection `π : I ≃ K` of the points moves partitions, noise, weights and `R`. So a bound for every `Fin n` gives a bound for all types of points
with a bounded number of elements.
-/

@[expose] public section
namespace IsingCompleteness.Graf.G2
open scoped BigOperators InnerProductSpace
open MeasureTheory Finset
attribute [local instance] pne lpr

noncomputable section

/-- The mean over the noise does not depend on the names of the components. -/
lemma pm_equiv (T : Noise) {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J') (F : (J → ℝ) → ℝ) :
    ∫ u, F (fun j => u (e j)) ∂(pm T J') = ∫ h, F h ∂(pm T J) := by
  have h1 := (measurePreserving_piCongrLeft (α := fun _ : J' => ℝ) (fun _ : J' => T.law) e).integral_comp'
    (fun u : J' → ℝ => F fun j => u (e j))
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  refine congrArg F (funext fun j => ?_)
  rw [MeasurableEquiv.coe_piCongrLeft]
  exact Equiv.piCongrLeft_apply_apply (fun _ : J' => ℝ) e h j

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The images of sets as an isomorphism of orders. -/
def fso (π : I ≃ K) : Finset I ≃o Finset K where
  toEquiv := π.finsetCongr
  map_rel_iff' := by
    intro s t
    exact map_subset_map

/-- The image of a partition. -/
def trP (π : I ≃ K) (a : Part I) : Part K :=
  (a.map (fso π)).copy (by
    change (Finset.univ : Finset I).map π.toEmbedding = Finset.univ
    exact map_univ_equiv π)

lemma trP_parts (π : I ≃ K) (a : Part I) : (trP π a).parts = a.parts.map π.finsetCongr.toEmbedding := rfl

/-- The images of partitions as a bijection. -/
def trE (π : I ≃ K) : Part I ≃ Part K where
  toFun := trP π
  invFun := trP π.symm
  left_inv a := by
    refine Finpartition.ext ?_
    rw [trP_parts, trP_parts, map_map]
    ext C
    simp only [mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨D, hD, rfl⟩
      rw [map_map]
      simpa using hD
    · intro hC
      refine ⟨C, hC, ?_⟩
      rw [map_map]
      simp
  right_inv a := by
    refine Finpartition.ext ?_
    rw [trP_parts, trP_parts, map_map]
    ext C
    simp only [mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨D, hD, rfl⟩
      rw [map_map]
      simpa using hD
    · intro hC
      refine ⟨C, hC, ?_⟩
      rw [map_map]
      simp

lemma sum_trE (π : I ≃ K) (a : Part I) (f : Finset K → ℝ) :
    ∑ C ∈ (trE π a).parts, f C = ∑ C ∈ a.parts, f (C.map π.toEmbedding) := by
  change ∑ C ∈ (trP π a).parts, f C = _
  rw [trP_parts, sum_map]
  rfl

lemma card_trE (π : I ≃ K) (a : Part I) : (trE π a).parts.card = a.parts.card := by
  change (trP π a).parts.card = _
  rw [trP_parts, card_map]

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
lemma part_tr (π : I ≃ K) (E : K → ℝ) (k : K → V2) (C : Finset I) :
    part E k (C.map π.toEmbedding) = part (E ∘ π) (k ∘ π) C := by
  unfold part
  rw [sum_map, sum_map]
  rfl

lemma val_tr (π : I ≃ K) (ε : ℝ) (E : K → ℝ) (k : K → V2) (a : Part I) :
    val ε E k (trE π a) = val ε (E ∘ π) (k ∘ π) a := by
  unfold val
  rw [sum_trE, card_trE]
  simp only [part_tr]

lemma noisy_tr (π : I ≃ K) (ε σ : ℝ) (E : K → ℝ) (k : K → V2) (h : Finset K → ℝ) (a : Part I) :
    noisy ε σ E k h (trE π a) = noisy ε σ (E ∘ π) (k ∘ π) (fun C => h (π.finsetCongr C)) a := by
  unfold noisy
  rw [val_tr, sum_trE]
  rfl

lemma weight_tr (T : Noise) (π : I ≃ K) (ε σ : ℝ) (E : K → ℝ) (k : K → V2) (a : Part I) :
    weight T ε σ E k (trE π a) = weight T ε σ (E ∘ π) (k ∘ π) a := by
  rw [wit, wit, ← pm_equiv T π.finsetCongr]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have e : h ∈ win (nz ε σ E k) (trE π a) ↔ (fun C => h (π.finsetCongr C)) ∈ win (nz ε σ (E ∘ π) (k ∘ π)) a := by
    change (∀ b, b ≠ trE π a → noisy ε σ E k h b < noisy ε σ E k h (trE π a)) ↔
      ∀ b, b ≠ a → noisy ε σ (E ∘ π) (k ∘ π) (fun C => h (π.finsetCongr C)) b <
        noisy ε σ (E ∘ π) (k ∘ π) (fun C => h (π.finsetCongr C)) a
    rw [← (trE π).forall_congr_right]
    simp only [noisy_tr, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  by_cases h1 : h ∈ win (nz ε σ E k) (trE π a)
  · exact (Set.indicator_of_mem h1 1).trans (Set.indicator_of_mem (e.1 h1) 1).symm
  · exact (Set.indicator_of_notMem h1 1).trans (Set.indicator_of_notMem (fun h2 => h1 (e.2 h2)) 1).symm

lemma R_tr (T : Noise) (π : I ≃ K) (ε σ : ℝ) (E : K → ℝ) (k : K → V2) :
    R T ε σ E k = R T ε σ (E ∘ π) (k ∘ π) := by
  unfold R
  rw [← pm_equiv T π.finsetCongr]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  change (⨆ a : Part K, noisy ε σ E k h a) = ⨆ a : Part I, noisy ε σ (E ∘ π) (k ∘ π) (fun C => h (π.finsetCongr C)) a
  rw [← (trE π).iSup_comp]
  simp only [noisy_tr]

lemma relevant_tr (π : I ≃ K) (ε σ : ℝ) (E : K → ℝ) (k : K → V2) (a : Part I) :
    Relevant ε σ E k (trE π a) ↔ Relevant ε σ (E ∘ π) (k ∘ π) a := by
  unfold Relevant
  rw [← (trE π).forall_congr_right]
  simp only [val_tr, Fintype.card_congr π]

lemma etaSq_tr (π : I ≃ K) (ε σ : ℝ) (E : K → ℝ) (k η : K → V2) :
    etaSq ε σ E k η = etaSq ε σ (E ∘ π) (k ∘ π) (η ∘ π) := by
  classical
  unfold etaSq
  rw [← (trE π).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  have h1 := relevant_tr π ε σ E k a
  have h2 : ∑ C ∈ (trE π a).parts, ‖∑ c ∈ C, η c‖ ^ 2 = ∑ C ∈ a.parts, ‖∑ c ∈ C, (η ∘ π) c‖ ^ 2 := by
    rw [sum_trE]
    refine sum_congr rfl fun C _ => ?_
    rw [sum_map]
    rfl
  rw [h2]
  by_cases h : Relevant ε σ (E ∘ π) (k ∘ π) a
  · simp [h, h1.2 h]
  · have h3 : ¬ Relevant ε σ E k (trE π a) := mt h1.1 h
    simp [h, h3]

omit [DecidableEq I] [DecidableEq K] in
lemma admissible_tr (π : I ≃ K) {m Y : ℝ} {E : I → ℝ} (hE : Admissible m Y E) : Admissible m Y (E ∘ π.symm) :=
  ⟨fun c => hE.1 _, by
    rw [show ∑ c, (E ∘ π.symm) c = ∑ c, E c from π.symm.sum_comp E]
    exact hE.2⟩

omit [DecidableEq I] in
lemma card_adm {m Y : ℝ} (hm : 0 < m) {E : I → ℝ} (hE : Admissible m Y E) : Fintype.card I ≤ ⌊Y / m⌋₊ := by
  have h1 := card_nsmul_le_sum (univ : Finset I) E m fun c _ => hE.1 c
  rw [nsmul_eq_mul, card_univ] at h1
  exact Nat.le_floor ((le_div_iff₀ hm).2 (h1.trans hE.2))

omit [DecidableEq I] [DecidableEq K] in
/-- The new names as a linear isometry of the configurations. -/
def liso (π : I ≃ K) : ((I → ℝ) × (I → V2)) ≃ₗᵢ[ℝ] ((K → ℝ) × (K → V2)) :=
  LinearIsometryEquiv.ofBounds
    (LinearEquiv.prodCongr (LinearEquiv.funCongrLeft ℝ ℝ π.symm) (LinearEquiv.funCongrLeft ℝ V2 π.symm))
    (fun x => by
      refine max_le ?_ ?_
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => (norm_le_pi_norm x.1 (π.symm c)).trans (le_max_left _ _)
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => (norm_le_pi_norm x.2 (π.symm c)).trans (le_max_right _ _))
    (fun y => by
      refine max_le ?_ ?_
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => (norm_le_pi_norm y.1 (π c)).trans (le_max_left _ _)
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => (norm_le_pi_norm y.2 (π c)).trans (le_max_right _ _))

omit [DecidableEq I] [DecidableEq K] in
lemma liso_apply (π : I ≃ K) (x : (I → ℝ) × (I → V2)) : liso π x = (x.1 ∘ π.symm, x.2 ∘ π.symm) := rfl

/-- Finitely many constants have a common bound. -/
lemma uni (N : ℕ) {Q : ℕ → ℝ → Prop} (hQ : ∀ n D D', D ≤ D' → Q n D → Q n D') (h : ∀ n, ∃ D, Q n D) :
    ∃ D, ∀ n ≤ N, Q n D := by
  choose D hD using h
  refine ⟨∑ n ∈ range (N + 1), |D n|, fun n hn => hQ n _ _ ?_ (hD n)⟩
  exact (le_abs_self _).trans
    (single_le_sum (f := fun n => |D n|) (fun _ _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hn)))

/-- The same for a finite set of indices. -/
lemma unf {A : Type} [Fintype A] {Q : A → ℝ → Prop} (hQ : ∀ a D D', D ≤ D' → Q a D → Q a D') (h : ∀ a, ∃ D, Q a D) :
    ∃ D, ∀ a, Q a D := by
  choose D hD using h
  refine ⟨∑ a, |D a|, fun a => hQ a _ _ ?_ (hD a)⟩
  exact (le_abs_self _).trans (single_le_sum (f := fun a => |D a|) (fun _ _ => abs_nonneg _) (mem_univ a))
end
end IsingCompleteness.Graf.G2
