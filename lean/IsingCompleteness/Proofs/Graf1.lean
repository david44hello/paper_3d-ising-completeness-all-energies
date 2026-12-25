-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Probability.Independence.Basic
public import IsingCompleteness.Defs.Graf

/-!
# Relevant partitions: distances, merging, convexity, scales and far groups
-/

@[expose] public section

namespace IsingCompleteness.Graf
open scoped BigOperators InnerProductSpace
open MeasureTheory

section Comb
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma same_iff (a : Part ι) (x y : ι) : Same a x y ↔ x ∈ a.part y :=
  (a.mem_part_iff_exists).symm

private lemma same_symm {a : Part ι} {x y : ι} (h : Same a x y) : Same a y x := by
  obtain ⟨C, hC, h1, h2⟩ := h
  exact ⟨C, hC, h2, h1⟩

private lemma le_of_same {a b : Part ι} (h : ∀ x y, Same a x y → Same b x y) : a ≤ b := by
  intro C hC
  obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts hC
  refine ⟨b.part x, b.part_mem.2 (Finset.mem_univ x), fun y hy => ?_⟩
  exact (same_iff b y x).1 (same_symm (h x y ⟨C, hC, hx, hy⟩))

private lemma val_eq (ε : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) :
    val ε E k a = ∑ C ∈ a.parts, (part E k C - ε ^ 2) := by
  unfold val
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma noise_sum {h : Finset ι → ℝ} (hh : ∀ C, |h C| < 1) (a : Part ι) :
    |∑ C ∈ a.parts, h C| ≤ Fintype.card ι := by
  have h1 : |∑ C ∈ a.parts, h C| ≤ ∑ C ∈ a.parts, |h C| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ C ∈ a.parts, |h C| ≤ ∑ C ∈ a.parts, (1 : ℝ) := Finset.sum_le_sum fun C _ => (hh C).le
  have h3 : ∑ C ∈ a.parts, (1 : ℝ) = (a.parts.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h4 := a.card_parts_le_card
  rw [Finset.card_univ] at h4
  have h5 : (a.parts.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast h4
  linarith

private lemma relevant_of_max {ε σ : ℝ} (hσ : 0 < σ) {E : ι → ℝ} {k : ι → V2} {h : Finset ι → ℝ}
    (hh : ∀ C, |h C| < 1) {a : Part ι} (hmax : ∀ b, noisy ε σ E k h b ≤ noisy ε σ E k h a) :
    Relevant ε σ E k a := by
  intro b
  have h1 := hmax b
  unfold noisy at h1
  have hs : 0 ≤ σ * ε ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (noise_sum hh a)).2 hs
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 (noise_sum hh b)).1 hs
  linarith

private lemma exists_replace (a : Part ι) (S T : Finset (Finset ι)) (hS : S ⊆ a.parts) (h0 : ∅ ∉ T)
    (h1 : ∀ D ∈ T, ∀ x ∈ D, ∃ C ∈ S, x ∈ C) (h2 : ∀ C ∈ S, ∀ x ∈ C, ∃ D ∈ T, x ∈ D)
    (h3 : ∀ D ∈ T, ∀ D' ∈ T, ∀ x, x ∈ D → x ∈ D' → D = D') :
    ∃ b : Part ι, ∀ f : Finset ι → ℝ,
      ∑ C ∈ b.parts, f C = ∑ C ∈ a.parts, f C - ∑ C ∈ S, f C + ∑ D ∈ T, f D := by
  have hd : ∀ C ∈ a.parts, C ∉ S → ∀ D ∈ T, ∀ x ∈ C, x ∉ D := by
    intro C hC hCS D hD x hxC hxD
    obtain ⟨C', hC', hx'⟩ := h1 D hD x hxD
    refine hCS ?_
    rw [a.eq_of_mem_parts hC (hS hC') hxC hx']
    exact hC'
  refine ⟨Finpartition.ofExistsUnique ((a.parts \ S) ∪ T) (fun _ _ => Finset.subset_univ _) ?_ ?_,
    fun f => ?_⟩
  · intro x _
    obtain ⟨C, hC, hx⟩ := a.exists_mem (Finset.mem_univ x)
    by_cases hCS : C ∈ S
    · obtain ⟨D, hD, hxD⟩ := h2 C hCS x hx
      refine ⟨D, ⟨Finset.mem_union_right _ hD, hxD⟩, ?_⟩
      rintro D' ⟨hD', hxD'⟩
      rcases Finset.mem_union.1 hD' with h | h
      · exact absurd hxD (hd D' (Finset.mem_sdiff.1 h).1 (Finset.mem_sdiff.1 h).2 D hD x hxD')
      · exact h3 D' h D hD x hxD' hxD
    · refine ⟨C, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hC, hCS⟩), hx⟩, ?_⟩
      rintro D' ⟨hD', hxD'⟩
      rcases Finset.mem_union.1 hD' with h | h
      · exact a.eq_of_mem_parts (Finset.mem_sdiff.1 h).1 hC hxD' hx
      · exact absurd hxD' (hd C hC hCS D' h x hx)
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact a.empty_notMem_parts (Finset.mem_sdiff.1 h).1
    · exact h0 h
  · have hdis : Disjoint (a.parts \ S) T := by
      refine Finset.disjoint_left.2 fun C hC hCT => ?_
      obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts (Finset.mem_sdiff.1 hC).1
      exact hd C (Finset.mem_sdiff.1 hC).1 (Finset.mem_sdiff.1 hC).2 C hCT x hx hx
    change ∑ C ∈ (a.parts \ S) ∪ T, f C = _
    rw [Finset.sum_union hdis, ← Finset.sum_sdiff hS]
    ring

/-! ### Partitions and maps of the points -/

private lemma same_trans {a : Part ι} {x y z : ι} (h : Same a x y) (h' : Same a y z) : Same a x z := by
  obtain ⟨C, hC, h1, h2⟩ := h
  obtain ⟨D, hD, h3, h4⟩ := h'
  obtain rfl := a.eq_of_mem_parts hC hD h2 h3
  exact ⟨C, hC, h1, h4⟩

private lemma ext_same {a b : Part ι} (h : ∀ x y, Same a x y ↔ Same b x y) : a = b :=
  le_antisymm (le_of_same fun x y => (h x y).1) (le_of_same fun x y => (h x y).2)

private lemma same_ofSetoid (r : Setoid ι) {_ : DecidableRel r.r} (x y : ι) : Same (Finpartition.ofSetoid r) x y ↔ r x y := by
  rw [same_iff, Finpartition.mem_part_ofSetoid_iff_rel]
  exact ⟨r.symm, r.symm⟩

private lemma same_pullback (π : ι → κ) (b : Part κ) (x y : ι) : Same (pullback π b) x y ↔ Same b (π x) (π y) := by
  unfold pullback
  exact same_ofSetoid _ x y

private lemma mem_parts_iff (a : Part ι) (C : Finset ι) : C ∈ a.parts ↔ ∃ x, C = a.part x :=
  ⟨fun hC => by
    obtain ⟨x, hx⟩ := a.nonempty_of_mem_parts hC
    exact ⟨x, (a.part_eq_of_mem hC hx).symm⟩, fun ⟨x, h⟩ => h ▸ a.part_mem.2 (Finset.mem_univ x)⟩

/-- The points whose image lies in `D`. -/
private def pre (π : ι → κ) (D : Finset κ) : Finset ι := Finset.univ.filter fun c => π c ∈ D

private lemma mem_pre {π : ι → κ} {D : Finset κ} {c : ι} : c ∈ pre π D ↔ π c ∈ D := by simp [pre]

private lemma parts_pullback {π : ι → κ} (hπ : Function.Surjective π) (b : Part κ) : (pullback π b).parts = b.parts.image (pre π) := by
  have key : ∀ x, (pullback π b).part x = pre π (b.part (π x)) := fun x => by
    ext y
    rw [← same_iff, same_pullback, same_iff, mem_pre]
  ext C
  rw [mem_parts_iff, Finset.mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, b.part_mem.2 (Finset.mem_univ _), (key x).symm⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_parts_iff b D).1 hD
    obtain ⟨x, rfl⟩ := hπ u
    exact ⟨x, (key x).symm⟩

private lemma pre_injective {π : ι → κ} (hπ : Function.Surjective π) : Function.Injective (pre π) := by
  intro D D' h
  ext u
  obtain ⟨x, rfl⟩ := hπ u
  rw [← mem_pre, h, mem_pre]

private lemma noisy_pullback {π : ι → κ} (hπ : Function.Surjective π) {E : ι → ℝ} {k : ι → V2} {E' : κ → ℝ} {k' : κ → V2} (hM : Merged π E k E' k')
    (ε σ : ℝ) (h : Finset ι → ℝ) (b : Part κ) : noisy ε σ E k h (pullback π b) = noisy ε σ E' k' (h ∘ pre π) b := by
  have h1 : ∀ D : Finset κ, part E k (pre π D) = part E' k' D := fun D => by
    unfold part pre
    rw [← Finset.sum_fiberwise_eq_sum_filter, ← Finset.sum_fiberwise_eq_sum_filter, Finset.sum_congr rfl fun j _ => hM.1 j,
      Finset.sum_congr rfl fun j _ => hM.2 j]
  unfold noisy val
  rw [parts_pullback hπ, Finset.sum_image (pre_injective hπ).injOn, Finset.sum_image (pre_injective hπ).injOn,
    Finset.card_image_of_injective _ (pre_injective hπ)]
  simp only [h1, Function.comp_apply]

private lemma pullback_injective {π : ι → κ} (hπ : Function.Surjective π) : Function.Injective (pullback π) := fun b b' h => ext_same fun u v => by
  obtain ⟨x, rfl⟩ := hπ u
  obtain ⟨y, rfl⟩ := hπ v
  rw [← same_pullback, h, same_pullback]

private lemma exists_pullback {π : ι → κ} (hπ : Function.Surjective π) (a : Part ι) (h : ∀ x y, π x = π y → Same a x y) : ∃ b, a = pullback π b := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  refine ⟨pullback s a, ext_same fun x y => ?_⟩
  rw [same_pullback, same_pullback]
  have h1 : ∀ z, Same a z (s (π z)) := fun z => h _ _ (hs (π z)).symm
  exact ⟨fun g => same_trans (same_trans (same_symm (h1 x)) g) (h1 y), fun g => same_trans (same_trans (h1 x) g) (same_symm (h1 y))⟩

/-! ### Partitions that do not join different groups -/

end Comb

section Geom
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def cen (E : ι → ℝ) (k : ι → V2) (C : Finset ι) : V2 := (∑ c ∈ C, E c)⁻¹ • ∑ c ∈ C, k c

private lemma sum_k {E : ι → ℝ} (k : ι → V2) {C : Finset ι} (h : 0 < ∑ c ∈ C, E c) :
    ∑ c ∈ C, k c = (∑ c ∈ C, E c) • cen E k C := by
  unfold cen
  rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

private lemma cen_single (E : ι → ℝ) (k : ι → V2) (c : ι) : cen E k {c} = pos E k c := by
  unfold cen pos
  rw [Finset.sum_singleton, Finset.sum_singleton]

private lemma two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : V2) :
    ‖a • x‖ ^ 2 / a + ‖b • y‖ ^ 2 / b - ‖a • x + b • y‖ ^ 2 / (a + b) = a * b / (a + b) * ‖x - y‖ ^ 2 := by
  have hab : 0 < a + b := by positivity
  have hx : ‖a • x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hy : ‖b • y‖ ^ 2 = b ^ 2 * ‖y‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hx, hy]
  field_simp
  ring

private lemma part_union {E : ι → ℝ} (k : ι → V2) {A B : Finset ι} (hd : Disjoint A B)
    (hA : 0 < ∑ c ∈ A, E c) (hB : 0 < ∑ c ∈ B, E c) :
    part E k A + part E k B - part E k (A ∪ B) =
      (∑ c ∈ A, E c) * (∑ c ∈ B, E c) / (∑ c ∈ A, E c + ∑ c ∈ B, E c) * ‖cen E k A - cen E k B‖ ^ 2 := by
  unfold part
  rw [Finset.sum_union hd, Finset.sum_union hd, sum_k k hA, sum_k k hB]
  exact two _ _ hA hB _ _

private lemma cen_diff {E : ι → ℝ} (k : ι → V2) {A : Finset ι} {c : ι} (hc : c ∉ A)
    (hA : 0 < ∑ c ∈ A, E c) (he : 0 < E c) :
    ‖cen E k (A ∪ {c}) - pos E k c‖ = (∑ c ∈ A, E c) / (∑ c ∈ A, E c + E c) * ‖cen E k A - pos E k c‖ := by
  have hd : Disjoint A {c} := Finset.disjoint_singleton_right.2 hc
  have hk : k c = E c • pos E k c := by
    unfold pos
    rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  have h : cen E k (A ∪ {c}) - pos E k c =
      ((∑ c ∈ A, E c) / (∑ c ∈ A, E c + E c)) • (cen E k A - pos E k c) := by
    have h1 : cen E k (A ∪ {c}) =
        (∑ c ∈ A, E c + E c)⁻¹ • ((∑ c ∈ A, E c) • cen E k A + E c • pos E k c) := by
      rw [← hk, ← sum_k k hA]
      unfold cen
      rw [Finset.sum_union hd, Finset.sum_union hd, Finset.sum_singleton, Finset.sum_singleton]
    rw [h1]
    generalize cen E k A = u
    generalize pos E k c = v
    generalize (∑ c ∈ A, E c) = s at *
    generalize E c = e at *
    have hse : s + e ≠ 0 := by positivity
    have h2 : (s + e)⁻¹ * e = 1 - s / (s + e) := by
      field_simp
      ring
    rw [smul_add, smul_smul, smul_smul, h2, sub_smul, one_smul, smul_sub, inv_mul_eq_div]
    abel
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma take_out {E : ι → ℝ} (k : ι → V2) {A : Finset ι} {c : ι} (hc : c ∉ A)
    (hA : 0 < ∑ c ∈ A, E c) (he : 0 < E c) :
    part E k A + part E k {c} - part E k (A ∪ {c}) =
      E c * (1 + E c / ∑ c ∈ A, E c) * ‖cen E k (A ∪ {c}) - pos E k c‖ ^ 2 := by
  have hd : Disjoint A {c} := Finset.disjoint_singleton_right.2 hc
  rw [part_union k hd hA (by rw [Finset.sum_singleton]; exact he), cen_diff k hc hA he, cen_single,
    Finset.sum_singleton]
  generalize ‖cen E k A - pos E k c‖ = r
  generalize (∑ c ∈ A, E c) = s at *
  generalize E c = e at *
  field_simp

private lemma erase_union {C : Finset ι} {c : ι} (hc : c ∈ C) : C.erase c ∪ {c} = C := by
  ext x
  by_cases h : x = c <;> simp [h, hc]

private lemma sum_pos' {E : ι → ℝ} (hE : ∀ c, 0 < E c) {C : Finset ι} (hC : C.Nonempty) : 0 < ∑ c ∈ C, E c :=
  Finset.sum_pos (fun c _ => hE c) hC

private lemma upper_step {ε σ : ℝ} {E : ι → ℝ} (hE : ∀ c, 0 < E c) {k : ι → V2} {a : Part ι}
    (ha : Relevant ε σ E k a) {C : Finset ι} (hC : C ∈ a.parts) {c : ι} (hc : c ∈ C) (hσ : 0 < σ) :
    E c * ‖cen E k C - pos E k c‖ ^ 2 ≤ ε ^ 2 + 2 * σ * ε ^ 2 * (Fintype.card ι + 1) := by
  have hκ : 0 ≤ 2 * σ * ε ^ 2 * ((Fintype.card ι : ℝ) + 1) := by positivity
  have hεε : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hU := erase_union hc
  by_cases hA : (C.erase c).Nonempty
  · have hcA : c ∉ C.erase c := Finset.notMem_erase c C
    have hne : C.erase c ≠ {c} := fun h => hcA (by rw [h]; exact Finset.mem_singleton_self c)
    obtain ⟨b, hb⟩ := exists_replace a {C} {C.erase c, {c}} (by simpa using hC) (by
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact hA.ne_empty h.symm
        · exact Finset.singleton_ne_empty c (Finset.mem_singleton.1 h).symm)
      (by
        intro D hD x hx
        refine ⟨C, Finset.mem_singleton_self C, ?_⟩
        rcases Finset.mem_insert.1 hD with rfl | h
        · exact Finset.mem_of_mem_erase hx
        · rw [Finset.mem_singleton.1 h, Finset.mem_singleton] at hx
          rw [hx]
          exact hc)
      (by
        intro C' hC' x hx
        rw [Finset.mem_singleton.1 hC'] at hx
        by_cases h : x = c
        · exact ⟨{c}, by simp, by simp [h]⟩
        · exact ⟨C.erase c, by simp, Finset.mem_erase.2 ⟨h, hx⟩⟩)
      (by
        intro D hD D' hD' x hx hx'
        rcases Finset.mem_insert.1 hD with rfl | h <;> rcases Finset.mem_insert.1 hD' with rfl | h'
        · rfl
        · rw [Finset.mem_singleton.1 h', Finset.mem_singleton] at hx'
          rw [hx'] at hx
          exact absurd hx hcA
        · rw [Finset.mem_singleton.1 h, Finset.mem_singleton] at hx
          rw [hx] at hx'
          exact absurd hx' hcA
        · rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 h'])
    have h1 := ha b
    rw [val_eq, val_eq, hb, Finset.sum_singleton, Finset.sum_pair hne] at h1
    have hs := sum_pos' hE hA
    have h2 := take_out k hcA hs (hE c)
    rw [hU] at h2
    have h3 : E c * ‖cen E k C - pos E k c‖ ^ 2 ≤
        E c * (1 + E c / ∑ c ∈ C.erase c, E c) * ‖cen E k C - pos E k c‖ ^ 2 := by
      have h4 : 0 ≤ E c / ∑ c ∈ C.erase c, E c := (div_pos (hE c) hs).le
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [hE c, mul_nonneg (hE c).le h4]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.empty_union] at hU
    rw [← hU, cen_single, sub_self, norm_zero]
    nlinarith

private lemma merge_step {ε σ Y : ℝ} {E : ι → ℝ} (hE : ∀ c, 0 < E c) (hY : ∑ c, E c ≤ Y) {k : ι → V2}
    {a : Part ι} (ha : Relevant ε σ E k a) {C C' : Finset ι} (hC : C ∈ a.parts) (hC' : C' ∈ a.parts)
    (hne : C ≠ C') :
    ε ^ 2 - Y * ‖cen E k C - cen E k C'‖ ^ 2 ≤ 2 * σ * ε ^ 2 * (Fintype.card ι + 1) := by
  have hdis : Disjoint C C' :=
    Finset.disjoint_left.2 fun x hx hx' => hne (a.eq_of_mem_parts hC hC' hx hx')
  have hn := a.nonempty_of_mem_parts hC
  have hn' := a.nonempty_of_mem_parts hC'
  obtain ⟨b, hb⟩ := exists_replace a {C, C'} {C ∪ C'} (by
      intro D hD
      rcases Finset.mem_insert.1 hD with rfl | h
      · exact hC
      · rw [Finset.mem_singleton.1 h]
        exact hC')
    (by
      intro h
      obtain ⟨x, hx⟩ := hn
      have hx' := Finset.mem_union_left C' hx
      rw [← Finset.mem_singleton.1 h] at hx'
      exact Finset.notMem_empty x hx')
    (by
      intro D hD x hx
      rw [Finset.mem_singleton.1 hD] at hx
      rcases Finset.mem_union.1 hx with h | h
      · exact ⟨C, by simp, h⟩
      · exact ⟨C', by simp, h⟩)
    (by
      intro D hD x hx
      refine ⟨C ∪ C', Finset.mem_singleton_self _, ?_⟩
      rcases Finset.mem_insert.1 hD with rfl | h
      · exact Finset.mem_union_left _ hx
      · rw [Finset.mem_singleton.1 h] at hx
        exact Finset.mem_union_right _ hx)
    (by
      intro D hD D' hD' x _ _
      rw [Finset.mem_singleton.1 hD, Finset.mem_singleton.1 hD'])
  have h1 := ha b
  rw [val_eq, val_eq, hb, Finset.sum_singleton, Finset.sum_pair hne] at h1
  have hs := sum_pos' hE hn
  have hs' := sum_pos' hE hn'
  have h2 := part_union k hdis hs hs'
  have h3 : ∑ c ∈ C', E c ≤ Y :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C') fun c _ _ => (hE c).le).trans hY
  have h4 : (∑ c ∈ C, E c) * (∑ c ∈ C', E c) / (∑ c ∈ C, E c + ∑ c ∈ C', E c) ≤ Y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖cen E k C - cen E k C'‖)
  linarith

private lemma move_step {ε σ : ℝ} {E : ι → ℝ} (hE : ∀ c, 0 < E c) {k : ι → V2}
    {a : Part ι} (ha : Relevant ε σ E k a) {C C' : Finset ι} (hC : C ∈ a.parts) (hC' : C' ∈ a.parts)
    (hne : C ≠ C') {c : ι} (hc : c ∈ C) (hA : (C.erase c).Nonempty) :
    E c * (1 + E c / ∑ c ∈ C.erase c, E c) * ‖cen E k C - pos E k c‖ ^ 2 -
      E c * ‖cen E k C' - pos E k c‖ ^ 2 ≤ 2 * σ * ε ^ 2 * (Fintype.card ι + 1) := by
  have hdis : ∀ x, x ∈ C → x ∉ C' := fun x hx hx' => hne (a.eq_of_mem_parts hC hC' hx hx')
  have hU := erase_union hc
  have hcA : c ∉ C.erase c := Finset.notMem_erase c C
  have hcC' : c ∉ C' := hdis c hc
  have hn' := a.nonempty_of_mem_parts hC'
  have hdis' : ∀ x, x ∈ C.erase c → x ∉ C' ∪ {c} := by
    intro x hx hx'
    rcases Finset.mem_union.1 hx' with h | h
    · exact hdis x (Finset.mem_of_mem_erase hx) h
    · exact Finset.ne_of_mem_erase hx (Finset.mem_singleton.1 h)
  have hne' : C.erase c ≠ C' ∪ {c} := by
    intro h
    obtain ⟨x, hx⟩ := hA
    exact hdis' x hx (h ▸ hx)
  obtain ⟨b, hb⟩ := exists_replace a {C, C'} {C.erase c, C' ∪ {c}} (by
      intro D hD
      rcases Finset.mem_insert.1 hD with rfl | h
      · exact hC
      · rw [Finset.mem_singleton.1 h]
        exact hC')
    (by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hA.ne_empty h.symm
      · have hx' : c ∈ C' ∪ {c} := by simp
        rw [← Finset.mem_singleton.1 h] at hx'
        exact Finset.notMem_empty c hx')
    (by
      intro D hD x hx
      rcases Finset.mem_insert.1 hD with rfl | h
      · exact ⟨C, by simp, Finset.mem_of_mem_erase hx⟩
      · rw [Finset.mem_singleton.1 h] at hx
        rcases Finset.mem_union.1 hx with h | h
        · exact ⟨C', by simp, h⟩
        · rw [Finset.mem_singleton.1 h]
          exact ⟨C, by simp, hc⟩)
    (by
      intro D hD x hx
      rcases Finset.mem_insert.1 hD with rfl | h
      · by_cases h : x = c
        · exact ⟨C' ∪ {c}, by simp, by simp [h]⟩
        · exact ⟨D.erase c, by simp, Finset.mem_erase.2 ⟨h, hx⟩⟩
      · rw [Finset.mem_singleton.1 h] at hx
        exact ⟨C' ∪ {c}, by simp, Finset.mem_union_left _ hx⟩)
    (by
      intro D hD D' hD' x hx hx'
      rcases Finset.mem_insert.1 hD with h1 | h1 <;> rcases Finset.mem_insert.1 hD' with h2 | h2
      · rw [h1, h2]
      · rw [h1] at hx
        rw [Finset.mem_singleton.1 h2] at hx'
        exact absurd hx' (hdis' x hx)
      · rw [h2] at hx'
        rw [Finset.mem_singleton.1 h1] at hx
        exact absurd hx (hdis' x hx')
      · rw [Finset.mem_singleton.1 h1, Finset.mem_singleton.1 h2])
  have h1 := ha b
  rw [val_eq, val_eq, hb, Finset.sum_pair hne, Finset.sum_pair hne'] at h1
  have hs := sum_pos' hE hA
  have hs' := sum_pos' hE hn'
  have h2 := take_out k hcA hs (hE c)
  rw [hU] at h2
  have he : 0 < ∑ x ∈ ({c} : Finset ι), E x := by
    rw [Finset.sum_singleton]
    exact hE c
  have h3 := part_union k (Finset.disjoint_singleton_right.2 hcC') hs' he
  rw [cen_single, Finset.sum_singleton] at h3
  have h4 : (∑ c ∈ C', E c) * E c / (∑ c ∈ C', E c + E c) ≤ E c := by
    rw [div_le_iff₀ (add_pos hs' (hE c))]
    nlinarith [hE c, mul_pos (hE c) (hE c)]
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖cen E k C' - pos E k c‖)
  linarith

private lemma move_aux {m₀ ε τ q g κ e p r r' : ℝ} (hm : 0 < m₀) (hτε : 0 < τ * ε) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hg0 : 0 < g) (hg2 : g ≤ m₀ * q * τ ^ 2 / 2) (he : m₀ ≤ e) (hqp : q ≤ p)
    (V : e * (1 + p) * r ^ 2 - e * r' ^ 2 ≤ κ) (hκ : κ ≤ g / 2 * ε ^ 2) (hr : τ * ε ≤ r) (hr0' : 0 ≤ r')
    (ht : r' ≤ r + q / 8 * τ * ε) (hε : 0 < ε) : False := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : q / 8 * (τ * ε) ≤ q / 8 * r := mul_le_mul_of_nonneg_left hr (by positivity)
  have h2 : r' ≤ (1 + q / 8) * r := by linarith
  have h3 : r' ^ 2 ≤ ((1 + q / 8) * r) ^ 2 := pow_le_pow_left₀ hr0' h2 2
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have h4 : q / 2 * r ^ 2 ≤ (1 + p) * r ^ 2 - r' ^ 2 := by
    have h5 : q * r ^ 2 ≤ p * r ^ 2 := mul_le_mul_of_nonneg_right hqp hr2
    have h6 : q * q * r ^ 2 ≤ 1 * q * r ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq1 hq0.le) hr2
    have h7 : 0 ≤ q * r ^ 2 := by positivity
    have h8 : ((1 + q / 8) * r) ^ 2 = r ^ 2 + 1 / 4 * (q * r ^ 2) + 1 / 64 * (q * q * r ^ 2) := by ring
    rw [h8] at h3
    linarith
  have h5 : (τ * ε) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hτε.le hr 2
  have h6 : q / 2 * (τ * ε) ^ 2 ≤ (1 + p) * r ^ 2 - r' ^ 2 :=
    (mul_le_mul_of_nonneg_left h5 (by positivity)).trans h4
  have h7 : m₀ * (q / 2 * (τ * ε) ^ 2) ≤ e * ((1 + p) * r ^ 2 - r' ^ 2) :=
    mul_le_mul he h6 (by positivity) (hm.le.trans he)
  have h8 := mul_le_mul_of_nonneg_right hg2 hε2.le
  have h9 : 0 < g * ε ^ 2 := by positivity
  linarith

private lemma lower_aux {m₀ Y ε σ τ q g : ℝ} (hm : 0 < m₀) (hY : m₀ ≤ Y) (hε : 0 < ε) (hτ : 0 < τ)
    (hq : q = m₀ / Y) (hYτ : Y * τ ^ 2 ≤ 1 / 25) (hg0 : 0 < g) (hg1 : g ≤ 1 / 2) (hg2 : g ≤ m₀ * q * τ ^ 2 / 2)
    {E : ι → ℝ} (hE : Admissible m₀ Y E) {k : ι → V2} {a : Part ι} (ha : Relevant ε σ E k a)
    (hκ : 2 * σ * ε ^ 2 * ((Fintype.card ι : ℝ) + 1) ≤ g / 2 * ε ^ 2)
    {C C' : Finset ι} (hC : C ∈ a.parts) (hC' : C' ∈ a.parts) (hne : C ≠ C') {c c' : ι} (hc : c ∈ C)
    (hr : ‖cen E k C' - pos E k c'‖ ≤ ‖cen E k C - pos E k c‖)
    (hd : ‖pos E k c - pos E k c'‖ < q / 8 * τ * ε) : False := by
  have hY0 : 0 < Y := hm.trans_le hY
  have hE0 : ∀ c, 0 < E c := fun c => hm.trans_le (hE.1 c)
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hY0]; exact hY
  have hε2 : 0 < ε ^ 2 := by positivity
  have hτε : 0 < τ * ε := by positivity
  have t1 : ‖cen E k C' - pos E k c‖ ≤ ‖cen E k C' - pos E k c'‖ + ‖pos E k c' - pos E k c‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (pos E k c') (pos E k c)] at t1
  have t2 : ‖cen E k C - cen E k C'‖ ≤ ‖cen E k C - pos E k c‖ + ‖pos E k c - cen E k C'‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (pos E k c) (cen E k C')] at t2
  have hd0 := norm_nonneg (pos E k c - pos E k c')
  have hR0 := norm_nonneg (cen E k C - cen E k C')
  have hr0 := norm_nonneg (cen E k C - pos E k c)
  have hr0' := norm_nonneg (cen E k C' - pos E k c)
  have M := merge_step hE0 hE.2 ha hC hC' hne
  have hV := fun hA => move_step hE0 ha hC hC' hne hc hA
  by_cases hrτ : ‖cen E k C - pos E k c‖ < τ * ε
  · have hq8 : q / 8 * (τ * ε) ≤ 1 * (τ * ε) := mul_le_mul_of_nonneg_right (by linarith) hτε.le
    have h1 : ‖cen E k C - cen E k C'‖ ≤ 3 * (τ * ε) := by linarith
    have h2 : ‖cen E k C - cen E k C'‖ ^ 2 ≤ (3 * (τ * ε)) ^ 2 := pow_le_pow_left₀ hR0 h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hY0.le
    have h4 : Y * (3 * (τ * ε)) ^ 2 ≤ 9 / 25 * ε ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_right hYτ hε2.le
      have h6 : Y * (3 * (τ * ε)) ^ 2 = 9 * (Y * τ ^ 2 * ε ^ 2) := by ring
      rw [h6]
      linarith
    have h5 : g * ε ^ 2 ≤ 1 / 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hg1 hε2.le
    linarith
  · have hrτ' := not_lt.1 hrτ
    have hA : (C.erase c).Nonempty := by
      by_contra hA
      rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hU := erase_union hc
      rw [hA, Finset.empty_union] at hU
      rw [← hU, cen_single, sub_self, norm_zero] at hrτ'
      linarith
    have V := hV hA
    have hs := sum_pos' hE0 hA
    have hsY : ∑ c ∈ C.erase c, E c ≤ Y :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => (hE0 c).le).trans hE.2
    have hqe : q ≤ E c / ∑ c ∈ C.erase c, E c := by
      rw [hq, div_le_div_iff₀ hY0 hs]
      nlinarith [hE.1 c, hE0 c]
    have he := hE.1 c
    have he0 := hE0 c
    exact move_aux hm hτε hq0 hq1 hg0 hg2 (hE.1 c) hqe V hκ hrτ' hr0' (t1.trans (add_le_add hr hd.le)) hε

end Geom

/-- Points in one cluster of a relevant partition are close, points in different clusters are not. -/
theorem relevant_geometry (m₀ Y : ℝ) (hm : 0 < m₀) (hY : m₀ ≤ Y) : ∃ σ₀ c C : ℝ, 0 < σ₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι), 0 < ε → 0 < σ → σ ≤ σ₀ → Admissible m₀ Y E →
      Relevant ε σ E k a → ∀ x y : ι, (Same a x y → ‖pos E k x - pos E k y‖ ≤ C * ε) ∧ (¬ Same a x y → c * ε ≤ ‖pos E k x - pos E k y‖) := by
  have hY0 : 0 < Y := hm.trans_le hY
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 1 / (5 * (1 + Y)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = m₀ / Y := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = min (1 / 2) (m₀ * q * τ ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Y / m₀ + 1 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hW0 : 0 < W := by rw [hW]; positivity
  have hg0 : 0 < g := by rw [hg]; exact lt_min (by norm_num) (by positivity)
  have hg1 : g ≤ 1 / 2 := by rw [hg]; exact min_le_left _ _
  have hg2 : g ≤ m₀ * q * τ ^ 2 / 2 := by rw [hg]; exact min_le_right _ _
  have hYτ : Y * τ ^ 2 ≤ 1 / 25 := by
    have h1 : (5 * (1 + Y)) * τ = 1 := by rw [hτ]; field_simp
    have h2 : ((5 * (1 + Y)) * τ) ^ 2 = 1 := by rw [h1]; norm_num
    have h3 : 0 ≤ (1 + Y + Y ^ 2) * τ ^ 2 := by positivity
    nlinarith
  refine ⟨g / (4 * W), q / 8 * τ, 2 * (1 + 2 / m₀), by positivity, by positivity, by positivity, ?_⟩
  intro ι _ _ ε σ E k a hε hσ hσ₀ hE ha x y
  have hE0 : ∀ c, 0 < E c := fun c => hm.trans_le (hE.1 c)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hn : (Fintype.card ι : ℝ) + 1 ≤ W := by
    have h1 := Finset.card_nsmul_le_sum (Finset.univ : Finset ι) E m₀ fun c _ => hE.1 c
    rw [nsmul_eq_mul, Finset.card_univ] at h1
    have h2 : (Fintype.card ι : ℝ) ≤ Y / m₀ := (le_div_iff₀ hm).2 (h1.trans hE.2)
    rw [hW]
    linarith
  have hκ : 2 * σ * ε ^ 2 * ((Fintype.card ι : ℝ) + 1) ≤ g / 2 * ε ^ 2 := by
    have h1 : σ * ((Fintype.card ι : ℝ) + 1) ≤ g / (4 * W) * W :=
      mul_le_mul hσ₀ hn (by positivity) (by positivity)
    have h2 : g / (4 * W) * W = g / 4 := by field_simp
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 hε2.le
    nlinarith
  constructor
  · rintro ⟨C, hC, hx, hy⟩
    have key : ∀ c ∈ C, ‖cen E k C - pos E k c‖ ≤ (1 + 2 / m₀) * ε := by
      intro c hc
      have h1 := upper_step hE0 ha hC hc hσ
      have h2 := mul_le_mul_of_nonneg_right (hE.1 c) (sq_nonneg ‖cen E k C - pos E k c‖)
      by_contra hlt
      have h3 := pow_lt_pow_left₀ (not_le.1 hlt) (by positivity) two_ne_zero
      have h4 := mul_lt_mul_of_pos_left h3 hm
      have h5 : m₀ * ((1 + 2 / m₀) * ε) ^ 2 = (m₀ + 4 / m₀) * ε ^ 2 + 4 * ε ^ 2 := by
        field_simp
        ring
      have h6 : 0 < (m₀ + 4 / m₀) * ε ^ 2 := by positivity
      have h7 : g / 2 * ε ^ 2 ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hε2.le
      rw [h5] at h4
      linarith
    have t : ‖pos E k x - pos E k y‖ ≤ ‖pos E k x - cen E k C‖ + ‖cen E k C - pos E k y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (pos E k x) (cen E k C)] at t
    have h1 := key x hx
    have h2 := key y hy
    linarith
  · intro hxy
    by_contra hlt
    have hd := not_le.1 hlt
    have hC : a.part x ∈ a.parts := a.part_mem.2 (Finset.mem_univ x)
    have hC' : a.part y ∈ a.parts := a.part_mem.2 (Finset.mem_univ y)
    have hx : x ∈ a.part x := a.mem_part (Finset.mem_univ x)
    have hy : y ∈ a.part y := a.mem_part (Finset.mem_univ y)
    have hne : a.part x ≠ a.part y := fun h => hxy ⟨a.part x, hC, hx, by rw [h]; exact hy⟩
    rcases le_total ‖cen E k (a.part y) - pos E k y‖ ‖cen E k (a.part x) - pos E k x‖ with h | h
    · exact lower_aux hm hY hε hτ0 hq hYτ hg0 hg1 hg2 hE ha hκ hC hC' hne hx h hd
    · rw [norm_sub_rev] at hd
      exact lower_aux hm hY hε hτ0 hq hYτ hg0 hg1 hg2 hE ha hκ hC' hC hne.symm hy h hd

section
variable (θ : Noise) {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma law_univ : θ.law Set.univ = 1 := by
  have hi : Integrable θ.den := by
    by_contra h
    have h1 := θ.mass
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  unfold Noise.law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall θ.nonneg), θ.mass, ENNReal.ofReal_one]

private instance law_prob : IsProbabilityMeasure θ.law := ⟨law_univ θ⟩

private lemma law_abs : ∀ᵐ x ∂θ.law, |x| < 1 := by
  unfold Noise.law
  rw [ae_withDensity_iff θ.smooth.continuous.measurable.ennreal_ofReal]
  refine Filter.Eventually.of_forall fun x hx => (θ.pos x).1 ?_
  by_contra h
  exact hx (ENNReal.ofReal_of_nonpos (not_lt.1 h))

private lemma ae_bound (β : Type) [Fintype β] :
    ∀ᵐ h ∂(Measure.pi fun _ : β => θ.law), ∀ C, |h C| < 1 := by
  rw [ae_all_iff]
  intro C
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : β => θ.law) (i := C)).eventually (law_abs θ)

private lemma exists_of_weight {ε σ : ℝ} {E : ι → ℝ} {k : ι → V2} {a : Part ι} (hw : weight θ ε σ E k a ≠ 0) :
    ∃ h : Finset ι → ℝ, (∀ C, |h C| < 1) ∧ ∀ b, noisy ε σ E k h b ≤ noisy ε σ E k h a := by
  by_contra hne
  refine hw ?_
  have h0 : (Measure.pi fun _ : Finset ι => θ.law)
      {h | ∀ b, b ≠ a → noisy ε σ E k h b < noisy ε σ E k h a} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_bound θ (Finset ι)).mono fun h hh hS => hne ⟨h, hh, fun b => ?_⟩)
    have hS' : ∀ b, b ≠ a → noisy ε σ E k h b < noisy ε σ E k h a := hS
    by_cases hb : b = a
    · rw [hb]
    · exact (hS' b hb).le
  unfold weight
  rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- Only relevant partitions have a positive weight. -/
theorem relevant_of_weight (ε σ : ℝ) (hσ : 0 < σ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) (h : weight θ ε σ E k a ≠ 0) :
    Relevant ε σ E k a := by
  obtain ⟨f, hf, hmax⟩ := exists_of_weight θ h
  exact relevant_of_max hσ hf hmax

theorem weight_nonneg (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : 0 ≤ weight θ ε σ E k a := measureReal_nonneg

private lemma noisy_measurable (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : Measurable fun h : Finset ι → ℝ => noisy ε σ E k h a := by
  unfold noisy
  exact measurable_const.add ((Finset.measurable_fun_sum _ fun C _ => measurable_pi_apply C).const_mul _)

/-- The noise for which `a` wins. -/
private def win (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : Set (Finset ι → ℝ) := {h | ∀ b, b ≠ a → noisy ε σ E k h b < noisy ε σ E k h a}

private lemma win_measurable (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (a : Part ι) : MeasurableSet (win ε σ E k a) := by
  have h1 : win ε σ E k a = ⋂ b, ⋂ (_ : b ≠ a), {h | noisy ε σ E k h b < noisy ε σ E k h a} := by
    ext h
    simp [win]
  rw [h1]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => measurableSet_lt (noisy_measurable ε σ E k b) (noisy_measurable ε σ E k a)

private lemma no_tie {ε σ : ℝ} (hs : σ * ε ^ 2 ≠ 0) (E : ι → ℝ) (k : ι → V2) {a b : Part ι} {C : Finset ι} (ha : C ∈ a.parts) (hb : C ∉ b.parts) :
    ∀ᵐ h ∂(Measure.pi fun _ : Finset ι => θ.law), noisy ε σ E k h a ≠ noisy ε σ E k h b := by
  have hm : MeasurableSet {h | noisy ε σ E k h a = noisy ε σ E k h b} := measurableSet_eq_fun (noisy_measurable ε σ E k a) (noisy_measurable ε σ E k b)
  suffices h0 : (Measure.pi fun _ : Finset ι => θ.law) {h | noisy ε σ E k h a = noisy ε σ E k h b} = 0 from
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun h g => g
  rw [← lintegral_indicator_one hm, lintegral_eq_of_lmarginal_eq {C} (measurable_one.indicator hm) measurable_zero ?_]
  · simp
  rw [lmarginal_singleton, lmarginal_singleton]
  funext x
  refine lintegral_congr_ae ?_
  have u : ∀ t t', noisy ε σ E k (Function.update x C t) a = noisy ε σ E k (Function.update x C t) b →
      noisy ε σ E k (Function.update x C t') a = noisy ε σ E k (Function.update x C t') b → t = t' := by
    intro t t' h h'
    unfold noisy at h h'
    rw [Finset.sum_update_of_mem ha, Finset.sum_update_of_notMem hb] at h h'
    exact mul_left_cancel₀ hs (by linarith)
  have hz : ∀ t, noisy ε σ E k (Function.update x C t) a ≠ noisy ε σ E k (Function.update x C t) b →
      ({h | noisy ε σ E k h a = noisy ε σ E k h b}.indicator 1 (Function.update x C t) : ENNReal) = 0 := fun t ht => by
    rw [Set.indicator_of_notMem]
    exact ht
  by_cases hx : ∃ t, noisy ε σ E k (Function.update x C t) a = noisy ε σ E k (Function.update x C t) b
  · obtain ⟨t, ht⟩ := hx
    have h0 : θ.law {t} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton t)
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun t' h => hz t' fun h' => h (u t' t h' ht)
  · exact Filter.Eventually.of_forall fun t => hz t fun h => hx ⟨t, h⟩

theorem weight_sum (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (E : ι → ℝ) (k : ι → V2) : ∑ a, weight θ ε σ E k a = 1 := by
  have hs : σ * ε ^ 2 ≠ 0 := by positivity
  change ∑ a, (Measure.pi fun _ : Finset ι => θ.law).real (win ε σ E k a) = 1
  rw [← measureReal_iUnion_fintype (f := win ε σ E k) (fun a b hab => Set.disjoint_left.2 fun h ha hb =>
    lt_asymm (ha b hab.symm) (hb a hab)) (win_measurable ε σ E k)]
  have hT : ∀ᵐ h ∂(Measure.pi fun _ : Finset ι => θ.law), ∀ a b, a ≠ b → noisy ε σ E k h a ≠ noisy ε σ E k h b := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun h g => absurd hab g
    by_cases hS : a.parts ⊆ b.parts
    · have hS' : ¬ b.parts ⊆ a.parts := fun g => hab (Finpartition.ext (hS.antisymm g))
      obtain ⟨C, h1, h2⟩ := Finset.not_subset.1 hS'
      exact (no_tie θ hs E k h1 h2).mono fun h g _ => g.symm
    · obtain ⟨C, h1, h2⟩ := Finset.not_subset.1 hS
      exact (no_tie θ hs E k h1 h2).mono fun h g _ => g
  have e : ∀ᵐ h ∂(Measure.pi fun _ : Finset ι => θ.law), h ∈ ⋃ a, win ε σ E k a := by
    refine hT.mono fun h g => ?_
    haveI : Nonempty (Part ι) := ⟨⊥⟩
    obtain ⟨m, hm⟩ := Finite.exists_max (noisy ε σ E k h)
    exact Set.mem_iUnion.2 ⟨m, fun b hb => lt_of_le_of_ne (hm b) (g b m hb)⟩
  have e' : (⋃ a, win ε σ E k a) =ᵐ[Measure.pi fun _ : Finset ι => θ.law] Set.univ := Filter.eventuallyEqSet_univ.2 e
  rw [measureReal_congr e', probReal_univ]

/-- The weights depend on the positions divided by `ε` only. -/
theorem weight_scale (ε σ s : ℝ) (hs : 0 < s) (E : ι → ℝ) (k : ι → V2) (a : Part ι) :
    weight θ (s * ε) σ E (fun c => s • k c) a = weight θ ε σ E k a := by
  have key : ∀ h a, noisy (s * ε) σ E (fun c => s • k c) h a = s ^ 2 * noisy ε σ E k h a := by
    intro h a
    have e : ∀ C, part E (fun c => s • k c) C = s ^ 2 * part E k C := fun C => by
      unfold part
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
    unfold noisy val
    rw [Finset.sum_congr rfl fun C _ => e C, ← Finset.mul_sum]
    ring
  unfold weight
  simp only [key, mul_lt_mul_iff_right₀ (pow_pos hs 2)]

private lemma map_comp {A B : Type} [Fintype A] [Fintype B] {φ : A → B} (hφ : Function.Injective φ) :
    (Measure.pi fun _ : B => θ.law).map (fun h : B → ℝ => h ∘ φ) = Measure.pi fun _ : A => θ.law := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun h : B → ℝ => h ∘ φ := measurable_pi_iff.2 fun a => measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun h : B → ℝ => h ∘ φ) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun b => ⋂ a, ⋂ (_ : φ a = b), s a := by
    ext h
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, Function.comp_apply]
    exact ⟨fun g b a hab => hab ▸ g a, fun g a => g (φ a) a rfl⟩
  rw [h1, Measure.pi_pi]
  refine (Fintype.prod_of_injective φ hφ _ _ (fun b hb => ?_) fun a => ?_).symm
  · have h2 : (⋂ a, ⋂ (_ : φ a = b), s a) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      simp only [Set.mem_iInter]
      exact fun a ha => absurd ⟨a, ha⟩ hb
    rw [h2]
    exact law_univ θ
  · congr 1
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun hx a' ha' => hφ ha' ▸ hx, fun hx => hx a rfl⟩

private lemma comp_measurable {A B : Type} (φ : A → B) : Measurable fun h : B → ℝ => h ∘ φ := measurable_pi_iff.2 fun a => measurable_pi_apply _

/-- If only partitions that come from the merged points can win, the merged configuration has the same `R` and the same weights. -/
private lemma merge_core {κ : Type} [Fintype κ] [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π) {E : ι → ℝ} {k : ι → V2} {E' : κ → ℝ} {k' : κ → V2}
    (hM : Merged π E k E' k') (ε σ : ℝ) (H : ∀ᵐ h ∂(Measure.pi fun _ : Finset ι => θ.law), ∀ a, (∀ c, noisy ε σ E k h c ≤ noisy ε σ E k h a) → ∃ b : Part κ, a = pullback π b) :
    R θ ε σ E k = R θ ε σ E' k' ∧ ∀ b : Part κ, weight θ ε σ E k (pullback π b) = weight θ ε σ E' k' b := by
  haveI : Nonempty (Part ι) := ⟨⊥⟩
  haveI : Nonempty (Part κ) := ⟨⊥⟩
  have hn := fun h b => noisy_pullback hπ hM ε σ h b
  constructor
  · unfold R
    have hms : Measurable fun h : Finset κ → ℝ => ⨆ b, noisy ε σ E' k' h b := Measurable.iSup fun b => noisy_measurable ε σ E' k' b
    rw [← map_comp θ (pre_injective hπ), integral_map (comp_measurable _).aemeasurable hms.aestronglyMeasurable]
    refine integral_congr_ae (H.mono fun h hh => ?_)
    obtain ⟨m, hm⟩ := Finite.exists_max (noisy ε σ E k h)
    obtain ⟨b, rfl⟩ := hh m hm
    refine le_antisymm (ciSup_le fun a => ?_) (ciSup_le fun b' => ?_)
    · refine (hm a).trans ?_
      rw [hn]
      exact le_ciSup (Finite.bddAbove_range (noisy ε σ E' k' (h ∘ pre π))) b
    · rw [← hn]
      exact le_ciSup (Finite.bddAbove_range (noisy ε σ E k h)) _
  · intro b
    change (Measure.pi fun _ : Finset ι => θ.law).real (win ε σ E k (pullback π b)) = (Measure.pi fun _ : Finset κ => θ.law).real (win ε σ E' k' b)
    rw [← map_comp θ (pre_injective hπ), measureReal_def, measureReal_def, Measure.map_apply (comp_measurable _) (win_measurable ε σ E' k' b)]
    congr 1
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (H.mono fun h hh => ?_))
    constructor
    · intro hw b' hb'
      rw [← hn, ← hn]
      exact hw _ fun g => hb' (pullback_injective hπ g)
    · intro hw a ha
      have hw' : ∀ b', b' ≠ b → noisy ε σ E k h (pullback π b') < noisy ε σ E k h (pullback π b) := fun b' hb' => by
        rw [hn, hn]
        exact hw b' hb'
      by_contra hle
      have hle' := not_lt.1 hle
      obtain ⟨m, hm⟩ := Finite.exists_max (noisy ε σ E k h)
      obtain ⟨bm, rfl⟩ := hh m hm
      have h1 : bm = b := by
        by_contra hne
        exact absurd (hm (pullback π b)) (not_le.2 (hw' bm hne))
      subst h1
      obtain ⟨b', rfl⟩ := hh a fun c => (hm c).trans hle'
      exact absurd hle' (not_le.2 (hw' b' fun g => ha (g ▸ rfl)))

private lemma sup_integrable (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) : Integrable (fun h => ⨆ a : Part ι, noisy ε σ E k h a) (Measure.pi fun _ : Finset ι => θ.law) := by
  haveI : Nonempty (Part ι) := ⟨⊥⟩
  refine (integrable_const (∑ a : Part ι, (|val ε E k a| + |σ * ε ^ 2| * (Fintype.card ι : ℝ)))).mono'
    (Measurable.iSup fun a => noisy_measurable ε σ E k a).aestronglyMeasurable ((ae_bound θ _).mono fun h hh => ?_)
  obtain ⟨m, hm⟩ := Finite.exists_max (noisy ε σ E k h)
  have h0 : (⨆ a, noisy ε σ E k h a) = noisy ε σ E k h m := le_antisymm (ciSup_le hm) (le_ciSup (Finite.bddAbove_range (noisy ε σ E k h)) m)
  rw [h0, Real.norm_eq_abs]
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => |val ε E k a| + |σ * ε ^ 2| * (Fintype.card ι : ℝ)) (fun a _ => by positivity) (Finset.mem_univ m))
  unfold noisy
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (noise_sum hh m) (abs_nonneg _)

private lemma part_convex {E : ι → ℝ} (hE : ∀ c, 0 < E c) (x y : ι → V2) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (C : Finset ι) :
    part E (s • x + t • y) C ≤ s * part E x C + t * part E y C := by
  have e : ∑ c ∈ C, (s • x + t • y) c = s • ∑ c ∈ C, x c + t • ∑ c ∈ C, y c := by simp [Finset.sum_add_distrib, Finset.smul_sum]
  unfold part
  rw [e, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun c _ => (hE c).le)
  have h := norm_add_le (s • ∑ c ∈ C, x c) (t • ∑ c ∈ C, y c)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (‖∑ c ∈ C, x c‖ - ‖∑ c ∈ C, y c‖))]

/-- At fixed energies `R` is a convex function of `k`. -/
theorem R_convex (ε σ : ℝ) (E : ι → ℝ) (hE : ∀ c, 0 < E c) : ConvexOn ℝ Set.univ (R θ ε σ E) := by
  haveI : Nonempty (Part ι) := ⟨⊥⟩
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have hx := (sup_integrable θ ε σ E x).const_mul s
  have hy := (sup_integrable θ ε σ E y).const_mul t
  unfold R
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hx hy]
  refine integral_mono (sup_integrable θ ε σ E _) (hx.add hy) fun h => ciSup_le fun a => ?_
  have h1 := Finset.sum_le_sum fun C (_ : C ∈ a.parts) => part_convex hE x y hs ht hst C
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range (noisy ε σ E x h)) a) hs
  have h3 := mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range (noisy ε σ E y h)) a) ht
  refine le_trans ?_ (add_le_add h2 h3)
  unfold noisy val
  obtain rfl : t = 1 - s := by linarith
  linarith

end

/-- Close points may be replaced by their sum: `R` does not change, a partition that separates two of them has the weight zero, and the other
ones have the weights of the partitions of the merged configuration. -/
theorem merge (θ : Noise) (m₀ Y : ℝ) (hm : 0 < m₀) (hY : m₀ ≤ Y) : ∃ σ₀ c : ℝ, 0 < σ₀ ∧ 0 < c ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (π : ι → κ) (ε σ : ℝ) (E : ι → ℝ) (k : ι → V2) (E' : κ → ℝ)
      (k' : κ → V2), Function.Surjective π → 0 < ε → 0 < σ → σ ≤ σ₀ → Admissible m₀ Y E → Merged π E k E' k' →
      (∀ x y, π x = π y → ‖pos E k x - pos E k y‖ ≤ c * ε) →
      R θ ε σ E k = R θ ε σ E' k' ∧ (∀ b : Part κ, weight θ ε σ E k (pullback π b) = weight θ ε σ E' k' b) ∧
        ∀ a : Part ι, weight θ ε σ E k a ≠ 0 → ∃ b : Part κ, a = pullback π b := by
  obtain ⟨σ₀, c, C, hσ₀, hc, hC, H⟩ := relevant_geometry m₀ Y hm hY
  refine ⟨σ₀, c / 2, hσ₀, by positivity, ?_⟩
  intro ι κ _ _ _ _ π ε σ E k E' k' hπ hε hσ hσ' hE hM hd
  have h1 : ∀ a : Part ι, Relevant ε σ E k a → ∃ b : Part κ, a = pullback π b := fun a ha => exists_pullback hπ a fun x y hxy => by
    by_contra hs
    have h2 := (H ι ε σ E k a hε hσ hσ' hE ha x y).2 hs
    have h3 := hd x y hxy
    have h4 := mul_pos hc hε
    linarith
  obtain ⟨h2, h3⟩ := merge_core θ hπ hM ε σ ((ae_bound θ (Finset ι)).mono fun h hh a ha => h1 a (relevant_of_max hσ hh ha))
  exact ⟨h2, h3, fun a ha => h1 a (relevant_of_weight θ ε σ hσ E k a ha)⟩

end IsingCompleteness.Graf
