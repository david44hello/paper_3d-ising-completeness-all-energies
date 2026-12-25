-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitMerge

/-!
# Numbered partitions: the number of the labels near a configuration, and the normalization of the splitting map
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The integer point `z` as a point of the plane. -/
noncomputable def ptZ (z : ℤ × ℤ) : Graf.V2 := !₂[(z.1 : ℝ), (z.2 : ℝ)]

/-! ### Numberings of a partition -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The labels given by a numbering of the clusters of `a`. -/
def labelOf (a : Graf.Part ι) {k : ℕ} (e : a.parts ≃ Fin k) : ι → Fin k := fun c => e ⟨a.part c, a.part_mem.2 (Finset.mem_univ c)⟩

theorem labelOf_injective (a : Graf.Part ι) {k : ℕ} : Function.Injective (labelOf a (k := k)) := fun e e' h => by
  ext1 ⟨D, hD⟩
  obtain ⟨c, rfl⟩ := (Graf.mem_parts_iff a D).1 hD
  exact congrFun h c

theorem labelOf_spec (a : Graf.Part ι) {k : ℕ} (e : a.parts ≃ Fin k) : Function.Surjective (labelOf a e) ∧ kerPart (labelOf a e) = a := by
  constructor
  · intro j
    obtain ⟨⟨D, hD⟩, rfl⟩ := e.surjective j
    obtain ⟨c, rfl⟩ := (Graf.mem_parts_iff a D).1 hD
    exact ⟨c, rfl⟩
  · refine Graf.part_ext fun x y => ?_
    rw [Graf.same_kerPart, Graf.same_iff]
    unfold labelOf
    rw [e.injective.eq_iff, Subtype.mk.injEq, a.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
    exact eq_comm

theorem exists_labelOf {k : ℕ} (b : ι → Fin k) (hb : Function.Surjective b) : ∃ e, labelOf (kerPart b) e = b := by
  let s : (kerPart b).parts → ι := fun D => ((kerPart b).nonempty_of_mem_parts D.2).choose
  have hs : ∀ D, s D ∈ D.1 := fun D => ((kerPart b).nonempty_of_mem_parts D.2).choose_spec
  have h1 : ∀ c (h : (kerPart b).part c ∈ (kerPart b).parts), b (s ⟨_, h⟩) = b c := fun c h => by
    have := hs ⟨_, h⟩
    exact ((Graf.same_kerPart b _ _).1 ((Graf.same_iff _ _ _).2 this)).symm
  have hi : Function.Bijective fun D => b (s D) := by
    constructor
    · intro D D' h
      have h2 : Graf.Same (kerPart b) (s D) (s D') := (Graf.same_kerPart b _ _).2 h
      obtain ⟨C, hC, hx, hy⟩ := h2
      exact Subtype.ext (((kerPart b).eq_of_mem_parts D.2 hC (hs D) hx).trans ((kerPart b).eq_of_mem_parts hC D'.2 hy (hs D')))
    · intro j
      obtain ⟨c, rfl⟩ := hb j
      exact ⟨⟨_, (kerPart b).part_mem.2 (Finset.mem_univ c)⟩, h1 c _⟩
  exact ⟨Equiv.ofBijective _ hi, funext fun c => h1 c _⟩

open Classical in
/-- The number of surjections with `k` values that give the partition `a`. -/
theorem card_labels (a : Graf.Part ι) (k : ℕ) : (Finset.univ.filter fun b : ι → Fin k => Function.Surjective b ∧ kerPart b = a).card = if a.parts.card = k then k.factorial else 0 := by
  have h : (Finset.univ.filter fun b : ι → Fin k => Function.Surjective b ∧ kerPart b = a) = Finset.univ.image (labelOf a (k := k)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hb, rfl⟩
      exact exists_labelOf b hb
    · rintro ⟨e, rfl⟩
      exact labelOf_spec a e
  rw [h, Finset.card_image_of_injective _ (labelOf_injective a), Finset.card_univ]
  split_ifs with hk
  · subst hk
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (Fintype.card_coe _)), Fintype.card_coe]
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e => hk (by simpa using Fintype.card_congr e)⟩

open Classical in
/-- The sum over all surjections with the weight `1 / k!` is the sum over all partitions. -/
theorem sum_surj (q : Graf.Part ι → ℝ) {N : ℕ} (hN : Fintype.card ι ≤ N) :
    ∑ k ∈ Finset.range (N + 1), ∑ b : ι → Fin k, (if Function.Surjective b then ((k.factorial : ℝ))⁻¹ * q (kerPart b) else 0) = ∑ a, q a := by
  have h1 : ∀ k, ∑ b : ι → Fin k, (if Function.Surjective b then ((k.factorial : ℝ))⁻¹ * q (kerPart b) else 0) = ∑ a : Graf.Part ι, if a.parts.card = k then q a else 0 := fun k => by
    have h2 : ∀ b : ι → Fin k, (if Function.Surjective b then ((k.factorial : ℝ))⁻¹ * q (kerPart b) else 0) = ∑ a : Graf.Part ι, if Function.Surjective b ∧ kerPart b = a then ((k.factorial : ℝ))⁻¹ * q a else 0 := fun b => by
      by_cases hb : Function.Surjective b <;> simp [hb]
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_labels a k, nsmul_eq_mul]
    split_ifs with hk
    · rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left]
  exact Finset.mem_range.2 (Nat.lt_succ_of_le ((a.card_parts_le_card).trans hN))

end

/-! ### Labels in several factors -/

section
variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {n : ℕ}

/-- The labels that arise from labels in every factor. -/
def glue (o : Fin n → ι₀) {κ : ι₀ → ℕ} (b : ∀ i, {c // o c = i} → Fin (κ i)) : Fin n → Σ i, Fin (κ i) := fun c => ⟨o c, b (o c) ⟨c, rfl⟩⟩

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem glue_apply (o : Fin n → ι₀) {κ : ι₀ → ℕ} (b : ∀ i, {c // o c = i} → Fin (κ i)) (i : ι₀) (c : {c // o c = i}) : glue o b c.1 = ⟨i, b i c⟩ := by
  obtain ⟨c, rfl⟩ := c
  rfl

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem glue_injective (o : Fin n → ι₀) {κ : ι₀ → ℕ} : Function.Injective (glue o (κ := κ)) := fun b b' h => by
  funext i c
  have := congrFun h c.1
  rw [glue_apply, glue_apply] at this
  simpa using this

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem exists_glue (o : Fin n → ι₀) {κ : ι₀ → ℕ} (t : Fin n → Σ i, Fin (κ i)) (ht : ∀ c, (t c).1 = o c) : ∃ b, glue o b = t := by
  obtain rfl : (fun c => (t c).1) = o := funext ht
  exact ⟨fun i c => c.2 ▸ (t c.1).2, rfl⟩

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem glue_surjective (o : Fin n → ι₀) {κ : ι₀ → ℕ} (b : ∀ i, {c // o c = i} → Fin (κ i)) : Function.Surjective (glue o b) ↔ ∀ i, Function.Surjective (b i) := by
  constructor
  · intro h i j
    obtain ⟨c, hc⟩ := h ⟨i, j⟩
    have h1 : o c = i := congrArg Sigma.fst hc
    refine ⟨⟨c, h1⟩, ?_⟩
    have h2 := glue_apply o b i ⟨c, h1⟩
    rw [hc] at h2
    simpa using h2.symm
  · rintro h ⟨i, j⟩
    obtain ⟨c, rfl⟩ := h i j
    exact ⟨c.1, glue_apply o b i c⟩

omit [Fintype ι₀] in
theorem kerPart_glue (o : Fin n → ι₀) {κ : ι₀ → ℕ} (b : ∀ i, {c // o c = i} → Fin (κ i)) (i : ι₀) : (kerPart fun c : {c // o c = i} => glue o b c.1) = kerPart (b i) :=
  Graf.part_ext fun x y => by
    rw [Graf.same_kerPart, Graf.same_kerPart, glue_apply, glue_apply]
    simp

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem label_lt {κ : ι₀ → ℕ} (t : Fin n → Σ i, Fin (κ i)) (ht : Function.Surjective t) (i : ι₀) : κ i ≤ n := by
  have h : Function.Injective fun j : Fin (κ i) => Function.surjInv ht ⟨i, j⟩ := fun j j' h => by
    simpa using Function.injective_surjInv ht h
  simpa using Fintype.card_le_of_injective _ h

open Classical in
/-- The sum over the numbers of the clusters and over the labels. -/
theorem hasSum_labels (o : Fin n → ι₀) (q : ∀ i, Graf.Part {c // o c = i} → ℝ) :
    HasSum (fun κ : ι₀ → ℕ => ∑ t : Fin n → Σ i, Fin (κ i), if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then
      ∏ i, (((κ i).factorial : ℝ))⁻¹ * q i (kerPart fun c : {c // o c = i} => t c.1) else 0) (∏ i, ∑ a, q i a) := by
  let H : ∀ (i : ι₀) (k : ℕ), ℝ := fun i k => ∑ b : {c // o c = i} → Fin k, if Function.Surjective b then ((k.factorial : ℝ))⁻¹ * q i (kerPart b) else 0
  have h1 : ∀ κ : ι₀ → ℕ, (∑ t : Fin n → Σ i, Fin (κ i), if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then
      ∏ i, (((κ i).factorial : ℝ))⁻¹ * q i (kerPart fun c : {c // o c = i} => t c.1) else 0) = ∏ i, H i (κ i) := fun κ => by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine (Fintype.sum_of_injective (glue o) (glue_injective o) _ _ (fun t ht => ite_eq_right fun h => ht (exists_glue o t h.1)) fun b => ?_).symm
    rw [Finset.prod_ite_zero]
    have h2 : (∀ i ∈ Finset.univ, Function.Surjective (b i)) ↔ (∀ c, (glue o b c).1 = o c) ∧ Function.Surjective (glue o b) := by
      rw [glue_surjective]; simp [glue]
    simp only [h2, kerPart_glue]
  simp only [h1]
  have h3 : ∑ κ ∈ Fintype.piFinset fun _ : ι₀ => Finset.range (n + 1), ∏ i, H i (κ i) = ∏ i, ∑ a, q i a := by
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_congr rfl fun i _ => sum_surj (q i) (by simpa using Fintype.card_subtype_le fun c => o c = i)
  rw [← h3]
  refine hasSum_sum_of_ne_finset_zero fun κ hκ => ?_
  rw [Fintype.mem_piFinset] at hκ
  push Not at hκ
  obtain ⟨i, hi⟩ := hκ
  refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hi ?_)
  have := Fintype.card_le_of_surjective b hb
  rw [Fintype.card_fin] at this
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (this.trans (by simpa using Fintype.card_subtype_le fun c => o c = i)))

/-- Sums over pairs of nonnegative numbers. -/
theorem hasSum_sigma_nonneg {α : Type} {β : α → Type} {f : (Σ a, β a) → ℝ} (h0 : ∀ x, 0 ≤ f x) {g : α → ℝ} {s : ℝ} (hf : ∀ a, HasSum (fun b => f ⟨a, b⟩) (g a)) (hg : HasSum g s) : HasSum f s := by
  have h1 : Summable f := (summable_sigma_of_nonneg h0).2 ⟨fun a => (hf a).summable, by simpa only [(hf _).tsum_eq] using hg.summable⟩
  exact hg.sigma_of_hasSum hf h1

theorem hasSum_prod_fin {φ : Type} [Fintype φ] [DecidableEq φ] {α : Type} (q : φ → α → ℝ) (s : φ → ℝ) (B : φ → Finset α) (hB : ∀ f, ∀ z ∉ B f, q f z = 0) (hq : ∀ f, HasSum (q f) (s f)) :
    HasSum (fun p : φ → α => ∏ f, q f (p f)) (∏ f, s f) := by
  have h1 : ∀ f, s f = ∑ z ∈ B f, q f z := fun f => (hq f).unique (hasSum_sum_of_ne_finset_zero (hB f))
  simp only [h1]
  rw [Finset.prod_univ_sum]
  refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
  rw [Fintype.mem_piFinset] at hp
  push Not at hp
  obtain ⟨f, hf⟩ := hp
  exact Finset.prod_eq_zero (Finset.mem_univ f) (hB f _ hf)

/-! ### Labels and positions near a configuration -/

/-- The integers near a real number. -/
noncomputable def nearZ (R : ℕ) (x : ℝ) : Finset ℤ := Finset.Icc ⌈x - R⌉ ⌊x + R⌋

theorem card_nearZ (R : ℕ) (x : ℝ) : (nearZ R x).card ≤ 2 * R + 1 := by
  unfold nearZ
  rw [Int.card_Icc, Int.toNat_le]
  have h1 : (⌊x + R⌋ : ℝ) ≤ x + R := Int.floor_le _
  have h2 : x - R ≤ ⌈x - R⌉ := Int.le_ceil _
  have h3 : (⌊x + R⌋ : ℝ) - ⌈x - R⌉ ≤ 2 * R := by linarith
  have h4 : ⌊x + R⌋ - ⌈x - R⌉ ≤ 2 * (R : ℤ) := by exact_mod_cast h3
  push_cast
  linarith

theorem mem_nearZ {R : ℕ} {x : ℝ} {z : ℤ} (h : |x - z| ≤ R) : z ∈ nearZ R x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

/-- The integer points near a point of the plane. -/
noncomputable def nearZ2 (R : ℕ) (y : Graf.V2) : Finset (ℤ × ℤ) := nearZ R (y 0) ×ˢ nearZ R (y 1)

theorem mem_nearZ2 {R : ℕ} {y : Graf.V2} {z : ℤ × ℤ} (h : ‖y - ptZ z‖ ≤ R) : z ∈ nearZ2 R y := by
  have h0 := (PiLp.norm_apply_le (y - ptZ z) 0).trans h
  have h1 := (PiLp.norm_apply_le (y - ptZ z) 1).trans h
  exact Finset.mem_product.2 ⟨mem_nearZ (by simpa [ptZ] using h0), mem_nearZ (by simpa [ptZ] using h1)⟩

theorem card_nearZ2 (R : ℕ) (y : Graf.V2) : (nearZ2 R y).card ≤ (2 * R + 1) * (2 * R + 1) := by
  unfold nearZ2
  rw [Finset.card_product]
  exact Nat.mul_le_mul (card_nearZ R _) (card_nearZ R _)

omit [Fintype ι₀] [DecidableEq ι₀] in
/-- Labels and positions are determined by the numbers and the positions at the points. -/
theorem code_injective (o : Fin n → ι₀) {κ κ' : ι₀ → ℕ} {p : (Σ i, Fin (κ i)) → ℤ × ℤ} {p' : (Σ i, Fin (κ' i)) → ℤ × ℤ} {t : Fin n → Σ i, Fin (κ i)} {t' : Fin n → Σ i, Fin (κ' i)}
    (h1 : ∀ c, (t c).1 = o c) (h1' : ∀ c, (t' c).1 = o c) (h2 : Function.Surjective t) (h2' : Function.Surjective t')
    (h : ∀ c, ((t c).2 : ℕ) = (t' c).2 ∧ p (t c) = p' (t' c)) : ∃ e : κ = κ', (∀ c, (t' c) = ⟨(t c).1, Fin.cast (congrFun e _) (t c).2⟩) ∧ ∀ f, p f = p' ⟨f.1, Fin.cast (congrFun e _) f.2⟩ := by
  have key : ∀ {κ κ' : ι₀ → ℕ} {t : Fin n → Σ i, Fin (κ i)} {t' : Fin n → Σ i, Fin (κ' i)}, (∀ c, (t c).1 = o c) → (∀ c, (t' c).1 = o c) → Function.Surjective t →
      (∀ c, ((t c).2 : ℕ) = (t' c).2) → ∀ i, κ i ≤ κ' i := fun {κ κ' t t'} h1 h1' h2 h i => by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc⟩ := h2 ⟨i, ⟨κ' i, hlt⟩⟩
    have h3 : (t' c).1 = i := by rw [h1' c, ← h1 c, hc]
    have h4 : ((t' c).2 : ℕ) = κ' i := by rw [← h c, hc]
    have h5 := (t' c).2.isLt
    rw [h4, h3] at h5
    exact lt_irrefl _ h5
  obtain rfl : κ = κ' := funext fun i => le_antisymm (key h1 h1' h2 (fun c => (h c).1) i) (key h1' h1 h2' (fun c => (h c).1.symm) i)
  have h3 : ∀ c, t' c = t c := fun c => by
    have h4 : (t' c).1 = (t c).1 := (h1' c).trans (h1 c).symm
    refine Sigma.ext h4 ?_
    refine (Fin.heq_ext_iff (congrArg κ h4)).2 (h c).1.symm
  refine ⟨rfl, fun c => h3 c, fun f => ?_⟩
  obtain ⟨c, rfl⟩ := h2 f
  have := (h c).2
  rw [h3 c] at this
  exact this

end

end IsingCompleteness
