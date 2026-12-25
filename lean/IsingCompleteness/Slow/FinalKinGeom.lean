-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinCut

/-!
# Clusters that join different factors, and the kinetic energy of the factors

`mixG r o l` is the weight of the partitions at the resolution `r` that join points with different labels. A cut does not change it (`mixG_split`), it grows with the resolution (`mixG_mono`), and the kinetic energy of the
factors relative to each other is at most the kinetic energy of the clusters plus a multiple of `mixG` (`kinO_le_kin`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

namespace Kin

/-! ### Clusters that join different labels -/

section
variable {n n' : ℕ} {ι₀ : Type}

/-- The labels are constant on the clusters of `a`. -/
def Fine (o : Fin n → ι₀) (a : Graf.Part (Fin n)) : Prop := ∀ x y, Graf.Same a x y → o x = o y

open Classical in
/-- The weight of the partitions at the resolution `r` that join points with different labels. -/
noncomputable def mixG (Z : Cut) (m Y r : ℝ) (o : Fin n → ι₀) (l : Fin n → Pt) : ℝ :=
  if Adm m Y l then ∑ a : Graf.Part (Fin n), (if Fine o a then 0 else Z.wt r l a) else 0

variable {Z : Cut} {m Y c C r r' : ℝ}

theorem mixG_nonneg (o : Fin n → ι₀) (l : Fin n → Pt) : 0 ≤ mixG Z m Y r o l := by
  unfold mixG
  split_ifs
  · exact Finset.sum_nonneg fun a _ => by split_ifs; exacts [le_rfl, wt_nonneg Z r l a]
  · exact le_rfl

theorem mixG_le_one (hr : 0 < r) (o : Fin n → ι₀) (l : Fin n → Pt) : mixG Z m Y r o l ≤ 1 := by
  unfold mixG
  split_ifs
  · rw [← wt_sum Z hr l]
    exact Finset.sum_le_sum fun a _ => by split_ifs; exacts [wt_nonneg Z r l a, le_rfl]
  · exact zero_le_one

theorem fine_pullback {π : Fin n → Fin n'} (hπ : Function.Surjective π) (o : Fin n' → ι₀) (b : Graf.Part (Fin n')) : Fine (o ∘ π) (Graf.pullback π b) ↔ Fine o b := by
  constructor
  · intro h x y hxy
    obtain ⟨x, rfl⟩ := hπ x
    obtain ⟨y, rfl⟩ := hπ y
    exact h x y ((Graf.same_pullback π b x y).2 hxy)
  · exact fun h x y hxy => h _ _ ((Graf.same_pullback π b x y).1 hxy)

theorem mixG_merge (hr : 0 < r) {π : Fin n → Fin n'} (hπ : Function.Surjective π) {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedL π l l') (H : NoCut Z r π l) (ha : Adm m Y l ↔ Adm m Y l') (o : Fin n' → ι₀) :
    mixG Z m Y r (o ∘ π) l = mixG Z m Y r o l' := by
  classical
  unfold mixG
  by_cases h : Adm m Y l
  · rw [if_pos h, if_pos (ha.1 h), Graf.sum_pullback hπ _ fun a ha' => Graf.exists_pullback hπ a (H a fun h0 => ha' (by simp [h0]))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wt_pullback hr hπ hM H]
    simp only [fine_pullback hπ]
  · rw [if_neg h, if_neg fun h' => h (ha.2 h')]

theorem adm_perm (hm : 0 < m) (π : Equiv.Perm (Fin n)) (l : Fin n → Pt) : Adm m Y (l ∘ π) ↔ Adm m Y l := by
  constructor
  · intro h
    have := h.comp hm π.symm.injective
    simpa using this
  · exact fun h => h.comp hm π.injective

/-- A relabelling of the factors does not change the weight. -/
theorem mixG_inj {κ : Type} {e : ι₀ → κ} (he : Function.Injective e) (o : Fin n → ι₀) (l : Fin n → Pt) : mixG Z m Y r (e ∘ o) l = mixG Z m Y r o l := by
  classical
  have h : ∀ a, Fine (e ∘ o) a ↔ Fine o a := fun a => ⟨fun h x y hxy => he (h x y hxy), fun h x y hxy => congrArg e (h x y hxy)⟩
  unfold mixG
  simp only [h]

/-- If all labels agree, the weight is zero. -/
theorem mixG_const [Subsingleton ι₀] (o : Fin n → ι₀) (l : Fin n → Pt) : mixG Z m Y r o l = 0 := by
  classical
  unfold mixG
  have h : ∀ a, Fine o a := fun a x y _ => Subsingleton.elim _ _
  simp [h]

/-- The weight grows with the resolution. -/
theorem mixG_mono (h : FarH Z m Y c C) (hr : 0 < r) (hr' : 0 < r') (hrr : C * r < c * r') (o : Fin n → ι₀) (l : Fin n → Pt) : mixG Z m Y r o l ≤ mixG Z m Y r' o l := by
  classical
  by_cases h0 : mixG Z m Y r o l = 0
  · rw [h0]; exact mixG_nonneg o l
  have hl : Adm m Y l := by
    by_contra hl
    exact h0 (by unfold mixG; rw [if_neg hl])
  have h1 : mixG Z m Y r' o l = 1 := by
    unfold mixG at h0 ⊢
    rw [if_pos hl] at h0 ⊢
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    by_cases hf : Fine o a
    · rw [if_pos hf] at ha; exact absurd rfl ha
    rw [if_neg hf] at ha
    unfold Fine at hf
    push Not at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    have h2 := (h.far _ r l a hr (fun i => (hl.1 i).1.le) hl.2.le ha i j).1 hij
    rw [← wt_sum Z hr' l]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : Z.wt r' l b = 0
    · rw [hb]; simp
    · rw [if_neg]
      intro hfb
      have h3 : ¬ Graf.Same b i j := fun hs => hne (hfb i j hs)
      have h4 := (h.far _ r' l b hr' (fun i => (hl.1 i).1.le) hl.2.le hb i j).2 h3
      linarith
  rw [h1]; exact mixG_le_one hr o l

end

section
variable {Z : Cut} {c C : ℝ}

/-- The weight as a function of the labels in a family. -/
noncomputable def mixL (Z : Cut) (m Y r : ℝ) (I : Idx) : LabF I := fun _ _ o l => mixG Z m Y r o l

/-- **The weight is a function with uniform bounds.** -/
theorem exists_mix_LF {m Y : ℝ} (h : FarH Z m Y c C) : ∃ K : ℕ → ℝ, ∀ (I : Idx) (L r : ℝ), 0 < L → L ≤ r → LF m Y K c L 1 (mixL Z m Y r I) := by
  classical
  obtain ⟨W, hW⟩ := exists_wt_DB Z h.m_pos h.Y_ge
  refine ⟨fun N => ((2 ^ 2 ^ ⌊4 * Y / m⌋₊ : ℕ) : ℝ) * |(|W N|)|, fun I L r hL hr => ?_⟩
  have hr0 : 0 < r := hL.trans_le hr
  have hm := h.m_pos
  refine ⟨fun N => by positivity, zero_le_one, fun w n π o l => ?_, fun w n o l hl => ?_, fun w n n' π o l l' hπ hM hl hd => ?_⟩
  · exact mixG_merge hr0 π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _) (adm_perm hm π l) o
  · have h1 : ∀ a ∈ (Finset.univ : Finset (Graf.Part (Fin n))), DB (fun N => |W N|) (fun u => if Fine o a then 0 else Z.wt r (movePts L l u) a) (0 : Fin n → Pt) := fun a _ => by
      by_cases ha : Fine o a
      · simp only [if_pos ha]
        exact (DB.const (0 : ℝ) (0 : Fin n → Pt)).mono fun N => by simp
      · simp only [if_neg ha]
        exact (hW (Fin n) n id Function.injective_id a L r l hL hr hl).abs
    refine ((DB.sum_le Finset.univ h1 (card_part_le (Fin n) (hl.card_le hm))).mono fun N => by rw [mul_one]).congr ?_
    filter_upwards [Virial.eventually_adm (L := L) hl] with u hu
    exact if_pos hu
  · exact mixG_merge hr0 hπ hM (h.noCut hr0 hl fun x y e => (hd x y e).trans (by have := h.c_pos; gcongr)) ⟨fun _ => Virial.adm_of_merged hm hπ hM hl, fun _ => hl⟩ o

/-- **A cut at a larger scale does not change the weight.** -/
theorem mixG_split {P : CalcParam} (h : FarH Z P.m P.Y c C) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hrL : C * r < c * L) {I : Idx} {w : I.W} {x : I.split.W} {n : ℕ} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} {l : Fin n → Pt}
    (h0 : Z.splitSym L I w x n o t l ≠ 0) : mixL Z P.m P.Y r I.split x n t l = mixL Z P.m P.Y r I w n o l := by
  classical
  unfold mixL mixG
  by_cases hl : Adm P.m P.Y l
  · rw [if_pos hl, if_pos hl]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : Z.wt r l a = 0
    · simp [ha]
    have hlab := lab_of_ne h0
    have hnear := (h.near hL hl (sv_ne h0)).2.1
    have h1 : Fine t a ↔ Fine o a := by
      constructor
      · exact fun h2 i j hij => (hlab.iff_eq i j).2 (congrArg Sigma.fst (h2 i j hij))
      · intro h2 i j hij
        by_contra hne
        have h3 := hnear i j ((hlab.iff_eq i j).1 (h2 i j hij)) hne
        have h4 := (h.far _ r l a hr (fun i => (hl.1 i).1.le) hl.2.le ha i j).1 hij
        linarith
    simp only [h1]
  · rw [if_neg hl, if_neg hl]

end

/-! ### The kinetic energy of the factors -/

/-- Joining clusters does not increase the kinetic energy. -/
theorem jensen {κ : Type*} (s : Finset κ) (e : κ → ℝ) (p : κ → Graf.V2) (b : Graf.V2) (he : ∀ i ∈ s, 0 < e i) :
    (∑ i ∈ s, e i) * ‖(∑ i ∈ s, e i)⁻¹ • ∑ i ∈ s, p i - b‖ ^ 2 ≤ ∑ i ∈ s, e i * ‖(e i)⁻¹ • p i - b‖ ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hE0 : 0 < ∑ i ∈ s, e i := Finset.sum_pos he hne
  have h2 : ∑ i ∈ s, e i • ((e i)⁻¹ • p i - b) = ∑ i ∈ s, p i - (∑ i ∈ s, e i) • b := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (he i hi).ne', one_smul]
  have h4 := Finset.sq_sum_div_le_sum_sq_div s (fun i => e i * ‖(e i)⁻¹ • p i - b‖) he
  have h3 : ‖∑ i ∈ s, e i • ((e i)⁻¹ • p i - b)‖ ≤ ∑ i ∈ s, e i * ‖(e i)⁻¹ • p i - b‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_of_nonneg (he i hi).le]
  set E := ∑ i ∈ s, e i with hE
  have h1 : E⁻¹ • ∑ i ∈ s, p i - b = E⁻¹ • ∑ i ∈ s, e i • ((e i)⁻¹ • p i - b) := by
    rw [h2, smul_sub, smul_smul, inv_mul_cancel₀ hE0.ne', one_smul]
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hE0.le, mul_pow]
  have hx00 : 0 ≤ ‖∑ i ∈ s, e i • ((e i)⁻¹ • p i - b)‖ := norm_nonneg _
  generalize ‖∑ i ∈ s, e i • ((e i)⁻¹ • p i - b)‖ = x at h3 hx00 ⊢
  have hx : E * (E⁻¹ ^ 2 * x ^ 2) = x ^ 2 / E := by field_simp
  rw [hx]
  have hx0 : x ^ 2 / E ≤ (∑ i ∈ s, e i * ‖(e i)⁻¹ • p i - b‖) ^ 2 / E := by
    gcongr
  refine hx0.trans (h4.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)))
  rw [mul_pow, div_eq_iff (he i hi).ne']
  ring

section
variable {n : ℕ} {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {Z : Cut} {m Y r : ℝ}

/-- The kinetic energy of the factors relative to each other, for the labels `o`. -/
noncomputable def kinO (o : Fin n → ι₀) (l : Fin n → Pt) : ℝ :=
  ∑ i, (∑ c with o c = i, (l c).1) * ‖velC l (Finset.univ.filter fun c => o c = i) - velC l Finset.univ‖ ^ 2

theorem kinO_le_parts {o : Fin n → ι₀} {a : Graf.Part (Fin n)} (ha : Fine o a) {l : Fin n → Pt} (hE : ∀ c, 0 < (l c).1) :
    kinO o l ≤ ∑ D ∈ a.parts, (∑ c ∈ D, (l c).1) * ‖velC l D - velC l Finset.univ‖ ^ 2 := by
  classical
  let g : Finset (Fin n) → Option ι₀ := fun D => if h : D.Nonempty then some (o h.choose) else none
  have hg : ∀ D ∈ a.parts, ∀ c ∈ D, g D = some (o c) := fun D hD c hc => by
    have hne : D.Nonempty := ⟨c, hc⟩
    simp only [g, dif_pos hne]
    exact congrArg some (ha _ _ ⟨D, hD, hne.choose_spec, hc⟩)
  have hset : ∀ i, (Finset.univ.filter fun c => o c = i) = (a.parts.filter fun D => g D = some i).biUnion id := fun i => by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id]
    constructor
    · rintro rfl
      exact ⟨a.part c, ⟨a.part_mem.2 (Finset.mem_univ c), hg _ (a.part_mem.2 (Finset.mem_univ c)) c (a.mem_part (Finset.mem_univ c))⟩, a.mem_part (Finset.mem_univ c)⟩
    · rintro ⟨D, ⟨hD, hgD⟩, hc⟩
      rw [hg D hD c hc] at hgD
      exact Option.some.inj hgD
  have hsum : ∀ (X : Type) [AddCommMonoid X] (f : Fin n → X) (i : ι₀), ∑ c with o c = i, f c = ∑ D ∈ a.parts.filter fun D => g D = some i, ∑ c ∈ D, f c := fun X _ f i => by
    rw [hset i, Finset.sum_biUnion]
    · rfl
    · exact a.disjoint.subset fun D hD => (Finset.mem_filter.1 hD).1
  have hpos : ∀ D ∈ a.parts, 0 < ∑ c ∈ D, (l c).1 := fun D hD => Finset.sum_pos (fun c _ => hE c) (a.nonempty_of_mem_parts hD)
  rw [← Finset.sum_fiberwise a.parts g, Fintype.sum_option]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun D hD => mul_nonneg (hpos D (Finset.mem_filter.1 hD).1).le (sq_nonneg _)) (Finset.sum_le_sum fun i _ => ?_)
  have h1 := jensen (a.parts.filter fun D => g D = some i) (fun D => ∑ c ∈ D, (l c).1) (fun D => ∑ c ∈ D, (l c).2.1) (velC l Finset.univ) fun D hD => hpos D (Finset.mem_filter.1 hD).1
  have h2 : velC l (Finset.univ.filter fun c => o c = i) = (∑ c with o c = i, (l c).1)⁻¹ • ∑ c with o c = i, (l c).2.1 := rfl
  rw [h2, hsum ℝ (fun c => (l c).1) i, hsum Graf.V2 (fun c => (l c).2.1) i]
  exact h1

theorem norm_velC_le (hm : 0 < m) {l : Fin n → Pt} (hl : Adm m Y l) (D : Finset (Fin n)) : ‖velC l D‖ ≤ 2 := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp [velC]
  have hE : 0 < ∑ c ∈ D, (l c).1 := Finset.sum_pos (fun c _ => hl.pos hm c) hD
  unfold velC
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hE.le, inv_mul_le_iff₀ hE, mul_comm, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (hl.1 c).2.le)

theorem kinO_le (hm : 0 < m) {l : Fin n → Pt} (hl : Adm m Y l) (o : Fin n → ι₀) : kinO o l ≤ 32 * Y := by
  have h1 : kinO o l ≤ ∑ i, (∑ c with o c = i, (l c).1) * 16 := Finset.sum_le_sum fun i _ => by
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun c _ => (hl.pos hm c).le)
    have h2 : ‖velC l (Finset.univ.filter fun c => o c = i) - velC l Finset.univ‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith [norm_velC_le hm hl (Finset.univ.filter fun c => o c = i), norm_velC_le hm hl Finset.univ])
    calc _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = 16 := by norm_num
  rw [← Finset.sum_mul, Finset.sum_fiberwise] at h1
  linarith [hl.2]

/-- **The kinetic energy of the factors** is at most that of the clusters, if no cluster joins two factors. -/
theorem kinO_le_kin (hm : 0 < m) (hr : 0 < r) {l : Fin n → Pt} (hl : Adm m Y l) (o : Fin n → ι₀) : kinO o l ≤ Z.kin r l + 32 * Y * mixG Z m Y r o l := by
  classical
  have h1 := wt_sum Z hr l
  unfold mixG Cut.kin
  rw [if_pos hl, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc kinO o l = ∑ a, Z.wt r l a * kinO o l := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      have h2 := wt_nonneg Z r l a
      by_cases ha : Fine o a
      · rw [if_pos ha, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (kinO_le_parts ha fun c => hl.pos hm c) h2
      · rw [if_neg ha]
        have h3 : 0 ≤ ∑ D ∈ a.parts, (∑ c ∈ D, (l c).1) * ‖velC l D - velC l Finset.univ‖ ^ 2 :=
          Finset.sum_nonneg fun D _ => mul_nonneg (Finset.sum_nonneg fun c _ => (hl.pos hm c).le) (sq_nonneg _)
        have h4 := mul_le_mul_of_nonneg_left (kinO_le hm hl o) h2
        nlinarith [mul_nonneg h2 h3]

end

end Kin

end IsingCompleteness.Fin6
