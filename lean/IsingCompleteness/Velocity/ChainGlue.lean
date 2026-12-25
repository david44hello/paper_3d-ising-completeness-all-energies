-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainDefs

/-!
# The glued symbols belong to the class of `velocity_limit`

`Z.glue m Y ε h` is `∑_a p_a ∏_{C ∈ a} h(labels of C, centre of C)`. It is a symbol at the scale one, it vanishes unless the points lie near the supports of the functions `h i j` for their labels, its matrix has a norm of at most one,
and its derivatives in the direction `η` are bounded by the powers of `|η|` that the relevant partitions see.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {Z : Cut} {P : CalcParam} {c C : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ} {R s ε : ℝ} {h : ι → κ → Graf.V2 → ℝ}

/-- The value of the glued symbol for configurations with room. -/
noncomputable def glueR (Z : Cut) (ε : ℝ) (h : ι → κ → Graf.V2 → ℝ) (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) : ℝ := ∑ a : Graf.Part (Fin n), Z.wt ε l a * ∏ C ∈ a.parts, lab h o t l C

open Classical in
lemma glue_apply (m Y ε : ℝ) (h : ι → κ → Graf.V2 → ℝ) (w z) (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) :
    Z.glue m Y ε h w z n o t l = if Room m Y (1 / 6) l ∧ Function.Surjective o ∧ Function.Surjective t then (glueR Z ε h o t l : ℂ) else 0 := rfl

lemma ite_congr_zero {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {a b : ℂ} (hab : a = b) : (if p then a else 0) = if q then b else 0 := by
  by_cases hq : q
  · rw [ite_eq_left (h.2 hq), ite_eq_left hq, hab]
  · rw [ite_eq_right fun hp => hq (h.1 hp), ite_eq_right hq]

open Classical in
lemma glue_congr {n' : ℕ} (m Y ε : ℝ) (h : ι → κ → Graf.V2 → ℝ) (w z w' z') (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) (o' : Fin n' → ι) (t' : Fin n' → κ) (l' : Fin n' → Pt)
    (h1 : (Room m Y (1 / 6) l ∧ Function.Surjective o ∧ Function.Surjective t) ↔ (Room m Y (1 / 6) l' ∧ Function.Surjective o' ∧ Function.Surjective t')) (h2 : glueR Z ε h o t l = glueR Z ε h o' t' l') :
    Z.glue m Y ε h w z n o t l = Z.glue m Y ε h w' z' n' o' t' l' := by
  rw [glue_apply, glue_apply]
  exact ite_congr_zero h1 (congrArg Complex.ofReal h2)

lemma glueR_swap (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) : glueR Z ε h o t l = glueR Z ε (fun j i => h i j) t o l := by
  unfold glueR
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun D _ => ?_
  unfold lab
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h2 : (∀ c ∈ D, o c = i ∧ t c = j) ↔ ∀ c ∈ D, t c = j ∧ o c = i := forall₂_congr fun _ _ => and_comm
  by_cases h3 : ∀ c ∈ D, o c = i ∧ t c = j
  · rw [ite_eq_left h3, ite_eq_left (h2.1 h3)]
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.2 h4)]

open Classical in
lemma glue_swap (m Y ε : ℝ) (h : ι → κ → Graf.V2 → ℝ) (w z w' z') (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) : star (Z.glue m Y ε h w z n o t l) = Z.glue m Y ε (fun j i => h i j) z' w' n t o l := by
  rw [glue_apply, glue_apply, apply_ite star, star_zero, ← glueR_swap]
  exact ite_congr_zero (and_congr_right fun _ => and_comm) (Complex.conj_ofReal _)

/-! ### Centres -/

lemma cen_dist {l : Fin n → Pt} {D : Finset (Fin n)} (hE : ∀ c ∈ D, 0 < (l c).1) {i : Fin n} (hi : i ∈ D) {d : ℝ} (hd : ∀ j ∈ D, ‖(l i).2.2 - (l j).2.2‖ ≤ d) : ‖(l i).2.2 - cen l D‖ ≤ d := by
  have hs : 0 < ∑ j ∈ D, (l j).1 := Finset.sum_pos hE ⟨i, hi⟩
  have h : (l i).2.2 - cen l D = (∑ j ∈ D, (l j).1)⁻¹ • ∑ j ∈ D, (l j).1 • ((l i).2.2 - (l j).2.2) := by
    simp only [cen, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [h, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hE j hj).le]
  exact mul_le_mul_of_nonneg_left (hd j hj) (hE j hj).le

lemma cen_pre {n' : ℕ} {ρ : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedL ρ l l') (D : Finset (Fin n')) : cen l (Graf.pre ρ D) = cen l' D := by
  unfold cen
  rw [Graf.sum_pre, Graf.sum_pre, Finset.sum_congr rfl fun d _ => ((hM d).1).symm, Finset.sum_congr rfl fun d _ => ((hM d).2.2).symm]

/-! ### The factor of a cluster -/

lemma lab_eq {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} {D : Finset (Fin n)} (hD : D.Nonempty) {i : ι} {j : κ} (hc : ∀ c ∈ D, o c = i ∧ t c = j) : lab h o t l D = h i j (cen l D) := by
  obtain ⟨c₀, h0⟩ := hD
  unfold lab
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · exact ite_eq_left hc
  · exact fun j' _ hj => ite_eq_right fun h' => hj ((h' c₀ h0).2.symm.trans (hc c₀ h0).2)
  · exact fun h' => absurd (Finset.mem_univ _) h'
  · exact fun i' _ hi => Finset.sum_eq_zero fun j' _ => ite_eq_right fun h' => hi ((h' c₀ h0).1.symm.trans (hc c₀ h0).1)
  · exact fun h' => absurd (Finset.mem_univ _) h'

lemma lab_ne {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} {D : Finset (Fin n)} (h0 : lab h o t l D ≠ 0) : ∃ i j, (∀ c ∈ D, o c = i ∧ t c = j) ∧ h i j (cen l D) ≠ 0 := by
  unfold lab at h0
  obtain ⟨i, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨j, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  by_cases h3 : ∀ c ∈ D, o c = i ∧ t c = j
  · rw [ite_eq_left h3] at h2; exact ⟨i, j, h3, h2⟩
  · exact absurd (ite_eq_right h3) h2

lemma lab_mem (hb : Bumps R s h) {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} {D : Finset (Fin n)} (hD : D.Nonempty) : |lab h o t l D| ≤ 1 := by
  by_cases h0 : lab h o t l D = 0
  · rw [h0, abs_zero]; exact zero_le_one
  · obtain ⟨i, j, h1, _⟩ := lab_ne h0
    rw [lab_eq hD h1]
    exact hb.le_one _ _ _

lemma lab_merge {n' : ℕ} {ρ : Fin n → Fin n'} (hρ : Function.Surjective ρ) {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedL ρ l l') (o : Fin n' → ι) (t : Fin n' → κ) (D : Finset (Fin n')) :
    lab h (o ∘ ρ) (t ∘ ρ) l (Graf.pre ρ D) = lab h o t l' D := by
  unfold lab
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : (∀ c ∈ Graf.pre ρ D, (o ∘ ρ) c = i ∧ (t ∘ ρ) c = j) ↔ ∀ d ∈ D, o d = i ∧ t d = j :=
    ⟨fun h1 d hd => by obtain ⟨c, rfl⟩ := hρ d; exact h1 c ((Graf.mem_pre ρ D c).2 hd), fun h1 c hc => h1 _ ((Graf.mem_pre ρ D c).1 hc)⟩
  rw [cen_pre hM]
  by_cases h2 : ∀ d ∈ D, o d = i ∧ t d = j
  · rw [ite_eq_left (h1.2 h2), ite_eq_left h2]
  · rw [ite_eq_right fun h3 => h2 (h1.1 h3), ite_eq_right h2]

/-! ### Values -/

lemma part_nonempty (a : Graf.Part (Fin n)) (i : Fin n) : i ∈ a.part i := a.mem_part_self.2 (Finset.mem_univ i)

/-- Where the glued symbol does not vanish, the points are close to the centres of their clusters, and the functions of these centres are not zero. -/
lemma glueR_ne (hf : CutFits Z P c C) (hε : 0 < ε) {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) (h0 : glueR Z ε h o t l ≠ 0) :
    ∃ y : Fin n → Graf.V2, ∀ i, ‖(l i).2.2 - y i‖ ≤ C * ε ∧ h (o i) (t i) (y i) ≠ 0 := by
  obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hw := left_ne_zero_of_mul h1
  have hp := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h1)
  refine ⟨fun i => cen l (a.part i), fun i => ⟨cen_dist (fun j _ => room_energy_pos hl j) (part_nonempty a i) fun j hj => ?_, ?_⟩⟩
  · exact (hf.far (Fin n) ε l a hε (room_energy hl).1 (room_energy hl).2 hw i j).1 ((Graf.same_iff a i j).2 hj)
  · obtain ⟨i', j', h2, h3⟩ := lab_ne (hp _ (a.part_mem.2 (Finset.mem_univ i)))
    obtain ⟨rfl, rfl⟩ := h2 i (part_nonempty a i)
    exact h3

lemma glueR_mem (hε : 0 < ε) (hb : Bumps R s h) (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt) : |glueR Z ε h o t l| ≤ 1 := by
  have h1 : ∀ a : Graf.Part (Fin n), |∏ D ∈ a.parts, lab h o t l D| ≤ 1 := fun a => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun D _ => abs_nonneg _) fun D hD => lab_mem hb (a.nonempty_of_mem_parts hD)
  rw [← wt_sum Z hε l]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _)]
  exact mul_le_of_le_one_right (wt_nonneg _ _ _ _) (h1 a)

/-- If all partitions of positive weight give the product `v`, the value is `v`. -/
lemma glueR_eq (hε : 0 < ε) {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} {v : ℝ} (hv : ∀ a : Graf.Part (Fin n), Z.wt ε l a ≠ 0 → ∏ D ∈ a.parts, lab h o t l D = v) : glueR Z ε h o t l = v := by
  have h1 : glueR Z ε h o t l = ∑ a : Graf.Part (Fin n), Z.wt ε l a * v := Finset.sum_congr rfl fun a _ => by
    by_cases h0 : Z.wt ε l a = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hv a h0]
  rw [h1, ← Finset.sum_mul, wt_sum Z hε, one_mul]

/-- **The value one**: the points with the same labels as each other's neighbors lie where the functions are one. -/
lemma glueR_eq_one (hf : CutFits Z P c C) (hε : 0 < ε) {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) (hlab : ∀ i j, ‖(l i).2.2 - (l j).2.2‖ ≤ C * ε → o i = o j ∧ t i = t j)
    (hone : ∀ i y, ‖(l i).2.2 - y‖ ≤ C * ε → h (o i) (t i) y = 1) : glueR Z ε h o t l = 1 := by
  refine glueR_eq hε fun a ha => Finset.prod_eq_one fun D hD => ?_
  obtain ⟨i, hi⟩ := a.nonempty_of_mem_parts hD
  have h1 : ∀ j ∈ D, ‖(l i).2.2 - (l j).2.2‖ ≤ C * ε := fun j hj => (hf.far (Fin n) ε l a hε (room_energy hl).1 (room_energy hl).2 ha i j).1 ⟨D, hD, hi, hj⟩
  rw [lab_eq ⟨i, hi⟩ (i := o i) (j := t i) fun j hj => ⟨(hlab i j (h1 j hj)).1.symm, (hlab i j (h1 j hj)).2.symm⟩]
  exact hone i _ (cen_dist (fun j _ => room_energy_pos hl j) hi h1)

/-- **Merging.** -/
lemma glueR_merge {n' : ℕ} (hε : 0 < ε) {ρ : Fin n → Fin n'} (hρ : Function.Surjective ρ) {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedL ρ l l') (H : NoCut Z ε ρ l) (o : Fin n' → ι) (t : Fin n' → κ) :
    glueR Z ε h (o ∘ ρ) (t ∘ ρ) l = glueR Z ε h o t l' := by
  unfold glueR
  rw [Graf.sum_pullback hρ _ fun a ha => Graf.exists_pullback hρ a (H a (left_ne_zero_of_mul ha))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wt_pullback hε hρ hM H, Graf.parts_pullback hρ, Finset.prod_image (Graf.pre_injective hρ).injOn]
  congr 1
  exact Finset.prod_congr rfl fun D _ => lab_merge hρ hM o t D

lemma room_merge {m Y : ℝ} (hm : 0 < m) {n' : ℕ} {ρ : Fin n → Fin n'} (hρ : Function.Surjective ρ) {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedPts ρ l l') (hl : Room m Y (1 / 6) l) : Room m Y (1 / 6) l' := by
  have hpos : ∀ c, 0 < (l c).1 := fun c => by have := (hl.1 c).1; linarith
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hρ j
    have hc : c ∈ Finset.univ.filter fun c' => ρ c' = ρ c := by simp
    obtain ⟨h1, h2, -⟩ := hM (ρ c)
    constructor
    · rw [h1]
      exact (hl.1 c).1.trans_le (Finset.single_le_sum (f := fun c => (l c).1) (fun c' _ => (hpos c').le) hc)
    · rw [h1, h2, Finset.mul_sum]
      exact (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty ⟨c, hc⟩ fun c' _ => (hl.1 c').2)
  · have h1 : ∑ j, (l' j).1 = ∑ c, (l c).1 := by
      rw [← Finset.sum_fiberwise Finset.univ ρ]; exact Finset.sum_congr rfl fun d _ => (hM d).1
    rw [h1]; exact hl.2

/-! ### Uniform bounds of the derivatives -/

/-- The centre of a tight cluster, relative to one of its points. -/
lemma exists_cen_DB {m Y : ℝ} (hm : 0 < m) (hY : m ≤ Y) (hε : 0 < ε) (hε1 : ε ≤ 1) (d : ℝ) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (l : Fin n → Pt) (D : Finset (Fin n)) (c₀ : Fin n), Adm m Y l → c₀ ∈ D → (∀ j ∈ D, ‖(l j).2.2 - (l c₀).2.2‖ ≤ d) →
    DB M (fun u => cen (movePts ε l u) D - (l c₀).2.2) 0 := by
  obtain ⟨I, hI⟩ := exists_invE_DB (m := m) (Y := Y) hm hY
  let E : ℕ → ℝ := fun N => if N = 0 then 2 * Y else 1
  let X : ℕ → ℝ := fun N => if N = 0 then d else 1
  refine ⟨mulB I fun N => (⌊4 * Y / m⌋₊ : ℕ) * |mulB E X N|, fun n l D c₀ hl h0 hd => ?_⟩
  have hX : ∀ c ∈ D, DB X (fun u : Fin n → Pt => ((l c).2.2 - (l c₀).2.2) + ε • (u c).2.2) 0 := fun c hc => by
    refine DB.affine _ (ε • ((ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp ((ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c)))) 0 ?_ ?_
    · rw [map_zero, add_zero]; exact hd c hc
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      change ‖ε • (u c).2.2‖ ≤ 1 * ‖u‖
      rw [norm_smul, Real.norm_of_nonneg hε.le, one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hε1).trans ((norm_pt_le _).2.2.trans (norm_le_pi_norm u c))
  have hc : D.card ≤ ⌊4 * Y / m⌋₊ := (Finset.card_le_univ D).trans (hl.card_le hm)
  have h1 := (hI (Fin n) n id Function.injective_id D ε l ⟨c₀, h0⟩ hl).1.smul (DB.sum_le D (fun c hc => (DB_energy hm hl ε c).smul (hX c hc)) hc)
  refine h1.congr ?_
  have h3 : ∀ᶠ u in nhds (0 : Fin n → Pt), 0 < ∑ c ∈ D, (movePts ε l u c).1 := by
    have hcont : Continuous fun u : Fin n → Pt => ∑ c ∈ D, (movePts ε l u c).1 := by unfold movePts; fun_prop
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    exact Finset.sum_pos (fun c _ => by simpa [movePts] using hl.pos hm c) ⟨c₀, h0⟩
  filter_upwards [h3] with u hu
  unfold cen
  set s : ℝ := ∑ c ∈ D, (movePts ε l u c).1 with hs
  have h4 : ∀ c, (movePts ε l u c).1 • (((l c).2.2 - (l c₀).2.2) + ε • (u c).2.2) = (movePts ε l u c).1 • (movePts ε l u c).2.2 - (movePts ε l u c).1 • (l c₀).2.2 := fun c => by
    have : (movePts ε l u c).2.2 = (l c).2.2 + ε • (u c).2.2 := rfl
    rw [this]; module
  simp only [id, h4, Finset.sum_sub_distrib, ← Finset.sum_smul, ← hs]
  rw [smul_sub, smul_smul s⁻¹ s, inv_mul_cancel₀ hu.ne', one_smul]

/-- All functions `h i j` have common bounds. -/
lemma exists_bump_DB (hb : Bumps R s h) : ∃ V : ℕ → ℝ, ∀ i j x, DB V (h i j) x := by
  have h1 : ∀ i j, ∃ M : ℕ → ℝ, ∀ x, DB M (h i j) x := fun i j => exists_DB_of_support (hb.smooth i j) (R := R + 1) fun x hx => by
    by_contra h0
    linarith [hb.bdd i j x h0]
  choose V hV using h1
  refine ⟨fun N => ∑ i, ∑ j, |V i j N|, fun i j x => (hV i j x).mono fun N => (le_abs_self _).trans ?_⟩
  exact (Finset.single_le_sum (f := fun j => |V i j N|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |V i j N|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- **The bounds of the values.** -/
lemma exists_glueR_DB (hf : CutFits Z P c C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : Bumps R s h) : ∃ M : ℕ → ℝ, ∀ (n : ℕ) (o : Fin n → ι) (t : Fin n → κ) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → DB M (fun u => glueR Z ε h o t (movePts ε l u)) 0 := by
  have hF := hf.farH
  obtain ⟨A, hA⟩ := exists_wt_DB Z P.m_pos P.Y_large
  obtain ⟨V, hV⟩ := exists_bump_DB hb
  obtain ⟨X, hX⟩ := exists_cen_DB P.m_pos P.Y_large hε hε1 (C * ε)
  let n₀ := ⌊4 * P.Y / P.m⌋₊
  let one : ℕ → ℝ := fun N => |compB V X N| + 0
  let M₁ : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (n₀ + 1), |powB one j N|
  refine ⟨fun N => ((2 ^ 2 ^ n₀ : ℕ) : ℝ) * |mulB A M₁ N|, fun n o t l hl => ?_⟩
  have hla := hl.adm P.m_pos P.Y_large
  have hn : n ≤ n₀ := adm_n_le hla P.m_pos
  have key : ∀ a : Graf.Part (Fin n), DB (fun N => |mulB A M₁ N|) (fun u => Z.wt ε (movePts ε l u) a * ∏ D ∈ a.parts, lab h o t (movePts ε l u) D) 0 := by
    intro a
    have hcm := continuous_movePts ε l
    by_cases h0 : ∀ᶠ l' in nhds l, Z.wt ε l' a = 0
    · have h1 : ∀ᶠ u in nhds (0 : Fin n → Pt), Z.wt ε (movePts ε l u) a = 0 := hcm.continuousAt.eventually (by rw [movePts_zero]; exact h0)
      refine ((DB.const (0 : ℝ) (0 : Fin n → Pt)).mono (M' := fun N => |mulB A M₁ N|) fun N => by simp).congr ?_
      filter_upwards [h1] with u hu
      rw [hu, zero_mul]
    · have hN := fun i j => hF.closed hε hla (Filter.not_eventually.1 h0) i j
      refine ((hA (Fin n) n id Function.injective_id a ε ε l hε le_rfl hla).mul (DB.prod_le a.parts (fun D hD => ?_) (k := n₀) (((a.card_parts_le_card).trans (by simp)).trans hn))).abs
      obtain ⟨c₀, h1⟩ := a.nonempty_of_mem_parts hD
      by_cases h2 : ∃ i j, ∀ c ∈ D, o c = i ∧ t c = j
      · obtain ⟨i, j, h2⟩ := h2
        have h3 := hX n l D c₀ hla h1 fun j hj => (hN j c₀).1 ⟨D, hD, hj, h1⟩
        have h4 := DB.comp (g := fun y => h i j ((l c₀).2.2 + y)) ((hV i j _).shift) h3
        refine (h4.mono fun N => by simp only [one, add_zero]; exact le_abs_self _).congr (Eventually.of_forall fun u => ?_)
        change lab h o t (movePts ε l u) D = h i j ((l c₀).2.2 + (cen (movePts ε l u) D - (l c₀).2.2))
        rw [lab_eq ⟨c₀, h1⟩ h2, add_sub_cancel]
      · refine ((DB.const (0 : ℝ) (0 : Fin n → Pt)).mono (M' := one) fun N => by simp [one]).congr (Eventually.of_forall fun u => ?_)
        by_contra h3
        obtain ⟨i, j, h4, -⟩ := lab_ne h3
        exact h2 ⟨i, j, h4⟩
  have h5 := DB.sum_le (Finset.univ : Finset (Graf.Part (Fin n))) (fun a _ => key a) (card_part_le (Fin n) (by simpa using hn))
  refine h5.mono fun N => by rw [abs_abs]

/-! ### The glued symbol is a symbol -/

/-- What a value different from zero says about the points. -/
lemma glue_ne (hf : CutFits Z P c C) (hε : 0 < ε) {w z} {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} (h0 : Z.glue P.m P.Y ε h w z n o t l ≠ 0) :
    Room P.m P.Y (1 / 6) l ∧ Function.Surjective o ∧ Function.Surjective t ∧ ∃ y : Fin n → Graf.V2, ∀ i, ‖(l i).2.2 - y i‖ ≤ C * ε ∧ h (o i) (t i) (y i) ≠ 0 := by
  rw [glue_apply] at h0
  split_ifs at h0 with h1
  · exact ⟨h1.1, h1.2.1, h1.2.2, glueR_ne hf hε h1.1 (by exact_mod_cast h0)⟩
  · exact absurd rfl h0

lemma glue_bdd (hf : CutFits Z P c C) (hε : 0 < ε) (hb : Bumps R s h) {w z} {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} (h0 : Z.glue P.m P.Y ε h w z n o t l ≠ 0) (i : Fin n) : ‖(l i).2.2‖ ≤ R + C * ε := by
  obtain ⟨-, -, -, y, hy⟩ := glue_ne hf hε h0
  have h1 := norm_sub_norm_le (l i).2.2 (y i)
  linarith [(hy i).1, hb.bdd _ _ _ (hy i).2]

/-- Two points with different labels have a distance. -/
lemma glue_sep (hf : CutFits Z P c C) (hε : 0 < ε) (hb : Bumps R s h) {w z} {o : Fin n → ι} {t : Fin n → κ} {l : Fin n → Pt} (h0 : Z.glue P.m P.Y ε h w z n o t l ≠ 0) (i j : Fin n) (hij : (o i, t i) ≠ (o j, t j)) :
    s - 2 * (C * ε) ≤ ‖(l i).2.2 - (l j).2.2‖ := by
  obtain ⟨-, -, -, y, hy⟩ := glue_ne hf hε h0
  have h1 := hb.sep _ _ _ _ _ _ (hy i).2 (hy j).2 hij
  have h2 : y i - y j = ((l i).2.2 - (l j).2.2) - ((l i).2.2 - y i) + ((l j).2.2 - y j) := by abel
  have h3 : ‖y i - y j‖ ≤ ‖(l i).2.2 - (l j).2.2‖ + ‖(l i).2.2 - y i‖ + ‖(l j).2.2 - y j‖ := by
    rw [h2]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith [(hy i).1, (hy j).1]

lemma room_perm {m Y : ℝ} (π : Equiv.Perm (Fin n)) (l : Fin n → Pt) : Room m Y (1 / 6) (l ∘ π) ↔ Room m Y (1 / 6) l := by
  unfold Room
  have h1 : ∑ c, ((l ∘ π) c).1 = ∑ c, (l c).1 := Equiv.sum_comp π fun c => (l c).1
  rw [h1]
  refine and_congr_left fun _ => ⟨fun h c => ?_, fun h c => h (π c)⟩
  have := h (π.symm c)
  simpa using this

/-- **The glued symbol is a symbol at the scale one.** -/
theorem glue_isSym (hf : CutFits Z P c C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : Bumps R s h) (h0 : P.ε₀ ≤ c * ε) (h2 : P.ε₂ + 2 * (C * ε) ≤ s) : ∃ K : ℕ → ℝ, IsSym P K 1 1 (Z.glue P.m P.Y ε h) := by
  obtain ⟨M, hM⟩ := exists_glueR_DB (Z := Z) (h := h) hf hε hε1 hb
  let n₀ := ⌊4 * P.Y / P.m⌋₊
  -- the derivatives of one entry
  have hb1 : ∀ N w z n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → symDeriv 1 N (Z.glue P.m P.Y ε h w z n o t) l ≤ ε⁻¹ ^ N * |M N| := by
    intro N w z n o t l hl
    refine (symDeriv_scale hε hε1 1 N _ l).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_one]
    by_cases hs : Function.Surjective o ∧ Function.Surjective t
    · have h3 := (hM n o t l hl).ofReal.abs
      refine (h3.congr ?_).2 N
      have h4 : ∀ᶠ u in nhds (0 : Fin n → Pt), Room P.m P.Y (1 / 6) (movePts ε l u) := (continuous_movePts ε l).continuousAt.eventually (by rw [movePts_zero]; exact (isOpen_room _ _ _).mem_nhds hl)
      filter_upwards [h4] with u hu
      rw [glue_apply, ite_eq_left ⟨hu, hs⟩]
    · have h3 : ∀ᶠ l' in nhds l, Z.glue P.m P.Y ε h w z n o t l' = 0 := Eventually.of_forall fun l' => by rw [glue_apply]; exact ite_eq_right fun h' => hs h'.2
      rw [symDeriv_eq_zero _ _ h3]; exact abs_nonneg _
  have hsm : ∀ w z n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (Z.glue P.m P.Y ε h w z n o t) l := by
    intro w z n o t l hl
    by_cases hs : Function.Surjective o ∧ Function.Surjective t
    · refine (contDiffAt_of_movePts (F := fun l => ((glueR Z ε h o t l : ℝ) : ℂ)) hε.ne' (hM n o t l hl).ofReal.1).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_room _ _ _).mem_nhds hl] with l' hl'
      rw [glue_apply, ite_eq_left ⟨hl', hs⟩]
    · exact contDiffAt_const.congr_of_eventuallyEq (Eventually.of_forall fun l' => by rw [glue_apply]; exact ite_eq_right fun h' => hs h'.2)
  -- the number of labels
  let G : ℝ := (Fintype.card ι + 1) ^ n₀ * (Fintype.card κ + 1) ^ n₀
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)])) (one_le_pow₀ (by linarith [(Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ _)]))
  have hcard : ∀ (X : Type) [Fintype X] (n : ℕ), n ≤ n₀ → (Fintype.card (Fin n → X) : ℝ) ≤ (Fintype.card X + 1) ^ n₀ := fun X _ n hn => by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) n).trans (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (Fintype.card X) : (0 : ℝ) ≤ _)]) hn)
  have hUnit : ∀ X : Finset Unit, (X.card : ℝ) ≤ 1 := fun X => by exact_mod_cast (Finset.card_le_univ X).trans (by simp)
  refine ⟨fun N => G * (ε⁻¹ ^ N * |M N|), one_pos, zero_le_one, fun w z n π o t l => ?_, fun w z n o t l hl => (hsm w z n o t l hl).contDiffWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · -- permutations
    have h1 : (Room P.m P.Y (1 / 6) (l ∘ π) ∧ Function.Surjective (o ∘ π) ∧ Function.Surjective (t ∘ π)) ↔ (Room P.m P.Y (1 / 6) l ∧ Function.Surjective o ∧ Function.Surjective t) := by
      rw [room_perm, π.surjective_comp, π.surjective_comp]
    have h3 : glueR Z ε h (o ∘ π) (t ∘ π) (l ∘ π) = glueR Z ε h o t l := glueR_merge hε π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _) o t
    exact glue_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h3
  · -- rows
    intro N w n o l hl X
    have hn := hl.n_le P.m_pos P.Y_large
    rw [Real.one_rpow, mul_one, mul_one]
    calc ∑ z ∈ X, ∑ t : Fin n → κ, symDeriv 1 N (Z.glue P.m P.Y ε h w z n o t) l ≤ ∑ z ∈ X, ∑ t : Fin n → κ, ε⁻¹ ^ N * |M N| := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => hb1 N w z n o t l hl
      _ = X.card * (Fintype.card (Fin n → κ) * (ε⁻¹ ^ N * |M N|)) := by rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
      _ ≤ 1 * ((Fintype.card κ + 1) ^ n₀ * (ε⁻¹ ^ N * |M N|)) := by
          refine mul_le_mul (hUnit X) (mul_le_mul_of_nonneg_right (hcard κ n hn) (by positivity)) (by positivity) zero_le_one
      _ ≤ _ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]))
  · -- columns
    intro N z n t l hl X
    have hn := hl.n_le P.m_pos P.Y_large
    rw [Real.one_rpow, mul_one, mul_one]
    calc ∑ w ∈ X, ∑ o : Fin n → ι, symDeriv 1 N (Z.glue P.m P.Y ε h w z n o t) l ≤ ∑ w ∈ X, ∑ o : Fin n → ι, ε⁻¹ ^ N * |M N| := Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => hb1 N w z n o t l hl
      _ = X.card * (Fintype.card (Fin n → ι) * (ε⁻¹ ^ N * |M N|)) := by rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
      _ ≤ 1 * ((Fintype.card ι + 1) ^ n₀ * (ε⁻¹ ^ N * |M N|)) := by
          refine mul_le_mul (hUnit X) (mul_le_mul_of_nonneg_right (hcard ι n hn) (by positivity)) (by positivity) zero_le_one
      _ ≤ _ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [(Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ _)]))
  · -- merging
    intro w z n n' π o t l l' hπ hM' hl hd
    have hl' := room_merge P.m_pos hπ hM' hl
    have hF := hf.farH
    have h3 : glueR Z ε h (o ∘ π) (t ∘ π) l = glueR Z ε h o t l' :=
      glueR_merge hε hπ hM' (hF.noCut hε (hl.adm P.m_pos P.Y_large) fun x y e => (hd x y e).trans (by rw [mul_one]; exact h0)) o t
    have h1 : (Room P.m P.Y (1 / 6) l ∧ Function.Surjective (o ∘ π) ∧ Function.Surjective (t ∘ π)) ↔ (Room P.m P.Y (1 / 6) l' ∧ Function.Surjective o ∧ Function.Surjective t) :=
      ⟨fun ⟨_, h5, h6⟩ => ⟨hl', h5.of_comp, h6.of_comp⟩, fun ⟨_, h5, h6⟩ => ⟨hl, h5.comp hπ, h6.comp hπ⟩⟩
    exact glue_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h3
  · intro w z n o t l h3
    obtain ⟨-, h4, h5, -⟩ := glue_ne hf hε h3
    exact ⟨h4, h5⟩
  · intro w z n o t l hl h3 i j hij
    have h4 := glue_sep hf hε hb h3 i j fun e => hij (by
      have e1 : o i = o j := congrArg Prod.fst e
      have e2 : t i = t j := congrArg Prod.snd e
      exact ⟨fun _ => e2, fun _ => e1⟩)
    rw [mul_one]
    linarith

/-- **The adjoint** is the glued symbol with the labels exchanged. -/
lemma glue_adj (m Y : ℝ) : (Z.glue m Y ε h).adj = Z.glue m Y ε fun j i => h i j := by
  funext z w n t o l
  exact glue_swap m Y ε h w z w z o t l

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
lemma Bumps.swap (hb : Bumps R s h) : Bumps R s fun j i => h i j :=
  ⟨fun j i => hb.smooth i j, fun j i => hb.le_one i j, fun j i => hb.bdd i j, fun j i j' i' x x' h1 h2 hne => hb.sep i j i' j' x x' h1 h2 fun e => hne (by rw [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)⟩

/-- A sum with at most one term. -/
lemma sum_le_one_of_unique {α : Type*} (A : Finset α) (f : α → ℝ) (h1 : ∀ x ∈ A, f x ≤ 1) (h2 : ∀ x ∈ A, ∀ y ∈ A, f x ≠ 0 → f y ≠ 0 → x = y) : ∑ x ∈ A, f x ≤ 1 := by
  by_cases h3 : ∃ x ∈ A, f x ≠ 0
  · obtain ⟨x, hx, hx0⟩ := h3
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => by_contra fun hy0 => hne (h2 y hy x hx hy0 hx0)]
    exact h1 x hx
  · push Not at h3
    rw [Finset.sum_eq_zero h3]; exact zero_le_one

/-- **The matrix of the glued symbol has at most one entry different from zero**, so its norm is at most one. -/
theorem glue_supLE (hf : CutFits Z P c C) (hε : 0 < ε) (hb : Bumps R s h) (h2 : P.ε₂ + 2 * (C * ε) ≤ s) : (Z.glue P.m P.Y ε h).SupLE P 1 := by
  refine ⟨zero_le_one, fun n l hl X X' a => ?_⟩
  have hεp : 0 < P.ε₂ := by have := P.ε₀_pos; have := P.ε₀_small; linarith
  -- the labels are determined by the points
  have huniq : ∀ w z w' z' (o o' : Fin n → ι) (t t' : Fin n → κ), Z.glue P.m P.Y ε h w z n o t l ≠ 0 → Z.glue P.m P.Y ε h w' z' n o' t' l ≠ 0 → o = o' ∧ t = t' := by
    intro w z w' z' o o' t t' h3 h4
    obtain ⟨-, -, -, y, hy⟩ := glue_ne hf hε h3
    obtain ⟨-, -, -, y', hy'⟩ := glue_ne hf hε h4
    have h5 : ∀ i, (o i, t i) = (o' i, t' i) := fun i => by
      by_contra hne
      have h6 := hb.sep _ _ _ _ _ _ (hy i).2 (hy' i).2 hne
      have h7 : ‖y i - y' i‖ ≤ ‖(l i).2.2 - y i‖ + ‖(l i).2.2 - y' i‖ := by
        rw [show y i - y' i = ((l i).2.2 - y' i) - ((l i).2.2 - y i) by abel, add_comm]; exact norm_sub_le _ _
      linarith [(hy i).1, (hy' i).1]
    exact ⟨funext fun i => congrArg Prod.fst (h5 i), funext fun i => congrArg Prod.snd (h5 i)⟩
  have hle : ∀ w z (o : Fin n → ι) (t : Fin n → κ), ‖Z.glue P.m P.Y ε h w z n o t l‖ ^ 2 ≤ 1 := fun w z o t => by
    rw [glue_apply]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (glueR_mem hε hb o t l)
    · simp
  have hW : ∀ w w' : Unit, w = w' := fun _ _ => rfl
  have h1 : ∀ (z : Unit) (t : Fin n → κ), ‖∑ w ∈ X, ∑ o : Fin n → ι, Z.glue P.m P.Y ε h w z n o t l * a w o‖ ^ 2 = ∑ w ∈ X, ∑ o : Fin n → ι, ‖Z.glue P.m P.Y ε h w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2 := fun z t => by
    rw [Finset.sum_sigma', Finset.sum_sigma', norm_sum_sq_of_unique _ _ fun x _ y _ hx hy => ?_]
    · exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, mul_pow]
    · have h3 := (huniq _ _ _ _ _ _ _ _ (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)).1
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      obtain rfl : x1 = y1 := hW _ _
      have h4 : x2 = y2 := h3
      rw [h4]
  rw [one_pow, one_mul]
  calc ∑ z ∈ X', ∑ t : Fin n → κ, ‖∑ w ∈ X, ∑ o : Fin n → ι, Z.glue P.m P.Y ε h w z n o t l * a w o‖ ^ 2
      = ∑ z ∈ X', ∑ t : Fin n → κ, ∑ w ∈ X, ∑ o : Fin n → ι, ‖Z.glue P.m P.Y ε h w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2 := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => h1 z t
    _ = ∑ w ∈ X, ∑ o : Fin n → ι, ∑ z ∈ X', ∑ t : Fin n → κ, ‖Z.glue P.m P.Y ε h w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2 := by
        exact sum_swap4 (α := Unit) (β := Unit) (γ := fun _ => Fin n → κ) (δ := fun _ => Fin n → ι) X' X fun z t w o => ‖Z.glue P.m P.Y ε h w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2
    _ ≤ _ := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => ?_
        rw [Finset.sum_sigma']
        rw [← Finset.sum_mul]
        refine mul_le_of_le_one_left (sq_nonneg _) ?_
        refine sum_le_one_of_unique _ _ (fun x _ => hle _ _ _ _) fun x _ y _ hx0 hy0 => ?_
        have h4 := (huniq _ _ _ _ _ _ _ _ (norm_ne_zero_iff.1 (pow_ne_zero_iff two_ne_zero |>.1 hx0)) (norm_ne_zero_iff.1 (pow_ne_zero_iff two_ne_zero |>.1 hy0))).2
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        obtain rfl : x1 = y1 := hW _ _
        have h5 : x2 = y2 := h4
        rw [h5]

end IsingCompleteness.VelMain
