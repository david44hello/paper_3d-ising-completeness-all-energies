-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainSym

/-!
# Partitions at different resolutions, and the partition of unity for tight and separated clusters

1. A relevant partition at a small resolution refines the relevant ones at a much larger resolution, so it has at least as many clusters, and it is the same partition if the numbers are equal.
2. For a configuration of `j` tight clusters with large distances the squares of the glued symbols with the windows `ϖ (x / ρ - z_i)` add up to `j!`, summed over the labels and the positions `z`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {Z : Cut} {P : CalcParam} {c C : ℝ} {n : ℕ}

/-! ### Refinements -/

lemma parts_eq_image (a : Graf.Part (Fin n)) : a.parts = Finset.univ.image a.part := by
  ext D
  rw [Graf.mem_parts_iff, Finset.mem_image]
  simp

lemma part_eq_iff (a : Graf.Part (Fin n)) (x y : Fin n) : a.part x = a.part y ↔ Graf.Same a x y := by
  constructor
  · intro h
    rw [Graf.same_iff, h]
    exact part_nonempty a y
  · intro h
    ext z
    rw [← Graf.same_iff, ← Graf.same_iff]
    exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

/-- The map from the clusters of a finer partition to the ones of a coarser one. -/
lemma exists_coarse {a b : Graf.Part (Fin n)} (h : ∀ x y, Graf.Same a x y → Graf.Same b x y) : ∃ φ : Finset (Fin n) → Finset (Fin n), ∀ x, φ (a.part x) = b.part x := by
  classical
  refine ⟨fun D => if hD : D.Nonempty then b.part hD.choose else ∅, fun x => ?_⟩
  have hne : (a.part x).Nonempty := ⟨x, part_nonempty a x⟩
  simp only [hne, dite_true]
  exact ((part_eq_iff b x _).2 (h _ _ ((Graf.same_iff a x _).2 hne.choose_spec))).symm

lemma card_le_of_refine {a b : Graf.Part (Fin n)} (h : ∀ x y, Graf.Same a x y → Graf.Same b x y) : b.parts.card ≤ a.parts.card := by
  classical
  obtain ⟨φ, hφ⟩ := exists_coarse h
  have h1 : b.parts = a.parts.image φ := by
    rw [parts_eq_image a, parts_eq_image b, Finset.image_image]
    exact Finset.image_congr fun x _ => (hφ x).symm
  rw [h1]
  exact Finset.card_image_le

lemma eq_of_refine {a b : Graf.Part (Fin n)} (h : ∀ x y, Graf.Same a x y → Graf.Same b x y) (hc : a.parts.card ≤ b.parts.card) : a = b := by
  classical
  obtain ⟨φ, hφ⟩ := exists_coarse h
  have hinj : Set.InjOn φ a.parts := by
    refine Finset.injOn_of_surjOn_of_card_le φ (t := b.parts) (fun D hD => ?_) (fun D hD => ?_) hc
    · obtain ⟨x, rfl⟩ := (Graf.mem_parts_iff a D).1 hD
      rw [hφ]; exact b.part_mem.2 (Finset.mem_univ x)
    · obtain ⟨x, rfl⟩ := (Graf.mem_parts_iff b D).1 hD
      exact ⟨a.part x, a.part_mem.2 (Finset.mem_univ x), hφ x⟩
  refine Graf.part_ext fun x y => ⟨h x y, fun h1 => ?_⟩
  rw [← part_eq_iff]
  refine hinj (a.part_mem.2 (Finset.mem_univ x)) (a.part_mem.2 (Finset.mem_univ y)) ?_
  rw [hφ, hφ, part_eq_iff]; exact h1

/-- Relevant partitions at different resolutions. -/
lemma refine_of_scales (hf : CutFits Z P c C) {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : C * r < c * r') {a b : Graf.Part (Fin n)} (ha : Z.wt r l a ≠ 0) (hb : Z.wt r' l b ≠ 0) :
    ∀ x y, Graf.Same a x y → Graf.Same b x y := fun x y hxy => by
  by_contra hs
  have h1 := (hf.far (Fin n) r l a hr (room_energy hl).1 (room_energy hl).2 ha x y).1 hxy
  have h2 := (hf.far (Fin n) r' l b hr' (room_energy hl).1 (room_energy hl).2 hb x y).2 hs
  linarith

lemma exists_wt {ε : ℝ} (hε : 0 < ε) (l : Fin n → Pt) : ∃ a : Graf.Part (Fin n), Z.wt ε l a ≠ 0 := by
  by_contra! h
  have := wt_sum Z hε l
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_const_zero] at this
  exact zero_ne_one this

lemma card_parts_le_n (a : Graf.Part (Fin n)) : a.parts.card ≤ n := (a.card_parts_le_card).trans (by simp)

lemma numW_ne {ε : ℝ} {p : ℕ → Prop} [DecidablePred p] {l : Fin n → Pt} (h : numW Z ε p l ≠ 0) : ∃ a : Graf.Part (Fin n), p a.parts.card ∧ Z.wt ε l a ≠ 0 := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at ha with h1
  · exact ⟨a, h1, ha⟩
  · exact absurd rfl ha

lemma numW_compl {ε : ℝ} (hε : 0 < ε) (p : ℕ → Prop) [DecidablePred p] (l : Fin n → Pt) : numW Z ε p l + numW Z ε (fun k => ¬ p k) l = 1 := by
  unfold numW
  rw [← Finset.sum_add_distrib, ← wt_sum Z hε l]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : p a.parts.card <;> simp [h]

/-- `η_ε` is the weight of the partitions with at least two clusters. -/
lemma spread_eq_numW {ε : ℝ} (hε : 0 < ε) (l : Fin n → Pt) : Z.spread ε l = numW Z ε (fun k => 2 ≤ k) l := by
  classical
  have h1 : ∀ a : Graf.Part (Fin n), ¬ 2 ≤ a.parts.card ↔ a = kerPart fun _ : Fin n => () := fun a => by
    constructor
    · intro h
      have h2 : a.parts.card ≤ 1 := by omega
      refine Graf.part_ext fun x y => ⟨fun _ => same_one x y, fun _ => ?_⟩
      rw [← part_eq_iff]
      exact Finset.card_le_one.1 h2 _ (a.part_mem.2 (Finset.mem_univ x)) _ (a.part_mem.2 (Finset.mem_univ y))
    · rintro rfl
      have h2 : (kerPart fun _ : Fin n => ()).parts.card ≤ 1 := by
        rw [parts_eq_image]
        refine Finset.card_le_one.2 fun D hD D' hD' => ?_
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hD
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hD'
        exact (part_eq_iff _ x y).2 (same_one x y)
      omega
  have h2 : numW Z ε (fun k => ¬ 2 ≤ k) l = Z.one ε l := by
    unfold numW Cut.one
    rw [Finset.sum_eq_single (kerPart fun _ : Fin n => ())]
    · exact ite_eq_left ((h1 _).2 rfl)
    · exact fun a _ ha => ite_eq_right fun h => ha ((h1 a).1 h)
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 := numW_compl (Z := Z) hε (fun k => 2 ≤ k) l
  unfold Cut.spread
  linarith

/-! ### The partition of unity -/

/-- The window about the grid point `z i`, in units of `ρ`. -/
noncomputable def winB (Z : Cut) (ρ : ℝ) {j : ℕ} (z : Fin j → ℤ × ℤ) (i : Fin j) (x : Graf.V2) : ℝ := Z.ϖ (ρ⁻¹ • x - ptZ (z i))

lemma win_le_one (Z : Cut) (x : Graf.V2) : |Z.ϖ x| ≤ 1 := by
  have h1 := hasSum_window Z x
  have h2 := h1.summable.sum_le_tsum {(0, 0)} fun z _ => sq_nonneg _
  rw [Finset.sum_singleton, h1.tsum_eq] at h2
  have h3 : x - ptZ (0, 0) = x := by ext i; fin_cases i <;> simp [ptZ]
  rw [h3] at h2
  exact (sq_le_one_iff_abs_le_one _).1 h2

lemma winB_ne {ρ : ℝ} (hρ : 0 < ρ) {j : ℕ} {z : Fin j → ℤ × ℤ} {i : Fin j} {x : Graf.V2} (h : winB Z ρ z i x ≠ 0) : ‖x - ρ • ptZ (z i)‖ ≤ 2 * ρ := by
  have h1 : ‖ρ⁻¹ • x - ptZ (z i)‖ < 2 := not_le.1 fun h1 => h (Z.support _ h1)
  have h2 : x - ρ • ptZ (z i) = ρ • (ρ⁻¹ • x - ptZ (z i)) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  rw [h2, norm_smul, Real.norm_of_nonneg hρ.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h1.le hρ.le

lemma winB_smooth {ρ : ℝ} {j : ℕ} (z : Fin j → ℤ × ℤ) (i : Fin j) : ContDiff ℝ (⊤ : ℕ∞) (winB Z ρ z i) := Z.smooth.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : Graf.V2 => ρ⁻¹ • x - ptZ (z i))

/-- The positions that occur for points of size at most `B`. -/
noncomputable def boxZ (ρ B : ℝ) (j : ℕ) : Finset (Fin j → ℤ × ℤ) := Fintype.piFinset fun _ => nearZ2 ⌈ρ⁻¹ * B + 2⌉₊ 0

/-- The squares of the windows add up to one. -/
lemma sum_box {ρ B : ℝ} (hρ : 0 < ρ) {j : ℕ} (y : Fin j → Graf.V2) (hy : ∀ i, ‖y i‖ ≤ B) : ∑ z ∈ boxZ ρ B j, ∏ i, winB Z ρ z i (y i) ^ 2 = 1 := by
  have h1 : ∀ i, ∑ z ∈ nearZ2 ⌈ρ⁻¹ * B + 2⌉₊ 0, Z.ϖ (ρ⁻¹ • y i - ptZ z) ^ 2 = 1 := fun i => by
    rw [← (hasSum_window Z (ρ⁻¹ • y i)).tsum_eq]
    refine (tsum_eq_sum fun z hz => ?_).symm
    rw [Z.support, sq, zero_mul]
    by_contra h
    refine hz (mem_nearZ2 (le_trans ?_ (Nat.le_ceil _)))
    rw [zero_sub, norm_neg]
    have h2 : ‖ptZ z‖ ≤ ‖ρ⁻¹ • y i - ptZ z‖ + ‖ρ⁻¹ • y i‖ := by
      have := norm_sub_le (ρ⁻¹ • y i) (ρ⁻¹ • y i - ptZ z)
      rw [sub_sub_cancel] at this; linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le] at h2
    have h3 : ρ⁻¹ * ‖y i‖ ≤ ρ⁻¹ * B := mul_le_mul_of_nonneg_left (hy i) (by positivity)
    linarith [not_le.1 h]
  have h2 := (Finset.prod_univ_sum (fun _ : Fin j => nearZ2 ⌈ρ⁻¹ * B + 2⌉₊ 0) fun i z => Z.ϖ (ρ⁻¹ • y i - ptZ z) ^ 2).symm
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const_one] at h2
  exact h2

/-- The labels that number the clusters of `a`. -/
def labE {j : ℕ} (a : Graf.Part (Fin n)) (e : a.parts ≃ Fin j) (i : Fin n) : Fin j := e ⟨a.part i, a.part_mem.2 (Finset.mem_univ i)⟩

lemma labE_surj {j : ℕ} (a : Graf.Part (Fin n)) (e : a.parts ≃ Fin j) : Function.Surjective (labE a e) := fun i => by
  obtain ⟨⟨D, hD⟩, rfl⟩ := e.surjective i
  obtain ⟨x, rfl⟩ := (Graf.mem_parts_iff a D).1 hD
  exact ⟨x, rfl⟩

lemma labE_inj {j : ℕ} (a : Graf.Part (Fin n)) : Function.Injective (labE a (j := j)) := fun e e' h => by
  ext ⟨D, hD⟩
  obtain ⟨x, rfl⟩ := (Graf.mem_parts_iff a D).1 hD
  exact congrArg Fin.val (congrFun h x)

/-- **The sum of the squares** of the glued symbol with windows over the labels and the positions, for a configuration with one relevant partition into `j` clusters. -/
lemma sum_glue_sq {ε ρ B : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) {j : ℕ} {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) {a : Graf.Part (Fin n)} (hj : a.parts.card = j) (ha : ∀ b : Graf.Part (Fin n), Z.wt ε l b ≠ 0 → b = a)
    (hB : ∀ D ∈ a.parts, ‖cen l D‖ ≤ B) (hs : Function.Surjective fun _ : Fin n => ()) :
    ∑ z ∈ boxZ ρ B j, ∑ t : Fin n → Fin j, (if Function.Surjective t then glueR Z ε (fun (_ : Unit) i => winB Z ρ z i) (fun _ => ()) t l else 0) ^ 2 = j.factorial := by
  classical
  -- the value for given labels
  have hval : ∀ z (t : Fin n → Fin j), glueR Z ε (fun (_ : Unit) i => winB Z ρ z i) (fun _ => ()) t l = ∏ D ∈ a.parts, lab (fun (_ : Unit) i => winB Z ρ z i) (fun _ => ()) t l D := fun z t =>
    glueR_eq hε fun b hb => by rw [ha b hb]
  -- labels that number the clusters
  have hE : ∀ z (e : a.parts ≃ Fin j), glueR Z ε (fun (_ : Unit) i => winB Z ρ z i) (fun _ => ()) (labE a e) l = ∏ i, winB Z ρ z i (cen l (e.symm i).1) := fun z e => by
    rw [hval, ← Finset.prod_coe_sort a.parts, ← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨⟨D, hD⟩, hi⟩ : ∃ x, x = e.symm i := ⟨_, rfl⟩
    rw [← hi]
    have hi' : e ⟨D, hD⟩ = i := by rw [hi, Equiv.apply_symm_apply]
    refine lab_eq (h := fun (_ : Unit) i => winB Z ρ z i) (a.nonempty_of_mem_parts hD) (i := ()) fun x hx => ⟨rfl, ?_⟩
    rw [← hi']
    unfold labE
    congr 2
    exact a.part_eq_of_mem hD hx
  have hsum : ∀ z, ∑ t : Fin n → Fin j, (if Function.Surjective t then glueR Z ε (fun (_ : Unit) i => winB Z ρ z i) (fun _ => ()) t l else 0) ^ 2 = ∑ e : a.parts ≃ Fin j, ∏ i, winB Z ρ z i (cen l (e.symm i).1) ^ 2 := fun z => by
    refine (Fintype.sum_of_injective (labE a (j := j)) (labE_inj a) _ _ (fun t ht => ?_) fun e => ?_).symm
    · -- other labels give nothing
      by_contra h0
      have h1 : (if Function.Surjective t then glueR Z ε (fun (_ : Unit) i => winB Z ρ z i) (fun _ => ()) t l else 0) ≠ 0 := fun h => h0 (by rw [h]; ring)
      split_ifs at h1 with hts
      · rw [hval, Finset.prod_ne_zero_iff] at h1
        have h2 : ∀ x y, a.part x = a.part y → t x = t y := fun x y hxy => by
          obtain ⟨_, i, h3, -⟩ := lab_ne (h1 _ (a.part_mem.2 (Finset.mem_univ x)))
          rw [(h3 x (part_nonempty a x)).2, (h3 y (by rw [hxy]; exact part_nonempty a y)).2]
        let f : a.parts → Fin j := fun D => t (a.nonempty_of_mem_parts D.2).choose
        have hf : ∀ x, f ⟨a.part x, a.part_mem.2 (Finset.mem_univ x)⟩ = t x := fun x => by
          refine h2 _ _ ?_
          exact a.part_eq_of_mem (a.part_mem.2 (Finset.mem_univ x)) (a.nonempty_of_mem_parts (a.part_mem.2 (Finset.mem_univ x))).choose_spec
        have hfs : Function.Surjective f := fun i => by
          obtain ⟨x, rfl⟩ := hts i
          exact ⟨_, hf x⟩
        have hfb : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨hfs, by rw [Fintype.card_coe, hj, Fintype.card_fin]⟩
        exact ht ⟨Equiv.ofBijective f hfb, funext hf⟩
      · exact h1 rfl
    · rw [ite_eq_left (labE_surj a e), hE, Finset.prod_pow]
  rw [Finset.sum_congr rfl fun z _ => hsum z, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun e _ => sum_box hρ (fun i => cen l (e.symm i).1) fun i => hB _ (e.symm i).2]
  have h1 : Fintype.card (a.parts ≃ Fin j) = j.factorial := by
    have e₀ : a.parts ≃ Fin j := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hj, Fintype.card_fin])
    rw [Fintype.card_equiv e₀, Fintype.card_coe, hj]
  rw [Finset.sum_const, Finset.card_univ, h1, nsmul_eq_mul, mul_one]

end IsingCompleteness.VelMain
