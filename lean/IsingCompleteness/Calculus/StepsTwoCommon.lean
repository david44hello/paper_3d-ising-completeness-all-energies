-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoChange

/-!
# Two cuttings: the common pieces

`comCut 𝒯 𝒯'` is the cutting whose cells are the nonempty intersections of a cell of `𝒯` and a cell of `𝒯'`. A state on the cells of `𝒯` and of `𝒯'` with margin `L^{1/3} / 8` lives on the common pieces with margin `L^{1/3} / 16` (`com_fSt`).
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

/-! ### Counting separated points in a ball -/

section apart

/-- Separated points in a ball of the plane are finitely many, with a polynomial bound. -/
theorem fin_apart {α : Type} (S : Set α) (f : α → Plane) (z₀ : Plane) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (hball : ∀ a ∈ S, dist (f a) z₀ ≤ R)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ dist (f a) (f b)) : ∃ F : Finset α, (∀ a, a ∈ F ↔ a ∈ S) ∧ (F.card : ℝ) ≤ (2 * (2 * R / d + 2) + 1) ^ 2 := by
  classical
  set h := d / 2 with hh
  have hh0 : 0 < h := by positivity
  have hRh0 : 0 ≤ R / h := by positivity
  set M : ℕ := ⌈R / h⌉₊ + 1 with hM
  let B : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let φ : S → ℤ × ℤ := fun a => (⌊((f a.1).1 - z₀.1) / h⌋, ⌊((f a.1).2 - z₀.2) / h⌋)
  have hcoord : ∀ {u : ℝ}, |u| ≤ R → ⌊u / h⌋ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := fun {u} hu => by
    have hu1 := (abs_le.1 hu).1
    have hu2 := (abs_le.1 hu).2
    have h1 : ((-(M : ℤ) : ℤ) : ℝ) ≤ u / h := by
      have k1 : -(R / h) ≤ u / h := by rw [← neg_div]; exact div_le_div_of_nonneg_right hu1 hh0.le
      have k2 : (R / h : ℝ) ≤ ⌈R / h⌉₊ := Nat.le_ceil _
      push_cast [hM]
      linarith
    have h2 : (⌊u / h⌋ : ℝ) ≤ ((M : ℤ) : ℝ) := by
      have k1 : u / h ≤ R / h := div_le_div_of_nonneg_right hu2 hh0.le
      have k2 : (R / h : ℝ) ≤ ⌈R / h⌉₊ := Nat.le_ceil _
      have k3 := Int.floor_le (u / h)
      push_cast [hM]
      linarith
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 h1, Int.cast_le.1 h2⟩
  have hmem : ∀ a : S, φ a ∈ B := fun a => by
    have hd1 : |(f a.1).1 - z₀.1| ≤ R := (le_max_left _ _).trans (by simpa [Prod.dist_eq, Real.dist_eq] using hball a.1 a.2)
    have hd2 : |(f a.1).2 - z₀.2| ≤ R := (le_max_right _ _).trans (by simpa [Prod.dist_eq, Real.dist_eq] using hball a.1 a.2)
    exact Finset.mem_product.2 ⟨hcoord hd1, hcoord hd2⟩
  have hinj : Function.Injective (fun a : S => (⟨φ a, hmem a⟩ : B)) := fun a b hab => by
    have hab' : φ a = φ b := congrArg Subtype.val hab
    have hclose : ∀ {u v : ℝ}, ⌊(u - z₀.1) / h⌋ = ⌊(v - z₀.1) / h⌋ → |u - v| < h := fun {u v} he => by
      have l1 := Int.floor_le ((u - z₀.1) / h)
      have l2 := Int.lt_floor_add_one ((u - z₀.1) / h)
      have l3 := Int.floor_le ((v - z₀.1) / h)
      have l4 := Int.lt_floor_add_one ((v - z₀.1) / h)
      rw [← he] at l3 l4
      have l5 : |(u - v) / h| < 1 := by
        have e1 : (u - v) / h = (u - z₀.1) / h - (v - z₀.1) / h := by ring
        rw [e1, abs_lt]
        exact ⟨by linarith, by linarith⟩
      rwa [abs_div, abs_of_pos hh0, div_lt_one hh0] at l5
    have hclose2 : ∀ {u v : ℝ}, ⌊(u - z₀.2) / h⌋ = ⌊(v - z₀.2) / h⌋ → |u - v| < h := fun {u v} he => by
      have l1 := Int.floor_le ((u - z₀.2) / h)
      have l2 := Int.lt_floor_add_one ((u - z₀.2) / h)
      have l3 := Int.floor_le ((v - z₀.2) / h)
      have l4 := Int.lt_floor_add_one ((v - z₀.2) / h)
      rw [← he] at l3 l4
      have l5 : |(u - v) / h| < 1 := by
        have e1 : (u - v) / h = (u - z₀.2) / h - (v - z₀.2) / h := by ring
        rw [e1, abs_lt]
        exact ⟨by linarith, by linarith⟩
      rwa [abs_div, abs_of_pos hh0, div_lt_one hh0] at l5
    have c1 := hclose (Prod.ext_iff.1 hab').1
    have c2 := hclose2 (Prod.ext_iff.1 hab').2
    have hdist : dist (f a.1) (f b.1) < d := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (max_lt c1 c2).trans (by rw [hh]; linarith)
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun e => hne (Subtype.ext e)
    exact (not_le_of_gt hdist) (hsep a.1 a.2 b.1 b.2 hne')
  have : Finite S := Finite.of_injective _ hinj
  let _ : Fintype S := Fintype.ofFinite S
  let F : Finset α := (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨F, fun a => by simp [F], ?_⟩
  have hcard1 : F.card ≤ B.card := by
    rw [Finset.card_map, Finset.card_univ]
    exact (Fintype.card_le_of_injective _ hinj).trans (by rw [Fintype.card_coe])
  have hcardB : B.card = (2 * M + 1) ^ 2 := by
    simp only [B, Finset.card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  have hMle : (M : ℝ) ≤ 2 * R / d + 2 := by
    have k1 : (⌈R / h⌉₊ : ℝ) < R / h + 1 := Nat.ceil_lt_add_one hRh0
    have k2 : R / h = 2 * R / d := by rw [hh]; ring
    push_cast [hM]
    linarith
  have h1 : (F.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← Nat.cast_pow, ← hcardB]
    exact_mod_cast hcard1
  refine h1.trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

end apart

/-! ### The cutting of the common pieces -/

section common

open Classical in
/-- The cutting whose cells are the nonempty intersections of a cell of `𝒯` and a cell of `𝒯'`. -/
noncomputable def comCut (𝒯 𝒯' : Cutting) : Cutting where
  Z := {d : 𝒯.Z × 𝒯'.Z // (𝒯.D d.1 ∩ 𝒯'.D d.2).Nonempty}
  dec := Classical.decEq _
  D d := 𝒯.D d.1.1 ∩ 𝒯'.D d.1.2
  z d := d.2.choose

/-- The cell of `𝒯` containing a common piece. -/
def comL {𝒯 𝒯' : Cutting} (d : (comCut 𝒯 𝒯').Z) : 𝒯.Z := d.1.1

/-- The cell of `𝒯'` containing a common piece. -/
def comR {𝒯 𝒯' : Cutting} (d : (comCut 𝒯 𝒯').Z) : 𝒯'.Z := d.1.2

theorem comL_refines (𝒯 𝒯' : Cutting) : Refines (comCut 𝒯 𝒯') 𝒯 comL := fun _ => Set.inter_subset_left

theorem comR_refines (𝒯 𝒯' : Cutting) : Refines (comCut 𝒯 𝒯') 𝒯' comR := fun _ => Set.inter_subset_right

theorem comL_dist {𝒯 𝒯' : Cutting} {s d₀ : ℝ} (h : 𝒯.Fits s d₀) (d : (comCut 𝒯 𝒯').Z) :
    2 * dist ((comCut 𝒯 𝒯').z d) (𝒯.z (comL d)) ≤ 2 * s :=
  mul_le_mul_of_nonneg_left (h.small _ d.2.choose_spec.1) (by norm_num)

theorem comR_dist {𝒯 𝒯' : Cutting} {s d₀ : ℝ} (h : 𝒯'.Fits s d₀) (d : (comCut 𝒯 𝒯').Z) :
    2 * dist ((comCut 𝒯 𝒯').z d) (𝒯'.z (comR d)) ≤ 2 * s :=
  mul_le_mul_of_nonneg_left (h.small _ d.2.choose_spec.2) (by norm_num)

theorem comCut_fits {𝒯 𝒯' : Cutting} {ε ε' L L' : ℝ} (hL : 0 ≤ L) (hLL' : L' ≤ 2 * L) (hε : 0 ≤ ε)
    (h : CutFine 𝒯 ε L' L) (h' : CutFine 𝒯' ε' L L) : CutFine (comCut 𝒯 𝒯') (min (4 * ε) (2 * ε')) L L := by
  refine ⟨fun d x hx => ?_, fun d₁ d₂ hne x hx y hy => ?_⟩
  · change dist x ((comCut 𝒯 𝒯').z d) ≤ min (4 * ε) (2 * ε') * L
    rw [min_mul_of_nonneg _ _ hL]
    refine le_min ?_ ?_
    · have a1 : dist x (𝒯.z d.1.1) ≤ ε * L' := h.small d.1.1 hx.1
      have a2 : dist ((comCut 𝒯 𝒯').z d) (𝒯.z d.1.1) ≤ ε * L' := h.small d.1.1 d.2.choose_spec.1
      have a3 := dist_triangle x (𝒯.z d.1.1) ((comCut 𝒯 𝒯').z d)
      rw [dist_comm (𝒯.z d.1.1)] at a3
      nlinarith
    · have a1 : dist x (𝒯'.z d.1.2) ≤ ε' * L := h'.small d.1.2 hx.2
      have a2 : dist ((comCut 𝒯 𝒯').z d) (𝒯'.z d.1.2) ≤ ε' * L := h'.small d.1.2 d.2.choose_spec.2
      have a3 := dist_triangle x (𝒯'.z d.1.2) ((comCut 𝒯 𝒯').z d)
      rw [dist_comm (𝒯'.z d.1.2)] at a3
      linarith
  · by_cases h1 : d₁.1.1 = d₂.1.1
    · have h2 : d₁.1.2 ≠ d₂.1.2 := fun e => hne (Subtype.ext (Prod.ext h1 e))
      exact h'.apart _ _ h2 x hx.2 y hy.2
    · exact h.apart _ _ h1 x hx.1 y hy.1

open Classical in
/-- The old cells of the common pieces: pairs `(i, d)` in both `𝒩` and `𝒩'`. -/
noncomputable def comSrc (𝒯 𝒯' : Cutting) {I : Idx} (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯' I) : Lists (comCut 𝒯 𝒯') I := fun w =>
  (((𝒩 w ×ˢ 𝒩' w).filter fun p => p.1.1 = p.2.1 ∧ (𝒯.D p.1.2 ∩ 𝒯'.D p.2.2).Nonempty).attach).image
    fun p => (p.1.1.1, ⟨(p.1.1.2, p.1.2.2), (Finset.mem_filter.1 p.2).2.2⟩)

theorem mem_comSrc {𝒯 𝒯' : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} {𝒩' : Lists 𝒯' I} {w : I.W} {x : I.ι w × (comCut 𝒯 𝒯').Z} :
    x ∈ comSrc 𝒯 𝒯' 𝒩 𝒩' w ↔ (x.1, comL x.2) ∈ 𝒩 w ∧ (x.1, comR x.2) ∈ 𝒩' w := by
  classical
  unfold comSrc
  constructor
  · intro hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hp1, heq, -⟩ := Finset.mem_filter.1 p.2
    obtain ⟨m1, m2⟩ := Finset.mem_product.1 hp1
    refine ⟨m1, ?_⟩
    change (p.1.1.1, p.1.2.2) ∈ 𝒩' w
    rw [heq]; exact m2
  · rintro ⟨h1, h2⟩
    refine Finset.mem_image.2 ?_
    have hm : ((x.1, x.2.1.1), (x.1, x.2.1.2)) ∈ (𝒩 w ×ˢ 𝒩' w).filter fun p => p.1.1 = p.2.1 ∧ (𝒯.D p.1.2 ∩ 𝒯'.D p.2.2).Nonempty :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, rfl, x.2.2⟩
    exact ⟨⟨((x.1, x.2.1.1), (x.1, x.2.1.2)), hm⟩, Finset.mem_attach _ _, Prod.ext rfl (Subtype.ext rfl)⟩

theorem card_comSrc {𝒯 𝒯' : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} {𝒩' : Lists 𝒯' I} {L : ℝ} (h𝒩 : Short L 𝒩) (h𝒩' : Short L 𝒩') (w : I.W) :
    ((comSrc 𝒯 𝒯' 𝒩 𝒩' w).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)) := by
  classical
  have h1 : (comSrc 𝒯 𝒯' 𝒩 𝒩' w).card ≤ (𝒩 w).card * (𝒩' w).card := by
    unfold comSrc
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    exact (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_product _ _))
  have h2 : ((comSrc 𝒯 𝒯' 𝒩 𝒩' w).card : ℝ) ≤ (𝒩 w).card * (𝒩' w).card := by exact_mod_cast h1
  calc _ ≤ Real.exp (L ^ (1 / 40 : ℝ)) * Real.exp (L ^ (1 / 40 : ℝ)) :=
        h2.trans (mul_le_mul (h𝒩 w) (h𝒩' w) (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = Real.exp (2 * L ^ (1 / 40 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

open Classical in
/-- The new cells of the common pieces: pairs `(t, d)` lying in `ℳ` or in `ℳ'`. -/
noncomputable def comTgt (𝒯 𝒯' : Cutting) {J : Idx} (ℳ : Lists 𝒯 J) (ℳ' : Lists 𝒯' J) : Lists (comCut 𝒯 𝒯') J := fun z =>
  if h : {x : J.ι z × (comCut 𝒯 𝒯').Z | (x.1, comL x.2) ∈ ℳ z ∨ (x.1, comR x.2) ∈ ℳ' z}.Finite then h.toFinset else ∅

theorem exists_comTgt {𝒯 𝒯' : Cutting} {ε ε' L L' : ℝ} (hL : 1 ≤ L) (hLL : L ≤ L') (hLL' : L' ≤ 2 * L) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (h : CutFine 𝒯 ε L' L) (h' : CutFine 𝒯' ε' L L) {J : Idx} (ℳ : Lists 𝒯 J) (ℳ' : Lists 𝒯' J) (hℳ : Short L ℳ) (hℳ' : Short L ℳ') :
    (∀ z t d, (t, comL d) ∈ ℳ z → (t, d) ∈ comTgt 𝒯 𝒯' ℳ ℳ' z) ∧
    (∀ z t d, (t, comR d) ∈ ℳ' z → (t, d) ∈ comTgt 𝒯 𝒯' ℳ ℳ' z) ∧
    ∀ z, ((comTgt 𝒯 𝒯' ℳ ℳ' z).card : ℝ) ≤ ((2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 + (2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2) * Real.exp (L ^ (1 / 40 : ℝ)) := by
  classical
  have hL0 : 0 < L := by linarith
  have hL'0 : 0 ≤ L' := by linarith
  have hd0 : 0 < L ^ (1 / 3 : ℝ) := by positivity
  have hfibL : ∀ c : 𝒯.Z, ∃ F : Finset (comCut 𝒯 𝒯').Z, (∀ d, d ∈ F ↔ comL d = c) ∧ (F.card : ℝ) ≤ (2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 := fun c => by
    obtain ⟨F, hF1, hF2⟩ := fin_apart {d : (comCut 𝒯 𝒯').Z | comL d = c} (comCut 𝒯 𝒯').z (𝒯.z c) (R := 2 * ε * L) (d := L ^ (1 / 3 : ℝ)) (by positivity) hd0
      (fun d hd => by
        have k1 := h.small c (by rw [← show comL d = c from hd]; exact d.2.choose_spec.1)
        exact k1.trans (by nlinarith))
      (fun d₁ hd₁ d₂ hd₂ hne => by
        have k1 : d₁.1.1 = d₂.1.1 := hd₁.trans hd₂.symm
        have k2 : d₁.1.2 ≠ d₂.1.2 := fun e => hne (Subtype.ext (Prod.ext k1 e))
        exact h'.apart _ _ k2 _ d₁.2.choose_spec.2 _ d₂.2.choose_spec.2)
    exact ⟨F, hF1, hF2.trans (le_of_eq (by ring_nf))⟩
  have hfibR : ∀ c' : 𝒯'.Z, ∃ F : Finset (comCut 𝒯 𝒯').Z, (∀ d, d ∈ F ↔ comR d = c') ∧ (F.card : ℝ) ≤ (2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 := fun c' => by
    obtain ⟨F, hF1, hF2⟩ := fin_apart {d : (comCut 𝒯 𝒯').Z | comR d = c'} (comCut 𝒯 𝒯').z (𝒯'.z c') (R := ε' * L) (d := L ^ (1 / 3 : ℝ)) (by positivity) hd0
      (fun d hd => by
        have k1 := h'.small c' (by rw [← show comR d = c' from hd]; exact d.2.choose_spec.2)
        exact k1)
      (fun d₁ hd₁ d₂ hd₂ hne => by
        have k1 : d₁.1.2 = d₂.1.2 := hd₁.trans hd₂.symm
        have k2 : d₁.1.1 ≠ d₂.1.1 := fun e => hne (Subtype.ext (Prod.ext e k1))
        exact h.apart _ _ k2 _ d₁.2.choose_spec.1 _ d₂.2.choose_spec.1)
    exact ⟨F, hF1, hF2.trans (le_of_eq (by ring_nf))⟩
  choose FL hFL1 hFL2 using hfibL
  choose FR hFR1 hFR2 using hfibR
  have hall : ∀ z, ∃ U : Finset (J.ι z × (comCut 𝒯 𝒯').Z),
      (∀ x, x ∈ U ↔ (x.1, comL x.2) ∈ ℳ z ∨ (x.1, comR x.2) ∈ ℳ' z) ∧
      (U.card : ℝ) ≤ ((2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 + (2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2) * Real.exp (L ^ (1 / 40 : ℝ)) := fun z => by
    let UL : Finset (J.ι z × (comCut 𝒯 𝒯').Z) := (ℳ z).biUnion fun p => (FL p.2).image fun d => (p.1, d)
    let UR : Finset (J.ι z × (comCut 𝒯 𝒯').Z) := (ℳ' z).biUnion fun p => (FR p.2).image fun d => (p.1, d)
    have mL : ∀ x, x ∈ UL ↔ (x.1, comL x.2) ∈ ℳ z := fun x => by
      simp only [UL, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨fun ⟨p, hp, d, hd, he⟩ => ?_, fun hx => ⟨(x.1, comL x.2), hx, x.2, (hFL1 _ _).2 rfl, rfl⟩⟩
      obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
      rw [← he1, ← he2, (hFL1 _ _).1 hd]
      exact hp
    have mR : ∀ x, x ∈ UR ↔ (x.1, comR x.2) ∈ ℳ' z := fun x => by
      simp only [UR, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨fun ⟨p, hp, d, hd, he⟩ => ?_, fun hx => ⟨(x.1, comR x.2), hx, x.2, (hFR1 _ _).2 rfl, rfl⟩⟩
      obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
      rw [← he1, ← he2, (hFR1 _ _).1 hd]
      exact hp
    refine ⟨UL ∪ UR, fun x => by rw [Finset.mem_union, mL, mR], ?_⟩
    have cL : (UL.card : ℝ) ≤ (ℳ z).card * (2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 := by
      have k1 : UL.card ≤ ∑ p ∈ ℳ z, (FL p.2).card := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_image_le)
      have k2 : (UL.card : ℝ) ≤ ∑ p ∈ ℳ z, ((FL p.2).card : ℝ) := by exact_mod_cast k1
      exact k2.trans ((Finset.sum_le_sum fun p _ => hFL2 p.2).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
    have cR : (UR.card : ℝ) ≤ (ℳ' z).card * (2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 := by
      have k1 : UR.card ≤ ∑ p ∈ ℳ' z, (FR p.2).card := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_image_le)
      have k2 : (UR.card : ℝ) ≤ ∑ p ∈ ℳ' z, ((FR p.2).card : ℝ) := by exact_mod_cast k1
      exact k2.trans ((Finset.sum_le_sum fun p _ => hFR2 p.2).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
    have cU : ((UL ∪ UR).card : ℝ) ≤ (UL.card : ℝ) + (UR.card : ℝ) := by exact_mod_cast Finset.card_union_le UL UR
    refine cU.trans ((add_le_add cL cR).trans ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_right (hℳ z) (sq_nonneg (2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1)))
      (mul_le_mul_of_nonneg_right (hℳ' z) (sq_nonneg (2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1)))).trans (le_of_eq (by ring))
  choose U hU1 hU2 using hall
  have heq : ∀ z, comTgt 𝒯 𝒯' ℳ ℳ' z = U z := fun z => by
    have hf : {x : J.ι z × (comCut 𝒯 𝒯').Z | (x.1, comL x.2) ∈ ℳ z ∨ (x.1, comR x.2) ∈ ℳ' z}.Finite :=
      (U z).finite_toSet.subset fun x hx => (hU1 z x).2 hx
    unfold comTgt
    rw [dite_eq_left hf]
    ext x
    exact (Set.Finite.mem_toFinset hf).trans (hU1 z x).symm
  refine ⟨fun z t d h1 => by rw [heq]; exact (hU1 z (t, d)).2 (Or.inl h1),
    fun z t d h1 => by rw [heq]; exact (hU1 z (t, d)).2 (Or.inr h1),
    fun z => by rw [heq]; exact hU2 z⟩

/-- The polynomial factor in `exists_comTgt` is absorbed by `exp (L^{1/40})`. -/
theorem ev_comTgt (ε ε' : ℝ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
    ((2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 + (2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2) ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  filter_upwards [tw_ev_cover 1 (4 * |ε| + 2 * |ε'|)] with L ⟨hL1, hcov⟩
  refine ⟨hL1, ?_⟩
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ L ^ (1 / 3 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  set s := (4 * |ε| + 2 * |ε'|) * L with hs
  have hs0 : 0 ≤ s := by positivity
  have b1 : 4 * ε * L / L ^ (1 / 3 : ℝ) ≤ max s 1 := by
    calc 4 * ε * L / L ^ (1 / 3 : ℝ)
        ≤ 4 * |ε| * L / L ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_right (by nlinarith [le_abs_self ε]) (by positivity)
      _ ≤ 4 * |ε| * L := div_le_self (by positivity) h1
      _ ≤ s := by rw [hs]; nlinarith [abs_nonneg ε']
      _ ≤ max s 1 := le_max_left _ _
  have b2 : 2 * ε' * L / L ^ (1 / 3 : ℝ) ≤ max s 1 := by
    calc 2 * ε' * L / L ^ (1 / 3 : ℝ)
        ≤ 2 * |ε'| * L / L ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_right (by nlinarith [le_abs_self ε']) (by positivity)
      _ ≤ 2 * |ε'| * L := div_le_self (by positivity) h1
      _ ≤ s := by rw [hs]; nlinarith [abs_nonneg ε]
      _ ≤ max s 1 := le_max_left _ _
  have hm1 : 1 ≤ max s 1 := le_max_right _ _
  have c1 : (2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 ≤ 25 * (1 + max s 1) ^ 2 := by
    have : -5 * (1 + max s 1) ≤ 2 * (4 * ε * L / L ^ (1 / 3 : ℝ) + 2) + 1 := by
      have k1 : -(4 * |ε| * L) ≤ 4 * ε * L := by nlinarith [neg_abs_le ε]
      have k2 : -(s / 1) ≤ 4 * ε * L / L ^ (1 / 3 : ℝ) := by
        rw [div_one]
        calc -s ≤ -(4 * |ε| * L) / L ^ (1 / 3 : ℝ) := by
              have : -(4 * |ε| * L) / L ^ (1 / 3 : ℝ) = -(4 * |ε| * L / L ^ (1 / 3 : ℝ)) := neg_div _ _
              rw [this, neg_le_neg_iff]
              exact (div_le_self (by positivity) h1).trans (by nlinarith [abs_nonneg ε'])
          _ ≤ 4 * ε * L / L ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_right k1 (by positivity)
      linarith [le_max_left s 1]
    nlinarith
  have c2 : (2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1) ^ 2 ≤ 25 * (1 + max s 1) ^ 2 := by
    have : -5 * (1 + max s 1) ≤ 2 * (2 * ε' * L / L ^ (1 / 3 : ℝ) + 2) + 1 := by
      have k1 : -(2 * |ε'| * L) ≤ 2 * ε' * L := by nlinarith [neg_abs_le ε']
      have k2 : -s ≤ 2 * ε' * L / L ^ (1 / 3 : ℝ) := by
        calc -s ≤ -(2 * |ε'| * L) / L ^ (1 / 3 : ℝ) := by
              have : -(2 * |ε'| * L) / L ^ (1 / 3 : ℝ) = -(2 * |ε'| * L / L ^ (1 / 3 : ℝ)) := neg_div _ _
              rw [this, neg_le_neg_iff]
              exact (div_le_self (by positivity) h1).trans (by nlinarith [abs_nonneg ε])
          _ ≤ 2 * ε' * L / L ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_right k1 (by positivity)
      linarith [le_max_left s 1]
    nlinarith
  have h4L : (2 : ℝ) ≤ (4 * L) ^ 4 := by
    have : (4 : ℝ) ^ 4 ≤ (4 * L) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    linarith
  calc _ ≤ 25 * (1 + max s 1) ^ 2 * 2 := by linarith
    _ ≤ 1 * (25 * (1 + max s 1) ^ 2) * (4 * L) ^ 4 := by nlinarith [sq_nonneg (1 + max s 1)]
    _ ≤ _ := hcov

end common

/-! ### States on the common pieces -/

section state
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Geometry of the two margins: points in `inn 𝒯' (𝒩' w) (2 r)` within `< r` of `inn 𝒯 (𝒩 w) (2 r)` lie in `inn (comCut 𝒯 𝒯') (comSrc 𝒯 𝒯' 𝒩 𝒩' w) r`. -/
theorem com_sep {𝒯 𝒯' : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} {𝒩' : Lists 𝒯' I} {w : I.W} {r : ℝ} (hr : 0 ≤ r)
    {x : I.ι w × Plane} (hx : x ∈ inn 𝒯' (𝒩' w) (2 * r))
    (hx' : x ∉ inn 𝒯' (𝒩' w) (2 * r) ∩ inn (comCut 𝒯 𝒯') (comSrc 𝒯 𝒯' 𝒩 𝒩' w) r)
    {y : Plane} (hy : (x.1, y) ∈ inn 𝒯 (𝒩 w) (2 * r)) : r ≤ dist x.2 y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c', hc', hxc'⟩ := hx
  obtain ⟨c, hc, hyc⟩ := hy
  have hall : ∀ z, dist x.2 z ≤ r → z ∈ 𝒯.D c ∩ 𝒯'.D c' := fun z hz => by
    refine ⟨hyc z ?_, hxc' z (hz.trans (by linarith))⟩
    have h1 := dist_triangle y x.2 z
    rw [dist_comm y x.2] at h1
    linarith
  have hne : (𝒯.D c ∩ 𝒯'.D c').Nonempty := ⟨x.2, hall x.2 (by rw [dist_self]; exact hr)⟩
  let d : (comCut 𝒯 𝒯').Z := ⟨(c, c'), hne⟩
  exact hx' ⟨⟨c', hc', hxc'⟩, d, mem_comSrc.2 ⟨hc, hc'⟩, hall⟩

set_option maxHeartbeats 800000 in
/-- **A state on the cells of two cuttings lives on their common pieces** with half the margin. -/
theorem com_fSt (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (L' : ℝ) (𝒯 𝒯' : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯' I) (E q : ℝ) (v : T.Fam I),
      L ≤ L' → L' ≤ 2 * L → CutFine 𝒯 ε L' L → Short L 𝒩 → E < (N₀ + 1) * T.m →
      IsState Em c L E q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      IsState Em c L E q (cellReg 𝒯' 𝒩' (L ^ (1 / 3 : ℝ) / 8)) v →
        ∃ u : T.Fam I, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic E) (u w)) ∧
          FSt Em (c / 2) L q (comCut 𝒯 𝒯') (comSrc 𝒯 𝒯' 𝒩 𝒩') v u := by
  have hm := T.m_pos
  obtain ⟨Cc, d₀, hCc, hd₀, hcut⟩ := K_cut hIn.lattice hω
  have hpow : (0 : ℝ) < T.m / 32 := by positivity
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop (16 * d₀),
    tw_ev_cover ((N₀ : ℝ) + 1) (2 * ε),
    tw_ev_exp Cc (3 + c) (T.m / 32) (1 / 3) (1 / 20) hpow (by norm_num) (by norm_num),
    tw_ev_exp 72 0 c (1 / 20) 0 hc le_rfl (by norm_num)] with L hd hcov hcutE hexp72
  intro L' 𝒯 𝒯' I 𝒩 𝒩' E q v hLL hLL' hfit h𝒩 hEN hv hv'
  have hL1 : 1 ≤ L := hcov.1
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := tw_state_nonneg Em hv
  obtain ⟨u, hu, hvu⟩ := tw_state_low Em hv
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  set e₂ := Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) with he₂
  have he_le : e ≤ e₂ := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    have h2 : q * e ≤ q := mul_le_of_le_one_right hq he1
    linarith [hv.norm]
  set r := L ^ (1 / 3 : ℝ) / 16 with hr
  have hr0 : 0 ≤ r := by positivity
  have hrd : d₀ ≤ r := by rw [hr]; linarith
  have h2r : 2 * r = L ^ (1 / 3 : ℝ) / 8 := by rw [hr]; ring
  have hfit2 : 𝒯.Fits (2 * ε * L) (L ^ (1 / 3 : ℝ)) := Fits.mono hfit (by nlinarith) le_rfl
  refine ⟨u, hu, hq, hv.norm, hvu.trans (mul_le_mul_of_nonneg_left he_le hq), fun w => (hu w).1, fun s => ?_⟩
  -- one component
  have hcomp : ∀ w : I.W, tw_tl Em (inn (comCut 𝒯 𝒯') (comSrc 𝒯 𝒯' 𝒩 𝒩' w) r) (u w) ≤
      tw_tl Em (cellReg 𝒯' 𝒩' (2 * r) w) (u w) + 2 * tw_tl Em (cellReg 𝒯 𝒩 (2 * r) w) (u w) + e * ‖u w‖ := fun w => by
    by_cases hcard : Fintype.card (I.ι w) ≤ N₀
    · set A := inn 𝒯 (𝒩 w) (2 * r)
      set X := inn 𝒯' (𝒩' w) (2 * r)
      set B₁ := inn (comCut 𝒯 𝒯') (comSrc 𝒯 𝒯' 𝒩 𝒩' w) r
      set X' := X ∩ B₁
      obtain ⟨p, hp1, hp2⟩ := covered_inn (id : I.ι w → I.ι w) (𝒩₁ := 𝒩 w) (by positivity : 0 ≤ 2 * r) hfit2
      have hlift : liftReg (id : I.ι w → I.ι w) A = A := by ext z; rfl
      rw [hlift] at hp1
      have hp_exp : (p : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
        have hn' : (Fintype.card (I.ι w) : ℝ) ≤ N₀ + 1 := by
          have : (Fintype.card (I.ι w) : ℝ) ≤ N₀ := by exact_mod_cast hcard
          linarith
        have h4L : (1 : ℝ) ≤ (4 * L) ^ 4 := one_le_pow₀ (by linarith)
        calc (p : ℝ) ≤ 25 * (1 + max (2 * ε * L) 1) ^ 2 * ((N₀ + 1) * Real.exp (L ^ (1 / 40 : ℝ))) * 1 := by
              rw [mul_one]
              refine hp2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              exact mul_le_mul hn' (h𝒩 w) (Nat.cast_nonneg _) (by positivity)
          _ ≤ ((N₀ : ℝ) + 1) * (25 * (1 + max (2 * ε * L) 1) ^ 2) * (4 * L) ^ 4 * Real.exp (L ^ (1 / 40 : ℝ)) := by
              have : 25 * (1 + max (2 * ε * L) 1) ^ 2 * ((N₀ + 1) * Real.exp (L ^ (1 / 40 : ℝ))) * 1 =
                  ((N₀ : ℝ) + 1) * (25 * (1 + max (2 * ε * L) 1) ^ 2) * 1 * Real.exp (L ^ (1 / 40 : ℝ)) := by ring
              rw [this]
              gcongr
          _ ≤ Real.exp (L ^ (1 / 40 : ℝ)) * Real.exp (L ^ (1 / 40 : ℝ)) := mul_le_mul_of_nonneg_right hcov.2 (Real.exp_pos _).le
          _ ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
              have h40 : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith)
      have hc1 := hcut (I.ι w) p r A X X' hrd hp1 Set.inter_subset_left (fun x hx hx' y hy => com_sep hr0 hx hx' hy) (Em.emb _ (u w))
      rw [(Em.emb _).norm_map] at hc1
      have hCe : Cc * p * Real.exp (-(T.m / 2 * r)) ≤ e := by
        have k1 : L ^ (1 / 40 : ℝ) ≤ L ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have k2 : (p : ℝ) * Real.exp (c * L ^ (1 / 20 : ℝ)) ≤ Real.exp ((3 + c) * L ^ (1 / 20 : ℝ)) := by
          calc _ ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) * Real.exp (c * L ^ (1 / 20 : ℝ)) :=
                mul_le_mul_of_nonneg_right hp_exp (Real.exp_pos _).le
            _ = Real.exp (3 * L ^ (1 / 40 : ℝ) + c * L ^ (1 / 20 : ℝ)) := (Real.exp_add _ _).symm
            _ ≤ _ := Real.exp_le_exp.2 (by linarith)
        have k3 : T.m / 2 * r = T.m / 32 * L ^ (1 / 3 : ℝ) := by rw [hr]; ring
        have k4 : e * Real.exp (c * L ^ (1 / 20 : ℝ)) = 1 := by rw [he, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [k3]
        calc Cc * p * Real.exp (-(T.m / 32 * L ^ (1 / 3 : ℝ))) =
              e * (Cc * (p * Real.exp (c * L ^ (1 / 20 : ℝ))) * Real.exp (-(T.m / 32 * L ^ (1 / 3 : ℝ)))) := by
              linear_combination -(Cc * p * Real.exp (-(T.m / 32 * L ^ (1 / 3 : ℝ)))) * k4
          _ ≤ e * (Cc * Real.exp ((3 + c) * L ^ (1 / 20 : ℝ)) * Real.exp (-(T.m / 32 * L ^ (1 / 3 : ℝ)))) := by
              have := Real.exp_pos (-(T.m / 32 * L ^ (1 / 3 : ℝ)))
              have := Real.exp_pos (-(c * L ^ (1 / 20 : ℝ)))
              gcongr
          _ ≤ e * 1 := mul_le_mul_of_nonneg_left hcutE.2 (Real.exp_pos _).le
          _ = e := mul_one _
      set f := Em.emb _ (u w)
      have eid : f - S.KE ω X' f = (f - S.KE ω X f) + S.KE ω X (f - S.KE ω A f) +
          (S.KE ω X (S.KE ω A f) - S.KE ω X' (S.KE ω A f)) - S.KE ω X' (f - S.KE ω A f) := by
        simp only [map_sub]; abel
      refine (tw_tl_mono Em (Set.inter_subset_right : X' ⊆ B₁) (u w)).trans ?_
      unfold tw_tl
      rw [eid]
      have n1 : ‖S.KE ω X (f - S.KE ω A f)‖ ≤ tw_tl Em A (u w) := norm_KE_apply_le S X _
      have n2 : ‖S.KE ω X' (f - S.KE ω A f)‖ ≤ tw_tl Em A (u w) := norm_KE_apply_le S X' _
      have n3 : ‖S.KE ω X (S.KE ω A f) - S.KE ω X' (S.KE ω A f)‖ ≤ e * ‖u w‖ :=
        hc1.trans (mul_le_mul_of_nonneg_right hCe (norm_nonneg _))
      have n4 := (norm_sub_le ((f - S.KE ω X f) + S.KE ω X (f - S.KE ω A f) + (S.KE ω X (S.KE ω A f) - S.KE ω X' (S.KE ω A f))) (S.KE ω X' (f - S.KE ω A f))).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl n1)) n3)) n2)
      refine n4.trans (le_of_eq ?_)
      change ‖f - S.KE ω X f‖ + tw_tl Em A (u w) + e * ‖u w‖ + tw_tl Em A (u w) =
        ‖f - S.KE ω X f‖ + 2 * tw_tl Em A (u w) + e * ‖u w‖
      ring
    · have hu0 : u w = 0 := by
        refine eq_zero_of_energies (hu w).1 (hu w).2 (hEN.trans_le ?_)
        have : (N₀ : ℝ) + 1 ≤ Fintype.card (I.ι w) := by
          have : N₀ + 1 ≤ Fintype.card (I.ι w) := Nat.succ_le_of_lt (not_le.1 hcard)
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right this hm.le
      rw [hu0]
      have z1 : ∀ B : Set (I.ι w × Plane), tw_tl Em B 0 = 0 := fun B => by unfold tw_tl; simp
      simp [z1]
  have hsq : ∀ w ∈ s, tw_tl Em (inn (comCut 𝒯 𝒯') (comSrc 𝒯 𝒯' 𝒩 𝒩' w) r) (u w) ^ 2 ≤
      3 * tw_tl Em (cellReg 𝒯' 𝒩' (2 * r) w) (u w) ^ 2 + 12 * tw_tl Em (cellReg 𝒯 𝒩 (2 * r) w) (u w) ^ 2 + 3 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
    have k1 := pow_le_pow_left₀ (tw_tl_nonneg Em _ _) (hcomp w) 2
    have k2 : ∀ a b d : ℝ, (a + 2 * b + d) ^ 2 ≤ 3 * a ^ 2 + 12 * b ^ 2 + 3 * d ^ 2 := fun a b d => by
      nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (a - d), sq_nonneg (2 * b - d)]
    exact k1.trans ((k2 _ _ _).trans (le_of_eq (by ring)))
  refine (Finset.sum_le_sum hsq).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have htail : ∀ (𝒯₀ : Cutting) (𝒩₀ : Lists 𝒯₀ I), IsState Em c L E q (cellReg 𝒯₀ 𝒩₀ (L ^ (1 / 3 : ℝ) / 8)) v →
      ∑ w ∈ s, tw_tl Em (cellReg 𝒯₀ 𝒩₀ (2 * r) w) (u w) ^ 2 ≤ 4 * (q * e) ^ 2 := fun 𝒯₀ 𝒩₀ hst => by
    rw [h2r]
    have k1 : ∀ w ∈ s, tw_tl Em (cellReg 𝒯₀ 𝒩₀ (L ^ (1 / 3 : ℝ) / 8) w) (u w) ^ 2 ≤
        2 * tw_tl Em (cellReg 𝒯₀ 𝒩₀ (L ^ (1 / 3 : ℝ) / 8) w) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have l1 := tw_tl_le Em (cellReg 𝒯₀ 𝒩₀ (L ^ (1 / 3 : ℝ) / 8) w) (u w) (v w)
      rw [norm_sub_rev, show ‖v w - u w‖ = ‖(v - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at l1
      exact (pow_le_pow_left₀ (tw_tl_nonneg Em _ _) l1 2).trans (tw_sq_add _ _)
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have l2 := tw_state_tail Em hst s
    have l3 := (fam_sum_sq_le (v - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    linarith
  have t1 := htail 𝒯' 𝒩' hv'
  have t2 := htail 𝒯 𝒩 hv
  have t3 : ∑ w ∈ s, ‖u w‖ ^ 2 ≤ 4 * q ^ 2 := (fam_sum_sq_le u s).trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  have t4 : 72 * e ^ 2 ≤ e₂ ^ 2 := by
    have l1 := hexp72.2
    rw [zero_mul, Real.exp_zero, mul_one] at l1
    have l2 : e = e₂ ^ 2 := by rw [he, he₂, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have l3 : 72 * e ≤ 1 := l1
    have l4 := sq_nonneg e₂
    rw [l2] at l3 ⊢
    nlinarith
  calc 3 * ∑ x ∈ s, tw_tl Em (cellReg 𝒯' 𝒩' (2 * r) x) (u x) ^ 2 + 12 * ∑ x ∈ s, tw_tl Em (cellReg 𝒯 𝒩 (2 * r) x) (u x) ^ 2 + 3 * e ^ 2 * ∑ x ∈ s, ‖u x‖ ^ 2
      ≤ 3 * (4 * (q * e) ^ 2) + 12 * (4 * (q * e) ^ 2) + 3 * e ^ 2 * (4 * q ^ 2) := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 (by norm_num)) (mul_le_mul_of_nonneg_left t2 (by norm_num)))
          (mul_le_mul_of_nonneg_left t3 (by positivity))
    _ = q ^ 2 * (72 * e ^ 2) := by ring
    _ ≤ q ^ 2 * e₂ ^ 2 := mul_le_mul_of_nonneg_left t4 (sq_nonneg q)
    _ = (q * e₂) ^ 2 := by ring

end state

end Steps
end IsingCompleteness
