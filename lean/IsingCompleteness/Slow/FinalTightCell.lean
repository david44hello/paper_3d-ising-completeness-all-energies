-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTightOne
public import IsingCompleteness.Slow.FinalTightAtom

/-!
# A splitting map on a sum of vectors in cells

`op_finsum`: a component of the image of an operator of the calculus is the sum over the components of the source that matter. `pick_state`: one cell is chosen in every component. `cells_sharp`: if there are at most `L^D` cells in every component, an operator applied to the sum of vectors in the cells is, up to `L^{-1}`, the operator of the near symbol `sharp`
applied to the family of these vectors.
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### Components of the image -/

theorem famSingle_self {I : Idx} (w : I.W) (x : T.HH (I.ι w)) : T.famSingle I w x w = x := by
  classical exact lp.single_apply_self (E := fun w : I.W => T.HH (I.ι w)) 2 w x

theorem famSingle_ne {I : Idx} {w w' : I.W} (h : w' ≠ w) (x : T.HH (I.ι w)) : T.famSingle I w x w' = 0 := by
  classical exact lp.single_apply_ne (E := fun w : I.W => T.HH (I.ι w)) 2 w x h

/-- **A component of the image** is a finite sum over the components of the source that matter. -/
theorem op_finsum (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → IsCell L B → Tame P 𝒞.r₀ L B Ψ →
    ∀ (y : J.W) (v : T.Fam I) (s : Finset I.W), (∀ w, w ∉ s → v w = 0 ∨ ∀ n o t l, Ψ w y n o t l = 0) → 𝒞.op L B Ψ v y = ∑ w ∈ s, 𝒞.op L B Ψ (T.famSingle I w (v w)) y := by
  classical
  obtain ⟨L₀, h⟩ := op_local 𝒞 K
  refine ⟨L₀, fun L hL I J B Ψ A hΨ hB ht y v s hs => ?_⟩
  have h1 := h L hL B Ψ A hΨ hB ht y v (∑ w ∈ s, T.famSingle I w (v w)) fun w' => by
    by_cases hw : w' ∈ s
    · left
      have e1 : (∑ w ∈ s, T.famSingle I w (v w)) w' = ∑ w ∈ s, T.famSingle I w (v w) w' := map_sum (evalF I w') _ _
      rw [e1, Finset.sum_eq_single w' (fun w _ hne => famSingle_ne (Ne.symm hne) _) fun h0 => absurd hw h0, famSingle_self]
    · rcases hs w' hw with h2 | h2
      · left
        have e1 : (∑ w ∈ s, T.famSingle I w (v w)) w' = ∑ w ∈ s, T.famSingle I w (v w) w' := map_sum (evalF I w') _ _
        rw [e1, h2]
        exact (Finset.sum_eq_zero fun w hw' => famSingle_ne (fun e => hw (by rw [e]; exact hw')) _).symm
      · exact Or.inr h2
  rw [h1, map_sum]
  exact map_sum (evalF J y) _ _

/-! ### One cell in every component -/

/-- The value at the chosen position. -/
noncomputable def pickV {I : Idx} (p : ∀ w : I.W, Option (I.ι w → ℤ × ℤ)) (v : T.Fam (un I)) (w : I.W) : T.HH (I.ι w) := (p w).elim 0 fun a => v ⟨w, a⟩

/-- The region of the chosen position. -/
def pickB {I : Idx} (p : ∀ w : I.W, Option (I.ι w → ℤ × ℤ)) (B : Reg (un I)) : Reg I := fun w => (p w).elim ∅ fun a => B ⟨w, a⟩

theorem sqLe_pick {I : Idx} {f : (un I).W → ℝ} {q : ℝ} (h : OG.SqLe f q) (p : ∀ w : I.W, Option (I.ι w → ℤ × ℤ)) : OG.SqLe (fun w => (p w).elim 0 fun a => f ⟨w, a⟩) q := by
  classical
  refine ⟨h.1, fun s => ?_⟩
  let g : I.W → Finset (un I).W := fun w => (p w).elim ∅ fun a => {⟨w, a⟩}
  have h1 : ∀ w, ((p w).elim 0 fun a => f ⟨w, a⟩) ^ 2 = ∑ x ∈ g w, f x ^ 2 := fun w => by
    change _ = ∑ x ∈ (p w).elim ∅ fun a => {⟨w, a⟩}, f x ^ 2
    cases p w <;> simp
  rw [Finset.sum_congr rfl fun w _ => h1 w, ← Finset.sum_biUnion]
  · exact h.2 _
  · intro w _ w' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    have h2 : ∀ w, x ∈ g w → x.1 = w := fun w hx => by
      change x ∈ (p w).elim (∅ : Finset (un I).W) fun a => ({⟨w, a⟩} : Finset (un I).W) at hx
      cases hp : p w with
      | none => rw [hp] at hx; exact absurd hx (Finset.notMem_empty x)
      | some a => rw [hp] at hx; rw [Finset.mem_singleton.1 hx]
    exact (h2 w hx).symm.trans (h2 w' hx')

/-- **The choice of one cell in every component** gives a state. -/
theorem pick_state {I : Idx} {c L Y' q : ℝ} {B : Reg (un I)} {v : T.Fam (un I)} (hv : IsState Em c L Y' q B v) (p : ∀ w : I.W, Option (I.ι w → ℤ × ℤ)) :
    ∃ v' : T.Fam I, (∀ w, v' w = pickV p v w) ∧ IsState Em c L Y' q (pickB p B) v' := by
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := (OG.isState_iff Em).1 hv
  have e1 : ∀ (x : T.Fam (un I)) w, ‖pickV p x w‖ = (p w).elim 0 fun a => ‖x ⟨w, a⟩‖ := fun x w => by unfold pickV; rcases p w with _ | a <;> simp
  obtain ⟨v', hv'⟩ := OG.exists_fam (pickV p v) (by simp only [e1]; exact sqLe_pick h3 p)
  obtain ⟨u', hu'⟩ := OG.exists_fam (pickV p u) (by simp only [e1]; exact sqLe_pick (OG.sqLe_norm u) p)
  refine ⟨v', hv', (OG.isState_iff Em).2 ⟨fun w => ?_, ⟨u', fun w => ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hv']; unfold pickV
    rcases p w with _ | a
    · exact map_zero _
    · exact h1 ⟨w, a⟩
  · rw [hu']; unfold pickV
    rcases p w with _ | a
    · exact fun g _ _ => map_zero _
    · exact hu ⟨w, a⟩
  · refine (sqLe_pick hvu p).mono (fun w => ⟨norm_nonneg _, le_of_eq ?_⟩) le_rfl
    rw [hv', hu']; unfold pickV
    rcases p w with _ | a <;> simp
  · refine (sqLe_pick h3 p).mono (fun w => ⟨norm_nonneg _, le_of_eq ?_⟩) le_rfl
    rw [hv', e1]
  · refine (sqLe_pick h4 p).mono (fun w => ⟨OG.out_nonneg _ _, le_of_eq ?_⟩) le_rfl
    rw [hv']; unfold pickV pickB
    rcases p w with _ | a
    · simp [OG.out]
    · rfl

/-! ### Regions of cells -/

open Classical in
/-- The cells of radius `K L` at the positions `N`; the other components have no region. -/
noncomputable def cellR {I : Idx} (K L : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) : Reg (un I) := fun x => if x.2 ∈ N x.1 then cellB K L x.2 else ∅

theorem isCell_cellR {I : Idx} {K L : ℝ} (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (h : K * L ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))) : IsCell L (cellR K L N) := fun x => by
  refine ⟨fun i => gridPt L (x.2 i), fun y hy => ?_⟩
  unfold cellR at hy
  split_ifs at hy with hx
  · exact le_trans hy h
  · exact absurd hy (Set.notMem_empty _)

theorem isCell_pickB {I : Idx} {L : ℝ} {B : Reg (un I)} (h : IsCell L B) (p : ∀ w : I.W, Option (I.ι w → ℤ × ℤ)) : IsCell L (pickB p B) := fun w => by
  unfold pickB
  rcases p w with _ | a
  · exact ⟨fun _ => 0, Set.empty_subset _⟩
  · exact h ⟨w, a⟩

/-! ### Symbols whose target knows the position -/

/-- What we use about a symbol from `I` to its cuts: the labels fit together, and the points are near the positions of the target. -/
structure ToCut (P : CalcParam) (K : ℕ → ℝ) (L A : ℝ) (R : ℕ) {I : Idx} (Φ : Sym I I.split) : Prop where
  sym : IsSym P K L A Φ
  src : ∀ w y n o t l, Φ w y n o t l ≠ 0 → w = y.1
  near : ∀ w y n o t l, Room P.m P.Y (1 / 6) l → Φ w y n o t l ≠ 0 → ∀ c, ‖L⁻¹ • (l c).2.2 - ptZ (y.2.2 (t c))‖ ≤ R

theorem ToCut.tame {K : ℕ → ℝ} {L A : ℝ} {R : ℕ} {I : Idx} {Φ : Sym I I.split} (h : ToCut P K L A R Φ) (hR : (R : ℝ) * L ≤ Real.exp (3 * L ^ (1 / 100 : ℝ))) (B : Reg I) (r : ℝ) : Tame P r L B Φ :=
  ⟨fun y f => (L * (y.2.2 f).1, L * (y.2.2 f).2), fun w y n o t l hl h0 _ i => (dist_grid_le h.sym.scale_pos (h.near w y n o t l hl h0 i)).trans hR⟩

theorem ToCut.mask {K : ℕ → ℝ} {L A : ℝ} {R : ℕ} {I : Idx} {Φ : Sym I I.split} (h : ToCut P K L A R Φ) {p : ∀ (w : I.W) (z : I.split.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → I.split.ι z) → Prop}
    (hp : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → I.split.ι z), Function.Surjective π → (p w z n (o ∘ π) (t ∘ π) ↔ p w z n' o t)) : ToCut P K L A R (mask p Φ) := by
  have hne : ∀ {w z n o t l}, Tight.mask p Φ w z n o t l ≠ 0 → Φ w z n o t l ≠ 0 := fun {w z n o t l} h0 h1 => h0 (by unfold Tight.mask; rw [h1, ite_self])
  exact ⟨isSym_mask h.sym hp, fun w y n o t l h0 => h.src w y n o t l (hne h0), fun w y n o t l hl h0 => h.near w y n o t l hl (hne h0)⟩

theorem tame_sharp {K : ℕ → ℝ} {L A : ℝ} {R : ℕ} {I : Idx} {Φ : Sym I I.split} (h : ToCut P K L A R Φ) (hR : (R : ℝ) * L ≤ Real.exp (3 * L ^ (1 / 100 : ℝ))) (R' : ℕ) (B : Reg (un I)) (r : ℝ) : Tame P r L B (sharp R' Φ) :=
  ⟨fun y f => (L * (y.2.2 f).1, L * (y.2.2 f).2), fun x y n o t l hl h0 _ i => by
    have h1 : Φ x.1 y n o t l ≠ 0 := fun h2 => h0 (by unfold sharp Tight.mask; simp only [h2, ite_self])
    exact (dist_grid_le h.sym.scale_pos (h.near x.1 y n o t l hl h1 i)).trans hR⟩

/-! ### All cells of a component -/

open Classical in
/-- The cell with the number `m`. -/
noncomputable def cellNo {I : Idx} (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (m : ℕ) (w : I.W) : Option (I.ι w → ℤ × ℤ) := if h : m < (N w).card then some ((N w).equivFin.symm ⟨m, h⟩).1 else none

theorem cellNo_mem {I : Idx} {N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)} {m : ℕ} {w : I.W} {a : I.ι w → ℤ × ℤ} (h : cellNo N m w = some a) : a ∈ N w := by
  unfold cellNo at h
  split_ifs at h with h1
  rw [← Option.some.inj h]; exact ((N w).equivFin.symm ⟨m, h1⟩).2

theorem sum_cellNo {I : Idx} {X : Type*} [AddCommMonoid X] (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (w : I.W) {M : ℕ} (hM : (N w).card ≤ M) (f : (I.ι w → ℤ × ℤ) → X) : ∑ m ∈ Finset.range M, (cellNo N m w).elim 0 f = ∑ a ∈ N w, f a := by
  classical
  have h0 : ∀ m, ¬ m < (N w).card → (cellNo N m w).elim 0 f = 0 := fun m h => by unfold cellNo; rw [dif_neg h]; rfl
  rw [← Finset.sum_subset (Finset.range_mono hM) fun m _ hm => h0 m fun h => hm (Finset.mem_range.2 h), ← Fin.sum_univ_eq_sum_range (fun m => (cellNo N m w).elim 0 f), ← Finset.sum_coe_sort (N w), ← (N w).equivFin.symm.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold cellNo
  rw [dif_pos m.2]; rfl

theorem norm_le_two_dist (a b : Graf.V2) : ‖a - b‖ ≤ 2 * dist (toPlane a) (toPlane b) := by
  have h1 : |a 0 - b 0| ≤ dist (toPlane a) (toPlane b) := by rw [← Real.dist_eq]; exact le_max_left _ _
  have h2 : |a 1 - b 1| ≤ dist (toPlane a) (toPlane b) := by rw [← Real.dist_eq]; exact le_max_right _ _
  have h0 : 0 ≤ dist (toPlane a) (toPlane b) := dist_nonneg
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  have e : ∀ i, ‖(a - b) i‖ ^ 2 = |a i - b i| ^ 2 := fun i => by rw [Real.norm_eq_abs]; rfl
  rw [e, e]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

/-- A point near a cell of the lattice. -/
theorem near_cell {L K₂ d : ℝ} (hL : 0 < L) {x : Graf.V2} {z : ℤ × ℤ} (h : dist (toPlane x) (gridPt L z) ≤ (K₂ + d) * L) : ‖L⁻¹ • x - ptZ z‖ ≤ 2 * (K₂ + d) := by
  have h1 : toPlane (L • ptZ z) = gridPt L z := by simp [toPlane, ptZ, gridPt]
  have h2 : L⁻¹ • x - ptZ z = L⁻¹ • (x - L • ptZ z) := by rw [smul_sub, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_le_iff₀ hL]
  have h3 := norm_le_two_dist x (L • ptZ z)
  rw [h1] at h3
  linarith

/-- The mask that belongs to the choice of one cell in every component. -/
def pickP {I : Idx} (Rs : ℕ) (p : ∀ w : I.W, Option (I.ι w → ℤ × ℤ)) (w : I.W) (y : I.split.W) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.split.ι y) : Prop := ∀ a, p w = some a → nearP (I := I) Rs ⟨w, a⟩ y n o t

theorem pick_component {I : Idx} {Rs : ℕ} {p : ∀ w : I.W, Option (I.ι w → ℤ × ℤ)} {w : I.W} {a : I.ι w → ℤ × ℤ} (ha : p w = some a) (Φ : Sym I I.split) (y : I.split.W) :
    (mask (pickP Rs p) Φ).component w y = (sharp Rs Φ).component (⟨w, a⟩ : (un I).W) y := by
  have key : ∀ (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.split.ι y) (l : Fin n → Pt), mask (pickP Rs p) Φ w y n o t l = mask (I := un I) (J := I.split) (nearP Rs) (fun x y n o t l => Φ x.1 y n o t l) ⟨w, a⟩ y n o t l := fun n o t l => by
    by_cases h : nearP (I := I) Rs ⟨w, a⟩ y n o t
    · rw [mask_pos (p := pickP Rs p) fun a' ha' => by rw [ha] at ha'; rw [← Option.some.inj ha']; exact h]
      exact (congrFun (mask_pos (I := un I) (J := I.split) (p := nearP Rs) (Ψ := fun x y n o t l => Φ x.1 y n o t l) h) l).symm
    · rw [mask_neg (p := pickP Rs p) fun h' => h (h' a ha)]
      exact (congrFun (mask_neg (I := un I) (J := I.split) (p := nearP Rs) (Ψ := fun x y n o t l => Φ x.1 y n o t l) h) l).symm
  funext _ _ n o t l
  exact key n o t l

set_option maxHeartbeats 1000000 in
/-- **An operator on a sum of vectors in cells**, for at most `L^D` cells in every component. -/
theorem exists_cells_sharp (𝒞 : Calculus Em P) (hr1 : 𝒞.r₀ ≤ 1) (K : ℕ → ℝ) {r : ℝ} (hr : 0 < r) (K₂ : ℝ) (R₁ D : ℕ) : ∃ C₀ L₀ : ℝ, 0 ≤ C₀ ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (Φ : Sym I I.split) (A Y' q : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (z : T.Fam (un I)) (F : T.Fam I),
    ToCut P K L A R₁ Φ → IsCell L B → (∀ w, ((N w).card : ℝ) ≤ L ^ D) → (∀ w, ∀ a ∈ N w, cellB K₂ L a ⊆ B w) → Y' ≤ P.Y → IsState Em r L Y' q (cellR K₂ L N) z → (∀ w a, a ∉ N w → z ⟨w, a⟩ = 0) → IsSum N z F →
      ‖𝒞.op L B Φ F - 𝒞.op L (cellR K₂ L N) (sharp (R₁ + ⌈2 * K₂⌉₊ + 2) Φ) z‖ ≤ C₀ * A * q * L ^ (-(1 : ℝ)) := by
  classical
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.region K r hr (D + 1)
  obtain ⟨c', hc', C₂, L₂, h2⟩ := 𝒞.far K r hr
  obtain ⟨L₃, h3⟩ := 𝒞.add K
  obtain ⟨L₄, h4⟩ := op_finsum 𝒞 K
  obtain ⟨L₅, h5⟩ := op_finsum 𝒞 fun N => cnt P (R₁ + ⌈2 * K₂⌉₊ + 2) * |K N|
  obtain ⟨L₆, h6⟩ := 𝒞.component K
  obtain ⟨L₇, h7⟩ := 𝒞.component fun N => cnt P (R₁ + ⌈2 * K₂⌉₊ + 2) * |K N|
  obtain ⟨L₈, hL₈, h8⟩ := exists_scale_le_exp (max K₂ R₁)
  obtain ⟨L₉, h9⟩ := eventually_atTop.1 (Spc.asy_neg D 1 hc' (show (0 : ℝ) < 1 / 20 by norm_num))
  let L₀ := max (max (max L₁ L₂) (max L₃ L₄)) (max (max L₅ L₆) (max L₇ (max L₈ L₉)))
  refine ⟨|C₁| + |C₂|, L₀, by positivity, hL₈.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))), fun L hL I B Φ A Y' q N z F hΦ hB hN hNB hY hz hz0 hF => ?_⟩
  have a1 : max (max L₁ L₂) (max L₃ L₄) ≤ L := (le_max_left _ _).trans hL
  have a2 : max (max L₅ L₆) (max L₇ (max L₈ L₉)) ≤ L := (le_max_right _ _).trans hL
  have b1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans a1
  have b2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans a1
  have b3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans a1
  have b4 : L₄ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans a1
  have b5 : L₅ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans a2
  have b6 : L₆ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans a2
  have b7 : L₇ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans a2
  have b8 : L₈ ≤ L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans a2
  have b9 : L₉ ≤ L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans a2
  have hL1 : 1 ≤ L := hL₈.trans b8
  have hL0 : 0 < L := by linarith
  have hr0 := 𝒞.r₀_pos
  have hx0 : 0 ≤ L ^ (1 / 100 : ℝ) := Real.rpow_nonneg hL0.le _
  have g1 := h8 L b8
  have gK : K₂ * L ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le).trans (g1.trans (Real.exp_le_exp.2 (by linarith)))
  have gR : (R₁ : ℝ) * L ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0.le).trans (g1.trans (Real.exp_le_exp.2 (by linarith)))
  set Rs : ℕ := R₁ + ⌈2 * K₂⌉₊ + 2 with hRs
  set M : ℕ := ⌊L ^ D⌋₊ with hM
  have hcard : ∀ w, (N w).card ≤ M := fun w => Nat.le_floor (hN w)
  have hML : (M : ℝ) ≤ L ^ D := Nat.floor_le (by positivity)
  set B₂ := cellR K₂ L N with hB₂
  have hB₂c : IsCell L B₂ := isCell_cellR N gK
  have hA := hΦ.sym.amp
  have hq : 0 ≤ q := (norm_nonneg z).trans hz.norm
  -- the parts
  choose v hv hvs using fun m => pick_state hz (cellNo N m)
  have hFv : F = ∑ m ∈ Finset.range M, v m := lp.ext (funext fun w => by
    have e1 : (∑ m ∈ Finset.range M, v m) w = ∑ m ∈ Finset.range M, v m w := map_sum (evalF I w) _ _
    rw [e1, hF w, ← sum_cellNo N w (hcard w)]
    exact Finset.sum_congr rfl fun m _ => ((hv m w).trans rfl).symm)
  let Bm : ℕ → Reg I := fun m => pickB (cellNo N m) B₂
  have hBm : ∀ m, IsCell L (Bm m) := fun m => isCell_pickB hB₂c _
  have hBmB : ∀ m w, Bm m w ⊆ B w := fun m w => by
    simp only [Bm, pickB]
    cases ha : cellNo N m w with
    | none => exact Set.empty_subset _
    | some a =>
      have ha' := cellNo_mem ha
      change B₂ ⟨w, a⟩ ⊆ B w
      rw [hB₂]; unfold cellR
      rw [if_pos ha']; exact hNB w a ha'
  let pm : ℕ → ∀ (w : I.W) (y : I.split.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → I.split.ι y) → Prop := fun m => pickP Rs (cellNo N m)
  have hpm : ∀ m w y n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → I.split.ι y), Function.Surjective π → (pm m w y n (o ∘ π) (t ∘ π) ↔ pm m w y n' o t) := fun m w y n n' π o t hπ =>
    forall_congr' fun a => imp_congr_right fun _ => nearP_comp (I := I) Rs ⟨w, a⟩ y n n' π o t hπ
  have hpm' : ∀ m w y n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → I.split.ι y), Function.Surjective π → (¬ pm m w y n (o ∘ π) (t ∘ π) ↔ ¬ pm m w y n' o t) := fun m w y n n' π o t hπ => not_congr (hpm m w y n n' π o t hπ)
  have hΦ1 : ∀ m, ToCut P K L A R₁ (mask (pm m) Φ) := fun m => hΦ.mask (hpm m)
  have hΦ2 : ∀ m, ToCut P K L A R₁ (mask (fun w y n o t => ¬ pm m w y n o t) Φ) := fun m => hΦ.mask (hpm' m)
  have herr : ∀ m, ‖𝒞.op L B Φ (v m) - 𝒞.op L (Bm m) (mask (pm m) Φ) (v m)‖ ≤ |C₁| * A * q * L ^ (-((D + 1 : ℕ) : ℝ)) + |C₂| * A * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := fun m => by
    have e1 := h1 L b1 I I.split Φ A B (Bm m) (v m) Y' q hΦ.sym hB (hBm m) (hΦ.tame gR B _) (hΦ.tame gR _ _) hY ((hvs m).widen (hBmB m) (hvs m).norm le_rfl) (hvs m)
    have e2 : 𝒞.op L (Bm m) Φ = 𝒞.op L (Bm m) (mask (pm m) Φ) + 𝒞.op L (Bm m) (mask (fun w y n o t => ¬ pm m w y n o t) Φ) := by
      rw [← h3 L b3 (Bm m) _ _ A A (hΦ1 m).sym (hΦ2 m).sym (hBm m) ((hΦ1 m).tame gR _ _) ((hΦ2 m).tame gR _ _)]
      congr 1
      funext w y n o t l
      by_cases hp : pm m w y n o t
      · rw [mask_pos hp, mask_neg (p := fun w y n o t => ¬ pm m w y n o t) (not_not.2 hp), add_zero]
      · rw [mask_neg hp, mask_pos (p := fun w y n o t => ¬ pm m w y n o t) hp, zero_add]
    have e3 := h2 L b2 I I.split (mask (fun w y n o t => ¬ pm m w y n o t) Φ) A (Bm m) (v m) Y' q (hΦ2 m).sym (hBm m) ((hΦ2 m).tame gR _ _) hY (hvs m) fun w y n o t l hl hin => by
      by_contra h0
      have hp : ¬ pm m w y n o t := fun hp => h0 (by rw [mask_neg (p := fun w y n o t => ¬ pm m w y n o t) (not_not.2 hp)])
      rw [mask_pos (p := fun w y n o t => ¬ pm m w y n o t) hp] at h0
      refine hp fun a ha i => ?_
      have k1 := hΦ.near w y n o t l hl h0 i
      obtain ⟨u, hu, hd⟩ := hin i
      have k2 : (o i, u) ∈ cellB K₂ L a := by
        simp only [Bm, pickB, ha] at hu
        change (o i, u) ∈ B₂ ⟨w, a⟩ at hu
        rw [hB₂] at hu; unfold cellR at hu
        rwa [if_pos (cellNo_mem ha)] at hu
      have k3 : dist (toPlane (l i).2.2) (gridPt L (a (o i))) ≤ (K₂ + 1) * L := by
        refine (dist_triangle _ u _).trans ((add_le_add hd (show dist u (gridPt L (a (o i))) ≤ K₂ * L from k2)).trans ?_)
        nlinarith
      have k4 := near_cell hL0 k3
      have e4 : ptZ (y.2.2 (t i)) - ptZ (a (o i)) = (L⁻¹ • (l i).2.2 - ptZ (a (o i))) - (L⁻¹ • (l i).2.2 - ptZ (y.2.2 (t i))) := by abel
      change ‖ptZ (y.2.2 (t i)) - ptZ (a (o i))‖ ≤ _
      rw [e4]
      refine (norm_sub_le _ _).trans ((add_le_add k4 k1).trans ?_)
      rw [hRs]; push_cast; linarith [Nat.le_ceil (2 * K₂)]
    have e5 : 𝒞.op L B Φ (v m) - 𝒞.op L (Bm m) (mask (pm m) Φ) (v m) = (𝒞.op L B Φ (v m) - 𝒞.op L (Bm m) Φ (v m)) + 𝒞.op L (Bm m) (mask (fun w y n o t => ¬ pm m w y n o t) Φ) (v m) := by
      rw [e2, ContinuousLinearMap.add_apply]; abel
    rw [e5]
    refine (norm_add_le _ _).trans (add_le_add (e1.trans ?_) (e3.trans ?_))
    · have := le_abs_self C₁; gcongr
    · have := le_abs_self C₂; gcongr
  -- the sum of the main parts
  have hsharp : IsSym P (fun N => cnt P Rs * |K N|) L A (sharp Rs Φ) := isSym_sharp hΦ.sym hL1 Rs
  have hsharpt : Tame P 𝒞.r₀ L B₂ (sharp Rs Φ) := tame_sharp hΦ gR Rs B₂ _
  have hmain : ∑ m ∈ Finset.range M, 𝒞.op L (Bm m) (mask (pm m) Φ) (v m) = 𝒞.op L B₂ (sharp Rs Φ) z := lp.ext (funext fun y => by
    have e1 : (∑ m ∈ Finset.range M, 𝒞.op L (Bm m) (mask (pm m) Φ) (v m)) y = ∑ m ∈ Finset.range M, 𝒞.op L (Bm m) (mask (pm m) Φ) (v m) y := map_sum (evalF I.split y) _ _
    rw [e1]
    let f : (I.ι y.1 → ℤ × ℤ) → T.HH (I.split.ι y) := fun a => 𝒞.op L B₂ (sharp Rs Φ) (T.famSingle (un I) ⟨y.1, a⟩ (z ⟨y.1, a⟩)) y
    have e2 : 𝒞.op L B₂ (sharp Rs Φ) z y = ∑ a ∈ N y.1, f a := by
      rw [h5 L b5 B₂ (sharp Rs Φ) A hsharp hB₂c hsharpt y z ((N y.1).map ⟨fun a => (⟨y.1, a⟩ : (un I).W), fun a a' e => eq_of_heq (Sigma.mk.inj_iff.1 e).2⟩) fun x hx => ?_, Finset.sum_map]
      · rfl
      · obtain ⟨w, a⟩ := x
        by_cases hw : w = y.1
        · subst hw
          left
          exact hz0 _ a fun ha => hx (Finset.mem_map.2 ⟨a, ha, rfl⟩)
        · right
          intro n o t l
          by_contra h0
          have h0' : Φ w y n o t l ≠ 0 := fun h' => h0 (by unfold sharp mask; simp only [h', ite_self])
          exact hw (hΦ.src w y n o t l h0')
    rw [e2, ← sum_cellNo N y.1 (hcard y.1) f]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [h4 L b4 (Bm m) (mask (pm m) Φ) A (hΦ1 m).sym (hBm m) ((hΦ1 m).tame gR _ _) y (v m) {y.1} fun w hw => ?_, Finset.sum_singleton]
    · cases ha : cellNo N m y.1 with
      | none =>
        have e3 : v m y.1 = 0 := by rw [hv m y.1]; unfold pickV; rw [ha]; rfl
        rw [e3, map_zero, map_zero]; rfl
      | some a =>
        have e3 : v m y.1 = z ⟨y.1, a⟩ := by rw [hv m y.1]; unfold pickV; rw [ha]; rfl
        change _ = f a
        simp only [f]
        rw [h6 L b6 (Bm m) (mask (pm m) Φ) A y.1 y (v m y.1) (hΦ1 m).sym (hBm m) ((hΦ1 m).tame gR _ _), h7 L b7 B₂ (sharp Rs Φ) A ⟨y.1, a⟩ y (z ⟨y.1, a⟩) hsharp hB₂c hsharpt, e3]
        have e4 : Bm m y.1 = B₂ ⟨y.1, a⟩ := by simp only [Bm, pickB, ha]; rfl
        have e5 := pick_component (Rs := Rs) ha Φ y
        rw [e4, e5]
    · right
      intro n o t l
      by_contra h0
      exact hw (Finset.mem_singleton.2 ((hΦ1 m).src w y n o t l h0)))
  rw [hFv, map_sum, ← hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => herr m).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have c1 : L ^ D * L ^ (-((D + 1 : ℕ) : ℝ)) = L ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_natCast L D, ← Real.rpow_add hL0]; congr 1; push_cast; ring
  have c2 : L ^ D * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(1 : ℝ)) := by
    have := h9 L b9
    rwa [Real.rpow_natCast] at this
  have c3 : 0 ≤ |C₁| * A * q := by positivity
  have c4 : 0 ≤ |C₂| * A * q := by positivity
  have c5 : 0 ≤ L ^ (-((D + 1 : ℕ) : ℝ)) := Real.rpow_nonneg hL0.le _
  calc (M : ℝ) * (|C₁| * A * q * L ^ (-((D + 1 : ℕ) : ℝ)) + |C₂| * A * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) ≤ L ^ D * (|C₁| * A * q * L ^ (-((D + 1 : ℕ) : ℝ)) + |C₂| * A * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hML (by positivity)
    _ = |C₁| * A * q * (L ^ D * L ^ (-((D + 1 : ℕ) : ℝ))) + |C₂| * A * q * (L ^ D * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) := by ring
    _ ≤ |C₁| * A * q * L ^ (-(1 : ℝ)) + |C₂| * A * q * L ^ (-(1 : ℝ)) := by rw [c1]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left c2 c4)
    _ = _ := by ring

end

end IsingCompleteness.Fin6.Tight
