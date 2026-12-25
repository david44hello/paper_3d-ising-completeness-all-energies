-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitState

/-!
# The operators of the splitting maps

The statements of `Slow/Split.lean` about the operators, for the symbol `Cut.splitSym` without empty factors, with the constants `m`, `Y`, `c`, `C` of the distances (`FarH`).
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Regions and tame symbols -/

theorem dist_toPlane_le (a b : Graf.V2) : dist (toPlane a) (toPlane b) ≤ ‖a - b‖ :=
  max_le (by simpa [Real.dist_eq, toPlane] using PiLp.norm_apply_le (a - b) 0) (by simpa [Real.dist_eq, toPlane] using PiLp.norm_apply_le (a - b) 1)

theorem dist_grid_le {L : ℝ} (hL : 0 < L) {x : Graf.V2} {z : ℤ × ℤ} {R : ℝ} (h : ‖L⁻¹ • x - ptZ z‖ ≤ R) : dist (toPlane x) (L * (z.1 : ℝ), L * (z.2 : ℝ)) ≤ R * L := by
  have h1 : toPlane (L • ptZ z) = (L * (z.1 : ℝ), L * (z.2 : ℝ)) := by simp [toPlane, ptZ]
  rw [← h1]
  refine (dist_toPlane_le _ _).trans ?_
  have h2 : x - L • ptZ z = L • (L⁻¹ • x - ptZ z) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  rw [h2, norm_smul, Real.norm_of_nonneg hL.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h hL.le

section
variable {P : CalcParam} {I : Idx} {L₁ L : ℝ}

theorem SplitLike.near_of_ne {M : ℕ → ℝ} {A : ℝ} {R : ℕ} {Ψ : Sym I I.split} (h : SplitLike P L₁ L M A R Ψ) {w x n} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} {l} (hl : Room P.m P.Y (1 / 6) l) (h0 : Ψ w x n o t l ≠ 0) (i : Fin n) :
    ‖L⁻¹ • (l i).2.2 - ptZ (x.2.2 (t i))‖ ≤ R :=
  h.near w x n o t l hl (fun h' => (Filter.Eventually.self_of_nhds h') h0) i

/-- A symbol to the family of the cuts is tame, if the clusters are smaller than the cells. -/
theorem SplitLike.tame {M : ℕ → ℝ} {A : ℝ} {R : ℕ} {Ψ : Sym I I.split} (h : SplitLike P L₁ L M A R Ψ) (hL : 0 < L) (B : Reg I) (r : ℝ) (hR : ∀ x : I.split.W, I.split.ι x → R * L ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ))) : Tame P r L₁ B Ψ :=
  ⟨fun x f => (L * (x.2.2 f).1, L * (x.2.2 f).2), fun _ x _ _ t _ hl h0 _ i => (dist_grid_le hL (h.near_of_ne hl h0 i)).trans (hR x (t i))⟩

/-- The part of the balls about the new factors that lies near the old regions. -/
def adjReg (B : Reg I) (s C₃ L : ℝ) : Reg I.split := fun x => splitReg C₃ L I x ∩ {y | ((⟨y.1.1, y.2⟩ : I.ι x.1 × Plane)) ∈ nbhd s (B x.1)}

/-- The adjoint symbol is tame on regions near the old ones. -/
theorem tame_adj {Ψ : Sym I I.split} (hlab : ∀ w x n (o : Fin n → I.ι w) (t : Fin n → I.split.ι x) l, Ψ w x n o t l ≠ 0 → ∃ h : w = x.1, ∀ c, (t c).1 = h ▸ o c) (B : Reg I) {r s : ℝ} (hB : IsCell L₁ B) (hs : r * L₁ + s + Real.exp (2 * L₁ ^ (1 / 100 : ℝ)) ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ))) (B' : Reg I.split)
    (hB' : ∀ x, B' x ⊆ {y | ((⟨y.1.1, y.2⟩ : I.ι x.1 × Plane)) ∈ nbhd s (B x.1)}) : Tame P r L₁ B' Ψ.adj := by
  choose ζ hζ using hB
  refine ⟨ζ, fun x w n t o l hl h0 hin i => ?_⟩
  have h1 : Ψ w x n o t l ≠ 0 := fun e => h0 (by simp [Sym.adj, e])
  obtain ⟨rfl, h2⟩ := hlab _ _ _ _ _ _ h1
  obtain ⟨y, hy, hd⟩ := hin i
  obtain ⟨y', hy', hd'⟩ := hB' x hy
  have h3 : dist y' (ζ x.1 (t i).1) ≤ Real.exp (2 * L₁ ^ (1 / 100 : ℝ)) := hζ x.1 hy'
  have h4 : (t i).1 = o i := h2 i
  rw [← h4]
  calc dist (toPlane (l i).2.2) (ζ x.1 (t i).1) ≤ dist (toPlane (l i).2.2) y + dist y y' + dist y' (ζ x.1 (t i).1) := dist_triangle4 _ _ _ _
    _ ≤ r * L₁ + s + Real.exp (2 * L₁ ^ (1 / 100 : ℝ)) := add_le_add (add_le_add hd hd') h3
    _ ≤ _ := hs

/-- The images of the points lie in the regions of the adjoint map. -/
theorem reach {Z : Cut} {c C C₃ r₀ : ℝ} (h : FarH Z P.m P.Y c C) (hL₁ : 0 < L₁) (hL : L₁ ≤ L) (_hr : 0 ≤ r₀) (hr1 : r₀ ≤ 1) (hC : C + 3 ≤ C₃) (B : Reg I) {w x n} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} {l}
    (hl : Room P.m P.Y (1 / 6) l) (h0 : Z.splitSym L I w x n o t l ≠ 0) (hin : InReg (nbhd (r₀ * L₁) (B w)) o l) (i : Fin n) : nbhd (r₀ * L₁) {(t i, toPlane (l i).2.2)} ⊆ adjReg B (2 * (r₀ * L₁)) C₃ L x := by
  have hL0 : 0 < L := hL₁.trans_le hL
  rintro ⟨f, y⟩ ⟨y', hy', hd⟩
  have e1 : f = t i := congrArg Prod.fst (Set.mem_singleton_iff.1 hy')
  have e2 : y' = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hy')
  subst e1
  subst e2
  have h1 := dist_grid_le hL0 ((h.near hL0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 i)
  constructor
  · have h2 : dist y (L * (x.2.2 (t i)).1, L * (x.2.2 (t i)).2) ≤ r₀ * L₁ + (C + 2) * L := (dist_triangle _ _ _).trans (add_le_add hd h1)
    have h3 : r₀ * L₁ ≤ 1 * L := mul_le_mul hr1 hL hL₁.le zero_le_one
    exact h2.trans (by nlinarith)
  · obtain ⟨rfl, h2, -, -⟩ := lab_of_ne h0
    obtain ⟨y'', hy'', hd'⟩ := hin i
    have h4 : (t i).1 = o i := h2 i
    refine ⟨y'', ?_, (dist_triangle _ _ _).trans (by linarith)⟩
    change ((t i).1, y'') ∈ B x.1
    rw [h4]
    exact hy''

/-- The radius of the balls about the new factors, if they are cells. -/
theorem cell_radius {C₃ : ℝ} (hC : 0 ≤ C₃ * L) (h : IsCell L₁ (splitReg C₃ L I)) (x : I.split.W) (f : I.split.ι x) : C₃ * L ≤ Real.exp (2 * L₁ ^ (1 / 100 : ℝ)) := by
  obtain ⟨z, hz⟩ := h x
  let p : Plane := (L * (x.2.2 f).1, L * (x.2.2 f).2)
  have h1 : dist (p.1 + C₃ * L, p.2) (z f) ≤ Real.exp (2 * L₁ ^ (1 / 100 : ℝ)) := hz (a := (f, (p.1 + C₃ * L, p.2))) (by
    change dist (p.1 + C₃ * L, p.2) p ≤ C₃ * L
    simpa [Prod.dist_eq, abs_mul, hC] using (abs_mul C₃ L).symm.le.trans (abs_of_nonneg hC).le)
  have h2 : dist (p.1 - C₃ * L, p.2) (z f) ≤ Real.exp (2 * L₁ ^ (1 / 100 : ℝ)) := hz (a := (f, (p.1 - C₃ * L, p.2))) (by
    change dist (p.1 - C₃ * L, p.2) p ≤ C₃ * L
    simpa [Prod.dist_eq, abs_mul, hC] using (abs_mul C₃ L).symm.le.trans (abs_of_nonneg hC).le)
  have h3 : dist (p.1 + C₃ * L) (p.1 - C₃ * L) ≤ dist (p.1 + C₃ * L, p.2) (p.1 - C₃ * L, p.2) := le_max_left _ _
  have h4 := h3.trans (dist_triangle_right _ _ (z f))
  rw [Real.dist_eq, show p.1 + C₃ * L - (p.1 - C₃ * L) = 2 * (C₃ * L) by ring, abs_of_nonneg (by linarith)] at h4
  linarith

theorem isCell_splitReg {C₃ : ℝ} (h : C₃ * L ≤ Real.exp (2 * L₁ ^ (1 / 100 : ℝ))) : IsCell L₁ (splitReg C₃ L I) := fun x => ⟨fun f => (L * (x.2.2 f).1, L * (x.2.2 f).2), fun _ hy => le_trans hy h⟩

end

/-! ### Functions that do not see the factors -/

/-- A function of the configuration that is a symbol in every family. -/
structure FunSym (P : CalcParam) (K : ℕ → ℝ) (L A : ℝ) (f : ∀ n, (Fin n → Pt) → ℂ) : Prop where
  amp : 0 ≤ A
  perm : ∀ n (π : Equiv.Perm (Fin n)) l, f n (l ∘ π) = f n l
  smooth : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) {l | Room P.m P.Y (1 / 6) l}
  bound : ∀ N n l, Room P.m P.Y (1 / 6) l → symDeriv L N (f n) l ≤ K N * A * L ^ (P.δ * N)
  merge : ∀ n n' (π : Fin n → Fin n') l l', Function.Surjective π → MergedPts π l l' → Room P.m P.Y (1 / 6) l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ P.ε₀ * L) → f n l = f n' l'

section
variable {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {f : ∀ n, (Fin n → Pt) → ℂ}

/-- The identity times the function `f` is a symbol. -/
theorem FunSym.isSym (h : FunSym P K L A f) (hL : 0 < L) (I : Idx) : IsSym P K L A (Sym.diag (I := I) fun _ n _ l => f n l) := by
  classical
  have h0 : ∀ N n l, Room P.m P.Y (1 / 6) l → 0 ≤ K N * A * L ^ (P.δ * N) := fun N n l hl => (symDeriv_nonneg _ _ _ _).trans (h.bound N n l hl)
  have h1 : ∀ (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z), ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩ ∧ (Sym.diag (I := I) fun _ n _ l => f n l) w z n o t = f n) ∨ (Sym.diag (I := I) fun _ n _ l => f n l) w z n o t = fun _ => 0 := fun w z n o t => by
    by_cases h2 : ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩) ∧ Function.Surjective o
    · obtain ⟨h3, ho⟩ := h2
      obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
      obtain rfl := eq_of_heq h4
      exact Or.inl ⟨rfl, funext fun l => diag_self _ w o ho l⟩
    · exact Or.inr (funext fun l => by_contra fun h3 => h2 (diag_ne h3))
  have h2 : ∀ (N n : ℕ) (l : Fin n → Pt), symDeriv L N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := fun N n l => symDeriv_eq_zero L N (Eventually.of_forall fun _ => rfl)
  have h3 : ∀ {α : Type} (T : Finset α) (g : α → ℝ) (B : ℝ), 0 ≤ B → (∀ x ∈ T, g x ≤ B) → (∀ x ∈ T, ∀ y ∈ T, g x ≠ 0 → g y ≠ 0 → x = y) → ∑ x ∈ T, g x ≤ B := fun T g B hB hg hu => by
    rw [← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_card_nsmul _ _ B fun x hx => hg x (Finset.mem_filter.1 hx).1).trans ?_
    have h4 : (T.filter fun x => g x ≠ 0).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => hu x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hB (by exact_mod_cast h4)
  have hd : ∀ (N : ℕ) (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z) l, Room P.m P.Y (1 / 6) l → symDeriv L N ((Sym.diag (I := I) fun _ n _ l => f n l) w z n o t) l ≤ K N * A * L ^ (P.δ * N) := fun N w z n o t l hl => by
    rcases h1 w z n o t with ⟨-, h4⟩ | h4
    · rw [h4]; exact h.bound N n l hl
    · rw [h4, h2]; exact h0 N n l hl
  have hu : ∀ (N : ℕ) (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z) l, symDeriv L N ((Sym.diag (I := I) fun _ n _ l => f n l) w z n o t) l ≠ 0 → (⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩ := fun N w z n o t l h5 => by
    rcases h1 w z n o t with ⟨h4, -⟩ | h4
    · exact h4
    · rw [h4, h2] at h5; exact absurd rfl h5
  have hiff : ∀ {n n' : ℕ} {π : Fin n → Fin n'} (_ : Function.Surjective π) (w z : I.W) (o : Fin n' → I.ι w) (t : Fin n' → I.ι z) (l : Fin n → Pt) (l' : Fin n' → Pt), f n l = f n' l' →
      (Sym.diag (I := I) fun _ n _ l => f n l) w z n (o ∘ π) (t ∘ π) l = (Sym.diag (I := I) fun _ n _ l => f n l) w z n' o t l' := fun {n n' π} hπ w z o t l l' he => by
    unfold Sym.diag
    by_cases hw : w = z
    · subst hw
      rw [dite_eq_left rfl, dite_eq_left rfl]
      have h5 : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) :=
        and_congr ⟨fun e => hπ.injective_comp_right e, fun e => by rw [e]⟩ ⟨fun e => Function.Surjective.of_comp e, fun e => e.comp hπ⟩
      simp only [h5, he]
    · rw [dite_eq_right hw, dite_eq_right hw]
  refine ⟨hL, h.amp, fun w z n π o t l => hiff π.surjective w z o t _ _ (h.perm n π l), fun w z n o t => ?_, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl hd' => hiff hπ w z o t _ _ (h.merge n n' π l l' hπ hM hl hd'), fun w z n o t l h5 => ?_, fun w z n o t l hl h5 i j hij => ?_⟩
  · rcases h1 w z n o t with ⟨-, h4⟩ | h4
    · rw [h4]; exact h.smooth n
    · rw [h4]; exact contDiffOn_const
  · rw [Finset.sum_sigma']
    exact h3 _ _ _ (h0 N n l hl) (fun x _ => hd N w x.1 n o x.2 l hl) fun x _ y _ hx hy => (hu N _ _ _ _ _ _ hx).symm.trans (hu N _ _ _ _ _ _ hy)
  · rw [Finset.sum_sigma']
    exact h3 _ _ _ (h0 N n l hl) (fun x _ => hd N x.1 z n x.2 t l hl) fun x _ y _ hx hy => (hu N _ _ _ _ _ _ hx).trans (hu N _ _ _ _ _ _ hy).symm
  · obtain ⟨h6, h7⟩ := diag_ne h5
    obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
    obtain rfl := eq_of_heq h8
    exact ⟨h7, h7⟩
  · obtain ⟨h6, h7⟩ := diag_ne h5
    obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
    obtain rfl := eq_of_heq h8
    exact absurd Iff.rfl hij

/-- The function one. -/
theorem funSym_one (P : CalcParam) {L : ℝ} (hL : 1 ≤ L) : FunSym P (fun N => if N = 0 then 1 else 0) L 1 fun _ _ => 1 where
  amp := zero_le_one
  perm _ _ _ := rfl
  smooth _ := contDiffOn_const
  bound N n l _ := by
    have h1 := (DB.const (1 : ℂ) (0 : Fin n → Pt)).2 N
    have h2 : 1 ≤ L ^ (P.δ * N) := Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))
    refine (show symDeriv L N (fun _ : Fin n → Pt => (1 : ℂ)) l ≤ _ from h1).trans ?_
    by_cases hN : N = 0
    · simp [hN]
    · simp [hN]
  merge _ _ _ _ _ _ _ _ _ := rfl

end

end IsingCompleteness
