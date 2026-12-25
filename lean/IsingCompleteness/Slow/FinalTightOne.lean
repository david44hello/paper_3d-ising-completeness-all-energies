-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTightSym

/-!
# The part of the splitting map in which no factor is split

`oneS` is the symbol of the splitting map between the family `I` and the components of `I.split` with one new factor for every old one, with the old names of the factors (`un I`). `relS` only renames the factors. `fd` is the diagonal of `oneS`, a function on the components of `un I`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {I J J' : Idx}

/-! ### Changing the names of the components and of the factors -/

/-- The symbol with other names for the target. -/
def pull (φ : J'.W → J.W) (e : ∀ z, J'.ι z ≃ J.ι (φ z)) (Ψ : Sym I J) : Sym I J' := fun w z n o t l => Ψ w (φ z) n o (fun c => e z (t c)) l

theorem isSym_pull {Ψ : Sym I J} (h : IsSym P K L A Ψ) {φ : J'.W → J.W} (hφ : Function.Injective φ) (e : ∀ z, J'.ι z ≃ J.ι (φ z)) : IsSym P K L A (pull φ e Ψ) := by
  classical
  refine ⟨h.scale_pos, h.amp, fun w z n π o t l => h.perm w (φ z) n π o (fun c => e z (t c)) l, fun w z n o t => h.smooth w (φ z) n o _, fun N w n o l hl s => ?_, fun N z n t l hl s => h.col N (φ z) n _ l hl s, fun w z n n' π o t l l' hπ hM hl hd => h.merge w (φ z) n n' π o (fun c => e z (t c)) l l' hπ hM hl hd,
    fun w z n o t l h0 => ?_, fun w z n o t l hl h0 c c' hc => h.sep w (φ z) n o _ l hl h0 c c' fun h1 => hc (h1.trans (e z).injective.eq_iff)⟩
  · have h1 : ∀ z, ∑ t, symDeriv L N (pull φ e Ψ w z n o t) l = ∑ t', symDeriv L N (Ψ w (φ z) n o t') l := fun z =>
      Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) (e z)) _ _ fun t => rfl
    rw [Finset.sum_congr rfl fun z _ => h1 z]
    have h2 := h.row N w n o l hl (s.map ⟨φ, hφ⟩)
    rwa [Finset.sum_map] at h2
  · obtain ⟨h1, h2⟩ := h.occupied _ _ _ _ _ _ h0
    refine ⟨h1, fun i => ?_⟩
    obtain ⟨c, hc⟩ := h2 (e z i)
    exact ⟨c, (e z).injective hc⟩

/-- The symbol with other names for the source. -/
def pullS (φ : J'.W → J.W) (e : ∀ z, J'.ι z ≃ J.ι (φ z)) (Ψ : Sym J I) : Sym J' I := fun w z n o t l => Ψ (φ w) z n (fun c => e w (o c)) t l

theorem isSym_pullS {Ψ : Sym J I} (h : IsSym P K L A Ψ) {φ : J'.W → J.W} (hφ : Function.Injective φ) (e : ∀ z, J'.ι z ≃ J.ι (φ z)) : IsSym P K L A (pullS φ e Ψ) := by
  have h1 := (isSym_pull h.adj hφ e).adj
  have h2 : (pull φ e Ψ.adj).adj = pullS φ e Ψ := by funext w z n o t l; exact star_star _
  rwa [h2] at h1

/-- The product with a diagonal symbol on the right. -/
theorem comp_diag (Φ : Sym I J) (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) {w : I.W} {z : J.W} {n : ℕ} {o : Fin n → I.ι w} {t : Fin n → J.ι z} {l : Fin n → Pt} (h : Φ w z n o t l ≠ 0 → Function.Surjective o) :
    (Φ.comp (Sym.diag f)) w z n o t l = Φ w z n o t l * f w n o l := by
  unfold Sym.comp
  have h1 : ∀ (y : I.W) (a : Fin n → I.ι y), Sym.diag f w y n o a l ≠ 0 → (⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨y, a⟩ := fun y a h0 => (IsingCompleteness.diag_ne h0).1
  rw [tsum_eq_single w, Finset.sum_eq_single o]
  · by_cases h0 : Φ w z n o t l = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [IsingCompleteness.diag_self f w o (h h0) l]
  · intro a _ ha
    by_contra h0
    have h2 := h1 w a (right_ne_zero_of_mul h0)
    exact ha (eq_of_heq (Sigma.mk.inj_iff.1 h2).2).symm
  · exact fun h0 => absurd (Finset.mem_univ _) h0
  · intro y hy
    refine Finset.sum_eq_zero fun a _ => ?_
    by_contra h0
    exact hy (Sigma.mk.inj_iff.1 (h1 y a (right_ne_zero_of_mul h0))).1.symm

/-! ### Diagonal symbols that see the factors -/

theorem isSym_diag {f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} (hL : 0 < L) (hA : 0 ≤ A) (hperm : ∀ w n (π : Equiv.Perm (Fin n)) o l, f w n (o ∘ π) (l ∘ π) = f w n o l)
    (hsmooth : ∀ w n o, ContDiffOn ℝ (⊤ : ℕ∞) (f w n o) {l | Room P.m P.Y (1 / 6) l}) (hbound : ∀ N w n o l, Room P.m P.Y (1 / 6) l → symDeriv L N (f w n o) l ≤ K N * A * L ^ (P.δ * N))
    (hmerge : ∀ w n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) l l', Function.Surjective π → MergedPts π l l' → Room P.m P.Y (1 / 6) l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ P.ε₀ * L) → f w n (o ∘ π) l = f w n' o l') :
    IsSym P K L A (Sym.diag f) := by
  classical
  have h0 : ∀ N w n (o : Fin n → I.ι w) l, Room P.m P.Y (1 / 6) l → 0 ≤ K N * A * L ^ (P.δ * N) := fun N w n o l hl => (symDeriv_nonneg _ _ _ _).trans (hbound N w n o l hl)
  have h1 : ∀ (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z), ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩ ∧ Sym.diag f w z n o t = f w n o) ∨ Sym.diag f w z n o t = fun _ => 0 := fun w z n o t => by
    by_cases h2 : ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩) ∧ Function.Surjective o
    · obtain ⟨h3, ho⟩ := h2
      obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
      obtain rfl := eq_of_heq h4
      exact Or.inl ⟨rfl, funext fun l => IsingCompleteness.diag_self f w o ho l⟩
    · exact Or.inr (funext fun l => by_contra fun h3 => h2 (IsingCompleteness.diag_ne h3))
  have h3 : ∀ {α : Type} (T : Finset α) (g : α → ℝ) (B : ℝ), 0 ≤ B → (∀ x ∈ T, g x ≤ B) → (∀ x ∈ T, ∀ y ∈ T, g x ≠ 0 → g y ≠ 0 → x = y) → ∑ x ∈ T, g x ≤ B := fun T g B hB hg hu => by
    rw [← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_card_nsmul _ _ B fun x hx => hg x (Finset.mem_filter.1 hx).1).trans ?_
    have h4 : (T.filter fun x => g x ≠ 0).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => hu x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hB (by exact_mod_cast h4)
  have hd : ∀ (N : ℕ) (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z) l, Room P.m P.Y (1 / 6) l → symDeriv L N (Sym.diag f w z n o t) l ≤ K N * A * L ^ (P.δ * N) := fun N w z n o t l hl => by
    rcases h1 w z n o t with ⟨-, h4⟩ | h4
    · rw [h4]; exact hbound N w n o l hl
    · rw [h4, symDeriv_zero_fun]; exact h0 N w n o l hl
  have hu : ∀ (N : ℕ) (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z) l, symDeriv L N (Sym.diag f w z n o t) l ≠ 0 → (⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩ := fun N w z n o t l h5 => by
    rcases h1 w z n o t with ⟨h4, -⟩ | h4
    · exact h4
    · rw [h4, symDeriv_zero_fun] at h5; exact absurd rfl h5
  have hiff : ∀ {n n' : ℕ} {π : Fin n → Fin n'} (_ : Function.Surjective π) (w z : I.W) (o : Fin n' → I.ι w) (t : Fin n' → I.ι z) (l : Fin n → Pt) (l' : Fin n' → Pt), f w n (o ∘ π) l = f w n' o l' →
      Sym.diag f w z n (o ∘ π) (t ∘ π) l = Sym.diag f w z n' o t l' := fun {n n' π} hπ w z o t l l' he => by
    unfold Sym.diag
    by_cases hw : w = z
    · subst hw
      rw [dite_eq_left rfl, dite_eq_left rfl]
      have h5 : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) :=
        and_congr ⟨fun e => hπ.injective_comp_right e, fun e => by rw [e]⟩ ⟨fun e => Function.Surjective.of_comp e, fun e => e.comp hπ⟩
      simp only [h5, he]
    · rw [dite_eq_right hw, dite_eq_right hw]
  refine ⟨hL, hA, fun w z n π o t l => hiff π.surjective w z o t _ _ (hperm w n π o l), fun w z n o t => ?_, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl hd' => hiff hπ w z o t _ _ (hmerge w n n' π o l l' hπ hM hl hd'), fun w z n o t l h5 => ?_, fun w z n o t l hl h5 i j hij => ?_⟩
  · rcases h1 w z n o t with ⟨-, h4⟩ | h4
    · rw [h4]; exact hsmooth w n o
    · rw [h4]; exact contDiffOn_const
  · rw [Finset.sum_sigma']
    exact h3 _ _ _ (h0 N w n o l hl) (fun x _ => hd N w x.1 n o x.2 l hl) fun x _ y _ hx hy => (hu N _ _ _ _ _ _ hx).symm.trans (hu N _ _ _ _ _ _ hy)
  · rw [Finset.sum_sigma']
    exact h3 _ _ _ (h0 N z n t l hl) (fun x _ => hd N x.1 z n x.2 t l hl) fun x _ y _ hx hy => (hu N _ _ _ _ _ _ hx).trans (hu N _ _ _ _ _ _ hy).symm
  · obtain ⟨h6, h7⟩ := IsingCompleteness.diag_ne h5
    obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
    obtain rfl := eq_of_heq h8
    exact ⟨h7, h7⟩
  · obtain ⟨h6, h7⟩ := IsingCompleteness.diag_ne h5
    obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
    obtain rfl := eq_of_heq h8
    exact absurd Iff.rfl hij

/-! ### The unsplit part of the splitting map -/

/-- The component of `I.split` with one new factor for every old one. -/
def unW (x : (un I).W) : I.split.W := ⟨x.1, fun _ => 1, fun f => x.2 f.1⟩

theorem unW_injective : Function.Injective (unW (I := I)) := by
  rintro ⟨w, a⟩ ⟨w', a'⟩ h
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h
  have h2 := congrFun (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h1)).2)
  exact congrArg (Sigma.mk w) (funext fun i => h2 ⟨i, 0⟩)

/-- The names of the factors. -/
def unE (x : (un I).W) : (un I).ι x ≃ I.split.ι (unW x) where
  toFun i := ⟨i, (0 : Fin 1)⟩
  invFun f := f.1
  left_inv _ := rfl
  right_inv := fun ⟨i, j⟩ => by
    have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    rw [this]

/-- **The symbol of the unsplit part.** -/
noncomputable def oneS (Z : Cut) (L : ℝ) (I : Idx) : Sym I (un I) := pull unW unE (Z.splitSym L I)

/-- **Renaming the factors.** -/
noncomputable def relS (I : Idx) : Sym (un I) I.split := pullS unW unE (Sym.diag fun _ _ _ _ => 1)

/-- The diagonal of the unsplit part. -/
noncomputable def fd (Z : Cut) (L : ℝ) (I : Idx) (x : (un I).W) (n : ℕ) (o : Fin n → (un I).ι x) (l : Fin n → Pt) : ℂ := oneS Z L I x.1 x n o o l

variable {Z : Cut} {c C : ℝ}

theorem oneS_eq {w : I.W} {x : (un I).W} {n : ℕ} {o : Fin n → I.ι w} {t : Fin n → (un I).ι x} {l : Fin n → Pt} (h : oneS Z L I w x n o t l ≠ 0) : (⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨x.1, t⟩ ∧ Function.Surjective t := by
  obtain ⟨h1, h2, h3, h4⟩ := lab_of_ne h
  obtain ⟨x, a⟩ := x
  change w = x at h1
  subst h1
  have h5 : o = t := funext fun c => (h2 c).symm
  subst h5
  exact ⟨rfl, h4⟩

/-- The product of the adjoint splitting map with the renaming is the adjoint of the unsplit part. -/
theorem adj_comp_relS (Z : Cut) (L : ℝ) (I : Idx) : (Z.splitSym L I).adj.comp (relS I) = (oneS Z L I).adj := by
  funext x w n o t l
  change ((Z.splitSym L I).adj.comp (Sym.diag fun _ _ _ _ => 1)) (unW x) w n (fun c => unE x (o c)) t l = star (Z.splitSym L I w (unW x) n t (fun c => unE x (o c)) l)
  rw [comp_diag]
  · exact mul_one _
  · intro h
    exact (lab_of_ne (fun h0 : Z.splitSym L I w (unW x) n t (fun c => unE x (o c)) l = 0 => h (by simp [Sym.adj, h0]))).choose_spec.2.1

theorem splitSym_real (Z : Cut) (L : ℝ) (I : Idx) (w : I.W) (x : I.split.W) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.split.ι x) (l : Fin n → Pt) : star (Z.splitSym L I w x n o t l) = Z.splitSym L I w x n o t l := by
  by_cases h : Lab w x o t
  · rw [splitSym_of_lab h]; exact Complex.conj_ofReal _
  · rw [splitSym_of_not h, star_zero]

/-! ### The symbols of one splitting map -/

/-- All symbols of the unsplit part, at the own scale of the map and at every smaller scale. -/
theorem exists_one_consts (h : CutFits Z P c C) : ∃ K : ℕ → ℝ, ∀ (L L₁ : ℝ) (I : Idx), 1 ≤ L₁ → L₁ ≤ L → IsSym P K L₁ 1 (Z.splitSym L I) ∧ IsSym P K L₁ 1 (Z.splitSym L I).adj ∧ IsSym P K L₁ 1 (oneS Z L I) ∧ IsSym P K L₁ 1 (oneS Z L I).adj ∧
    IsSym P K L₁ 1 (relS I) ∧ IsSym P K L₁ 1 (Sym.diag (fd Z L I)) ∧ ∀ N w x n o t l, Room P.m P.Y (1 / 6) l → symDeriv L₁ N (Z.splitSym L I w x n o t) l ≤ K N := by
  obtain ⟨M, K₁, R, -, hS⟩ := exists_split_consts h.farH h.sep
  let K : ℕ → ℝ := fun N => |K₁ N| + |M N| + if N = 0 then 1 else 0
  have k1 : ∀ N, K₁ N ≤ K N := fun N => by simp only [K]; split_ifs <;> linarith [le_abs_self (K₁ N), abs_nonneg (M N)]
  have k2 : ∀ N, M N ≤ K N := fun N => by simp only [K]; split_ifs <;> linarith [le_abs_self (M N), abs_nonneg (K₁ N)]
  have k3 : ∀ N : ℕ, (if N = 0 then (1 : ℝ) else 0) ≤ K N := fun N => by simp only [K]; linarith [abs_nonneg (K₁ N), abs_nonneg (M N)]
  refine ⟨K, fun L L₁ I h1 hL => ?_⟩
  have hL₁ : 0 < L₁ := one_pos.trans_le h1
  obtain ⟨hlike, hs, hsa⟩ := hS L L₁ I h1 hL
  have h2 : IsSym P K L₁ 1 (oneS Z L I) := (isSym_pull hs unW_injective unE).mono k1
  have hb : ∀ N w x n o t l, Room P.m P.Y (1 / 6) l → symDeriv L₁ N (Z.splitSym L I w x n o t) l ≤ K N := fun N w x n o t l hl => (hlike.bound N w x n o t l hl).trans (by rw [one_mul]; exact k2 N)
  refine ⟨hs.mono k1, hsa.mono k1, h2, h2.adj, (isSym_pullS ((funSym_one P h1).isSym hL₁ I.split) unW_injective unE).mono k3, ?_, hb⟩
  refine isSym_diag hL₁ zero_le_one (fun x n π o l => h2.perm x.1 x n π o o l) (fun x n o => h2.smooth x.1 x n o o) (fun N x n o l hl => ?_) fun x n n' π o l l' hπ hM hl hd => h2.merge x.1 x n n' π o o l l' hπ hM hl hd
  rw [mul_one]
  have h5 := hb N x.1 (unW x) n o (fun c => unE x (o c)) l hl
  exact h5.trans (le_mul_of_one_le_right ((symDeriv_nonneg _ _ _ _).trans h5) (Real.one_le_rpow h1 (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))))

end

end IsingCompleteness.Fin6.Tight
