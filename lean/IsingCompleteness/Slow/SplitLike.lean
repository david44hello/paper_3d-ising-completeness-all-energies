-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitCount
public import IsingCompleteness.Slow.SplitBounds

/-!
# Symbols from a family to the family of its cuts

A symbol whose labels fit together, whose derivatives have uniform bounds for every single label, and which vanishes unless the points are near the positions of their clusters, is a symbol in the sense of the calculus:
only boundedly many labels and positions occur near a given configuration.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The labels fit together: `t` refines `o`, and no factor is empty. -/
def Lab {I : Idx} (w : I.W) (x : I.split.W) {n : ℕ} (o : Fin n → I.ι w) (t : Fin n → I.split.ι x) : Prop :=
  ∃ h : w = x.1, (∀ c, (t c).1 = h ▸ o c) ∧ Function.Surjective t ∧ Function.Surjective o

section
variable {I : Idx} {n : ℕ}

theorem Lab.iff_eq {w : I.W} {x : I.split.W} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} (h : Lab w x o t) (c c' : Fin n) : o c = o c' ↔ (t c).1 = (t c').1 := by
  obtain ⟨rfl, h1, -, -⟩ := h
  rw [h1, h1]

theorem Lab.surj {w : I.W} {x : I.split.W} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} (h : Lab w x o t) : Function.Surjective fun c => (t c).1 := by
  obtain ⟨rfl, h1, -, h3⟩ := h
  rw [show (fun c => (t c).1) = o from funext h1]
  exact h3

/-- The source labels are determined by the target labels. -/
theorem Lab.unique {w w' : I.W} {x : I.split.W} {o : Fin n → I.ι w} {o' : Fin n → I.ι w'} {t : Fin n → I.split.ι x} (h : Lab w x o t) (h' : Lab w' x o' t) :
    (⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨w', o'⟩ := by
  obtain ⟨rfl, h1, -, -⟩ := h
  obtain ⟨rfl, h1', -, -⟩ := h'
  congr 1
  funext c
  exact (h1 c).symm.trans (h1' c)

theorem Lab.comp_iff {n' : ℕ} {π : Fin n → Fin n'} (hπ : Function.Surjective π) (w : I.W) (x : I.split.W) (o : Fin n' → I.ι w) (t : Fin n' → I.split.ι x) : Lab w x (o ∘ π) (t ∘ π) ↔ Lab w x o t := by
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    exact ⟨h, fun c => by obtain ⟨d, rfl⟩ := hπ c; exact h1 d, Function.Surjective.of_comp h2, Function.Surjective.of_comp h3⟩
  · rintro ⟨h, h1, h2, h3⟩
    exact ⟨h, fun c => h1 (π c), h2.comp hπ, h3.comp hπ⟩

open Classical in
/-- **Counting**: near a configuration only boundedly many labels and positions occur. -/
theorem card_labels_le (w : I.W) (o : Fin n → I.ι w) (y : Fin n → Graf.V2) (R : ℕ) (T : Finset (Σ x : I.split.W, Fin n → I.split.ι x))
    (hT : ∀ z ∈ T, Lab w z.1 o z.2 ∧ ∀ c, ‖y c - ptZ (z.1.2.2 (z.2 c))‖ ≤ R) : T.card ≤ (n * ((2 * R + 1) * (2 * R + 1))) ^ n := by
  let code : (Σ x : I.split.W, Fin n → I.split.ι x) → Fin n → ℕ × (ℤ × ℤ) := fun z c => (((z.2 c).2 : ℕ), z.1.2.2 (z.2 c))
  let B : Finset (Fin n → ℕ × (ℤ × ℤ)) := Fintype.piFinset fun c => Finset.range n ×ˢ nearZ2 R (y c)
  have h1 : ∀ z ∈ T, code z ∈ B := fun z hz => by
    obtain ⟨⟨h, h2, h3, h4⟩, h5⟩ := hT z hz
    refine Fintype.mem_piFinset.2 fun c => Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, mem_nearZ2 (h5 c)⟩
    exact ((z.2 c).2.isLt).trans_le (label_lt z.2 h3 _)
  have h2 : Set.InjOn code T := by
    rintro ⟨⟨w₁, κ, p⟩, t⟩ hz ⟨⟨w₂, κ', p'⟩, t'⟩ hz' he
    obtain ⟨⟨e1, h2, h3, h4⟩, h5⟩ := hT _ hz
    obtain ⟨⟨e2, h2', h3', h4'⟩, h5'⟩ := hT _ hz'
    dsimp only at e1 e2
    subst e1
    subst e2
    have h6 : ∀ c, ((t c).2 : ℕ) = (t' c).2 ∧ p (t c) = p' (t' c) := fun c => ⟨congrArg Prod.fst (congrFun he c), congrArg Prod.snd (congrFun he c)⟩
    obtain ⟨e, h7, h8⟩ := code_injective (κ := κ) (κ' := κ') (p := p) (p' := p') (t := t) (t' := t') o h2 h2' h3 h3' h6
    subst e
    obtain rfl : t' = t := funext h7
    obtain rfl : p = p' := funext h8
    rfl
  refine (Finset.card_le_card_of_injOn code h1 h2).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ (n * ((2 * R + 1) * (2 * R + 1))) fun c _ => ?_).trans (by simp)
  rw [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_left _ (card_nearZ2 R _)

end

/-- The number of labels near a configuration. -/
noncomputable def labCount (P : CalcParam) (R : ℕ) : ℕ := (⌊4 * P.Y / P.m⌋₊ * ((2 * R + 1) * (2 * R + 1)) + 1) ^ ⌊4 * P.Y / P.m⌋₊

theorem le_labCount (P : CalcParam) (R : ℕ) {n : ℕ} (hn : n ≤ ⌊4 * P.Y / P.m⌋₊) : (n * ((2 * R + 1) * (2 * R + 1))) ^ n ≤ labCount P R := by
  unfold labCount
  calc (n * ((2 * R + 1) * (2 * R + 1))) ^ n ≤ (⌊4 * P.Y / P.m⌋₊ * ((2 * R + 1) * (2 * R + 1)) + 1) ^ n := by gcongr; exact (Nat.mul_le_mul_right _ hn).trans (Nat.le_succ _)
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) hn

theorem Room.n_le {m Y : ℝ} (hm : 0 < m) (hY : m ≤ Y) {n : ℕ} {l : Fin n → Pt} (h : Room m Y (1 / 6) l) : n ≤ ⌊4 * Y / m⌋₊ := by
  apply Nat.le_floor
  have h1 : (n : ℝ) * (m / 2) ≤ ∑ i, (l i).1 := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (l i).1) (m / 2) fun i _ => by have := (h.1 i).1; linarith
    simpa using this
  rw [le_div_iff₀ hm]
  linarith [h.2]

theorem isOpen_room (m Y r : ℝ) {n : ℕ} : IsOpen {l : Fin n → Pt | Room m Y r l} := by
  have h : {l : Fin n → Pt | Room m Y r l} = (⋂ i, {l : Fin n → Pt | (1 - r) * m < (l i).1} ∩ {l : Fin n → Pt | ‖(l i).2.1‖ < (1 + r) * (l i).1}) ∩ {l : Fin n → Pt | ∑ i, (l i).1 < (1 + r) * Y} := by
    ext l; simp [Room]
  rw [h]
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_lt (by fun_prop) (by fun_prop))
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- What a symbol from a family to the family of its cuts has to satisfy label by label. -/
structure SplitLike (P : CalcParam) (L₁ L : ℝ) (M : ℕ → ℝ) (A : ℝ) (R : ℕ) {I : Idx} (Ψ : Sym I I.split) : Prop where
  amp : 0 ≤ A
  lab : ∀ w x n o t l, Ψ w x n o t l ≠ 0 → Lab w x o t
  perm : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Ψ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Ψ w z n o t l
  smooth : ∀ w x n o t l, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (Ψ w x n o t) l
  bound : ∀ N w x n o t l, Room P.m P.Y (1 / 6) l → symDeriv L₁ N (Ψ w x n o t) l ≤ A * M N
  near : ∀ w x n o t l, Room P.m P.Y (1 / 6) l → (∃ᶠ l' in nhds l, Ψ w x n o t l' ≠ 0) → ∀ c, ‖L⁻¹ • (l c).2.2 - ptZ (x.2.2 (t c))‖ ≤ R
  merge : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → I.split.ι z) l l', Function.Surjective π → MergedPts π l l' →
    Room P.m P.Y (1 / 6) l → (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ P.ε₀ * L₁) → Ψ w z n (o ∘ π) (t ∘ π) l = Ψ w z n' o t l'
  sep : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ c c', ¬(o c = o c' ↔ t c = t c') → P.ε₂ * L₁ ≤ ‖(l c).2.2 - (l c').2.2‖

theorem symDeriv_nonneg (L : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : 0 ≤ symDeriv L N F l := norm_nonneg _

/-- The derivatives vanish where the function vanishes locally. -/
theorem symDeriv_eq_zero (L : ℝ) (N : ℕ) {n : ℕ} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : ∀ᶠ l' in nhds l, F l' = 0) : symDeriv L N F l = 0 := by
  have hc : Continuous (movePts L l) := by unfold movePts; fun_prop
  have h0 : movePts L l 0 = l := by funext c; simp [movePts]
  have h1 : ∀ᶠ u in nhds 0, F (movePts L l u) = 0 := hc.continuousAt.eventually (by rw [h0]; exact h)
  have h2 := ((DB.const (0 : ℂ) (0 : Fin n → Pt)).congr h1).2 N
  exact le_antisymm (by unfold symDeriv; simpa using h2) (norm_nonneg _)

theorem freq_of_symDeriv {L : ℝ} {N : ℕ} {n : ℕ} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : symDeriv L N F l ≠ 0) : ∃ᶠ l' in nhds l, F l' ≠ 0 := by
  by_contra h0
  exact h (symDeriv_eq_zero L N (by simpa [Filter.not_frequently] using h0))

/-- The constants of the symbols. -/
noncomputable def splitK (P : CalcParam) (M : ℕ → ℝ) (R : ℕ) (N : ℕ) : ℝ := (labCount P R + 1) * |M N|

open Classical in
/-- **A symbol that is bounded label by label is a symbol.** -/
theorem SplitLike.isSym {P : CalcParam} {L₁ L : ℝ} {M : ℕ → ℝ} {A : ℝ} {R : ℕ} {I : Idx} {Ψ : Sym I I.split} (h : SplitLike P L₁ L M A R Ψ) (hL₁ : 1 ≤ L₁) : IsSym P (splitK P M R) L₁ A Ψ := by
  have hg : ∀ N : ℕ, 1 ≤ L₁ ^ (P.δ * N) := fun N => Real.one_le_rpow hL₁ (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))
  have hb : ∀ N w x n o t l, Room P.m P.Y (1 / 6) l → symDeriv L₁ N (Ψ w x n o t) l ≤ A * |M N| := fun N w x n o t l hl => (h.bound N w x n o t l hl).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.amp)
  have hA := h.amp
  refine ⟨one_pos.trans_le hL₁, h.amp, h.perm, fun w z n o t l hl => (h.smooth w z n o t l hl).contDiffWithinAt, ?_, ?_, h.merge, fun w z n o t l h0 => ?_, h.sep⟩
  · intro N w n o l hl s
    rw [Finset.sum_sigma' s (fun _ => Finset.univ) fun z t => symDeriv L₁ N (Ψ w z n o t) l, ← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_card_nsmul _ _ (A * |M N|) fun z _ => hb N w z.1 n o z.2 l hl).trans ?_
    have h1 := card_labels_le w o (fun c => L⁻¹ • (l c).2.2) R ((s.sigma fun _ => Finset.univ).filter fun z : (Σ x : I.split.W, Fin n → I.split.ι x) => symDeriv L₁ N (Ψ w z.1 n o z.2) l ≠ 0) fun z hz => by
      have h2 := freq_of_symDeriv (Finset.mem_filter.1 hz).2
      obtain ⟨l', hl'⟩ := h2.exists
      exact ⟨h.lab _ _ _ _ _ _ hl', h.near _ _ _ _ _ _ hl h2⟩
    have h3 : (((s.sigma fun _ => Finset.univ).filter fun z : (Σ x : I.split.W, Fin n → I.split.ι x) => symDeriv L₁ N (Ψ w z.1 n o z.2) l ≠ 0).card : ℝ) ≤ labCount P R := by
      exact_mod_cast h1.trans (le_labCount P R (hl.n_le P.m_pos P.Y_large))
    rw [nsmul_eq_mul]
    have h4 : 0 ≤ A * |M N| := mul_nonneg hA (abs_nonneg _)
    calc _ ≤ (labCount P R + 1 : ℝ) * (A * |M N|) := mul_le_mul_of_nonneg_right (h3.trans (by linarith)) h4
      _ = splitK P M R N * A := by unfold splitK; ring
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hA) (hg N)
  · intro N z n t l hl s
    rw [Finset.sum_sigma' s (fun _ => Finset.univ) fun w o => symDeriv L₁ N (Ψ w z n o t) l, ← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_card_nsmul _ _ (A * |M N|) fun y _ => hb N y.1 z n y.2 t l hl).trans ?_
    have h1 : ((s.sigma fun _ => Finset.univ).filter fun y : (Σ w : I.W, Fin n → I.ι w) => symDeriv L₁ N (Ψ y.1 z n y.2 t) l ≠ 0).card ≤ 1 := by
      refine Finset.card_le_one.2 fun y hy y' hy' => ?_
      obtain ⟨l₁, h2⟩ := (freq_of_symDeriv (Finset.mem_filter.1 hy).2).exists
      obtain ⟨l₂, h3⟩ := (freq_of_symDeriv (Finset.mem_filter.1 hy').2).exists
      exact (h.lab _ _ _ _ _ _ h2).unique (h.lab _ _ _ _ _ _ h3)
    have h3 : (((s.sigma fun _ => Finset.univ).filter fun y : (Σ w : I.W, Fin n → I.ι w) => symDeriv L₁ N (Ψ y.1 z n y.2 t) l ≠ 0).card : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [nsmul_eq_mul]
    have h4 : 0 ≤ A * |M N| := mul_nonneg hA (abs_nonneg _)
    calc _ ≤ (labCount P R + 1 : ℝ) * (A * |M N|) := mul_le_mul_of_nonneg_right (h3.trans (by linarith [(Nat.cast_nonneg (labCount P R) : (0 : ℝ) ≤ _)])) h4
      _ = splitK P M R N * A := by unfold splitK; ring
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hA) (hg N)
  · obtain ⟨h1, h2, h3, h4⟩ := h.lab _ _ _ _ _ _ h0
    exact ⟨h4, h3⟩

/-- The derivatives of the adjoint symbol. -/
theorem symDeriv_star (L : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv L N (fun l => star (F l)) l = symDeriv L N F l :=
  LinearIsometryEquiv.norm_iteratedFDeriv_comp_left Complex.conjLIE (fun u => F (movePts L l u)) 0 N

/-- The adjoint of a symbol is a symbol. -/
theorem IsSym.adj {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (h : IsSym P K L A Ψ) : IsSym P K L A Ψ.adj where
  scale_pos := h.scale_pos
  amp := h.amp
  perm w z n π o t l := congrArg star (h.perm z w n π t o l)
  smooth w z n o t := Complex.conjCLE.contDiff.comp_contDiffOn (h.smooth z w n t o)
  row N w n o l hl s := (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => (symDeriv_star L N (Ψ z w n t o) l).le).trans (h.col N w n o l hl s)
  col N z n t l hl s := (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => (symDeriv_star L N (Ψ z w n t o) l).le).trans (h.row N z n t l hl s)
  merge w z n n' π o t l l' hπ hM hl hd := congrArg star (h.merge z w n n' π t o l l' hπ hM hl hd)
  occupied w z n o t l h0 := (h.occupied z w n t o l fun e => h0 (by simp [Sym.adj, e])).symm
  sep w z n o t l hl h0 c c' hc := h.sep z w n t o l hl (fun e => h0 (by simp [Sym.adj, e])) c c' fun e => hc e.symm

/-- Larger constants and amplitudes. -/
theorem IsSym.mono {P : CalcParam} {K K' : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (h : IsSym P K L A Ψ) (hK : ∀ N, K N ≤ K' N) : IsSym P K' L A Ψ where
  scale_pos := h.scale_pos
  amp := h.amp
  perm := h.perm
  smooth := h.smooth
  row N w n o l hl s := (h.row N w n o l hl s).trans (by have := h.amp; have := h.scale_pos; have := hK N; gcongr)
  col N z n t l hl s := (h.col N z n t l hl s).trans (by have := h.amp; have := h.scale_pos; have := hK N; gcongr)
  merge := h.merge
  occupied := h.occupied
  sep := h.sep

/-! ### Norms -/

theorem sum_swap4 {α β : Type} {γ : α → Type} {δ : β → Type} [∀ a, Fintype (γ a)] [∀ b, Fintype (δ b)] (X : Finset α) (X' : Finset β) (g : ∀ a, γ a → ∀ b, δ b → ℝ) :
    ∑ a ∈ X, ∑ c, ∑ b ∈ X', ∑ d, g a c b d = ∑ b ∈ X', ∑ d, ∑ a ∈ X, ∑ c, g a c b d :=
  calc ∑ a ∈ X, ∑ c, ∑ b ∈ X', ∑ d, g a c b d = ∑ a ∈ X, ∑ b ∈ X', ∑ c, ∑ d, g a c b d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ X, ∑ b ∈ X', ∑ d, ∑ c, g a c b d := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b ∈ X', ∑ a ∈ X, ∑ d, ∑ c, g a c b d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The square of a sum with at most one term. -/
theorem norm_sum_sq_of_unique {α : Type*} (S : Finset α) (f : α → ℂ) (h : ∀ x ∈ S, ∀ y ∈ S, f x ≠ 0 → f y ≠ 0 → x = y) : ‖∑ x ∈ S, f x‖ ^ 2 = ∑ x ∈ S, ‖f x‖ ^ 2 := by
  by_cases h0 : ∃ x ∈ S, f x ≠ 0
  · obtain ⟨x, hx, hfx⟩ := h0
    have h1 : ∀ y ∈ S, y ≠ x → f y = 0 := fun y hy hne => by_contra fun hfy => hne (h y hy x hx hfy hfx)
    rw [Finset.sum_eq_single_of_mem x hx h1, Finset.sum_eq_single_of_mem x hx fun y hy hne => by rw [h1 y hy hne]; simp]
  · push Not at h0
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun x hx => by rw [h0 x hx]; simp]
    simp

open Classical in
/-- The norm of the matrix of a symbol to the family of the cuts, and of its adjoint. -/
theorem supLE_of_lab {P : CalcParam} {I : Idx} {Ψ : Sym I I.split} (hlab : ∀ w x n o t l, Ψ w x n o t l ≠ 0 → Lab w x o t) {s : ℝ} (hs : 0 ≤ s)
    (hsq : ∀ w n (o : Fin n → I.ι w) l, Room P.m P.Y (1 / 6) l → ∀ X : Finset I.split.W, ∑ x ∈ X, ∑ t, ‖Ψ w x n o t l‖ ^ 2 ≤ s ^ 2) : Ψ.SupLE P s ∧ Ψ.adj.SupLE P s := by
  constructor
  · refine ⟨hs, fun n l hl X X' a => ?_⟩
    have h1 : ∀ (z : I.split.W) (t : Fin n → I.split.ι z), ‖∑ w ∈ X, ∑ o, Ψ w z n o t l * a w o‖ ^ 2 = ∑ w ∈ X, ∑ o, ‖Ψ w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2 := fun z t => by
      rw [Finset.sum_sigma', Finset.sum_sigma', norm_sum_sq_of_unique _ _ fun x _ y _ hx hy => (hlab _ _ _ _ _ _ (left_ne_zero_of_mul hx)).unique (hlab _ _ _ _ _ _ (left_ne_zero_of_mul hy))]
      exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, mul_pow]
    simp only [h1]
    calc ∑ z ∈ X', ∑ t, ∑ w ∈ X, ∑ o, ‖Ψ w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2 = ∑ w ∈ X, ∑ o, ∑ z ∈ X', ∑ t, ‖Ψ w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2 := sum_swap4 X' X fun z t w o => ‖Ψ w z n o t l‖ ^ 2 * ‖a w o‖ ^ 2
      _ ≤ ∑ w ∈ X, ∑ o, s ^ 2 * ‖a w o‖ ^ 2 := by
          refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => ?_
          simp only [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hsq w n o l hl X') (sq_nonneg _)
      _ = _ := by simp only [Finset.mul_sum]
  · refine ⟨hs, fun n l hl X X' a => ?_⟩
    have h1 : ∀ w (o : Fin n → I.ι w), ‖∑ z ∈ X, ∑ t, Ψ.adj z w n t o l * a z t‖ ^ 2 ≤ s ^ 2 * ∑ z ∈ X, ∑ t, if Lab w z o t then ‖a z t‖ ^ 2 else 0 := fun w o => by
      have h2 : ‖∑ z ∈ X, ∑ t, Ψ.adj z w n t o l * a z t‖ ≤ ∑ z ∈ X, ∑ t, ‖Ψ w z n o t l‖ * (if Lab w z o t then ‖a z t‖ else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => le_of_eq ?_))
        rw [norm_mul, show ‖Ψ.adj z w n t o l‖ = ‖Ψ w z n o t l‖ from norm_star _]
        by_cases h0 : Ψ w z n o t l = 0
        · simp [h0]
        · rw [ite_eq_left (hlab _ _ _ _ _ _ h0)]
      have h3 : (∑ z ∈ X, ∑ t, ‖Ψ w z n o t l‖ * (if Lab w z o t then ‖a z t‖ else 0)) ^ 2 ≤ (∑ z ∈ X, ∑ t, ‖Ψ w z n o t l‖ ^ 2) * ∑ z ∈ X, ∑ t, (if Lab w z o t then ‖a z t‖ else 0) ^ 2 := by
        simp only [Finset.sum_sigma']
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have h4 : ∀ z (t : Fin n → I.split.ι z), (if Lab w z o t then ‖a z t‖ else 0) ^ 2 = if Lab w z o t then ‖a z t‖ ^ 2 else 0 := fun z t => by split_ifs <;> simp
      simp only [h4] at h3
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans (mul_le_mul_of_nonneg_right (hsq w n o l hl X) ?_))
      exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
    refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => h1 w o).trans ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
    calc ∑ w ∈ X', ∑ o, ∑ z ∈ X, ∑ t, (if Lab w z o t then ‖a z t‖ ^ 2 else 0) = ∑ z ∈ X, ∑ t, ∑ w ∈ X', ∑ o, (if Lab w z o t then ‖a z t‖ ^ 2 else 0) := sum_swap4 X' X fun w o z t => if Lab w z o t then ‖a z t‖ ^ 2 else 0
      _ ≤ _ := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => ?_
          rw [Finset.sum_sigma', ← Finset.sum_filter]
          refine (Finset.sum_le_card_nsmul _ _ (‖a z t‖ ^ 2) fun _ _ => le_rfl).trans ?_
          have h5 : ((X'.sigma fun _ => (Finset.univ : Finset (Fin n → _))).filter fun y => Lab y.1 z y.2 t).card ≤ 1 :=
            Finset.card_le_one.2 fun y hy y' hy' => (Finset.mem_filter.1 hy).2.unique (Finset.mem_filter.1 hy').2
          rw [nsmul_eq_mul]
          exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast h5)

end IsingCompleteness
