-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalZero

/-!
# Symbols that agree on the room, and restrictions to a part of the components

The operator of a symbol depends only on the values of the symbol at configurations in the room (`op_congr`). The operator of a function on every component acts in every component alone (`op_component`), so it commutes with the restriction to a part of the components.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-- Merged points stay in the room. -/
theorem room_merge {m Y : ℝ} (hm : 0 < m) {n n' : ℕ} {π : Fin n → Fin n'} (hπ : Function.Surjective π) {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedPts π l l') (hl : Room m Y (1 / 6) l) : Room m Y (1 / 6) l' := by
  have hpos : ∀ c, 0 < (l c).1 := fun c => hl.pos hm c
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hπ j
    obtain ⟨h1, h2, -⟩ := hM j
    have hmem : c₀ ∈ Finset.univ.filter fun c => π c = j := by simp [hc₀]
    constructor
    · rw [h1]
      exact (hl.1 c₀).1.trans_le (Finset.single_le_sum (f := fun c => (l c).1) (fun c _ => (hpos c).le) hmem)
    · rw [h1, h2, Finset.mul_sum]
      exact (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty ⟨c₀, hmem⟩ fun c _ => (hl.1 c).2)
  · have : ∑ j, (l' j).1 = ∑ c, (l c).1 := by
      rw [Finset.sum_congr rfl fun j _ => (hM j).1]
      exact Finset.sum_fiberwise _ _ _
    rw [this]; exact hl.2

theorem symDeriv_congr (L : ℝ) (N : ℕ) {n : ℕ} {F G : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : ∀ᶠ l' in nhds l, F l' = G l') : symDeriv L N F l = symDeriv L N G l := by
  have hc : Continuous (movePts L l) := by unfold movePts; fun_prop
  have h0 : movePts L l 0 = l := by funext c; simp [movePts]
  have h1 : ∀ᶠ u in nhds 0, F (movePts L l u) = G (movePts L l u) := hc.continuousAt.eventually (by rw [h0]; exact h)
  have h2 : (fun u => F (movePts L l u)) =ᶠ[nhds 0] fun u => G (movePts L l u) := h1
  unfold symDeriv
  rw [(h2.iteratedFDeriv ℝ N).eq_of_nhds]

section
variable {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {I J : Idx}

/-- A symbol may be changed outside of the room. -/
theorem _root_.IsingCompleteness.IsSym.congr_room {Ψ Φ : Sym I J} (h : IsSym P K L A Ψ) (he : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Φ w z n o t l = Ψ w z n o t l)
    (hp : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Φ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Φ w z n o t l) (ho : ∀ w z n o t l, Φ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t) : IsSym P K L A Φ := by
  have hd : ∀ N w z n o t l, Room P.m P.Y (1 / 6) l → symDeriv L N (Φ w z n o t) l = symDeriv L N (Ψ w z n o t) l := fun N w z n o t l hl =>
    symDeriv_congr L N (by filter_upwards [(isOpen_room P.m P.Y (1 / 6)).mem_nhds hl] with l' hl'; exact he w z n o t l' hl')
  refine ⟨h.scale_pos, h.amp, hp, fun w z n o t => (h.smooth w z n o t).congr fun l hl => he w z n o t l hl, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl hd' => ?_, ho, fun w z n o t l hl h0 => ?_⟩
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => hd N w z n o t l hl) (h.row N w n o l hl s)
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => hd N w z n o t l hl) (h.col N z n t l hl s)
  · rw [he _ _ _ _ _ _ hl, he _ _ _ _ _ _ (room_merge P.m_pos hπ hM hl)]
    exact h.merge w z n n' π o t l l' hπ hM hl hd'
  · rw [he _ _ _ _ _ _ hl] at h0
    exact h.sep w z n o t l hl h0

end

section
variable {I : Idx}

theorem diag_congr {F F' : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} {w z : I.W} {n : ℕ} {o : Fin n → I.ι w} {t : Fin n → I.ι z} {l : Fin n → Pt} (h : Function.Surjective o → F w n o l = F' w n o l) :
    Sym.diag F w z n o t l = Sym.diag F' w z n o t l := by
  unfold Sym.diag
  split_ifs with h1 h2
  · exact h h2.2
  · rfl
  · rfl

theorem diag_perm {F : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} (hF : ∀ w n (π : Equiv.Perm (Fin n)) o l, F w n (o ∘ π) (l ∘ π) = F w n o l) (w z : I.W) (n : ℕ) (π : Equiv.Perm (Fin n))
    (o : Fin n → I.ι w) (t : Fin n → I.ι z) (l : Fin n → Pt) : Sym.diag F w z n (o ∘ π) (t ∘ π) (l ∘ π) = Sym.diag F w z n o t l := by
  unfold Sym.diag
  by_cases hw : w = z
  · subst hw
    rw [dite_eq_left rfl, dite_eq_left rfl]
    have h5 : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) :=
      and_congr ⟨fun e => π.surjective.injective_comp_right e, fun e => by rw [e]⟩ ⟨fun e => Function.Surjective.of_comp e, fun e => e.comp π.surjective⟩
    simp only [h5, hF]
  · rw [dite_eq_right hw, dite_eq_right hw]

theorem diag_occ {F : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} (w z : I.W) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.ι z) (l : Fin n → Pt) (h : Sym.diag F w z n o t l ≠ 0) : Function.Surjective o ∧ Function.Surjective t := by
  obtain ⟨h6, h7⟩ := diag_ne h
  obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
  obtain rfl := eq_of_heq h8
  exact ⟨h7, h7⟩

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- **The operator depends only on the values of the symbol in the room.** -/
theorem op_congr (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Ψ Φ : Sym I J) (A : ℝ), IsSym P K L A Ψ → IsSym P K L A Φ → IsCell L B → Tame P 𝒞.r₀ L B Ψ →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Φ w z n o t l = Ψ w z n o t l) → 𝒞.op L B Φ = 𝒞.op L B Ψ := by
  obtain ⟨L₁, h1⟩ := 𝒞.add K
  obtain ⟨C, L₂, h2⟩ := 𝒞.norm_le K
  refine ⟨max L₁ L₂, fun L hL I J B Ψ Φ A hΨ hΦ hB ht he => ?_⟩
  let X : Sym I J := fun w z n o t l => Φ w z n o t l - Ψ w z n o t l
  have h0 : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → X w z n o t l = 0 := fun w z n o t l hl => sub_eq_zero.2 (he w z n o t l hl)
  have hX : IsSym P K L 0 X := (isSym_zero P K hΨ.scale_pos I J).congr_room h0 (fun w z n π o t l => by simp only [X, hΨ.perm, hΦ.perm]) fun w z n o t l hne => by
    by_cases h3 : Φ w z n o t l = 0
    · exact hΨ.occupied w z n o t l fun h4 => hne (by simp only [X, h3, h4, sub_zero])
    · exact hΦ.occupied _ _ _ _ _ _ h3
  have hXt : Tame P 𝒞.r₀ L B X := ⟨fun _ _ => 0, fun w z n o t l hl hne => absurd (h0 w z n o t l hl) hne⟩
  have h3 : 𝒞.op L B X = 0 := by
    have h4 := h2 L ((le_max_right _ _).trans hL) I J X 0 0 B hX hB hXt ⟨le_rfl, fun n l hl F F' a => by
      have h5 : ∀ w z o t, X w z n o t l = 0 := fun w z o t => h0 w z n o t l hl
      simp [h5]⟩
    rw [mul_zero, zero_mul, add_zero] at h4
    exact norm_le_zero_iff.1 h4
  have h5 := h1 L ((le_max_left _ _).trans hL) B Ψ X A 0 hΨ hX hB ht hXt
  have h6 : (fun w z n o t l => Ψ w z n o t l + X w z n o t l) = Φ := by
    funext w z n o t l; simp only [X]; ring
  rw [h6, h3, add_zero] at h5
  exact h5

/-- The operator of a symbol that vanishes in the room is zero. -/
theorem op_vanish (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → IsCell L B → Tame P 𝒞.r₀ L B Ψ →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l = 0) → 𝒞.op L B Ψ = 0 := by
  obtain ⟨L₁, h1⟩ := op_congr 𝒞 K
  obtain ⟨L₂, h2⟩ := op_zero 𝒞 K
  refine ⟨max L₁ L₂, fun L hL I J B Ψ A hΨ hB ht h0 => ?_⟩
  have h3 : IsSym P K L A (fun (_ : I.W) (_ : J.W) _ _ _ _ => 0) := hΨ.congr_room (fun w z n o t l hl => (h0 w z n o t l hl).symm) (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ h => absurd rfl h
  rw [← h1 L ((le_max_left _ _).trans hL) B Ψ _ A hΨ h3 hB ht fun w z n o t l hl => (h0 w z n o t l hl).symm]
  exact h2 L ((le_max_right _ _).trans hL) I J B hB

/-- **The operator of a function acts in every component alone.** -/
theorem op_component (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I : Idx} (B : Reg I) (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (A : ℝ), IsSym P K L A (Sym.diag f) → IsCell L B → Tame P 𝒞.r₀ L B (Sym.diag f) →
    ∀ (v : T.Fam I) (z : I.W), 𝒞.op L B (Sym.diag f) v z =
      𝒞.op L (I := Idx.single (I.ι z)) (J := Idx.single (I.ι z)) (fun _ => B z) (Sym.diag (I := Idx.single (I.ι z)) fun _ => f z) (T.famSingle (Idx.single (I.ι z)) () (v z)) () := by
  classical
  obtain ⟨L₁, h1⟩ := op_local 𝒞 K
  obtain ⟨L₂, h2⟩ := 𝒞.component K
  refine ⟨max L₁ L₂, fun L hL I B f A hΨ hB ht v z => ?_⟩
  have h3 := h1 L ((le_max_left _ _).trans hL) B (Sym.diag f) A hΨ hB ht z v (T.famSingle I z (v z)) fun w => by
    by_cases hw : w = z
    · subst hw
      exact Or.inl (lp.single_apply_self (E := fun w : I.W => T.HH (I.ι w)) 2 w (v w)).symm
    · refine Or.inr fun n o t l => ?_
      unfold Sym.diag
      exact dite_eq_right hw
  rw [h3, h2 L ((le_max_right _ _).trans hL) B (Sym.diag f) A z z (v z) hΨ hB ht]
  have h4 : (Sym.diag f).component z z = Sym.diag (I := Idx.single (I.ι z)) fun _ => f z := by
    funext a b n o t l
    obtain ⟨⟩ := a
    obtain ⟨⟩ := b
    change Sym.diag f z z n o t l = _
    by_cases h5 : o = t ∧ Function.Surjective o
    · obtain ⟨rfl, ho⟩ := h5
      exact (diag_self f z o ho l).trans (diag_self (I := Idx.single (I.ι z)) (fun _ => f z) () o ho l).symm
    · have e1 : Sym.diag f z z n o t l = 0 := by
        by_contra hne
        obtain ⟨h6, h7⟩ := diag_ne hne
        exact h5 ⟨eq_of_heq (Sigma.mk.inj_iff.1 h6).2, h7⟩
      have e2 : Sym.diag (I := Idx.single (I.ι z)) (fun _ => f z) () () n o t l = 0 := by
        by_contra hne
        obtain ⟨h6, h7⟩ := diag_ne hne
        exact h5 ⟨eq_of_heq (Sigma.mk.inj_iff.1 h6).2, h7⟩
      exact e1.trans e2.symm
  rw [h4]

/-! ### Restriction to a part of the components -/

/-- The components of a family that satisfy `p`. -/
abbrev subI (I : Idx) (p : I.W → Prop) : Idx := ⟨{w // p w}, fun w => I.ι w.1⟩

theorem exists_restr {I : Idx} (p : I.W → Prop) (v : T.Fam I) : ∃ v' : T.Fam (subI I p), ∀ w, v' w = v w.1 := by
  have h : Memℓp (fun w : {w // p w} => v w.1) 2 := memℓp_gen (((lp.memℓp v).summable (by norm_num)).comp_injective Subtype.val_injective)
  exact ⟨⟨fun w => v w.1, h⟩, fun w => rfl⟩

theorem restr_norm_le {I : Idx} {p : I.W → Prop} {v : T.Fam I} {v' : T.Fam (subI I p)} (h : ∀ w, v' w = v w.1) : ‖v'‖ ≤ ‖v‖ := by
  have h1 := hasSum_le_inj (fun w : {w // p w} => w.1) Subtype.val_injective (fun _ _ => sq_nonneg _) (fun w => by rw [h w]) (fam_norm_sq v') (fam_norm_sq v)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- The restriction of a state is a state. -/
theorem IsState.restr {I : Idx} {p : I.W → Prop} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} (hv : IsState Em c L Y' q B v) {v' : T.Fam (subI I p)} (h : ∀ w, v' w = v w.1) :
    IsState Em c L Y' q (I := subI I p) (fun w => B w.1) v' := by
  obtain ⟨u, hu, hu'⟩ := hv.energy
  obtain ⟨u₁, hu₁⟩ := exists_restr p u
  have hs : Summable fun w : (subI I p).W => ‖Em.emb _ (v' w) - S.KE ω (B w.1) (Em.emb _ (v' w))‖ ^ 2 := by
    simp only [h]; exact hv.summable.comp_injective Subtype.val_injective
  refine ⟨fun w => by rw [h]; exact hv.occupied w.1, ⟨u₁, fun w => by rw [hu₁]; exact hu w.1, (restr_norm_le (v := v - u) fun w => ?_).trans hu'⟩, (restr_norm_le h).trans hv.norm, hs, le_trans ?_ hv.tail⟩
  · change v' w - u₁ w = v w.1 - u w.1
    rw [h, hu₁]
  · exact hasSum_le_inj (fun w : {w // p w} => w.1) Subtype.val_injective (fun _ _ => sq_nonneg _) (fun w => by rw [h w]) hs.hasSum hv.summable.hasSum

/-- A family is small if its restrictions to the components with `k ≤ k₀` factors and with more than `k₀` factors are small. -/
theorem norm_le_of_restr {I : Idx} {x : T.Fam I} (k₀ : ℕ) {a : ℝ} (ha : 0 ≤ a) (h1 : ∀ k ≤ k₀, ∃ y : T.Fam (subI I fun w => Fintype.card (I.ι w) = k), (∀ w, y w = x w.1) ∧ ‖y‖ ≤ a)
    (h2 : ∃ y : T.Fam (subI I fun w => k₀ < Fintype.card (I.ι w)), (∀ w, y w = x w.1) ∧ ‖y‖ ≤ a) : ‖x‖ ≤ (k₀ + 2) * a := by
  classical
  let g : I.W → ℝ := fun w => ‖x w‖ ^ 2
  have key : ∀ (p : I.W → Prop) (y : T.Fam (subI I p)), (∀ w, y w = x w.1) → HasSum (Set.indicator {w | p w} g) (‖y‖ ^ 2) := fun p y hy => by
    refine hasSum_subtype_iff_indicator.1 ((fam_norm_sq y).congr_fun fun w => ?_)
    change g w.1 = ‖y w‖ ^ 2
    rw [hy w]
  choose y hy hya using fun k : Fin (k₀ + 1) => h1 k.1 (Nat.lt_succ_iff.1 k.2)
  obtain ⟨z, hz, hza⟩ := h2
  have h3 := (hasSum_sum (s := Finset.univ) fun k _ => key _ (y k) (hy k)).add (key _ z hz)
  have h4 : ‖x‖ ^ 2 ≤ ∑ k : Fin (k₀ + 1), ‖y k‖ ^ 2 + ‖z‖ ^ 2 := by
    refine hasSum_le (fun w => ?_) (fam_norm_sq x) h3
    have hg : 0 ≤ g w := sq_nonneg _
    by_cases hw : k₀ < Fintype.card (I.ι w)
    · have e1 : Set.indicator {w | k₀ < Fintype.card (I.ι w)} g w = g w := Set.indicator_of_mem (show w ∈ {w | k₀ < Fintype.card (I.ι w)} from hw) _
      rw [e1]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    · have hk : Fintype.card (I.ι w) < k₀ + 1 := by omega
      have e1 : Set.indicator {w' | Fintype.card (I.ι w') = (⟨Fintype.card (I.ι w), hk⟩ : Fin (k₀ + 1)).1} g w = g w := Set.indicator_of_mem (by rfl) _
      refine le_add_of_le_of_nonneg ?_ (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
      calc ‖x w‖ ^ 2 = _ := e1.symm
        _ ≤ _ := Finset.single_le_sum (f := fun k : Fin (k₀ + 1) => Set.indicator {w' | Fintype.card (I.ι w') = k.1} g w) (fun k _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (Finset.mem_univ _)
  have h5 : ∑ k : Fin (k₀ + 1), ‖y k‖ ^ 2 ≤ (k₀ + 1) * a ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (a ^ 2) fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hya k) 2).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h6 := pow_le_pow_left₀ (norm_nonneg _) hza 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h7 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have h8 : 0 ≤ a ^ 2 := sq_nonneg a
  have h9 : ((k₀ : ℝ) + 2) * a ^ 2 ≤ (k₀ + 2) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) h8
  rw [mul_pow]
  linarith

end

end IsingCompleteness.Fin6
