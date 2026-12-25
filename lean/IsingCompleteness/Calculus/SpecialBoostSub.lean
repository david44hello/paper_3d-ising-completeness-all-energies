-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialFam

/-!
# The symbol `1 - ξ`

If `ξ` is the function of a flat diagonal symbol, then so is `1 - ξ`.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Spc
open scoped BigOperators Topology
open MeasureTheory Filter

section sub
variable {P : CalcParam} {I J : Idx}

theorem movePts_zero (L : ℝ) {n : ℕ} (l : Fin n → Pt) : movePts L l 0 = l := by
  funext c; simp [movePts]

theorem movePts_smooth (L : ℝ) {n : ℕ} (l : Fin n → Pt) : ContDiff ℝ (⊤ : ℕ∞) (movePts L l) := by
  unfold movePts
  refine contDiff_pi.2 fun c => ?_
  fun_prop

theorem room_open {m Y r : ℝ} {n : ℕ} : IsOpen {l : Fin n → Pt | Room m Y r l} := by
  have e : {l : Fin n → Pt | Room m Y r l} = (⋂ c, ({l | (1 - r) * m < (l c).1} ∩ {l | ‖(l c).2.1‖ < (1 + r) * (l c).1})) ∩ {l | ∑ c, (l c).1 < (1 + r) * Y} := by
    ext l; simp [Room]
  rw [e]
  refine (isOpen_iInter_of_finite fun c => ?_).inter (isOpen_lt (by fun_prop) (by fun_prop))
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem symDeriv_sub_le (L : ℝ) (N : ℕ) {n : ℕ} {F G : (Fin n → Pt) → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l}) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G {l | Room P.m P.Y (1 / 6) l}) {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) :
    symDeriv L N (fun l => F l - G l) l ≤ symDeriv L N F l + symDeriv L N G l := by
  have h : ∀ {F : (Fin n → Pt) → ℂ}, ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l} → ContDiffAt ℝ N (fun u => F (movePts L l u)) 0 := fun {F} hF => by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) F (movePts L l 0) := by rw [movePts_zero]; exact hF.contDiffAt (room_open.mem_nhds hl)
    exact (h1.comp (0 : Fin n → Pt) (movePts_smooth L l).contDiffAt).of_le (by exact_mod_cast le_top)
  unfold symDeriv
  have e : iteratedFDeriv ℝ N ((fun u => F (movePts L l u)) - (fun u => G (movePts L l u))) 0 = iteratedFDeriv ℝ N (fun u => F (movePts L l u)) 0 - iteratedFDeriv ℝ N (fun u => G (movePts L l u)) 0 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := N) (x := 0) (h hF) (h hG)
  change ‖iteratedFDeriv ℝ N ((fun u => F (movePts L l u)) - (fun u => G (movePts L l u))) 0‖ ≤ _
  rw [e]
  exact norm_sub_le _ _

/-- Differences of symbols. -/
theorem isSym_sub {K K' : ℕ → ℝ} {L : ℝ} {Ψ Φ : Sym I J} (h : IsSym P K L 1 Ψ) (h' : IsSym P K' L 1 Φ) : IsSym P (fun N => K N + K' N) L 1 (fun w z n o t l => Ψ w z n o t l - Φ w z n o t l) where
  scale_pos := h.scale_pos
  amp := zero_le_one
  perm w z n π o t l := by rw [h.perm, h'.perm]
  smooth w z n o t := (h.smooth w z n o t).sub (h'.smooth w z n o t)
  row N w n o l hl s := by
    calc _ ≤ ∑ z ∈ s, ∑ t, (symDeriv L N (Ψ w z n o t) l + symDeriv L N (Φ w z n o t) l) := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => symDeriv_sub_le L N (h.smooth _ _ _ _ _) (h'.smooth _ _ _ _ _) hl
      _ = ∑ z ∈ s, ∑ t, symDeriv L N (Ψ w z n o t) l + ∑ z ∈ s, ∑ t, symDeriv L N (Φ w z n o t) l := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add (h.row N w n o l hl s) (h'.row N w n o l hl s)).trans (le_of_eq (by ring))
  col N z n t l hl s := by
    calc _ ≤ ∑ w ∈ s, ∑ o, (symDeriv L N (Ψ w z n o t) l + symDeriv L N (Φ w z n o t) l) := Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => symDeriv_sub_le L N (h.smooth _ _ _ _ _) (h'.smooth _ _ _ _ _) hl
      _ = ∑ w ∈ s, ∑ o, symDeriv L N (Ψ w z n o t) l + ∑ w ∈ s, ∑ o, symDeriv L N (Φ w z n o t) l := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add (h.col N z n t l hl s) (h'.col N z n t l hl s)).trans (le_of_eq (by ring))
  merge w z n n' π o t l l' h1 h2 h3 h4 := by rw [h.merge w z n n' π o t l l' h1 h2 h3 h4, h'.merge w z n n' π o t l l' h1 h2 h3 h4]
  occupied w z n o t l hne := by
    by_cases h1 : Ψ w z n o t l = 0
    · refine h'.occupied w z n o t l fun h2 => hne ?_
      rw [h1, h2, sub_zero]
    · exact h.occupied w z n o t l h1
  sep w z n o t l hl hne := by
    by_cases h1 : Ψ w z n o t l = 0
    · refine h'.sep w z n o t l hl fun h2 => hne ?_
      rw [h1, h2, sub_zero]
    · exact h.sep w z n o t l hl h1

theorem flat_sub {K K' : ℕ → ℝ} {L : ℝ} {Ψ Φ : Sym I J} (hΨ : IsSym P K L 1 Ψ) (hΦ : IsSym P K' L 1 Φ) (h : Flat P K L 1 Ψ) (h' : Flat P K' L 1 Φ) : Flat P (fun N => K N + K' N) L 1 (fun w z n o t l => Ψ w z n o t l - Φ w z n o t l) := by
  refine ⟨fun N w n o l hl s => ?_, fun N z n t l hl s => ?_⟩
  · calc _ ≤ ∑ z ∈ s, ∑ t, (symDeriv L N (Ψ w z n o t) l + symDeriv L N (Φ w z n o t) l) := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => symDeriv_sub_le L N (hΨ.smooth _ _ _ _ _) (hΦ.smooth _ _ _ _ _) hl
      _ = ∑ z ∈ s, ∑ t, symDeriv L N (Ψ w z n o t) l + ∑ z ∈ s, ∑ t, symDeriv L N (Φ w z n o t) l := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add (h.1 N w n o l hl s) (h'.1 N w n o l hl s)).trans (le_of_eq (by ring))
  · calc _ ≤ ∑ w ∈ s, ∑ o, (symDeriv L N (Ψ w z n o t) l + symDeriv L N (Φ w z n o t) l) := Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => symDeriv_sub_le L N (hΨ.smooth _ _ _ _ _) (hΦ.smooth _ _ _ _ _) hl
      _ = ∑ w ∈ s, ∑ o, symDeriv L N (Ψ w z n o t) l + ∑ w ∈ s, ∑ o, symDeriv L N (Φ w z n o t) l := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add (h.2 N z n t l hl s) (h'.2 N z n t l hl s)).trans (le_of_eq (by ring))

/-- The symbol of the identity is flat. -/
theorem oneSym_flat (P : CalcParam) (L : ℝ) (I : Idx) : Flat P (fun _ => 1) L 1 (oneSym I) := by
  have h := oneSym_isSym (I := I) P (le_refl (1 : ℝ))
  have e : ∀ (N : ℕ) (w z : I.W) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.ι z) (l : Fin n → Pt), symDeriv L N (oneSym I w z n o t) l = symDeriv 1 N (oneSym I w z n o t) l := fun N w z n o t l => by
    obtain ⟨a, h1, -⟩ := oneSym_const w z n o t
    rw [h1, symDeriv_const, symDeriv_const]
  refine ⟨fun N w n o l hl s => ?_, fun N z n t l hl s => ?_⟩
  · simp only [e]
    exact (h.row N w n o l hl s).trans (le_of_eq (by rw [Real.one_rpow, mul_one]))
  · simp only [e]
    exact (h.col N z n t l hl s).trans (le_of_eq (by rw [Real.one_rpow, mul_one]))

theorem diag_one_sub (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) : (Sym.diag fun w n o l => 1 - ξ w n o l : Sym I I) = fun w z n o t l => oneSym I w z n o t l - Sym.diag ξ w z n o t l := by
  classical
  funext w z n o t l
  by_cases h : w = z
  · subst h
    rw [oneSym, diag_self, diag_self, diag_self]
    split_ifs
    · rfl
    · rw [sub_zero]
  · rw [oneSym, diag_ne _ h, diag_ne _ h, diag_ne _ h, sub_zero]

/-- **The symbol `1 - ξ`.** -/
theorem one_sub_sym {K : ℕ → ℝ} {L : ℝ} (hL : 1 ≤ L) {ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} (h : IsSym P K L 1 (Sym.diag ξ)) (h' : Flat P K L 1 (Sym.diag ξ)) :
    IsSym P (fun N => 1 + K N) L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) ∧ Flat P (fun N => 1 + K N) L 1 (Sym.diag fun w n o l => 1 - ξ w n o l) := by
  rw [diag_one_sub]
  exact ⟨isSym_sub (oneSym_isSym P hL) h, flat_sub (oneSym_isSym P hL) h (oneSym_flat P L I) h'⟩

end sub

end IsingCompleteness.Bst
