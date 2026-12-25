-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsVS

/-!
# Functions of the configuration along the motion
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators
open Set Filter

section
variable {P : CalcParam} {f g : ∀ n, (Fin n → Pt) → ℝ}

theorem FB.cb {K : ℕ → ℝ} {S r : ℝ} (h : FB P K S r f) (n : ℕ) : CB (f n) (RS P n) := ⟨h.smooth n, fun N => ⟨K N, fun l hl => h.bound N n l hl⟩⟩

/-- Constants for finitely many numbers of points. -/
theorem unifN (p : ∀ n : ℕ, (Fin n → Pt) → ℝ → Prop) (hmono : ∀ n l C C', C ≤ C' → p n l C → p n l C') (h : ∀ n, ∃ C : ℝ, ∀ l ∈ RS P n, p n l C) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ l ∈ RS P n, p n l C := by
  choose C hC using h
  obtain ⟨B, hB⟩ := (Set.finite_range fun n : Fin (nmax P + 1) => C n).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun n l hl => ?_⟩
  have hn : n < nmax P + 1 := Nat.lt_succ_of_le (rs_card' hl)
  have h1 : C n ≤ B := hB ⟨⟨n, hn⟩, rfl⟩
  exact hmono n l _ _ (h1.trans (le_max_left _ _)) (hC n l hl)

/-- A function with bounded derivatives for every number of points has uniform constants. -/
theorem fv_of {S r : ℝ} (hr : P.ε₀ < r) (perm : ∀ n (π : Equiv.Perm (Fin n)) l, f n (l ∘ π) = f n l) (cb : ∀ n, CB (f n) (RS P n)) (supp : ∀ n, ∀ l ∈ RS P n, f n l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ S)
    (merge : ∀ n n' (π : Fin n → Fin n') l l', Function.Surjective π → MergedPts π l l' → l ∈ RS P n → (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ r) → f n l = f n' l') : FV P f := by
  have h1 : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ l ∈ RS P n, ‖iteratedFDeriv ℝ N (f n) l‖ ≤ C := fun N =>
    unifN (P := P) (fun n l C => ‖iteratedFDeriv ℝ N (f n) l‖ ≤ C) (fun _ _ _ _ h h' => h'.trans h) fun n => (cb n).2 N
  choose K hK0 hK using h1
  exact ⟨K, S, r, hr, hK0, perm, fun n => (cb n).1, fun N n l hl => hK N n l hl, supp, merge⟩

/-- The derivative along the motion. -/
theorem FV.der (h : FV P f) : FV P fun n => Vel.der (f n) := by
  obtain ⟨K, S, r, h1, h4⟩ := h
  refine fv_of (S := S) (r := (P.ε₀ + r) / 2) (by linarith) (fun n π l => ?_) (fun n => (moved_facts (h4.cb n) (h4.supp n)).1) (fun n l hl h0 c => der_supp (h4.supp n) hl h0 c) fun n n' π l l' hπ hm hl hdd => ?_
  · refine der_congr (Eventually.of_forall fun r => ?_)
    rw [adv_perm]
    exact h4.perm n π _
  · refine der_congr ?_
    have h5 : ∀ᶠ r' : ℝ in nhds 0, ∀ c c', π c = π c' → ‖(Vel.adv r' l c).2.2 - (Vel.adv r' l c').2.2‖ < r := by
      refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
      by_cases hc : π c = π c'
      · filter_upwards [(adv_near hl).1 ((hdd c c' hc).trans_lt (by linarith : (P.ε₀ + r) / 2 < r))] with r' hr' _ using hr'
      · exact Eventually.of_forall fun _ h => absurd h hc
    filter_upwards [h5] with r' hr'
    exact h4.merge n n' π _ _ hπ (merged_adv hπ (rs_sub_os hl) hm r') (adv_mem_iff.2 hl) fun c c' hc => (hr' c c' hc).le

/-- The first Taylor polynomial along the motion. -/
theorem FV.taylor (h : FV P f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ l ∈ RS P n, ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → |f n (Vel.adv h l) - f n l - h * Vel.der (f n) l| ≤ C * h ^ 2 := by
  obtain ⟨K, S, r, h1, h4⟩ := h
  refine unifN (P := P) (fun n l C => ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → |f n (Vel.adv h l) - f n l - h * Vel.der (f n) l| ≤ C * h ^ 2)
    (fun _ _ _ _ hC h' h h0 hh => (h' h h0 hh).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg h))) fun n => ?_
  obtain ⟨C, -, hC⟩ := (moved_facts (h4.cb n) (h4.supp n)).2.2.1
  exact ⟨C, fun l hl h h0 hh => hC h h0 hh l hl⟩

theorem moved_supp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f : (Fin n → Pt) → E} {S : ℝ} (hS : ∀ l ∈ RS P n, f l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ S) {l : Fin n → Pt} (hl : l ∈ RS P n)
    (h : ∃ c, 2 * (|S| + 2) < ‖(l c).2.2‖) {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1 / 2) : f (adv r l) = 0 ∧ f l = 0 ∧ der f l = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 := le_abs_self S
  have h2 := abs_nonneg S
  refine ⟨?_, ?_, ?_⟩
  · by_contra h3
    have h5 := hS _ (adv_mem_iff.2 hl) h3 c
    have h6 := adv_norm_ge hl c (h := r) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h7 : 1 / 2 * ‖(l c).2.2‖ ≤ (1 - r) * ‖(l c).2.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  · by_contra h3
    linarith [hS l hl h3 c]
  · by_contra h3
    linarith [der_supp hS hl h3 c]

/-- `f` does not decrease along the motion. -/
structure Obs (P : CalcParam) (f : ∀ n, (Fin n → Pt) → ℝ) : Prop where
  fv : FV P f
  mono : ∀ n, ∀ l ∈ RS P n, 0 ≤ der (f n) l

/-- There are cutoffs that are one on large sets. -/
def CutOK (P : CalcParam) : Prop := ∀ K₁ : ℝ, ∃ χ : ∀ n, (Fin n → Pt) → ℝ, FV P χ ∧ (∀ n, ∀ l ∈ RS P n, 0 ≤ χ n l) ∧ ∀ n, ∀ l ∈ RS P n, (∀ c, ‖(l c).2.2‖ ≤ K₁) → 1 ≤ χ n l

end

end IsingCompleteness.Vel
