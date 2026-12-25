-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsOp

/-!
# A Cauchy-Schwarz inequality for symbols

If the entries of `Λ` are at most the function `p` of the configuration, then `|⟨w, Op(Λ) u⟩|` is at most a multiple of `⟨u, Op(p) u⟩ + ⟨w, Op(p) w⟩`, up to `t^{-δ/2}` (`opt_cs`). The proof is the positivity of the block matrix
`[[N p, Λ*], [Λ, N p]]` on the family with two components.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-- A matrix with a dominating diagonal is positive. -/
theorem dom_nonneg {β : Type*} [DecidableEq β] (Z : Finset β) (M : β → β → ℂ) (a : β → ℂ) (h : ∀ i ∈ Z, ∑ j ∈ Z.erase i, (‖M i j‖ + ‖M j i‖) ≤ 2 * (M i i).re) :
    0 ≤ (∑ j ∈ Z, ∑ i ∈ Z, star (a j) * M i j * a i).re := by
  have h1 : ∀ j ∈ Z, (∑ i ∈ Z, star (a j) * M i j * a i).re ≥ (M j j).re * ‖a j‖ ^ 2 - ∑ i ∈ Z.erase j, ‖M i j‖ * ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) := fun j hj => by
    rw [← Finset.add_sum_erase Z _ hj, Complex.add_re]
    have h2 : (star (a j) * M j j * a j).re = (M j j).re * ‖a j‖ ^ 2 := by
      have : star (a j) * M j j * a j = M j j * ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
        have h3 : star (a j) * a j = ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [← h3]
        ring
      rw [this, Complex.re_mul_ofReal]
    have h4 : |(∑ i ∈ Z.erase j, star (a j) * M i j * a i).re| ≤ ∑ i ∈ Z.erase j, ‖M i j‖ * ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [norm_mul, norm_mul, norm_star]
      have h5 : ‖a j‖ * ‖a i‖ ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]
      calc _ = ‖M i j‖ * (‖a j‖ * ‖a i‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
    rw [h2]
    linarith [(abs_le.1 h4).1]
  have h6 : ∑ j ∈ Z, ∑ i ∈ Z.erase j, ‖M i j‖ * ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) = ∑ j ∈ Z, (∑ i ∈ Z.erase j, (‖M j i‖ + ‖M i j‖)) * (‖a j‖ ^ 2 / 2) := by
    have h7 : ∑ j ∈ Z, ∑ i ∈ Z.erase j, ‖M i j‖ * (‖a i‖ ^ 2 / 2) = ∑ j ∈ Z, ∑ i ∈ Z.erase j, ‖M j i‖ * (‖a j‖ ^ 2 / 2) := by
      refine Finset.sum_comm' fun x y => ?_
      simp only [Finset.mem_erase]
      tauto
    calc _ = ∑ j ∈ Z, ∑ i ∈ Z.erase j, ‖M i j‖ * (‖a i‖ ^ 2 / 2) + ∑ j ∈ Z, ∑ i ∈ Z.erase j, ‖M i j‖ * (‖a j‖ ^ 2 / 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [h7, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  rw [Complex.re_sum]
  calc (0 : ℝ) ≤ ∑ j ∈ Z, ((M j j).re * ‖a j‖ ^ 2 - (∑ i ∈ Z.erase j, (‖M j i‖ + ‖M i j‖)) * (‖a j‖ ^ 2 / 2)) :=
        Finset.sum_nonneg fun j hj => by nlinarith [h j hj, sq_nonneg ‖a j‖]
    _ = ∑ j ∈ Z, ((M j j).re * ‖a j‖ ^ 2 - ∑ i ∈ Z.erase j, ‖M i j‖ * ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h6]
    _ ≤ _ := Finset.sum_le_sum h1

/-- The family with the two components `ι` and `κ`. -/
def two (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] : Idx where
  W := Bool
  ι := fun b => match b with
    | false => ι
    | true => κ
  fin := fun b => match b with
    | false => (inferInstance : Fintype ι)
    | true => (inferInstance : Fintype κ)
  dec := fun b => match b with
    | false => (inferInstance : DecidableEq ι)
    | true => (inferInstance : DecidableEq κ)

section
variable {P : CalcParam} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The first component. -/
abbrev lft (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] : (two ι κ).W := false

/-- The second component. -/
abbrev rgt (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] : (two ι κ).W := true

instance : Fintype (two ι κ).W := inferInstanceAs (Fintype Bool)
instance : DecidableEq (two ι κ).W := inferInstanceAs (DecidableEq Bool)

/-- The block matrix `[[a p, Λ*], [Λ, a p]]`. -/
noncomputable def blk (a : ℂ) (p : ∀ n, (Fin n → Pt) → ℝ) (Λ : Sym (Idx.single ι) (Idx.single κ)) : Sym (two ι κ) (two ι κ) := fun w z => match w, z with
  | false, false => fun n o t l => a * dg ι p () () n o t l
  | false, true => fun n o t l => Λ () () n o t l
  | true, false => fun n o t l => Λ.adj () () n o t l
  | true, true => fun n o t l => a * dg κ p () () n o t l

theorem SB.rescale {I J : Idx} {K : ℕ → ℝ} {E r s A a : ℝ} {Λ : Sym I J} (ha : 0 ≤ a) (hA : 0 ≤ A) (h : SB P K E r s (a * A) Λ) : SB P (fun N => a * K N) E r s A Λ :=
  { h with amp := hA, pos := fun N => mul_nonneg ha (h.pos N), bound := fun N w z n o t l hl => (h.bound N w z n o t l hl).trans (le_of_eq (by ring)) }

theorem blk_sb {K : ℕ → ℝ} {E r s A : ℝ} {a : ℝ} (ha : 1 ≤ a) {p : ∀ n, (Fin n → Pt) → ℝ} {Λ : Sym (Idx.single ι) (Idx.single κ)} (h1 : SB P K E r s A (dg ι p)) (h2 : SB P K E r s A (dg κ p)) (h3 : SB P K E r s A Λ) :
    SB P (fun N => a * K N) E r s A (blk (a : ℂ) p Λ) := by
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hK : ∀ N, K N ≤ a * K N := fun N => le_mul_of_one_le_left (h1.pos N) ha
  have g1 := (h1.smul (a : ℂ))
  have g2 := (h2.smul (a : ℂ))
  rw [hn] at g1 g2
  have g1 := g1.rescale (by linarith) h1.amp
  have g2 := g2.rescale (by linarith) h1.amp
  have g3 := h3.mono hK le_rfl le_rfl le_rfl le_rfl
  have g4 := g3.adj
  refine { amp := h1.amp, pos := g1.pos, perm := ?_, smooth := ?_, bound := ?_, supp := ?_, merge := ?_, occupied := ?_, sep := ?_ }
  · rintro (_ | _) (_ | _) n π o t l
    · exact g1.perm () () n π o t l
    · exact g3.perm () () n π o t l
    · exact g4.perm () () n π o t l
    · exact g2.perm () () n π o t l
  · rintro (_ | _) (_ | _) n o t
    · exact g1.smooth () () n o t
    · exact g3.smooth () () n o t
    · exact g4.smooth () () n o t
    · exact g2.smooth () () n o t
  · rintro N (_ | _) (_ | _) n o t l hl
    · exact g1.bound N () () n o t l hl
    · exact g3.bound N () () n o t l hl
    · exact g4.bound N () () n o t l hl
    · exact g2.bound N () () n o t l hl
  · rintro (_ | _) (_ | _) n o t l hl
    · exact g1.supp () () n o t l hl
    · exact g3.supp () () n o t l hl
    · exact g4.supp () () n o t l hl
    · exact g2.supp () () n o t l hl
  · rintro (_ | _) (_ | _) n n' π o t l l' hπ hm hl hd
    · exact g1.merge () () n n' π o t l l' hπ hm hl hd
    · exact g3.merge () () n n' π o t l l' hπ hm hl hd
    · exact g4.merge () () n n' π o t l l' hπ hm hl hd
    · exact g2.merge () () n n' π o t l l' hπ hm hl hd
  · rintro (_ | _) (_ | _) n o t l
    · exact g1.occupied () () n o t l
    · exact g3.occupied () () n o t l
    · exact g4.occupied () () n o t l
    · exact g2.occupied () () n o t l
  · rintro (_ | _) (_ | _) n o t l hl
    · exact g1.sep () () n o t l hl
    · exact g3.sep () () n o t l hl
    · exact g4.sep () () n o t l hl
    · exact g2.sep () () n o t l hl

/-- The number of labels. -/
noncomputable def labels (P : CalcParam) (ι : Type) [Fintype ι] : ℝ := ((Fintype.card ι : ℝ) + 1) ^ nmax P

theorem labels_one (P : CalcParam) (ι : Type) [Fintype ι] : 1 ≤ labels P ι := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])

theorem card_labels {n : ℕ} (hn : n ≤ nmax P) : (Fintype.card (Fin n → ι) : ℝ) ≤ labels P ι := by
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  calc (Fintype.card ι : ℝ) ^ n ≤ ((Fintype.card ι : ℝ) + 1) ^ n := by gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) hn

/-- Functions with nonnegative values give nonnegative symbols. -/
theorem dg_nonneg {f : ∀ n, (Fin n → Pt) → ℝ} (h : ∀ n, ∀ l ∈ RS P n, 0 ≤ f n l) : (dg ι f).Nonneg P := by
  classical
  intro n l hl X a
  have key := dom_nonneg (X.sigma fun w => (Finset.univ : Finset (Fin n → (Idx.single ι).ι w))) (fun x z => dg ι f x.1 z.1 n x.2 z.2 l) (fun x => a x.1 x.2) fun i _ => ?_
  · simpa only [Finset.sum_sigma] using key
  · obtain ⟨w, o⟩ := i
    rw [Finset.sum_eq_zero fun j hj => ?_]
    · have h1 := dg_apply (f := f) w w n o o l
      simp only [h1]
      split_ifs
      · rw [Complex.ofReal_re]
        linarith [h n l hl]
      · simp
    · obtain ⟨z, t⟩ := j
      have h2 : ¬ @Eq (Fin n → ι) o t := fun h3 => (Finset.mem_erase.1 hj).1 (by
        have h4 : z = w := rfl
        subst h4
        exact congrArg _ (Eq.symm h3))
      have h5 := dg_apply (f := f) w z n o t l
      have h6 := dg_apply (f := f) z w n t o l
      simp only [h5, h6]
      rw [if_neg (fun h => h2 h.1), if_neg (fun h => h2 h.1.symm)]
      simp

/-- A block matrix with a dominating diagonal is positive. -/
theorem block_dom {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] {p D : ℝ} (hp : 0 ≤ p) (G : β → Prop) (G' : γ → Prop) [DecidablePred G] [DecidablePred G'] (L : β → γ → ℂ) (hL : ∀ o t, ‖L o t‖ ≤ p)
    (h0 : ∀ o t, L o t ≠ 0 → G o ∧ G' t) (hβ : (Fintype.card β : ℝ) ≤ D) (hγ : (Fintype.card γ : ℝ) ≤ D) (x : β → ℂ) (y : γ → ℂ) :
    0 ≤ ((∑ t, ∑ o, star (x t) * (if o = t ∧ G o then ((D * p : ℝ) : ℂ) else 0) * x o + ∑ t, ∑ o, star (x t) * star (L t o) * y o) +
      (∑ t, ∑ o, star (y t) * L o t * x o + ∑ t, ∑ o, star (y t) * (if o = t ∧ G' o then ((D * p : ℝ) : ℂ) else 0) * y o)).re := by
  have hsq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have d1 : ∑ t, ∑ o, star (x t) * (if o = t ∧ G o then ((D * p : ℝ) : ℂ) else 0) * x o = ((D * p * ∑ o, (if G o then ‖x o‖ ^ 2 else 0) : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t (fun o _ ho => by rw [if_neg fun h => ho h.1]; ring) fun h => absurd (Finset.mem_univ t) h]
    by_cases hG : G t
    · rw [if_pos ⟨rfl, hG⟩, if_pos hG, mul_comm (star (x t)), mul_assoc, hsq]
      push_cast
      ring
    · rw [if_neg fun h => hG h.2, if_neg hG]
      simp
  have d2 : ∑ t, ∑ o, star (y t) * (if o = t ∧ G' o then ((D * p : ℝ) : ℂ) else 0) * y o = ((D * p * ∑ o, (if G' o then ‖y o‖ ^ 2 else 0) : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t (fun o _ ho => by rw [if_neg fun h => ho h.1]; ring) fun h => absurd (Finset.mem_univ t) h]
    by_cases hG : G' t
    · rw [if_pos ⟨rfl, hG⟩, if_pos hG, mul_comm (star (y t)), mul_assoc, hsq]
      push_cast
      ring
    · rw [if_neg fun h => hG h.2, if_neg hG]
      simp
  set X := ∑ o, (if G o then ‖x o‖ ^ 2 else 0) with hX
  set Y := ∑ o, (if G' o then ‖y o‖ ^ 2 else 0) with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun o _ => by split_ifs <;> positivity
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun o _ => by split_ifs <;> positivity
  have hent : ∀ o t, ‖L o t‖ * (‖x o‖ * ‖y t‖) ≤ p / 2 * ((if G o then ‖x o‖ ^ 2 else 0) + (if G' t then ‖y t‖ ^ 2 else 0)) := fun o t => by
    by_cases h : L o t = 0
    · rw [h, norm_zero, zero_mul]
      refine mul_nonneg (by linarith) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
    · obtain ⟨h1, h2⟩ := h0 o t h
      rw [if_pos h1, if_pos h2]
      have h3 : ‖x o‖ * ‖y t‖ ≤ (‖x o‖ ^ 2 + ‖y t‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖x o‖ - ‖y t‖)]
      calc _ ≤ p * ((‖x o‖ ^ 2 + ‖y t‖ ^ 2) / 2) := mul_le_mul (hL o t) h3 (by positivity) hp
        _ = _ := by ring
  have hsum : ∑ t, ∑ o, ‖L o t‖ * (‖x o‖ * ‖y t‖) ≤ p / 2 * (D * X + D * Y) := by
    calc _ ≤ ∑ t : γ, ∑ o : β, p / 2 * ((if G o then ‖x o‖ ^ 2 else 0) + (if G' t then ‖y t‖ ^ 2 else 0)) := Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun o _ => hent o t
      _ = p / 2 * ((Fintype.card γ : ℝ) * X + (Fintype.card β : ℝ) * Y) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          rw [← hX, ← hY]
      _ ≤ _ := by gcongr
  have c1 : |(∑ t, ∑ o, star (x t) * star (L t o) * y o).re| ≤ p / 2 * (D * X + D * Y) := by
    refine (Complex.abs_re_le_norm _).trans (((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => norm_sum_le _ _)).trans ?_)
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hsum
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun o _ => ?_
    rw [norm_mul, norm_mul, norm_star, norm_star]
    ring
  have c2 : |(∑ t, ∑ o, star (y t) * L o t * x o).re| ≤ p / 2 * (D * X + D * Y) := by
    refine (Complex.abs_re_le_norm _).trans (((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => norm_sum_le _ _)).trans ?_)
    refine le_trans (le_of_eq ?_) hsum
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun o _ => ?_
    rw [norm_mul, norm_mul, norm_star]
    ring
  rw [d1, d2, Complex.add_re, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have c3 := (abs_le.1 c1).1
  have c4 := (abs_le.1 c2).1
  nlinarith

theorem bool_sum (X : Finset Bool) (g : Bool → ℂ) [Decidable (false ∈ X)] [Decidable (true ∈ X)] : ∑ w ∈ X, g w = (if false ∈ X then g false else 0) + (if true ∈ X then g true else 0) := by
  classical
  have h1 : ∑ w ∈ X, g w = ∑ w : Bool, if w ∈ X then g w else 0 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fintype.sum_bool, add_comm]
  congr 1 <;> · split_ifs <;> rfl

/-- The block matrix is positive. -/
theorem blk_nonneg {K : ℕ → ℝ} {E r s A : ℝ} {p : ∀ n, (Fin n → Pt) → ℝ} {Λ : Sym (Idx.single ι) (Idx.single κ)} (h : SB P K E r s A Λ) (hp : ∀ n, ∀ l ∈ RS P n, 0 ≤ p n l)
    (hΛ : ∀ n o t, ∀ l ∈ RS P n, ‖Λ () () n o t l‖ ≤ p n l) : (blk ((labels P ι + labels P κ : ℝ) : ℂ) p Λ).Nonneg P := by
  classical
  intro n l hl X a
  set D := labels P ι + labels P κ with hD
  have hD1 : 1 ≤ labels P ι := labels_one P ι
  have hD2 : 1 ≤ labels P κ := labels_one P κ
  have hcι : (Fintype.card (Fin n → ι) : ℝ) ≤ D := (card_labels (rs_card' hl)).trans (by linarith)
  have hcκ : (Fintype.card (Fin n → κ) : ℝ) ≤ D := (card_labels (rs_card' hl)).trans (by linarith)
  let x : (Fin n → ι) → ℂ := fun o => if (false : Bool) ∈ X then a false o else 0
  let y : (Fin n → κ) → ℂ := fun o => if (true : Bool) ∈ X then a true o else 0
  have key := block_dom (hp n l hl) (fun o : Fin n → ι => Function.Surjective o) (fun t : Fin n → κ => Function.Surjective t) (fun o t => Λ () () n o t l) (fun o t => hΛ n o t l hl)
    (fun o t h0 => h.occupied () () n o t l h0) hcι hcκ x y
  have e1 : ∀ o t : Fin n → ι, blk (D : ℂ) p Λ false false n o t l = if o = t ∧ Function.Surjective o then ((D * p n l : ℝ) : ℂ) else 0 := fun o t => by
    have h1 := dg_apply (f := p) () () n (o : Fin n → ι) (t : Fin n → ι) l
    change (D : ℂ) * dg ι p () () n o t l = _
    rw [h1]
    by_cases h2 : o = t ∧ Function.Surjective o
    · rw [if_pos h2, if_pos h2]; push_cast; ring
    · rw [if_neg h2, if_neg h2, mul_zero]
  have e2 : ∀ o t : Fin n → κ, blk (D : ℂ) p Λ true true n o t l = if o = t ∧ Function.Surjective o then ((D * p n l : ℝ) : ℂ) else 0 := fun o t => by
    have h1 := dg_apply (f := p) () () n (o : Fin n → κ) (t : Fin n → κ) l
    change (D : ℂ) * dg κ p () () n o t l = _
    rw [h1]
    by_cases h2 : o = t ∧ Function.Surjective o
    · rw [if_pos h2, if_pos h2]; push_cast; ring
    · rw [if_neg h2, if_neg h2, mul_zero]
  have hbool : ∀ g : (two ι κ).W → ℂ, ∑ w ∈ X, g w = (if (false : Bool) ∈ X then g false else 0) + (if (true : Bool) ∈ X then g true else 0) := fun g => bool_sum X g
  refine le_of_le_of_eq key (congrArg Complex.re ?_)
  symm
  have f1 : ∀ z : (two ι κ).W, (∑ t : Fin n → (two ι κ).ι z, ∑ w ∈ X, ∑ o : Fin n → (two ι κ).ι w, star (a z t) * blk (D : ℂ) p Λ w z n o t l * a w o) =
      ∑ t : Fin n → (two ι κ).ι z, (∑ o : Fin n → ι, star (a z t) * blk (D : ℂ) p Λ false z n o t l * x o + ∑ o : Fin n → κ, star (a z t) * blk (D : ℂ) p Λ true z n o t l * y o) := fun z => by
    refine Finset.sum_congr rfl fun t _ => ?_
    refine (hbool fun w => ∑ o : Fin n → (two ι κ).ι w, star (a z t) * blk (D : ℂ) p Λ w z n o t l * a w o).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h1 : (false : Bool) ∈ X
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun o _ => ?_
        simp only [x, if_pos h1]
      · rw [if_neg h1]
        simp only [x, if_neg h1, mul_zero]
        exact Finset.sum_const_zero.symm
    · by_cases h1 : (true : Bool) ∈ X
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun o _ => ?_
        simp only [y, if_pos h1]
      · rw [if_neg h1]
        simp only [y, if_neg h1, mul_zero]
        exact Finset.sum_const_zero.symm
  refine (hbool fun z => ∑ t : Fin n → (two ι κ).ι z, ∑ w ∈ X, ∑ o : Fin n → (two ι κ).ι w, star (a z t) * blk (D : ℂ) p Λ w z n o t l * a w o).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h1 : (false : Bool) ∈ X
    · rw [if_pos h1]
      refine (f1 false).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => congrArg₂ (· + ·) (Finset.sum_congr rfl fun o _ => ?_) (Finset.sum_congr rfl fun o _ => ?_)
      · have := e1 o t
        simp only [x, if_pos h1]
        rw [this]
      · simp only [x, if_pos h1]
        rfl
    · rw [if_neg h1]
      simp only [x, if_neg h1, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · by_cases h1 : (true : Bool) ∈ X
    · rw [if_pos h1]
      refine (f1 true).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => congrArg₂ (· + ·) (Finset.sum_congr rfl fun o _ => ?_) (Finset.sum_congr rfl fun o _ => ?_)
      · simp only [y, if_pos h1]
        rfl
      · have := e2 o t
        simp only [y, if_pos h1]
        rw [this]
    · rw [if_neg h1]
      simp only [y, if_neg h1, star_zero, zero_mul, Finset.sum_const_zero, add_zero]

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Two vectors as one family. -/
noncomputable def pair (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)) : T.Fam (two ι κ) := T.famSingle (two ι κ) (lft ι κ) (val1 u) + T.famSingle (two ι κ) (rgt ι κ) (val1 w)

theorem pair_false (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)) : pair u w (lft ι κ) = val1 u := by
  have h1 := famSingle_self (T := T) (two ι κ) (lft ι κ) (val1 u)
  have h2 := famSingle_ne (T := T) (two ι κ) (rgt ι κ) (val1 w) (lft ι κ) (by simp)
  change T.famSingle (two ι κ) (lft ι κ) (val1 u) (lft ι κ) + T.famSingle (two ι κ) (rgt ι κ) (val1 w) (lft ι κ) = _
  rw [h1, h2, add_zero]
  rfl

theorem pair_true (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)) : pair u w (rgt ι κ) = val1 w := by
  have h1 := famSingle_self (T := T) (two ι κ) (rgt ι κ) (val1 w)
  have h2 := famSingle_ne (T := T) (two ι κ) (lft ι κ) (val1 u) (rgt ι κ) (by simp)
  change T.famSingle (two ι κ) (lft ι κ) (val1 u) (rgt ι κ) + T.famSingle (two ι κ) (rgt ι κ) (val1 w) (rgt ι κ) = _
  rw [h1, h2, zero_add]
  rfl

theorem two_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E] (f : (two ι κ).W → E) : ∑' w, f w = f (lft ι κ) + f (rgt ι κ) := by
  rw [tsum_fintype]
  exact (Fintype.sum_bool f).trans (add_comm _ _)

theorem pair_state {c t Y' q q' : ℝ} {u : T.Fam (Idx.single ι)} {w : T.Fam (Idx.single κ)} (hu : IsState Em c t Y' q (wide P t _) u) (hw : IsState Em c t Y' q' (wide P t _) w) :
    IsState Em c t Y' (q + q') (wide P t (two ι κ)) (pair u w) := by
  obtain ⟨x, hx, hx'⟩ := hu.energy
  obtain ⟨y, hy, hy'⟩ := hw.energy
  have hq := hu.q_nonneg
  have hq' := hw.q_nonneg
  have h1 : ∀ (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)), ‖pair u w‖ ≤ ‖u‖ + ‖w‖ := fun u w => by
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    exact le_of_eq (congrArg₂ (· + ·) (norm_val1 u) (norm_val1 w))
  refine ⟨?_, ⟨pair x y, ?_, ?_⟩, (h1 u w).trans (add_le_add hu.norm hw.norm), Summable.of_finite, ?_⟩
  · have g1 : T.Occupied (pair u w (lft ι κ)) := by rw [pair_false]; exact hu.occupied (one ι)
    have g2 : T.Occupied (pair u w (rgt ι κ)) := by rw [pair_true]; exact hw.occupied (one κ)
    rintro (_ | _)
    · exact g1
    · exact g2
  · have g1 : EnergiesIn (T.stepH ((two ι κ).ι (lft ι κ))) (Iic Y') (pair x y (lft ι κ)) := by rw [pair_false]; exact hx (one ι)
    have g2 : EnergiesIn (T.stepH ((two ι κ).ι (rgt ι κ))) (Iic Y') (pair x y (rgt ι κ)) := by rw [pair_true]; exact hy (one κ)
    rintro (_ | _)
    · exact g1
    · exact g2
  · have h2 : pair u w - pair x y = pair (u - x) (w - y) := by
      simp only [pair]
      have h3 : T.famSingle (two ι κ) (lft ι κ) (val1 (u - x)) = T.famSingle (two ι κ) (lft ι κ) (val1 u) - T.famSingle (two ι κ) (lft ι κ) (val1 x) := map_sub (T.famSingle (two ι κ) (lft ι κ)) (val1 u) (val1 x)
      have h4 : T.famSingle (two ι κ) (rgt ι κ) (val1 (w - y)) = T.famSingle (two ι κ) (rgt ι κ) (val1 w) - T.famSingle (two ι κ) (rgt ι κ) (val1 y) := map_sub (T.famSingle (two ι κ) (rgt ι κ)) (val1 w) (val1 y)
      rw [h3, h4]
      abel
    rw [h2]
    refine (h1 _ _).trans ((add_le_add hx' hy').trans (le_of_eq (by ring)))
  · have h5 : tailSq Em (wide P t (two ι κ)) (pair u w) = tailSq Em (wide P t _) u + tailSq Em (wide P t _) w := by
      rw [tailSq_single, tailSq_single]
      refine (two_tsum _).trans ?_
      rw [pair_false, pair_true]
      rfl
    rw [h5]
    refine (add_le_add hu.tail hw.tail).trans ?_
    have h6 := (Real.exp_pos (-(c * t ^ (1 / 20 : ℝ)))).le
    nlinarith [mul_nonneg hq hq', mul_nonneg h6 h6]

/-- **The Cauchy-Schwarz inequality for symbols.** -/
theorem opt_cs (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (K : ℕ → ℝ) (E c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (A : ℝ) (p : ∀ n, (Fin n → Pt) → ℝ) (Λ : Sym (Idx.single ι) (Idx.single κ))
    (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)) (Y' q q' : ℝ), SB P K E P.ε₀ P.ε₂ A (dg ι p) → SB P K E P.ε₀ P.ε₂ A (dg κ p) → SB P K E P.ε₀ P.ε₂ A Λ → (∀ n, ∀ l ∈ RS P n, 0 ≤ p n l) →
      (∀ n o t, ∀ l ∈ RS P n, ‖Λ () () n o t l‖ ≤ p n l) → Y' ≤ P.Y → IsState Em c t Y' q (wide P t _) u → IsState Em c t Y' q' (wide P t _) w →
        |(⟪w, opt 𝒞 t Λ u⟫_ℂ).re| ≤ (labels P ι + labels P κ) * ((⟪u, opt 𝒞 t (dg ι p) u⟫_ℂ).re + (⟪w, opt 𝒞 t (dg κ p) w⟫_ℂ).re) + C * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) := by
  set D := labels P ι + labels P κ with hD
  have hD1 : 1 ≤ D := by linarith [labels_one P ι, labels_one P κ]
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := two ι κ) (J := two ι κ) P
  obtain ⟨L₀, hL₀⟩ := 𝒞.component fun N => M * (D * K N)
  obtain ⟨C1, t1, hC1, ht1, h1⟩ := opt_nonneg 𝒞 (I := two ι κ) (fun N => D * K N) c hc
  obtain ⟨C2, t2, hC2, ht2, h2⟩ := opt_adj 𝒞 (I := Idx.single ι) (J := Idx.single κ) K E c hc
  obtain ⟨t3, ht3, h3⟩ := opt_smul' 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨t4, ht4, h4⟩ := opt_smul' 𝒞 (I := Idx.single κ) (J := Idx.single κ) K
  obtain ⟨t5, ht5, h5⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le 0).and (eventually_ge_atTop L₀))
  refine ⟨C1 + C2, max t1 (max t2 (max t3 (max t4 t5))), by linarith, ht1.trans (le_max_left _ _), fun t ht A p Λ u w Y' q q' g1 g2 g3 hp hΛ hY hu hw => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨⟨ht0, -, -, hcell, htame⟩, htL⟩ := h5 t ht.2.2.2.2
  have ht' : (0 : ℝ) < t := by linarith
  have hsb := blk_sb hD1 g1 g2 g3
  -- the inequality for one sign
  have key : ∀ (w : T.Fam (Idx.single κ)), IsState Em c t Y' q' (wide P t _) w →
      -(C1 * A * (q + q') ^ 2 * t ^ (-(P.δ / 2))) - C2 * A * q * ‖w‖ * t ^ (-(1 / 2) : ℝ) ≤
        D * ((⟪u, opt 𝒞 t (dg ι p) u⟫_ℂ).re + (⟪w, opt 𝒞 t (dg κ p) w⟫_ℂ).re) + 2 * (⟪w, opt 𝒞 t Λ u⟫_ℂ).re := fun w hw => by
    have h6 := h1 t ht.1 E P.ε₀ P.ε₂ A _ (pair u w) Y' (q + q') le_rfl le_rfl hsb (blk_nonneg g3 hp hΛ) hY (pair_state hu hw)
    have hsym := (hM _ E _ _ A _ hsb le_rfl le_rfl t t ht0 le_rfl).1
    have hc0 := hcell (two ι κ) _ (inBall_wide (P := P) ht'.le _)
    have ht0' := htame (two ι κ) (two ι κ) _ ((blk (D : ℂ) p Λ).scaled t) (inBall_wide (P := P) ht'.le _)
    have comp1 : ∀ (b b' : (two ι κ).W) (x : T.HH ((two ι κ).ι b)), opt 𝒞 t (blk (D : ℂ) p Λ) (T.famSingle (two ι κ) b x) b' =
        𝒞.op t (I := Idx.single ((two ι κ).ι b)) (J := Idx.single ((two ι κ).ι b')) (fun _ => wide P t (two ι κ) b) (((blk (D : ℂ) p Λ).scaled t).component b b') (T.famSingle (Idx.single ((two ι κ).ι b)) () x) () :=
      fun b b' x => hL₀ t htL (wide P t (two ι κ)) _ A b b' x hsym hc0 ht0'
    have a1 : opt 𝒞 t (blk (D : ℂ) p Λ) (T.famSingle (two ι κ) (lft ι κ) (val1 u)) (lft ι κ) = val1 (opt 𝒞 t (fun w z n o t l => (D : ℂ) * dg ι p w z n o t l) u) := by
      refine (comp1 (lft ι κ) (lft ι κ) (val1 u)).trans ?_
      conv_rhs => rw [fam_single u]
      rfl
    have a2 : opt 𝒞 t (blk (D : ℂ) p Λ) (T.famSingle (two ι κ) (lft ι κ) (val1 u)) (rgt ι κ) = val1 (opt 𝒞 t Λ u) := by
      refine (comp1 (lft ι κ) (rgt ι κ) (val1 u)).trans ?_
      conv_rhs => rw [fam_single u]
      rfl
    have a3 : opt 𝒞 t (blk (D : ℂ) p Λ) (T.famSingle (two ι κ) (rgt ι κ) (val1 w)) (lft ι κ) = val1 (opt 𝒞 t Λ.adj w) := by
      refine (comp1 (rgt ι κ) (lft ι κ) (val1 w)).trans ?_
      conv_rhs => rw [fam_single w]
      rfl
    have a4 : opt 𝒞 t (blk (D : ℂ) p Λ) (T.famSingle (two ι κ) (rgt ι κ) (val1 w)) (rgt ι κ) = val1 (opt 𝒞 t (fun w z n o t l => (D : ℂ) * dg κ p w z n o t l) w) := by
      refine (comp1 (rgt ι κ) (rgt ι κ) (val1 w)).trans ?_
      conv_rhs => rw [fam_single w]
      rfl
    have b1 : opt 𝒞 t (fun w z n o t l => (D : ℂ) * dg ι p w z n o t l) = (D : ℂ) • opt 𝒞 t (dg ι p) := h3 t ht.2.2.1 _ E _ _ A D _ (inBall_wide ht'.le _) le_rfl le_rfl g1
    have b2 : opt 𝒞 t (fun w z n o t l => (D : ℂ) * dg κ p w z n o t l) = (D : ℂ) • opt 𝒞 t (dg κ p) := h4 t ht.2.2.2.1 _ E _ _ A D _ (inBall_wide ht'.le _) le_rfl le_rfl g2
    have h7 : ⟪pair u w, opt 𝒞 t (blk (D : ℂ) p Λ) (pair u w)⟫_ℂ = (D : ℂ) * ⟪u, opt 𝒞 t (dg ι p) u⟫_ℂ + ⟪u, opt 𝒞 t Λ.adj w⟫_ℂ + (⟪w, opt 𝒞 t Λ u⟫_ℂ + (D : ℂ) * ⟪w, opt 𝒞 t (dg κ p) w⟫_ℂ) := by
      have h8 : ∀ b, opt 𝒞 t (blk (D : ℂ) p Λ) (pair u w) b = opt 𝒞 t (blk (D : ℂ) p Λ) (T.famSingle (two ι κ) (lft ι κ) (val1 u)) b + opt 𝒞 t (blk (D : ℂ) p Λ) (T.famSingle (two ι κ) (rgt ι κ) (val1 w)) b := fun b => by
        rw [pair, map_add]
        rfl
      have g1 : ⟪val1 u, val1 (((D : ℂ) • opt 𝒞 t (dg ι p)) u) + val1 (opt 𝒞 t Λ.adj w)⟫_ℂ = (D : ℂ) * ⟪u, opt 𝒞 t (dg ι p) u⟫_ℂ + ⟪u, opt 𝒞 t Λ.adj w⟫_ℂ := by
        rw [inner_add_right, inner_single u, inner_single u, ← inner_smul_right]
        rfl
      have g2 : ⟪val1 w, val1 (opt 𝒞 t Λ u) + val1 (((D : ℂ) • opt 𝒞 t (dg κ p)) w)⟫_ℂ = ⟪w, opt 𝒞 t Λ u⟫_ℂ + (D : ℂ) * ⟪w, opt 𝒞 t (dg κ p) w⟫_ℂ := by
        rw [inner_add_right, inner_single w, inner_single w, ← inner_smul_right]
        rfl
      rw [lp.inner_eq_tsum, two_tsum, h8, h8, pair_false, pair_true, a1, a2, a3, a4, b1, b2]
      exact congrArg₂ (· + ·) g1 g2
    have h11 := h2 t ht.2.1 _ _ A Λ u w Y' q le_rfl le_rfl g3 hY hu
    have h12 : (⟪u, opt 𝒞 t Λ.adj w⟫_ℂ).re = (⟪opt 𝒞 t Λ.adj w, u⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have h13 := (Complex.abs_re_le_norm _).trans h11
    rw [Complex.sub_re] at h13
    have h14 := (abs_le.1 h13).1
    rw [h7] at h6
    simp only [Complex.add_re, Complex.re_ofReal_mul] at h6
    linarith
  have hpow : t ^ (-(1 / 2) : ℝ) ≤ t ^ (-(P.δ / 2)) := Real.rpow_le_rpow_of_exponent_le ht0 (by linarith [delta_le P])
  have hpow0 : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht'.le _
  have hq := hu.q_nonneg
  have hq' := hw.q_nonneg
  have hA := g3.amp
  have h20 : ∀ w : T.Fam (Idx.single κ), ‖w‖ ≤ q' → C2 * A * q * ‖w‖ * t ^ (-(1 / 2) : ℝ) ≤ C2 * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) := fun w hw => by
    have h21 : q * ‖w‖ ≤ (q + q') ^ 2 := by nlinarith [norm_nonneg w]
    have h22 : 0 ≤ C2 * A := mul_nonneg hC2 hA
    calc _ = C2 * A * (q * ‖w‖) * t ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ C2 * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) := mul_le_mul (mul_le_mul_of_nonneg_left h21 h22) hpow hpow0 (by positivity)
  have hwm := hw.smul (-1)
  rw [norm_neg, norm_one, one_mul] at hwm
  have k1 := key w hw
  have k2 := key _ hwm
  have h23 := h20 w hw.norm
  have h24 := h20 _ hwm.norm
  simp only [neg_smul, one_smul, map_neg, inner_neg_left, inner_neg_right, neg_neg, Complex.neg_re] at k2 h24
  have hsum : 0 ≤ C1 * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) := by positivity
  have hD0 : (0 : ℝ) ≤ C2 * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) := by positivity
  have hfin : (C1 + C2) * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) = C1 * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) + C2 * A * (q + q') ^ 2 * t ^ (-(P.δ / 2)) := by ring
  rw [hfin, abs_le]
  constructor <;> linarith

end

end IsingCompleteness.Vel
