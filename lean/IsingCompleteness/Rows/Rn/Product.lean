-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Limits

/-!
# Finite laws of independent copies

The spins of the copies `κ` on the sites `L` are the rows on `κ × L`. The Ising weight without bonds between the copies is a product.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators

section
variable {κ L : Type}

/-- The spins of the copy `j`. -/
def part (j : κ) (σ : Row (κ × L)) : Row L := fun x => σ (j, x)

/-- The sites of a set in the copy `j`. -/
def slice [Fintype L] [DecidableEq κ] [DecidableEq L] (j : κ) (A : Finset (κ × L)) : Finset L := Finset.univ.filter fun x => (j, x) ∈ A

theorem mem_slice [Fintype L] [DecidableEq κ] [DecidableEq L] {j : κ} {A : Finset (κ × L)} {x : L} : x ∈ slice j A ↔ (j, x) ∈ A := by
  simp [slice]

/-- The bonds of independent copies. -/
noncomputable def copyJ [DecidableEq κ] (J : L → L → ℝ) (x y : κ × L) : ℝ := if x.1 = y.1 then J x.2 y.2 else 0

theorem copyJ_nonneg [DecidableEq κ] {J : L → L → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (x y : κ × L) : 0 ≤ copyJ J x y := by
  unfold copyJ; split_ifs; exacts [hJ _ _, le_rfl]

theorem copyJ_symm [DecidableEq κ] {J : L → L → ℝ} (hJ : ∀ x y, J x y = J y x) (x y : κ × L) : copyJ J x y = copyJ J y x := by
  unfold copyJ; simp only [eq_comm (a := x.1), hJ x.2]

variable [Fintype κ] [DecidableEq κ] [Fintype L] [DecidableEq L]

theorem agreeOn_iff_slice (A : Finset (κ × L)) (ξ σ : Row (κ × L)) :
    AgreeOn A ξ σ ↔ ∀ j, AgreeOn (slice j A) (part j ξ) (part j σ) :=
  ⟨fun h j x hx => h (j, x) (mem_slice.1 hx), fun h x hx => h x.1 x.2 (mem_slice.2 hx)⟩

theorem copy_weight (J : L → L → ℝ) (h : κ × L → ℝ) (σ : Row (κ × L)) :
    isingWeight (copyJ J) h σ = ∏ j, isingWeight J (fun x => h (j, x)) (part j σ) := by
  unfold isingWeight
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun y _ => by simp only [copyJ, ite_true]; rfl
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun y _ => ?_
    have : copyJ J (j, x) (j', y) = 0 := ite_eq_right fun h => hj' (Eq.symm h)
    rw [this, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sum_copies (f : κ → Row L → ℝ) : ∑ σ : Row (κ × L), ∏ j, f j (part j σ) = ∏ j, ∑ ρ, f j ρ := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry κ L Bool) _ _ fun σ => rfl

section
variable {W : Row (κ × L) → ℝ} {w : κ → Row L → ℝ} (hW : ∀ σ, W σ = ∏ j, w j (part j σ))
include hW

theorem meanW_copies (f : κ → Row L → ℝ) : meanW W (fun σ => ∏ j, f j (part j σ)) = ∏ j, meanW (w j) (f j) := by
  unfold meanW
  simp only [hW, ← Finset.prod_mul_distrib]
  rw [sum_copies fun j ρ => w j ρ * f j ρ, sum_copies, Finset.prod_div_distrib]

theorem pinW_copies (P : Finset (κ × L)) (η σ : Row (κ × L)) :
    pinW P η W σ = ∏ j, pinW (slice j P) (part j η) (w j) (part j σ) := by
  by_cases h : AgreeOn P η σ
  · rw [pinW_of_agree _ h, hW]
    exact Finset.prod_congr rfl fun j _ => (pinW_of_agree _ ((agreeOn_iff_slice P η σ).1 h j)).symm
  · rw [pinW_of_not _ h]
    have h' : ∃ j, ¬ AgreeOn (slice j P) (part j η) (part j σ) := by
      by_contra hcon
      push Not at hcon
      exact h ((agreeOn_iff_slice P η σ).2 hcon)
    obtain ⟨j, hj⟩ := h'
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (pinW_of_not _ hj)).symm

/-- The law of one copy. -/
theorem meanW_part (hw : ∀ j, 0 < ∑ ρ, w j ρ) (j : κ) (f : Row L → ℝ) : meanW W (fun σ => f (part j σ)) = meanW (w j) f := by
  have h := meanW_copies hW fun i => if i = j then f else fun _ => 1
  have e1 : ∀ σ : Row (κ × L), ∏ i, (if i = j then f else fun _ => 1) (part i σ) = f (part j σ) := by
    intro σ
    rw [Finset.prod_eq_single j]
    · simp only [ite_true]
    · intro i _ hi; simp only [hi, ite_false]
    · exact fun h => absurd (Finset.mem_univ _) h
  have e2 : ∏ i, meanW (w i) (if i = j then f else fun _ => 1) = meanW (w j) f := by
    rw [Finset.prod_eq_single j]
    · simp only [ite_true]
    · intro i _ hi; simp only [hi, ite_false]; exact meanW_const (hw i) 1
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [e1] at h
  rw [h, e2]

theorem mean2_part (hw : ∀ j, 0 < ∑ ρ, w j ρ) (j : κ) (H : Row L → Row L → ℝ) :
    mean2 W (fun σ τ => H (part j σ) (part j τ)) = mean2 (w j) H := by
  unfold mean2
  have h1 : ∀ ρ, meanW W (fun τ => H ρ (part j τ)) = meanW (w j) fun τ => H ρ τ := fun ρ => meanW_part hW hw j (H ρ)
  simp only [h1]
  exact meanW_part hW hw j fun ρ => meanW (w j) fun τ => H ρ τ

end

/-! ### The likelihood ratios of independent copies -/

theorem pat_copies (A : Finset (κ × L)) (a σ : Row (κ × L)) : pat A a σ = ∏ j, pat (slice j A) (part j a) (part j σ) := by
  by_cases h : AgreeOn A a σ
  · have h' := (agreeOn_iff_slice A a σ).1 h
    unfold pat
    rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun j _ => ite_eq_left (h' j)).symm
  · have h' : ∃ j, ¬ AgreeOn (slice j A) (part j a) (part j σ) := by
      by_contra hcon
      push Not at hcon
      exact h ((agreeOn_iff_slice A a σ).2 hcon)
    obtain ⟨j, hj⟩ := h'
    unfold pat
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

theorem lik_copies {W : Row (κ × L) → ℝ} {w : κ → Row L → ℝ} (hW : ∀ σ, W σ = ∏ j, w j (part j σ)) (I A : Finset (κ × L))
    (a σ : Row (κ × L)) : lik I A W a σ = ∏ j, lik (slice j I) (slice j A) (w j) (part j a) (part j σ) := by
  unfold lik cmean
  have e : pat A a = fun σ => ∏ j, pat (slice j A) (part j a) (part j σ) := funext fun σ => pat_copies A a σ
  rw [e, meanW_copies hW fun j => pat (slice j A) (part j a),
    meanW_copies (fun ρ => pinW_copies hW I σ ρ) fun j => pat (slice j A) (part j a), Finset.prod_div_distrib]

/-- The bounds for the likelihood ratios multiply. -/
theorem lik_copies_bounds {W : Row (κ × L) → ℝ} {w : κ → Row L → ℝ} (hW : ∀ σ, W σ = ∏ j, w j (part j σ)) (I A : Finset (κ × L))
    (K K' : ℝ) (hK : Fintype.card κ * K ≤ K')
    (h : ∀ j a σ, Real.exp (-K) ≤ lik (slice j I) (slice j A) (w j) a σ ∧ lik (slice j I) (slice j A) (w j) a σ ≤ Real.exp K)
    (a σ : Row (κ × L)) : Real.exp (-K') ≤ lik I A W a σ ∧ lik I A W a σ ≤ Real.exp K' := by
  rw [lik_copies hW]
  constructor
  · refine le_trans ?_ (Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => (h j (part j a) (part j σ)).1)
    rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ]
    exact Real.exp_le_exp.2 (by linarith)
  · refine (Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le.trans (h j (part j a) (part j σ)).1)
      fun j _ => (h j (part j a) (part j σ)).2).trans ?_
    rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ]
    exact Real.exp_le_exp.2 (by linarith)

end

end ReadingsAux
end IsingCompleteness
