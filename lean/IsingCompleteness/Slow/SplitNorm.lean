-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitValue

/-!
# The normalization of the splitting map
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {κ : ι₀ → ℕ} {n : ℕ}

open Classical in
/-- The sum over the labels of the squares of the values, for given numbers `κ` and positions `p`. -/
noncomputable def labSum (Z : Cut) (L : ℝ) (o : Fin n → ι₀) (l : Fin n → Pt) (κ : ι₀ → ℕ) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) : ℝ :=
  ∑ t : Fin n → Σ i, Fin (κ i), if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then Z.sv L t p l ^ 2 else 0

theorem labSum_nonneg (Z : Cut) (L : ℝ) (o : Fin n → ι₀) (l : Fin n → Pt) (κ : ι₀ → ℕ) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) : 0 ≤ labSum Z L o l κ p :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

open Classical in
theorem hasSum_sv_fix (Z : Cut) (L : ℝ) (o : Fin n → ι₀) (t : Fin n → Σ i, Fin (κ i)) (l : Fin n → Pt) (q : ∀ i, Graf.Part {c // o c = i} → ℝ)
    (hq : ∀ i a, q i a = Z.amp L (fun c : {c // o c = i} => l c.1) a ^ 2) :
    HasSum (fun p : (Σ i, Fin (κ i)) → ℤ × ℤ => if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then Z.sv L t p l ^ 2 else 0)
      (if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then ∏ i, (((κ i).factorial : ℝ))⁻¹ * q i (kerPart fun c : {c // o c = i} => t c.1) else 0) := by
  by_cases ht : (∀ c, (t c).1 = o c) ∧ Function.Surjective t
  · obtain rfl : (fun c => (t c).1) = o := funext ht.1
    have h : (fun p : (Σ i, Fin (κ i)) → ℤ × ℤ => if (∀ c, (t c).1 = (t c).1) ∧ Function.Surjective t then Z.sv L t p l ^ 2 else 0) = fun p => Z.sv L t p l ^ 2 := funext fun p => ite_eq_left ht
    rw [ite_eq_left ht, h]
    simp only [hq]
    exact hasSum_sv_pos Z L t l
  · have h : (fun p : (Σ i, Fin (κ i)) → ℤ × ℤ => if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then Z.sv L t p l ^ 2 else 0) = fun _ => 0 := funext fun p => ite_eq_right ht
    rw [ite_eq_right ht, h]
    exact hasSum_zero

theorem prod_amp_sq (Z : Cut) (L : ℝ) (o : Fin n → ι₀) (l : Fin n → Pt) (q : ∀ i, Graf.Part {c // o c = i} → ℝ)
    (hq : ∀ i a, q i a = Z.amp L (fun c : {c // o c = i} => l c.1) a ^ 2) (hL : 0 < L) : ∏ i, ∑ a, q i a = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Finset.sum_congr rfl fun a _ => hq i a]
  exact amp_sq_sum Z hL _

open Classical in
theorem hasSum_labSum (Z : Cut) (L : ℝ) (o : Fin n → ι₀) (l : Fin n → Pt) (q : ∀ i, Graf.Part {c // o c = i} → ℝ)
    (hq : ∀ i a, q i a = Z.amp L (fun c : {c // o c = i} => l c.1) a ^ 2) (κ : ι₀ → ℕ) :
    HasSum (fun p => labSum Z L o l κ p) (∑ t : Fin n → Σ i, Fin (κ i), if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then
      ∏ i, (((κ i).factorial : ℝ))⁻¹ * q i (kerPart fun c : {c // o c = i} => t c.1) else 0) := by
  unfold labSum
  exact hasSum_sum fun t _ => hasSum_sv_fix Z L o t l q hq

open Classical in
theorem hasSum_sv_number (Z : Cut) (L : ℝ) (hL : 0 < L) (o : Fin n → ι₀) (l : Fin n → Pt) (q : ∀ i, Graf.Part {c // o c = i} → ℝ)
    (hq : ∀ i a, q i a = Z.amp L (fun c : {c // o c = i} => l c.1) a ^ 2) :
    HasSum (fun κ : ι₀ → ℕ => ∑ t : Fin n → Σ i, Fin (κ i), if (∀ c, (t c).1 = o c) ∧ Function.Surjective t then
      ∏ i, (((κ i).factorial : ℝ))⁻¹ * q i (kerPart fun c : {c // o c = i} => t c.1) else 0) 1 :=
  prod_amp_sq Z L o l q hq hL ▸ hasSum_labels o q

theorem hasSum_sigma_fun {α : Type} {β : α → Type} (F : ∀ a, β a → ℝ) (h0 : ∀ a b, 0 ≤ F a b) (g : α → ℝ) {s : ℝ} (h1 : ∀ a, HasSum (F a) (g a)) (h2 : HasSum g s) :
    HasSum (fun x : Σ a, β a => F x.1 x.2) s := by
  refine hasSum_sigma_nonneg (fun x => ?_) ?_ h2
  · exact h0 x.1 x.2
  · exact h1

/-- **Normalization**: the squares of the values add up to one, over the numbers of the clusters, their positions and the labels. -/
theorem hasSum_sv (Z : Cut) {L : ℝ} (hL : 0 < L) (o : Fin n → ι₀) (l : Fin n → Pt) :
    HasSum (fun x : Σ κ : ι₀ → ℕ, ((Σ i, Fin (κ i)) → ℤ × ℤ) => labSum Z L o l x.1 x.2) 1 := by
  have h1 := hasSum_labSum Z L o l (fun i a => Z.amp L (fun c : {c // o c = i} => l c.1) a ^ 2) fun _ _ => rfl
  have h2 := hasSum_sv_number Z L hL o l (fun i a => Z.amp L (fun c : {c // o c = i} => l c.1) a ^ 2) fun _ _ => rfl
  exact hasSum_sigma_fun (labSum Z L o l) (labSum_nonneg Z L o l) _ h1 h2

end

end IsingCompleteness
