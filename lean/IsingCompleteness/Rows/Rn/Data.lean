-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.Rn.Product

/-!
# The data of independent copies

The box `c` is read in the copy `cc c`. The scalar product of two signals is the sum of the scalar products of the copies, and each of them has the form of
`Readings/Package.lean` with the boxes of this copy only.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a R r : ℕ} (cc : Fin r → κ)

/-! ### The boxes of one copy -/

/-- The number of boxes in the copy `j`. -/
noncomputable def fibCard (j : κ) : ℕ := Fintype.card {c // cc c = j}

/-- The boxes in the copy `j`. -/
noncomputable def fib (j : κ) (c : Fin (fibCard cc j)) : Fin r := ((Fintype.equivFin {c // cc c = j}).symm c).1

theorem fib_copy (j : κ) (c : Fin (fibCard cc j)) : cc (fib cc j c) = j := ((Fintype.equivFin {c // cc c = j}).symm c).2

theorem sum_fib_one (g : Fin r → ℝ) (j : κ) : ∑ c, g (fib cc j c) = ∑ c, if cc c = j then g c else 0 := by
  unfold fib fibCard
  rw [Equiv.sum_comp (Fintype.equivFin {c // cc c = j}).symm fun c : {c // cc c = j} => g c.1, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) g).symm

theorem sum_fib (g : Fin r → ℝ) : ∑ j, ∑ c, g (fib cc j c) = ∑ c, g c := by
  simp only [sum_fib_one]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp

/-- The shares of the boxes of the copy `j`. -/
noncomputable def fibv (v : Site → Fin r → ℝ) (j : κ) (i : Site) (c : Fin (fibCard cc j)) : ℝ := v i (fib cc j c)

variable {v w : Site → Fin r → ℝ} (A : ℝ) {Λ : Finset Site} (hΛ : cube (a * R) ⊆ Λ)

theorem fibv_nonneg (hv : ∀ i c, 0 ≤ v i c) (j : κ) (i : Site) (c : Fin (fibCard cc j)) : 0 ≤ fibv cc v j i c := hv i _

theorem fib_cvol (j : κ) (i : Site) : cvol (fibv cc v j) (fibv cc w j) i = ∑ c, if cc c = j then v i c + w i c else 0 :=
  sum_fib_one cc (fun c => v i c + w i c) j

/-! ### The data -/

/-- The place of a reading: the copy of its box and its site. -/
noncomputable def locN (hΛ : cube (a * R) ⊆ Λ) (p : Fin (cnt a R r)) : κ × Λ := (cc (idx a R r p).2.1, loc hΛ p)

theorem sig_eqN (σ : Row (κ × Λ)) (p : Fin (cnt a R r)) : sig (locN cc hΛ) (amp v w A) σ p =
    A * Real.sqrt (pvol v w (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2) *
      spin (ext Λ (part (cc (idx a R r p).2.1) σ) (idx a R r p).1.1) := by
  unfold sig amp
  rw [ext_of_mem _ (hΛ (idx a R r p).1.2)]
  rfl

/-- The readings of the boxes. -/
theorem proj_sigN (hv : ∀ i c, 0 ≤ v i c) (hV : ∀ c, 0 < tot a R v c) (σ : Row (κ × Λ)) (c : Fin r) :
    (proj a R v).mulVec (sig (locN cc hΛ) (amp v w A) σ) c =
      A / Real.sqrt (tot a R v c) * ∑ i ∈ cube (a * R), v i c * spin (ext Λ (part (cc c) σ) i) := by
  simp only [Matrix.mulVec, dotProduct, sig_eqN, proj, Matrix.of_apply]
  rw [sum_idx (a := a) (R := R) fun i c' b => (if ((c', b) : Fin r × Bool) = (c, true) then Real.sqrt (v i c / tot a R v c) else 0) *
    (A * Real.sqrt (pvol v w i c' b) * spin (ext Λ (part (cc c') σ) i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, ite_false, zero_mul, add_zero, ite_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, pvol]
  have := sqrt_div_mul_sqrt (hv i c) (hV c)
  calc _ = A * (Real.sqrt (v i c / tot a R v c) * Real.sqrt (v i c)) * spin (ext Λ (part (cc c) σ) i) := by ring
    _ = _ := by rw [this]; ring

/-- The precision at a site is the observed volume of its cell in its copy. -/
theorem prec_dataN (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c) (x : κ × Λ) :
    prec (locN cc hΛ : Fin (cnt a R r) → κ × Λ) (amp v w A) x =
      if x.2.1 ∈ cube (a * R) then A ^ 2 * cvol (fibv cc v x.1) (fibv cc w x.1) x.2.1 else 0 := by
  have hp : ∀ i c b, 0 ≤ pvol v w i c b := fun i c b => by unfold pvol; split_ifs; exacts [hv i c, hw i c]
  unfold prec amp
  have h1 : ∀ p : Fin (cnt a R r), (if locN cc hΛ p = x then
      (A * Real.sqrt (pvol v w (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2)) ^ 2 else 0) =
      if (idx a R r p).1.1 = x.2.1 ∧ cc (idx a R r p).2.1 = x.1 then
        A ^ 2 * pvol v w (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2 else 0 := by
    intro p
    rw [mul_pow, Real.sq_sqrt (hp _ _ _)]
    have : locN cc hΛ p = x ↔ (idx a R r p).1.1 = x.2.1 ∧ cc (idx a R r p).2.1 = x.1 := by
      unfold locN loc
      rw [Prod.ext_iff, and_comm]
      exact and_congr Subtype.ext_iff Iff.rfl
    simp only [this]
  simp only [h1]
  rw [sum_idx (a := a) (R := R) fun i c b => if i = x.2.1 ∧ cc c = x.1 then A ^ 2 * pvol v w i c b else 0]
  have h2 : ∀ i, ∑ c, ((if i = x.2.1 ∧ cc c = x.1 then A ^ 2 * pvol v w i c true else 0) +
      if i = x.2.1 ∧ cc c = x.1 then A ^ 2 * pvol v w i c false else 0) =
      if i = x.2.1 then A ^ 2 * cvol (fibv cc v x.1) (fibv cc w x.1) i else 0 := by
    intro i
    rw [fib_cvol]
    by_cases h : i = x.2.1
    · simp only [h, true_and, ite_true, pvol, Bool.false_eq_true, ite_false]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    · simp only [h, false_and, ite_false, add_zero, Finset.sum_const_zero]
  simp only [h2]
  rw [Finset.sum_ite_eq']

/-! ### The scalar product of two signals -/

theorem dot_dataN (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c) (σ τ : Row (κ × Λ)) :
    dot2 (sig (locN cc hΛ : Fin (cnt a R r) → κ × Λ) (amp v w A)) σ τ =
      ∑ j, dot2 (sig (loc hΛ : Fin (cnt a R (fibCard cc j)) → Λ) (amp (fibv cc v j) (fibv cc w j) A)) (part j σ) (part j τ) := by
  have hp : ∀ i c b, 0 ≤ pvol v w i c b := fun i c b => by unfold pvol; split_ifs; exacts [hv i c, hw i c]
  let g : Fin r → ℝ := fun c => ∑ i ∈ cube (a * R), A ^ 2 * (v i c + w i c) *
    (spin (ext Λ (part (cc c) σ) i) * spin (ext Λ (part (cc c) τ) i))
  have e1 : dot2 (sig (locN cc hΛ : Fin (cnt a R r) → κ × Λ) (amp v w A)) σ τ = ∑ c, g c := by
    unfold dot2
    simp only [sig_eqN]
    rw [sum_idx (a := a) (R := R) fun i c b => A * Real.sqrt (pvol v w i c b) * spin (ext Λ (part (cc c) σ) i) *
      (A * Real.sqrt (pvol v w i c b) * spin (ext Λ (part (cc c) τ) i)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∀ b, A * Real.sqrt (pvol v w i c b) * spin (ext Λ (part (cc c) σ) i) *
        (A * Real.sqrt (pvol v w i c b) * spin (ext Λ (part (cc c) τ) i)) =
        A ^ 2 * pvol v w i c b * (spin (ext Λ (part (cc c) σ) i) * spin (ext Λ (part (cc c) τ) i)) := fun b => by
      linear_combination (A ^ 2 * (spin (ext Λ (part (cc c) σ) i) * spin (ext Λ (part (cc c) τ) i))) * Real.mul_self_sqrt (hp i c b)
    rw [h2, h2]
    simp only [pvol, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [e1, ← sum_fib cc g]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dot_data A hΛ (fibv_nonneg cc hv j) (fibv_nonneg cc hw j)]
  unfold dot2
  rw [Finset.sum_coe_sort (cube (a * R)) fun i => Real.sqrt (A ^ 2 * cvol (fibv cc v j) (fibv cc w j) i) * spin (ext Λ (part j σ) i) *
    (Real.sqrt (A ^ 2 * cvol (fibv cc v j) (fibv cc w j) i) * spin (ext Λ (part j τ) i))]
  simp only [g, fib_copy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := Real.mul_self_sqrt (mul_nonneg (sq_nonneg A) (cvol_nonneg (fibv_nonneg cc hv j) (fibv_nonneg cc hw j) i))
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  change A ^ 2 * cvol (fibv cc v j) (fibv cc w j) i * _ = _
  linear_combination (-(spin (ext Λ (part j σ) i) * spin (ext Λ (part j τ) i))) * h1

theorem dot_projN (hv : ∀ i c, 0 ≤ v i c) (hV : ∀ c, 0 < tot a R v c) (σ τ : Row (κ × Λ)) :
    dot2 (fun σ => (proj a R v).mulVec (sig (locN cc hΛ : Fin (cnt a R r) → κ × Λ) (amp v w A) σ)) σ τ =
      ∑ j, dot2 (fun σ => (proj a R (fibv cc v j)).mulVec (sig (loc hΛ : Fin (cnt a R (fibCard cc j)) → Λ)
        (amp (fibv cc v j) (fibv cc w j) A) σ)) (part j σ) (part j τ) := by
  unfold dot2
  simp only [proj_sigN cc A hΛ hv hV]
  rw [← sum_fib cc]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  rw [proj_sig A hΛ (fibv_nonneg cc hv j) (fun c => hV _), proj_sig A hΛ (fibv_nonneg cc hv j) (fun c => hV _), fib_copy cc]
  rfl

/-! ### Sums over the copies -/

theorem even_pow_sum_le (x : κ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ j, x j) ^ (2 * m) ≤ (Fintype.card κ + 1 : ℝ) ^ (2 * m) * ∑ j, x j ^ (2 * m) := by
  have hsum : 0 ≤ ∑ j, x j ^ (2 * m) := Finset.sum_nonneg fun j _ => (even_two_mul m).pow_nonneg _
  rcases isEmpty_or_nonempty κ with h | h
  · rw [Finset.univ_eq_empty, Finset.sum_empty, zero_pow (by omega)]
    simp
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset κ) (fun j => |x j|) Finset.univ_nonempty
    have h1 : |∑ j, x j| ≤ (Fintype.card κ + 1 : ℝ) * |x j₀| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => hj₀ j hj).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc (∑ j, x j) ^ (2 * m) = |∑ j, x j| ^ (2 * m) := ((even_two_mul m).pow_abs _).symm
      _ ≤ ((Fintype.card κ + 1 : ℝ) * |x j₀|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) h1 _
      _ = (Fintype.card κ + 1 : ℝ) ^ (2 * m) * x j₀ ^ (2 * m) := by rw [mul_pow, (even_two_mul m).pow_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => x j ^ (2 * m))
          (fun j _ => (even_two_mul m).pow_nonneg _) (Finset.mem_univ j₀)) (by positivity)

variable {W : Row (κ × Λ) → ℝ} {W₁ : Row Λ → ℝ} (hW : ∀ σ, W σ = ∏ j, W₁ (part j σ)) (hW₁ : ∀ ρ, 0 < W₁ ρ)
include hW hW₁

theorem mean2_even_sum (H : κ → Row Λ → Row Λ → ℝ) (m : ℕ) (hm : 1 ≤ m) (b : ℝ) (hb : ∀ j, mean2 W₁ (fun σ τ => H j σ τ ^ (2 * m)) ≤ b)
    (hb0 : 0 ≤ b) : mean2 W (fun σ τ => (∑ j, H j (part j σ) (part j τ)) ^ (2 * m)) ≤ (Fintype.card κ + 1 : ℝ) ^ (2 * m + 1) * b := by
  have h0 : ∀ σ, 0 ≤ W σ := fun σ => by rw [hW]; exact Finset.prod_nonneg fun j _ => (hW₁ _).le
  have hz : 0 < ∑ ρ, W₁ ρ := Finset.sum_pos (fun ρ _ => hW₁ ρ) ⟨fun _ => true, Finset.mem_univ _⟩
  refine (mean2_mono h0 fun σ τ => even_pow_sum_le (fun j => H j (part j σ) (part j τ)) m hm).trans ?_
  rw [mean2_const_mul, mean2_sum, pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∀ j, mean2 W (fun σ τ => H j (part j σ) (part j τ) ^ (2 * m)) ≤ b := fun j => by
    rw [mean2_part (w := fun _ => W₁) hW (fun _ => hz) j fun σ τ => H j σ τ ^ (2 * m)]
    exact hb j
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by linarith) hb0

/-- The moments for the copies, from those for one copy. -/
theorem moments_copies (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c) (Am B : ℝ) (hB : (Fintype.card κ + 1 : ℝ) ^ 3 * |Am| ≤ B)
    (h : ∀ j, ∀ m : ℕ, 1 ≤ m → mean2 W₁ (fun σ τ => dot2 (sig (loc hΛ : Fin (cnt a R (fibCard cc j)) → Λ)
      (amp (fibv cc v j) (fibv cc w j) A)) σ τ ^ (2 * m)) ≤ (Am * ((2 * m : ℕ) : ℝ)) ^ m) (m : ℕ) (hm : 1 ≤ m) :
    mean2 W (fun σ τ => dot2 (sig (locN cc hΛ : Fin (cnt a R r) → κ × Λ) (amp v w A)) σ τ ^ (2 * m)) ≤ (B * ((2 * m : ℕ) : ℝ)) ^ m := by
  simp only [dot_dataN cc A hΛ hv hw]
  set x : ℝ := ((2 * m : ℕ) : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  refine (mean2_even_sum hW hW₁ _ m hm ((|Am| * x) ^ m) (fun j => (h j m hm).trans ?_) (by positivity)).trans ?_
  · refine (le_abs_self _).trans_eq ?_
    rw [abs_pow, abs_mul, abs_of_nonneg hx0]
  · set n : ℝ := (Fintype.card κ + 1 : ℝ) with hn
    have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ _)]
    calc n ^ (2 * m + 1) * (|Am| * x) ^ m ≤ n ^ (3 * m) * (|Am| * x) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by omega)) (by positivity)
      _ = (n ^ 3 * |Am| * x) ^ m := by rw [pow_mul, ← mul_pow, mul_assoc]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hB hx0) m

/-- The residual for the copies, from those for one copy. -/
theorem resid_copies (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c) (hV : ∀ c, 0 < tot a R v c) (η η' : ℝ) (hη : 0 ≤ η)
    (hη' : (Fintype.card κ + 1 : ℝ) ^ 3 * η ≤ η')
    (h : ∀ j, mean2 W₁ (fun σ τ => (dot2 (sig (loc hΛ : Fin (cnt a R (fibCard cc j)) → Λ) (amp (fibv cc v j) (fibv cc w j) A)) σ τ -
      dot2 (fun σ => (proj a R (fibv cc v j)).mulVec (sig (loc hΛ) (amp (fibv cc v j) (fibv cc w j) A) σ)) σ τ) ^ 2) ≤ η) :
    mean2 W (fun σ τ => (dot2 (sig (locN cc hΛ : Fin (cnt a R r) → κ × Λ) (amp v w A)) σ τ -
      dot2 (fun σ => (proj a R v).mulVec (sig (locN cc hΛ) (amp v w A) σ)) σ τ) ^ 2) ≤ η' := by
  simp only [dot_dataN cc A hΛ hv hw, dot_projN cc A hΛ hv hV, ← Finset.sum_sub_distrib]
  exact (mean2_even_sum hW hW₁ (fun j σ τ => dot2 (sig (loc hΛ : Fin (cnt a R (fibCard cc j)) → Λ) (amp (fibv cc v j) (fibv cc w j) A)) σ τ -
      dot2 (fun σ => (proj a R (fibv cc v j)).mulVec (sig (loc hΛ) (amp (fibv cc v j) (fibv cc w j) A) σ)) σ τ) 1 le_rfl η h hη).trans hη'

end

end ReadingsAux
end IsingCompleteness
