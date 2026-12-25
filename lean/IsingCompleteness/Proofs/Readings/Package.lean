-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Bulk
public import IsingCompleteness.Proofs.Readings.Moments
public import IsingCompleteness.Proofs.Readings.Observe
public import IsingCompleteness.Proofs.Readings.Riesz

/-!
# The data: one reading for the share of every cell in every box, and one for the rest of the cell
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators

/-- The labels of the readings: a site, a box, and whether the reading belongs to the shrunk box. -/
abbrev Idx (a R r : ℕ) : Type := (cube (a * R)) × (Fin r × Bool)

/-- The number of readings. -/
def cnt (a R r : ℕ) : ℕ := Fintype.card (Idx a R r)

/-- The numbering of the readings. -/
noncomputable def idx (a R r : ℕ) : Fin (cnt a R r) ≃ Idx a R r := (Fintype.equivFin _).symm

theorem sum_idx {a R r : ℕ} (f : Site → Fin r → Bool → ℝ) :
    ∑ p, f (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2 =
      ∑ i ∈ cube (a * R), ∑ c, (f i c true + f i c false) := by
  rw [Equiv.sum_comp (idx a R r) fun q : Idx a R r => f q.1.1 q.2.1 q.2.2, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort (cube (a * R))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ => by rw [Fintype.sum_bool]

section
variable {a R r : ℕ} (v w : Site → Fin r → ℝ) (A : ℝ)

/-- The volume that belongs to a reading. -/
def pvol (i : Site) (c : Fin r) (b : Bool) : ℝ := if b then v i c else w i c

/-- The amplitude of a reading. -/
noncomputable def amp (p : Fin (cnt a R r)) : ℝ :=
  A * Real.sqrt (pvol v w (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2)

/-- The site of a reading. -/
noncomputable def loc {Λ : Finset Site} (hΛ : cube (a * R) ⊆ Λ) (p : Fin (cnt a R r)) : Λ :=
  ⟨(idx a R r p).1.1, hΛ (idx a R r p).1.2⟩

/-- The total volume of the box `c`. -/
noncomputable def tot (a R : ℕ) (v : Site → Fin r → ℝ) (c : Fin r) : ℝ := ∑ i ∈ cube (a * R), v i c

/-- The projection to the readings of the boxes. -/
noncomputable def proj (a R : ℕ) {r : ℕ} (v : Site → Fin r → ℝ) : Matrix (Fin r) (Fin (cnt a R r)) ℝ := Matrix.of fun c p =>
  if (idx a R r p).2 = (c, true) then Real.sqrt (v (idx a R r p).1.1 c / tot a R v c) else 0

variable {v w}

theorem proj_orth (hv : ∀ i c, 0 ≤ v i c) (hV : ∀ c, 0 < tot a R v c) :
    proj a R v * (proj a R v).transpose = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [proj, Matrix.transpose_apply, Matrix.of_apply]
  rw [sum_idx (a := a) (R := R) fun i c'' b => (if ((c'', b) : Fin r × Bool) = (c, true) then Real.sqrt (v i c / tot a R v c) else 0) *
    if ((c'', b) : Fin r × Bool) = (c', true) then Real.sqrt (v i c' / tot a R v c') else 0]
  simp only [Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, if_false, mul_zero, add_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : c = c'
  · subst h
    simp only [if_true]
    have : ∀ i, Real.sqrt (v i c / tot a R v c) * Real.sqrt (v i c / tot a R v c) = v i c / tot a R v c := fun i =>
      Real.mul_self_sqrt (div_nonneg (hv i c) (hV c).le)
    simp only [this]
    rw [← Finset.sum_div]
    exact div_self (hV c).ne'
  · simp only [h, if_false, mul_zero, Finset.sum_const_zero]

variable {Λ : Finset Site} (hΛ : cube (a * R) ⊆ Λ)

theorem sig_eq (σ : Row Λ) (p : Fin (cnt a R r)) : sig (loc hΛ) (amp v w A) σ p =
    A * Real.sqrt (pvol v w (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2) * spin (ext Λ σ (idx a R r p).1.1) := by
  unfold sig amp
  rw [ext_of_mem σ (hΛ (idx a R r p).1.2)]
  rfl

theorem sqrt_div_mul_sqrt {x V : ℝ} (hx : 0 ≤ x) (hV : 0 < V) : Real.sqrt (x / V) * Real.sqrt x = x / Real.sqrt V := by
  rw [Real.sqrt_div hx, div_mul_eq_mul_div, Real.mul_self_sqrt hx]

/-- The readings of the boxes. -/
theorem proj_sig (hv : ∀ i c, 0 ≤ v i c) (hV : ∀ c, 0 < tot a R v c) (σ : Row Λ) (c : Fin r) :
    (proj a R v).mulVec (sig (loc hΛ) (amp v w A) σ) c =
      A / Real.sqrt (tot a R v c) * ∑ i ∈ cube (a * R), v i c * spin (ext Λ σ i) := by
  simp only [Matrix.mulVec, dotProduct, sig_eq, proj, Matrix.of_apply]
  rw [sum_idx (a := a) (R := R) fun i c' b => (if ((c', b) : Fin r × Bool) = (c, true) then Real.sqrt (v i c / tot a R v c) else 0) *
    (A * Real.sqrt (pvol v w i c' b) * spin (ext Λ σ i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, if_false, zero_mul, add_zero, ite_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, pvol]
  have := sqrt_div_mul_sqrt (hv i c) (hV c)
  calc _ = A * (Real.sqrt (v i c / tot a R v c) * Real.sqrt (v i c)) * spin (ext Λ σ i) := by ring
    _ = _ := by rw [this]; ring

/-! ### The scalar product of two copies -/

/-- The observed volume of a cell. -/
noncomputable def cvol (v w : Site → Fin r → ℝ) (i : Site) : ℝ := ∑ c, (v i c + w i c)

theorem cvol_nonneg (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c) (i : Site) : 0 ≤ cvol v w i :=
  Finset.sum_nonneg fun c _ => add_nonneg (hv i c) (hw i c)

theorem dot_data (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c) (σ τ : Row Λ) :
    dot2 (sig (loc hΛ : Fin (cnt a R r) → Λ) (amp v w A)) σ τ =
      dot2 (fun (σ : Row Λ) (i : cube (a * R)) => Real.sqrt (A ^ 2 * cvol v w i.1) * spin (ext Λ σ i.1)) σ τ := by
  have hp : ∀ i c b, 0 ≤ pvol v w i c b := fun i c b => by unfold pvol; split_ifs; exacts [hv i c, hw i c]
  unfold dot2
  simp only [sig_eq]
  rw [sum_idx (a := a) (R := R) fun i c b => A * Real.sqrt (pvol v w i c b) * spin (ext Λ σ i) *
    (A * Real.sqrt (pvol v w i c b) * spin (ext Λ τ i)), Finset.sum_coe_sort (cube (a * R)) fun i =>
      Real.sqrt (A ^ 2 * cvol v w i) * spin (ext Λ σ i) * (Real.sqrt (A ^ 2 * cvol v w i) * spin (ext Λ τ i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := Real.mul_self_sqrt (mul_nonneg (sq_nonneg A) (cvol_nonneg hv hw i))
  have h2 : ∀ c b, A * Real.sqrt (pvol v w i c b) * spin (ext Λ σ i) * (A * Real.sqrt (pvol v w i c b) * spin (ext Λ τ i)) =
      A ^ 2 * pvol v w i c b * (spin (ext Λ σ i) * spin (ext Λ τ i)) := fun c b => by
    linear_combination (A ^ 2 * (spin (ext Λ σ i) * spin (ext Λ τ i))) * Real.mul_self_sqrt (hp i c b)
  simp only [h2]
  calc _ = (A ^ 2 * cvol v w i) * (spin (ext Λ σ i) * spin (ext Λ τ i)) := by
        unfold cvol
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by simp only [pvol, if_true, Bool.false_eq_true, if_false]; ring
    _ = _ := by linear_combination (-(spin (ext Λ σ i) * spin (ext Λ τ i))) * h1

/-- The moments of the scalar product in terms of the correlations. -/
theorem moment_data {W : Row Λ → ℝ} (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c)
    (hsum : ∀ i, cvol v w i ≤ ((R : ℝ) ^ 3)⁻¹) (j : ℕ) (E : (Fin j → cube (a * R)) → ℝ)
    (hE : ∀ i, |meanW W fun σ => ∏ l, spin (ext Λ σ (i l).1)| ≤ E i) :
    mean2 W (fun σ τ => dot2 (sig (loc hΛ : Fin (cnt a R r) → Λ) (amp v w A)) σ τ ^ j) ≤
      (A ^ 2 * ((R : ℝ) ^ 3)⁻¹) ^ j * ∑ i, E i ^ 2 := by
  simp only [dot_data A hΛ hv hw]
  rw [mean2_dot_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  simp only [Finset.prod_mul_distrib, meanW_const_mul]
  rw [mul_pow (∏ l, Real.sqrt (A ^ 2 * cvol v w (f l).1))]
  have h1 : (∏ l, Real.sqrt (A ^ 2 * cvol v w (f l).1)) ^ 2 ≤ (A ^ 2 * ((R : ℝ) ^ 3)⁻¹) ^ j := by
    rw [← Finset.prod_pow]
    have : ∀ l, Real.sqrt (A ^ 2 * cvol v w (f l).1) ^ 2 = A ^ 2 * cvol v w (f l).1 := fun l =>
      Real.sq_sqrt (mul_nonneg (sq_nonneg A) (cvol_nonneg hv hw _))
    simp only [this]
    refine (Finset.prod_le_prod₀ (fun l _ => mul_nonneg (sq_nonneg A) (cvol_nonneg hv hw _)) fun l _ =>
      mul_le_mul_of_nonneg_left (hsum _) (sq_nonneg A)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul h1 ?_ (sq_nonneg _) (by positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hE f) 2

/-- The change of the scalar product under the projection, in terms of the two-point function. -/
theorem resid_data {W : Row Λ → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c)
    (hV : ∀ c, 0 < tot a R v c) (hsum : ∀ i, cvol v w i ≤ ((R : ℝ) ^ 3)⁻¹) (G : Site → Site → ℝ)
    (hG : ∀ y ∈ cube (a * R), ∀ i ∈ cube (a * R), A ^ 2 * meanW W (fun σ => spin (ext Λ σ y) * spin (ext Λ σ i)) = G y i) :
    mean2 W (fun σ τ => (dot2 (sig (loc hΛ : Fin (cnt a R r) → Λ) (amp v w A)) σ τ -
      dot2 (fun σ => (proj a R v).mulVec (sig (loc hΛ) (amp v w A) σ)) σ τ) ^ 2) ≤
      ∑ y ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (∑ i ∈ cube (a * R), ∑ c, (v i c + w i c) * G y i ^ 2 -
        ∑ c, (∑ i ∈ cube (a * R), v i c * G y i) ^ 2 / tot a R v c) := by
  have hp : ∀ i c b, 0 ≤ pvol v w i c b := fun i c b => by unfold pvol; split_ifs; exacts [hv i c, hw i c]
  refine (mean2_proj_diff W _ (proj a R v) (proj_orth hv hV)).trans ?_
  have hpq : ∀ p q : Fin (cnt a R r), (meanW W fun σ => sig (loc hΛ) (amp v w A) σ p * sig (loc hΛ) (amp v w A) σ q) =
      Real.sqrt (pvol v w (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2) *
        (Real.sqrt (pvol v w (idx a R r q).1.1 (idx a R r q).2.1 (idx a R r q).2.2) * G (idx a R r p).1.1 (idx a R r q).1.1) := by
    intro p q
    rw [← hG _ (idx a R r p).1.2 _ (idx a R r q).1.2, ← meanW_const_mul, ← meanW_const_mul, ← meanW_const_mul]
    congr 1
    funext σ
    rw [sig_eq, sig_eq]
    ring
  let T : Site → ℝ := fun y => ∑ i ∈ cube (a * R), ∑ c, (v i c + w i c) * G y i ^ 2 -
        ∑ c, (∑ i ∈ cube (a * R), v i c * G y i) ^ 2 / tot a R v c
  have hrow : ∀ p : Fin (cnt a R r), (∑ q, (meanW W fun σ => sig (loc hΛ) (amp v w A) σ p * sig (loc hΛ) (amp v w A) σ q) ^ 2 -
      ∑ c, (∑ q, proj a R v c q * meanW W fun σ => sig (loc hΛ) (amp v w A) σ p * sig (loc hΛ) (amp v w A) σ q) ^ 2) =
      pvol v w (idx a R r p).1.1 (idx a R r p).2.1 (idx a R r p).2.2 * T (idx a R r p).1.1 := by
    intro p
    simp only [hpq]
    set y := (idx a R r p).1.1 with hy
    set P := pvol v w y (idx a R r p).2.1 (idx a R r p).2.2 with hP
    have hP0 : 0 ≤ P := hp _ _ _
    have e1 : ∑ q : Fin (cnt a R r), (Real.sqrt P * (Real.sqrt (pvol v w (idx a R r q).1.1 (idx a R r q).2.1 (idx a R r q).2.2) *
        G y (idx a R r q).1.1)) ^ 2 = P * ∑ i ∈ cube (a * R), ∑ c, (v i c + w i c) * G y i ^ 2 := by
      rw [sum_idx (a := a) (R := R) fun i c b => (Real.sqrt P * (Real.sqrt (pvol v w i c b) * G y i)) ^ 2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt (hp _ _ _), Real.sq_sqrt (hp _ _ _)]
      simp only [pvol, if_true, Bool.false_eq_true, if_false]
      ring
    have e2 : ∀ c, (∑ q : Fin (cnt a R r), proj a R v c q * (Real.sqrt P *
        (Real.sqrt (pvol v w (idx a R r q).1.1 (idx a R r q).2.1 (idx a R r q).2.2) * G y (idx a R r q).1.1))) ^ 2 =
        P * ((∑ i ∈ cube (a * R), v i c * G y i) ^ 2 / tot a R v c) := by
      intro c
      simp only [proj, Matrix.of_apply]
      rw [sum_idx (a := a) (R := R) fun i c' b => (if ((c', b) : Fin r × Bool) = (c, true) then
        Real.sqrt (v i c / tot a R v c) else 0) * (Real.sqrt P * (Real.sqrt (pvol v w i c' b) * G y i))]
      simp only [Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, if_false, zero_mul, add_zero, ite_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, pvol]
      have e3 : ∀ i, Real.sqrt (v i c / tot a R v c) * (Real.sqrt P * (Real.sqrt (v i c) * G y i)) =
          Real.sqrt P / Real.sqrt (tot a R v c) * (v i c * G y i) := fun i => by
        have := sqrt_div_mul_sqrt (hv i c) (hV c)
        calc _ = Real.sqrt P * (Real.sqrt (v i c / tot a R v c) * Real.sqrt (v i c)) * G y i := by ring
          _ = _ := by rw [this]; ring
      simp only [e3]
      rw [← Finset.mul_sum, mul_pow, div_pow, Real.sq_sqrt hP0, Real.sq_sqrt (hV c).le]
      ring
    rw [e1]
    simp only [e2]
    rw [← Finset.mul_sum, ← mul_sub]
  simp only [hrow]
  rw [sum_idx (a := a) (R := R) fun i c b => pvol v w i c b * T i]
  refine Finset.sum_le_sum fun y _ => ?_
  have hT : 0 ≤ T y := by
    have h1 : ∀ c, (∑ i ∈ cube (a * R), v i c * G y i) ^ 2 / tot a R v c ≤ ∑ i ∈ cube (a * R), v i c * G y i ^ 2 := by
      intro c
      rw [div_le_iff₀ (hV c)]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (cube (a * R)) (fun i => Real.sqrt (v i c) * G y i) fun i => Real.sqrt (v i c)
      have h3 : ∀ i, Real.sqrt (v i c) * G y i * Real.sqrt (v i c) = v i c * G y i := fun i => by
        linear_combination G y i * Real.mul_self_sqrt (hv i c)
      simp only [h3, mul_pow, Real.sq_sqrt (hv _ c)] at h2
      exact h2
    refine sub_nonneg.2 ((Finset.sum_le_sum fun c _ => h1 c).trans ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hw i c)) (sq_nonneg _)
  calc ∑ c, (pvol v w y c true * T y + pvol v w y c false * T y) = cvol v w y * T y := by
        unfold cvol
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by simp only [pvol, if_true, Bool.false_eq_true, if_false]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsum y) hT

end

end ReadingsAux
end IsingCompleteness
