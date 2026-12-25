-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Riesz

/-!
# The shares of the cells in the boxes of a grid, and the signed distance to the boundary of a box
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

/-! ### Overlaps of intervals -/

/-- The length of the intersection of `[a, b]` and `[x, y]`. -/
noncomputable def ovl (a b x y : ℝ) : ℝ := max 0 (min b y - max a x)

theorem ovl_nonneg (a b x y : ℝ) : 0 ≤ ovl a b x y := le_max_left _ _

theorem ovl_comm (a b x y : ℝ) : ovl a b x y = ovl x y a b := by unfold ovl; rw [min_comm, max_comm a]

theorem ovl_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (x y : ℝ) : ovl a' b' x y ≤ ovl a b x y :=
  max_le_max le_rfl (sub_le_sub (min_le_min hb le_rfl) (max_le_max ha le_rfl))

theorem ovl_ne {a b x y : ℝ} (h : ovl a b x y ≠ 0) : a < y ∧ x < b := by
  have h1 : 0 < min b y - max a x := by
    by_contra h2
    exact h (max_eq_left (not_lt.1 h2))
  have h2 := min_le_left b y
  have h3 := min_le_right b y
  have h4 := le_max_left a x
  have h5 := le_max_right a x
  constructor <;> linarith

/-- The projection onto `[a, b]`. -/
noncomputable def clamp (a b t : ℝ) : ℝ := max a (min b t)

theorem ovl_eq_clamp {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y) : ovl a b x y = clamp a b y - clamp a b x := by
  unfold ovl clamp
  rcases le_total b y with h1 | h1 <;> rcases le_total a x with h2 | h2 <;> rcases le_total b x with h3 | h3 <;>
    rcases le_total a y with h4 | h4 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3, h4, hab] <;>
    first
      | (rw [max_eq_right (by linarith)]; done)
      | (rw [max_eq_left (by linarith)]; linarith)
      | (rw [max_eq_right (by linarith)]; linarith)
      | linarith

/-- The overlaps with the intervals of a grid add up. -/
theorem sum_ovl {a b : ℝ} (hab : a ≤ b) (x : ℤ → ℝ) (hx : ∀ n, x n ≤ x (n + 1)) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ovl a b (x n) (x (n + 1)) = clamp a b (x (N + 1)) - clamp a b (x (-(N : ℤ))) := by
  have hs : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ovl a b (x n) (x (n + 1)) =
      ∑ i ∈ Finset.range (2 * N + 1), (clamp a b (x (-(N : ℤ) + ((i + 1 : ℕ) : ℤ))) - clamp a b (x (-(N : ℤ) + (i : ℤ)))) := by
    symm
    refine Finset.sum_bij (fun i _ => -(N : ℤ) + (i : ℤ)) (fun i hi => ?_) (fun i _ j _ h => by omega) (fun n hn => ?_)
      fun i _ => ?_
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hn
      exact ⟨(n + N).toNat, by rw [Finset.mem_range]; omega, by omega⟩
    · rw [ovl_eq_clamp hab (hx _)]; push_cast; rw [add_assoc]
  rw [hs, Finset.sum_range_sub fun i : ℕ => clamp a b (x (-(N : ℤ) + (i : ℤ)))]
  have e1 : (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)) = N + 1 := by push_cast; ring
  have e2 : (-(N : ℤ) + ((0 : ℕ) : ℤ)) = -(N : ℤ) := by simp
  simp only [e1, e2]

theorem clamp_sub_le {a b x y : ℝ} (hab : a ≤ b) : clamp a b y - clamp a b x ≤ b - a := by
  unfold clamp
  have h1 : max a (min b y) ≤ b := max_le hab (min_le_left _ _)
  have h2 := le_max_left a (min b x)
  linarith

theorem clamp_sub_eq {a b x y : ℝ} (hab : a ≤ b) (hx : x ≤ a) (hy : b ≤ y) : clamp a b y - clamp a b x = b - a := by
  unfold clamp
  rw [min_eq_left hy, max_eq_right hab, min_eq_right (hx.trans hab), max_eq_left hx]

/-! ### Cells and boxes -/

/-- The volume of the share of the cell of `i` in the box, at the scale `R`. -/
noncomputable def cellv (R : ℕ) (i : Site) (lo hi : Vec3) : ℝ :=
  ovl lo.1 hi.1 ((i.1 - 1 / 2) / R) ((i.1 + 1 / 2) / R) * (ovl lo.2.1 hi.2.1 ((i.2.1 - 1 / 2) / R) ((i.2.1 + 1 / 2) / R) *
    ovl lo.2.2 hi.2.2 ((i.2.2 - 1 / 2) / R) ((i.2.2 + 1 / 2) / R))

theorem cellv_nonneg (R : ℕ) (i : Site) (lo hi : Vec3) : 0 ≤ cellv R i lo hi :=
  mul_nonneg (ovl_nonneg _ _ _ _) (mul_nonneg (ovl_nonneg _ _ _ _) (ovl_nonneg _ _ _ _))

theorem cellv_ne {R : ℕ} {i : Site} {lo hi : Vec3} (h : cellv R i lo hi ≠ 0) :
    (lo.1 < (i.1 + 1 / 2) / R ∧ (i.1 - 1 / 2) / R < hi.1) ∧ (lo.2.1 < (i.2.1 + 1 / 2) / R ∧ (i.2.1 - 1 / 2) / R < hi.2.1) ∧
      lo.2.2 < (i.2.2 + 1 / 2) / R ∧ (i.2.2 - 1 / 2) / R < hi.2.2 :=
  ⟨ovl_ne (left_ne_zero_of_mul h), ovl_ne (left_ne_zero_of_mul (right_ne_zero_of_mul h)),
    ovl_ne (right_ne_zero_of_mul (right_ne_zero_of_mul h))⟩

theorem cellv_mono {R : ℕ} (i : Site) {lo hi lo' hi' : Vec3} (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    cellv R i lo' hi' ≤ cellv R i lo hi := by
  unfold cellv
  have h1 := ovl_nonneg lo'.1 hi'.1 ((i.1 - 1 / 2) / R) ((i.1 + 1 / 2) / R)
  have h2 := ovl_nonneg lo'.2.1 hi'.2.1 ((i.2.1 - 1 / 2) / R) ((i.2.1 + 1 / 2) / R)
  have h3 := ovl_nonneg lo'.2.2 hi'.2.2 ((i.2.2 - 1 / 2) / R) ((i.2.2 + 1 / 2) / R)
  exact mul_le_mul (ovl_mono hl.1 hh.1 _ _) (mul_le_mul (ovl_mono hl.2.1 hh.2.1 _ _) (ovl_mono hl.2.2 hh.2.2 _ _) h3
    (h2.trans (ovl_mono hl.2.1 hh.2.1 _ _))) (mul_nonneg h2 h3) (h1.trans (ovl_mono hl.1 hh.1 _ _))

/-- The share is the volume that stands in the definition of the step integral. -/
theorem cellv_eq_volume {R : ℕ} (hR : 1 ≤ R) (i : Site) (lo hi : Vec3) :
    (volume (box lo hi ∩ {x : Vec3 | |x.1 - i.1 / R| ≤ 1 / (2 * R) ∧ |x.2.1 - i.2.1 / R| ≤ 1 / (2 * R) ∧
      |x.2.2 - i.2.2 / R| ≤ 1 / (2 * R)})).toReal = cellv R i lo hi := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hcell : ∀ (n : ℤ) (t : ℝ), |t - n / R| ≤ 1 / (2 * R) ↔ (n - 1 / 2) / (R : ℝ) ≤ t ∧ t ≤ (n + 1 / 2) / (R : ℝ) := by
    intro n t
    rw [abs_le]
    have e1 : ((n : ℝ) - 1 / 2) / R = n / R - 1 / (2 * R) := by field_simp
    have e2 : ((n : ℝ) + 1 / 2) / R = n / R + 1 / (2 * R) := by field_simp
    rw [e1, e2]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e : box lo hi ∩ {x : Vec3 | |x.1 - i.1 / R| ≤ 1 / (2 * R) ∧ |x.2.1 - i.2.1 / R| ≤ 1 / (2 * R) ∧
      |x.2.2 - i.2.2 / R| ≤ 1 / (2 * R)} =
      Set.Icc (max lo.1 ((i.1 - 1 / 2) / R)) (min hi.1 ((i.1 + 1 / 2) / R)) ×ˢ
        (Set.Icc (max lo.2.1 ((i.2.1 - 1 / 2) / R)) (min hi.2.1 ((i.2.1 + 1 / 2) / R)) ×ˢ
          Set.Icc (max lo.2.2 ((i.2.2 - 1 / 2) / R)) (min hi.2.2 ((i.2.2 + 1 / 2) / R))) := by
    ext x
    simp only [box, Set.mem_inter_iff, Set.mem_Icc, Set.mem_setOf_eq, Set.mem_prod, hcell, Prod.le_def, max_le_iff, le_min_iff]
    tauto
  rw [e]
  change ((volume.prod (volume.prod volume)) _).toReal = _
  rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  unfold cellv ovl
  simp only [max_comm (0 : ℝ)]

/-- The cells fill a box. -/
theorem sum_cells {R : ℕ} (hR : 1 ≤ R) (N : ℕ) (lo hi : Vec3) (hlh : lo ≤ hi)
    (h1 : (-(N : ℝ) - 1 / 2) / R ≤ min lo.1 (min lo.2.1 lo.2.2)) (h2 : max hi.1 (max hi.2.1 hi.2.2) ≤ ((N : ℝ) + 1 / 2) / R) :
    ∑ i ∈ cube N, cellv R i lo hi = (hi.1 - lo.1) * ((hi.2.1 - lo.2.1) * (hi.2.2 - lo.2.2)) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have line : ∀ a b : ℝ, a ≤ b → (-(N : ℝ) - 1 / 2) / R ≤ a → b ≤ ((N : ℝ) + 1 / 2) / R →
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ovl a b ((n - 1 / 2) / R) ((n + 1 / 2) / R) = b - a := by
    intro a b hab h3 h4
    have := sum_ovl hab (fun n : ℤ => ((n : ℝ) - 1 / 2) / R) (fun n => by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hR0.le) N
    have e : ∀ n : ℤ, (((n + 1 : ℤ) : ℝ) - 1 / 2) / (R : ℝ) = ((n : ℝ) + 1 / 2) / R := fun n => by push_cast; ring
    simp only [e] at this
    rw [this]
    exact clamp_sub_eq hab (by push_cast; exact h3) (by push_cast; exact h4)
  unfold cube cellv
  rw [Finset.sum_product]
  simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  have g1 := (min_le_left _ _).trans' h1
  have g2 := (min_le_right _ _).trans' h1
  have g3 := (le_max_left _ _).trans h2
  have g4 := (le_max_right _ _).trans h2
  rw [line _ _ hlh.1 g1 g3, line _ _ hlh.2.1 ((min_le_left _ _).trans' g2) ((le_max_left _ _).trans g4),
    line _ _ hlh.2.2 ((min_le_right _ _).trans' g2) ((le_max_right _ _).trans g4)]

/-- The corners of the cube `j` of the grid of side `1/m`, shrunk by the share `s` at each side. -/
noncomputable def gridLo (m : ℕ) (s : ℝ) (j : Site) : Vec3 := ((j.1 + s) / m, (j.2.1 + s) / m, (j.2.2 + s) / m)

/-- The upper corner. -/
noncomputable def gridHi (m : ℕ) (s : ℝ) (j : Site) : Vec3 := ((j.1 + 1 - s) / m, (j.2.1 + 1 - s) / m, (j.2.2 + 1 - s) / m)

theorem grid_line {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) (n : ℤ) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ovl ((j + 0) / m) ((j + 1 - 0) / m) ((n - 1 / 2) / R) ((n + 1 / 2) / R) =
      clamp (((n : ℝ) - 1 / 2) / R) ((n + 1 / 2) / R) ((N + 1) / m) -
        clamp (((n : ℝ) - 1 / 2) / R) ((n + 1 / 2) / R) (-(N : ℝ) / m) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have := sum_ovl (a := ((n : ℝ) - 1 / 2) / R) (b := ((n : ℝ) + 1 / 2) / R)
    (div_le_div_of_nonneg_right (by linarith) hR0.le) (fun j : ℤ => (j : ℝ) / m) (fun j => by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hm0.le) N
  push_cast at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by rw [ovl_comm, add_zero, sub_zero]

theorem cell_len {R : ℕ} (n : ℤ) : ((n : ℝ) + 1 / 2) / R - ((n : ℝ) - 1 / 2) / R = 1 / R := by
  rw [← sub_div]; congr 1; ring

theorem sum_grid_le {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) (i : Site) (N : ℕ) :
    ∑ j ∈ cube N, cellv R i (gridLo m 0 j) (gridHi m 0 j) ≤ ((R : ℝ) ^ 3)⁻¹ := by
  have hR0 : (0 : ℝ) < R := by positivity
  have line : ∀ n : ℤ, ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ovl ((j + 0) / m) ((j + 1 - 0) / m) ((n - 1 / 2) / R) ((n + 1 / 2) / R) ≤
      1 / (R : ℝ) := fun n => by
    rw [grid_line hR hm]
    exact (clamp_sub_le (div_le_div_of_nonneg_right (by linarith) hR0.le)).trans_eq (cell_len n)
  have hnn : ∀ n : ℤ, 0 ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ovl ((j + 0) / m) ((j + 1 - 0) / m) ((n - 1 / 2) / R) ((n + 1 / 2) / R) :=
    fun n => Finset.sum_nonneg fun j _ => ovl_nonneg _ _ _ _
  unfold cube cellv gridLo gridHi
  rw [Finset.sum_product]
  simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  have e : ((R : ℝ) ^ 3)⁻¹ = 1 / R * (1 / R * (1 / R)) := by field_simp
  rw [e]
  have hR1 : (0 : ℝ) ≤ 1 / R := by positivity
  exact mul_le_mul (line _) (mul_le_mul (line _) (line _) (hnn _) hR1) (mul_nonneg (hnn _) (hnn _)) hR1

theorem sum_grid_eq {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) (i : Site) (N : ℕ)
    (h1 : ∀ n ∈ ({i.1, i.2.1, i.2.2} : Finset ℤ), -(N : ℝ) / m ≤ ((n : ℝ) - 1 / 2) / R ∧ ((n : ℝ) + 1 / 2) / R ≤ (N + 1) / m) :
    ∑ j ∈ cube N, cellv R i (gridLo m 0 j) (gridHi m 0 j) = ((R : ℝ) ^ 3)⁻¹ := by
  have hR0 : (0 : ℝ) < R := by positivity
  have line : ∀ n ∈ ({i.1, i.2.1, i.2.2} : Finset ℤ),
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ovl ((j + 0) / m) ((j + 1 - 0) / m) ((n - 1 / 2) / R) ((n + 1 / 2) / R) = 1 / (R : ℝ) := by
    intro n hn
    rw [grid_line hR hm, clamp_sub_eq (div_le_div_of_nonneg_right (by linarith) hR0.le) (h1 n hn).1 (h1 n hn).2, cell_len]
  unfold cube cellv gridLo gridHi
  rw [Finset.sum_product]
  simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [line _ (by simp), line _ (by simp), line _ (by simp)]
  field_simp

end ReadingsAux
end IsingCompleteness
