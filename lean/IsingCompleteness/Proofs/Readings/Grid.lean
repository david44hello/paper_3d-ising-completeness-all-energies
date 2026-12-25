-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Boxes
public import IsingCompleteness.Proofs.Readings.Local

/-!
# The boxes of a grid around the boundary, and the readings that belong to them
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

/-- The rescaled position of a site. -/
noncomputable def pos (R : ℕ) (i : Site) : Vec3 := ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)

/-- The share of the cell of `i` in the shrunk box `c`. -/
noncomputable def gv (m : ℕ) (s : ℝ) {r : ℕ} (e : Fin r → Site) (R : ℕ) (i : Site) (c : Fin r) : ℝ :=
  cellv R i (gridLo m s (e c)) (gridHi m s (e c))

/-- The share of the cell of `i` in the rest of the grid cube `c`. -/
noncomputable def gw (m : ℕ) (s : ℝ) {r : ℕ} (e : Fin r → Site) (R : ℕ) (i : Site) (c : Fin r) : ℝ :=
  cellv R i (gridLo m 0 (e c)) (gridHi m 0 (e c)) - gv m s e R i c

theorem grid_le {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (j : Site) : gridLo m 0 j ≤ gridLo m s j ∧ gridHi m s j ≤ gridHi m 0 j := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simp only [gridLo, gridHi, Prod.le_def]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> exact div_le_div_of_nonneg_right (by linarith) hm

theorem gv_nonneg (m : ℕ) (s : ℝ) {r : ℕ} (e : Fin r → Site) (R : ℕ) (i : Site) (c : Fin r) : 0 ≤ gv m s e R i c :=
  cellv_nonneg _ _ _ _

theorem gw_nonneg {m : ℕ} {s : ℝ} (hs : 0 ≤ s) {r : ℕ} (e : Fin r → Site) (R : ℕ) (i : Site) (c : Fin r) :
    0 ≤ gw m s e R i c :=
  sub_nonneg.2 (cellv_mono i (grid_le hs (e c)).1 (grid_le hs (e c)).2)

theorem gv_add_gw (m : ℕ) (s : ℝ) {r : ℕ} (e : Fin r → Site) (R : ℕ) (i : Site) (c : Fin r) :
    gv m s e R i c + gw m s e R i c = cellv R i (gridLo m 0 (e c)) (gridHi m 0 (e c)) := by unfold gw; ring

/-- The number `a` bounds the region of interest. -/
def Bounded (a : ℕ) (u : ℝ) (lo hi : Vec3) : Prop :=
  (-(a : ℝ) + 8 * u + 1 ≤ lo.1 ∧ hi.1 ≤ a - 8 * u - 1) ∧ (-(a : ℝ) + 8 * u + 1 ≤ lo.2.1 ∧ hi.2.1 ≤ a - 8 * u - 1) ∧
    -(a : ℝ) + 8 * u + 1 ≤ lo.2.2 ∧ hi.2.2 ≤ a - 8 * u - 1

section
variable {lo hi : Vec3} {u : ℝ} {a m R : ℕ} {s : ℝ}

theorem corner_mem (hm : 1 ≤ m) (j : Site) : gridLo m 0 j ∈ box (gridLo m 0 j) (gridHi m 0 j) ∧
    gridHi m 0 j ∈ box (gridLo m 0 j) (gridHi m 0 j) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have h : gridLo m 0 j ≤ gridHi m 0 j := by
    simp only [gridLo, gridHi, Prod.le_def]
    refine ⟨?_, ?_, ?_⟩ <;> exact div_le_div_of_nonneg_right (by linarith) hm0.le
  exact ⟨⟨le_rfl, h⟩, ⟨h, le_rfl⟩⟩

/-- A site whose cell meets a cube of the grid is close to its lower corner. -/
theorem near_corner (hR : 1 ≤ R) {i j : Site} (h : cellv R i (gridLo m 0 j) (gridHi m 0 j) ≠ 0) :
    |(pos R i).1 - (gridLo m 0 j).1| ≤ 1 / m + 1 / R ∧ |(pos R i).2.1 - (gridLo m 0 j).2.1| ≤ 1 / m + 1 / R ∧
      |(pos R i).2.2 - (gridLo m 0 j).2.2| ≤ 1 / m + 1 / R := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hR1 : (0 : ℝ) < 1 / R := by positivity
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := cellv_ne h
  simp only [gridLo, gridHi, pos] at *
  have e1 : ∀ n : ℤ, ((n : ℝ) + 1 / 2) / R = n / R + 1 / 2 * (1 / R) := fun n => by ring
  have e2 : ∀ n : ℤ, ((n : ℝ) - 1 / 2) / R = n / R - 1 / 2 * (1 / R) := fun n => by ring
  have e3 : ∀ n : ℤ, ((n : ℝ) + 1 - 0) / m = (n + 0) / m + 1 / m := fun n => by ring
  rw [e1] at h1 h3 h5
  rw [e2, e3] at h2 h4 h6
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- All facts on the shares of the cells that the probabilistic part uses. -/
structure GridFacts (lo hi : Vec3) (u : ℝ) (a m R : ℕ) (s : ℝ) : Prop where
  bdd : Bounded a u lo hi
  u_pos : 0 < u
  m_pos : 1 ≤ m
  m_le : m ≤ R
  s_pos : 0 < s
  s_le : s ≤ 1 / 4
  small : 1 / (m : ℝ) + 1 / R ≤ u

/-- The shrunk cubes are disjoint. -/
theorem grid_disjoint (hm : 1 ≤ m) (hs : 0 < s) {j j' : Site} (h : j ≠ j') :
    Disjoint (box (gridLo m s j) (gridHi m s j)) (box (gridLo m s j') (gridHi m s j')) := by
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Set.disjoint_left]
  intro x hx hx'
  have key : ∀ (n n' : ℤ) (t : ℝ), (n + s) / (m : ℝ) ≤ t → t ≤ (n + 1 - s) / m → (n' + s) / (m : ℝ) ≤ t → t ≤ (n' + 1 - s) / m → n = n' := by
    intro n n' t h1 h2 h3 h4
    have h5 := (div_le_div_iff_of_pos_right hm0).1 (h1.trans h4)
    have h6 := (div_le_div_iff_of_pos_right hm0).1 (h3.trans h2)
    have h7 : (n : ℝ) < n' + 1 := by linarith
    have h8 : (n' : ℝ) < n + 1 := by linarith
    have h7' : n < n' + 1 := by exact_mod_cast h7
    have h8' : n' < n + 1 := by exact_mod_cast h8
    omega
  simp only [box, Set.mem_Icc, Prod.le_def, gridLo, gridHi] at hx hx'
  exact h (Prod.ext (key _ _ _ hx.1.1 hx.2.1 hx'.1.1 hx'.2.1) (Prod.ext (key _ _ _ hx.1.2.1 hx.2.2.1 hx'.1.2.1 hx'.2.2.1)
    (key _ _ _ hx.1.2.2 hx.2.2.2 hx'.1.2.2 hx'.2.2.2)))

end

end ReadingsAux
end IsingCompleteness
