-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.MetricSpace.Thickening
public import IsingCompleteness.Proofs.Readings.Patches
public import IsingCompleteness.Rows.Rn.Data

/-!
# The grid around compact sets in the copies, and the patches along the zero set of a height function

The boxes that are read lie close to the compact sets `F i` in the copies `i : ι`. A system puts the copy `i` into the copy `γ i : κ`, and it has a height function `δ j`
in every copy `j : κ`: it changes at most by the distance, it is small exactly close to the sets `F i` with `γ i = j`, and it is very negative outside of a bounded set.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

/-! ### Height functions -/

/-- `δ` changes at most by the distance in the maximum norm. -/
def Lip1 (δ : Vec3 → ℝ) : Prop :=
  ∀ (x y : Vec3) (e : ℝ), |x.1 - y.1| ≤ e → |x.2.1 - y.2.1| ≤ e → |x.2.2 - y.2.2| ≤ e → |δ x - δ y| ≤ e

/-- The point lies in the cube of radius `a`. -/
def InCube (a : ℕ) (x : Vec3) : Prop := (-(a : ℝ) ≤ x.1 ∧ x.1 ≤ a) ∧ (-(a : ℝ) ≤ x.2.1 ∧ x.2.1 ≤ a) ∧ -(a : ℝ) ≤ x.2.2 ∧ x.2.2 ≤ a

section
variable {δ : Vec3 → ℝ} {u : ℝ} {a R M : ℕ}

theorem pos_lipN (hl : Lip1 δ) (hR : 1 ≤ R) (x y : Site) : |δ (pos R x) - δ (pos R y)| ≤ (siteDist x y : ℝ) / R := by
  have hR0 : (0 : ℝ) < R := by positivity
  have key : ∀ m n : ℤ, |m - n| ≤ siteDist x y → |(m : ℝ) / R - (n : ℝ) / R| ≤ (siteDist x y : ℝ) / R := by
    intro m n h
    rw [← sub_div, abs_div, abs_of_pos hR0]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    exact_mod_cast h
  exact hl _ _ _ (key _ _ (le_max_left _ _)) (key _ _ ((le_max_left _ _).trans (le_max_right _ _)))
    (key _ _ ((le_max_right _ _).trans (le_max_right _ _)))

/-- The sites that are not far outside lie in a cube. -/
theorem mem_cube_of_height (hB : ∀ x, -(8 * u + 1) ≤ δ x → InCube a x) (hR : 1 ≤ R) {x : Site} (hx : -(8 * u + 1) ≤ δ (pos R x)) :
    x ∈ cube (a * R) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have h1 := hB _ hx
  have key : ∀ n : ℤ, -(a : ℝ) ≤ (n : ℝ) / R → (n : ℝ) / R ≤ a → -((a * R : ℕ) : ℤ) ≤ n ∧ n ≤ ((a * R : ℕ) : ℤ) := by
    intro n h2 h3
    rw [le_div_iff₀ hR0] at h2
    rw [div_le_iff₀ hR0] at h3
    constructor
    · have : (-((a * R : ℕ) : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ (((a * R : ℕ) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  rw [mem_cube]
  exact ⟨key _ h1.1.1 h1.1.2, key _ h1.2.1.1 h1.2.1.2, key _ h1.2.2.1 h1.2.2.2⟩

open Classical in
/-- The points of a grid of width `1/M` close to the zero set. -/
noncomputable def patchSetN (δ : Vec3 → ℝ) (a M : ℕ) : Finset Site := (cube (a * M)).filter fun g => |δ (pos M g)| ≤ 2 / M

theorem mem_patchSetN {g : Site} : g ∈ patchSetN δ a M ↔ g ∈ cube (a * M) ∧ |δ (pos M g)| ≤ 2 / M := by
  classical
  simp only [patchSetN, Finset.mem_filter]

theorem patch_nearN (hl : Lip1 δ) (hR : 1 ≤ R) {g x : Site} (hg : g ∈ patchSetN δ a M) {D : ℕ}
    (hx : x ∈ cubeAt (patchCenter R M g) D) : |δ (pos R x)| ≤ 2 / M + D / R + 1 / R := by
  have hR0 : (0 : ℝ) < R := by positivity
  rw [mem_cubeAt, mem_cube] at hx
  simp only [patchCenter, Prod.fst_sub, Prod.snd_sub] at hx
  have key : ∀ n k : ℤ, -(D : ℤ) ≤ n - ⌊(R : ℝ) * k / M⌋ → n - ⌊(R : ℝ) * k / M⌋ ≤ D →
      |(n : ℝ) / R - (k : ℝ) / M| ≤ D / R + 1 / R := by
    intro n k h1 h2
    have h3 := Int.floor_le ((R : ℝ) * k / M)
    have h4 := Int.lt_floor_add_one ((R : ℝ) * k / M)
    have h1' : -(D : ℝ) ≤ (n : ℝ) - (⌊(R : ℝ) * k / M⌋ : ℝ) := by exact_mod_cast h1
    have h2' : (n : ℝ) - (⌊(R : ℝ) * k / M⌋ : ℝ) ≤ D := by exact_mod_cast h2
    have e : (n : ℝ) / R - (k : ℝ) / M = (n - (R : ℝ) * k / M) / R := by field_simp
    rw [e, abs_div, abs_of_pos hR0, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    rw [abs_le]
    constructor <;> linarith
  have h5 := hl (pos R x) (pos M g) _ (key _ _ hx.1.1 hx.1.2) (key _ _ hx.2.1.1 hx.2.1.2) (key _ _ hx.2.2.1 hx.2.2.2)
  have h6 := abs_sub_abs_le_abs_sub (δ (pos R x)) (δ (pos M g))
  linarith [(mem_patchSetN.1 hg).2]

theorem patch_coverN (hl : Lip1 δ) (hB : ∀ x, -(8 * u + 1) ≤ δ x → InCube a x) (hu : 0 < u) (hM2 : 2 ≤ M) (hMR : M ≤ R) {x : Site}
    (hx : |δ (pos R x)| ≤ 1 / R) : ∃ g ∈ patchSetN δ a M, x ∈ cubeAt (patchCenter R M g) (⌈(R : ℝ) / M⌉₊ + 1) := by
  have hM : 1 ≤ M := by omega
  have hR : 1 ≤ R := hM.trans hMR
  have hR0 : (0 : ℝ) < R := by positivity
  have hM0 : (0 : ℝ) < M := by positivity
  have hRM : (1 : ℝ) / R ≤ 1 / M := one_div_le_one_div_of_le hM0 (by exact_mod_cast hMR)
  have hM1 : (1 : ℝ) / M ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hM2)
  let g : Site := (⌊(M : ℝ) * x.1 / R⌋, ⌊(M : ℝ) * x.2.1 / R⌋, ⌊(M : ℝ) * x.2.2 / R⌋)
  have key : ∀ n : ℤ, |(⌊(M : ℝ) * n / R⌋ : ℝ) / M - (n : ℝ) / R| ≤ 1 / M := by
    intro n
    have h3 := Int.floor_le ((M : ℝ) * n / R)
    have h4 := Int.lt_floor_add_one ((M : ℝ) * n / R)
    have e : (⌊(M : ℝ) * n / R⌋ : ℝ) / M - (n : ℝ) / R = (⌊(M : ℝ) * n / R⌋ - (M : ℝ) * n / R) / M := by field_simp
    rw [e, abs_div, abs_of_pos hM0]
    refine div_le_div_of_nonneg_right ?_ hM0.le
    rw [abs_le]
    constructor <;> linarith
  have h5 := hl (pos M g) (pos R x) _ (key _) (key _) (key _)
  have h6 := abs_sub_abs_le_abs_sub (δ (pos M g)) (δ (pos R x))
  have h8 : (2 : ℝ) / M = 1 / M + 1 / M := by ring
  have h7 : |δ (pos M g)| ≤ 2 / M := by linarith
  refine ⟨g, mem_patchSetN.2 ⟨mem_cube_of_height hB hM ?_, h7⟩, ?_⟩
  · have := (abs_le.1 h7).1
    linarith
  · have key2 : ∀ n : ℤ, -((⌈(R : ℝ) / M⌉₊ + 1 : ℕ) : ℤ) ≤ n - ⌊(R : ℝ) * (⌊(M : ℝ) * n / R⌋ : ℤ) / M⌋ ∧
        n - ⌊(R : ℝ) * (⌊(M : ℝ) * n / R⌋ : ℤ) / M⌋ ≤ ((⌈(R : ℝ) / M⌉₊ + 1 : ℕ) : ℤ) := by
      intro n
      set k := ⌊(M : ℝ) * n / R⌋ with hk
      have h1 := Int.floor_le ((R : ℝ) * k / M)
      have h2 := Int.lt_floor_add_one ((R : ℝ) * k / M)
      have h3 := Nat.le_ceil ((R : ℝ) / M)
      have h4 := key n
      rw [← hk] at h4
      have h5 : |(R : ℝ) * k / M - n| ≤ R / M := by
        have e : (R : ℝ) * k / M - n = R * ((k : ℝ) / M - n / R) := by field_simp
        rw [e, abs_mul, abs_of_pos hR0, div_eq_mul_one_div (R : ℝ) M]
        exact mul_le_mul_of_nonneg_left h4 hR0.le
      rw [abs_le] at h5
      constructor
      · have : (-((⌈(R : ℝ) / M⌉₊ + 1 : ℕ) : ℤ) : ℝ) ≤ ((n - ⌊(R : ℝ) * (k : ℤ) / M⌋ : ℤ) : ℝ) := by
          push_cast; linarith [h5.1, h5.2]
        exact_mod_cast this
      · have : ((n - ⌊(R : ℝ) * (k : ℤ) / M⌋ : ℤ) : ℝ) ≤ (((⌈(R : ℝ) / M⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
          push_cast; linarith [h5.1, h5.2]
        exact_mod_cast this
    rw [mem_cubeAt, mem_cube]
    exact ⟨key2 x.1, key2 x.2.1, key2 x.2.2⟩

end

/-! ### The boxes -/

/-- The height functions `δ` belong to the sets `F i`, put into the copies `γ i`. -/
structure Heights {ι κ : Type} (F : ι → Set Vec3) (γ : ι → κ) (δ : κ → Vec3 → ℝ) (u : ℝ) (a : ℕ) : Prop where
  lip : ∀ j, Lip1 (δ j)
  bdd : ∀ j x, -(8 * u + 1) ≤ δ j x → InCube a x
  near : ∀ i x, x ∈ Metric.cthickening (4 * u) (F i) → |δ (γ i) x| ≤ 4 * u
  of_near : ∀ j x, |δ j x| ≤ 2 * u → ∃ i, γ i = j ∧ x ∈ Metric.cthickening (2 * u) (F i)
  sep : ∀ i i', i ≠ i' → γ i = γ i' → Disjoint (Metric.cthickening (4 * u) (F i)) (Metric.cthickening (4 * u) (F i'))

open Classical in
/-- The cubes of the grid close to the sets `F i`. -/
noncomputable def shellN {ι : Type} [Fintype ι] (F : ι → Set Vec3) (u : ℝ) (a m : ℕ) : Finset (ι × Site) :=
  (Finset.univ ×ˢ cube (a * m)).filter fun z => box (gridLo m 0 z.2) (gridHi m 0 z.2) ⊆ Metric.cthickening (4 * u) (F z.1)

/-- The numbering of a finite set. -/
noncomputable def numN {X : Type} (J : Finset X) (c : Fin J.card) : X := (J.equivFin.symm c).1

theorem numN_mem {X : Type} (J : Finset X) (c : Fin J.card) : numN J c ∈ J := (J.equivFin.symm c).2

theorem numN_inj {X : Type} (J : Finset X) : Function.Injective (numN J) := fun _ _ h => J.equivFin.symm.injective (Subtype.ext h)

theorem numN_surj {X : Type} (J : Finset X) {x : X} (hx : x ∈ J) : ∃ c, numN J c = x :=
  ⟨J.equivFin ⟨x, hx⟩, by unfold numN; rw [Equiv.symm_apply_apply]⟩

theorem sum_numN {X : Type} (J : Finset X) (f : X → ℝ) : ∑ c, f (numN J c) = ∑ j ∈ J, f j := by
  unfold numN
  rw [Equiv.sum_comp J.equivFin.symm fun j : J => f j.1, Finset.sum_coe_sort]

section
variable {ι κ : Type} [Fintype ι] {F : ι → Set Vec3} {γ : ι → κ} {δ : κ → Vec3 → ℝ} {u : ℝ} {a m R : ℕ} {s : ℝ}

theorem mem_shellN {z : ι × Site} : z ∈ shellN F u a m ↔
    z.2 ∈ cube (a * m) ∧ box (gridLo m 0 z.2) (gridHi m 0 z.2) ⊆ Metric.cthickening (4 * u) (F z.1) := by
  classical
  simp only [shellN, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]

theorem shellN_card (hm : 1 ≤ m) : ((shellN F u a m).card : ℝ) ≤ Fintype.card ι * ((2 * a + 1) * m) ^ 3 := by
  classical
  have h3 : (shellN F u a m).card ≤ ((Finset.univ : Finset ι) ×ˢ cube (a * m)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_product, card_cube, Finset.card_univ] at h3
  have h4 : ((shellN F u a m).card : ℝ) ≤ Fintype.card ι * (2 * (a * m) + 1) ^ 3 := by exact_mod_cast h3
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (Nat.cast_nonneg _))
  linarith

/-- The copy of a box in the system `γ`. -/
noncomputable def boxCopy (F : ι → Set Vec3) (γ : ι → κ) (u : ℝ) (a m : ℕ) (c : Fin (shellN F u a m).card) : κ :=
  γ (numN (shellN F u a m) c).1

/-- The cube of the grid of a box. -/
noncomputable def boxSite (F : ι → Set Vec3) (u : ℝ) (a m : ℕ) (c : Fin (shellN F u a m).card) : Site := (numN (shellN F u a m) c).2

/-- The volume of a shrunk cube of the grid. -/
theorem sum_boxN (hm : 1 ≤ m) (hR : 1 ≤ R) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) {j : Site} (h1 : InCube a (gridLo m 0 j))
    (h2 : InCube a (gridHi m 0 j)) :
    ∑ i ∈ cube (a * R), cellv R i (gridLo m s j) (gridHi m s j) = ((1 - 2 * s) / m) ^ 3 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hR0 : (0 : ℝ) < R := by positivity
  obtain ⟨⟨b1, -⟩, ⟨b3, -⟩, b5, -⟩ := h1
  obtain ⟨⟨-, b2⟩, ⟨-, b4⟩, -, b6⟩ := h2
  have hle := grid_le (m := m) hs0 j
  have hlh : gridLo m s j ≤ gridHi m s j := by
    simp only [gridLo, gridHi, Prod.le_def]
    refine ⟨?_, ?_, ?_⟩ <;> exact div_le_div_of_nonneg_right (by linarith) hm0.le
  have e1 : (-((a * R : ℕ) : ℝ) - 1 / 2) / R ≤ -a := by
    rw [div_le_iff₀ hR0]; push_cast; linarith
  have e2 : (a : ℝ) ≤ (((a * R : ℕ) : ℝ) + 1 / 2) / R := by
    rw [le_div_iff₀ hR0]; push_cast; linarith
  rw [sum_cells hR (a * R) _ _ hlh
    (le_min (e1.trans (b1.trans hle.1.1)) (le_min (e1.trans (b3.trans hle.1.2.1)) (e1.trans (b5.trans hle.1.2.2))))
    (max_le ((hle.2.1.trans b2).trans e2) (max_le ((hle.2.2.1.trans b4).trans e2) ((hle.2.2.2.trans b6).trans e2)))]
  simp only [gridLo, gridHi]
  field_simp
  ring

theorem gv_closeN {r : ℕ} (e : Fin r → Site) (hm : 1 ≤ m) (hmR : m ≤ R) (hs : 0 < s) (c : Fin r) (i i' : Site)
    (h : gv m s e R i c ≠ 0) (h' : gv m s e R i' c ≠ 0) : i' - i ∈ cube ⌊2 * (R : ℝ) / m⌋₊ := by
  have hR0 : (0 : ℝ) < R := by have := hm.trans hmR; positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have key : ∀ (x y : ℤ) (l l' : ℝ), l' ≤ l + 1 / m → l < ((x : ℝ) + 1 / 2) / R → ((y : ℝ) - 1 / 2) / R < l' →
      y - x ≤ (⌊2 * (R : ℝ) / m⌋₊ : ℤ) := by
    intro x y l l' h1 h2 h3
    have h4 : ((y - x : ℤ) : ℝ) ≤ 2 * (R : ℝ) / m := by
      have h5 : ((y : ℝ) - 1 / 2) / R < ((x : ℝ) + 1 / 2) / R + 1 / m := by linarith
      have h6 : (y : ℝ) - 1 / 2 < (x : ℝ) + 1 / 2 + R / m := by
        have := mul_lt_mul_of_pos_right h5 hR0
        rw [add_mul, div_mul_cancel₀ _ hR0.ne', div_mul_cancel₀ _ hR0.ne', one_div_mul_eq_div] at this
        exact this
      have h7 : (1 : ℝ) ≤ R / m := by rw [one_le_div hm0]; exact_mod_cast hmR
      have h8 : 2 * (R : ℝ) / m = R / m + R / m := by ring
      push_cast
      linarith
    by_cases h9 : y - x ≤ 0
    · exact h9.trans (Int.natCast_nonneg _)
    · push Not at h9
      have h10 : (((y - x).toNat : ℕ) : ℝ) ≤ 2 * (R : ℝ) / m := by
        have : (((y - x).toNat : ℕ) : ℤ) = y - x := Int.toNat_of_nonneg h9.le
        have h11 : (((y - x).toNat : ℕ) : ℝ) = ((y - x : ℤ) : ℝ) := by exact_mod_cast this
        rw [h11]; exact h4
      have := Nat.le_floor h10
      omega
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := cellv_ne h
  obtain ⟨⟨h1', h2'⟩, ⟨h3', h4'⟩, h5', h6'⟩ := cellv_ne h'
  have hwid : ∀ n : ℤ, ((n : ℝ) + 1 - s) / m ≤ (n + s) / m + 1 / m := fun n => by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hm0.le
  simp only [gridLo, gridHi] at *
  rw [mem_cube]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have k1 := key _ _ _ _ (hwid _) h1 h2'
  have k2 := key _ _ _ _ (hwid _) h1' h2
  have k3 := key _ _ _ _ (hwid _) h3 h4'
  have k4 := key _ _ _ _ (hwid _) h3' h4
  have k5 := key _ _ _ _ (hwid _) h5 h6'
  have k6 := key _ _ _ _ (hwid _) h5' h6
  omega

/-- All facts on the shares of the cells that the probabilistic part uses. -/
structure GridN (F : ι → Set Vec3) (γ : ι → κ) (δ : κ → Vec3 → ℝ) (u : ℝ) (a m R : ℕ) (s : ℝ) : Prop extends Heights F γ δ u a where
  u_pos : 0 < u
  m_pos : 1 ≤ m
  m_le : m ≤ R
  s_pos : 0 < s
  s_le : s ≤ 1 / 4
  small : 1 / (m : ℝ) + 1 / R ≤ u

namespace GridN
variable (g : GridN F γ δ u a m R s)
include g

theorem R_pos : 1 ≤ R := g.m_pos.trans g.m_le

theorem height_box {z : ι × Site} (hz : z ∈ shellN F u a m) {x : Vec3} (hx : x ∈ box (gridLo m 0 z.2) (gridHi m 0 z.2)) :
    |δ (γ z.1) x| ≤ 4 * u := g.near _ _ ((mem_shellN.1 hz).2 hx)

theorem inCube_box {z : ι × Site} (hz : z ∈ shellN F u a m) : InCube a (gridLo m 0 z.2) ∧ InCube a (gridHi m 0 z.2) := by
  have h1 := abs_le.1 (g.height_box hz (corner_mem g.m_pos z.2).1)
  have h2 := abs_le.1 (g.height_box hz (corner_mem g.m_pos z.2).2)
  have := g.u_pos
  exact ⟨g.bdd _ _ (by linarith [h1.1]), g.bdd _ _ (by linarith [h2.1])⟩

/-- The bounds of the shrunk boxes. -/
theorem box_bounds (c : Fin (shellN F u a m).card) :
    (-(a : ℝ) ≤ (gridLo m s (boxSite F u a m c)).1 ∧ (gridHi m s (boxSite F u a m c)).1 ≤ a) ∧
      (-(a : ℝ) ≤ (gridLo m s (boxSite F u a m c)).2.1 ∧ (gridHi m s (boxSite F u a m c)).2.1 ≤ a) ∧
      -(a : ℝ) ≤ (gridLo m s (boxSite F u a m c)).2.2 ∧ (gridHi m s (boxSite F u a m c)).2.2 ≤ a := by
  obtain ⟨h1, h2⟩ := g.inCube_box (numN_mem _ c)
  have hle := grid_le (m := m) g.s_pos.le (boxSite F u a m c)
  exact ⟨⟨h1.1.1.trans hle.1.1, hle.2.1.trans h2.1.2⟩, ⟨h1.2.1.1.trans hle.1.2.1, hle.2.2.1.trans h2.2.1.2⟩,
    h1.2.2.1.trans hle.1.2.2, hle.2.2.2.trans h2.2.2.2⟩

theorem tot_eq (c : Fin (shellN F u a m).card) : tot a R (gv m s (boxSite F u a m) R) c = ((1 - 2 * s) / m) ^ 3 :=
  sum_boxN g.m_pos g.R_pos g.s_pos.le g.s_le (g.inCube_box (numN_mem _ c)).1 (g.inCube_box (numN_mem _ c)).2

theorem tot_ge (c : Fin (shellN F u a m).card) : 1 / (8 * (m : ℝ) ^ 3) ≤ tot a R (gv m s (boxSite F u a m) R) c := by
  have hm0 : (0 : ℝ) < m := by have := g.m_pos; positivity
  rw [g.tot_eq, div_pow]
  have h1 : (1 / 2 : ℝ) ^ 3 ≤ (1 - 2 * s) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [g.s_le]) 3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  nlinarith

theorem tot_pos (c : Fin (shellN F u a m).card) : 0 < tot a R (gv m s (boxSite F u a m) R) c := by
  have hm0 : (0 : ℝ) < m := by have := g.m_pos; positivity
  exact lt_of_lt_of_le (by positivity) (g.tot_ge c)

theorem gv_support {i : Site} {c : Fin (shellN F u a m).card} (h : gv m s (boxSite F u a m) R i c ≠ 0) :
    |δ (boxCopy F γ u a m c) (pos R i)| ≤ 5 * u := by
  have h0 : cellv R i (gridLo m 0 (boxSite F u a m c)) (gridHi m 0 (boxSite F u a m c)) ≠ 0 := fun h0 => h (le_antisymm (by
    rw [← h0]
    exact cellv_mono i (grid_le g.s_pos.le _).1 (grid_le g.s_pos.le _).2) (gv_nonneg _ _ _ _ _ _))
  obtain ⟨h1, h2, h3⟩ := near_corner g.R_pos h0
  have h4 := g.lip (boxCopy F γ u a m c) _ _ _ h1 h2 h3
  have h5 := g.height_box (numN_mem _ c) (corner_mem g.m_pos (boxSite F u a m c)).1
  have h6 := abs_sub_abs_le_abs_sub (δ (boxCopy F γ u a m c) (pos R i)) (δ (boxCopy F γ u a m c) (gridLo m 0 (boxSite F u a m c)))
  have h7 : |δ (boxCopy F γ u a m c) (gridLo m 0 (boxSite F u a m c))| ≤ 4 * u := h5
  linarith [g.small]

section
variable [Fintype κ] [DecidableEq κ]

/-- The cubes of the grid that are read in the copy `j`. -/
theorem cvol_eq (j : κ) (i : Site) : cvol (fibv (boxCopy F γ u a m) (gv m s (boxSite F u a m) R) j)
      (fibv (boxCopy F γ u a m) (gw m s (boxSite F u a m) R) j) i =
    ∑ p ∈ ((shellN F u a m).filter fun z => γ z.1 = j).image Prod.snd, cellv R i (gridLo m 0 p) (gridHi m 0 p) := by
  rw [fib_cvol]
  simp only [gv_add_gw]
  rw [Finset.sum_image, Finset.sum_filter]
  · exact sum_numN (shellN F u a m) fun z => if γ z.1 = j then cellv R i (gridLo m 0 z.2) (gridHi m 0 z.2) else 0
  · intro z hz z' hz' h
    rw [Finset.mem_coe, Finset.mem_filter] at hz hz'
    by_contra hne
    have h1 : z.1 ≠ z'.1 := fun h1 => hne (Prod.ext h1 h)
    have h2 := (mem_shellN.1 hz.1).2 (corner_mem g.m_pos z.2).1
    have h3 := (mem_shellN.1 hz'.1).2 (corner_mem g.m_pos z'.2).1
    rw [show z'.2 = z.2 from h.symm] at h3
    exact Set.disjoint_left.1 (g.sep _ _ h1 (hz.2.trans hz'.2.symm)) h2 h3

omit g [Fintype κ] in
theorem image_sub (j : κ) : ((shellN F u a m).filter fun z => γ z.1 = j).image Prod.snd ⊆ cube (a * m) := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
  exact (mem_shellN.1 (Finset.mem_filter.1 hz).1).1

theorem cvol_le (j : κ) (i : Site) : cvol (fibv (boxCopy F γ u a m) (gv m s (boxSite F u a m) R) j)
      (fibv (boxCopy F γ u a m) (gw m s (boxSite F u a m) R) j) i ≤ ((R : ℝ) ^ 3)⁻¹ := by
  rw [g.cvol_eq]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (image_sub j) fun j _ _ => cellv_nonneg _ _ _ _)
    (sum_grid_le g.R_pos g.m_pos i (a * m))

/-- The cells close to the zero set are observed completely. -/
theorem cvol_full {j : κ} {i : Site} (hi' : |δ j (pos R i)| ≤ 2 * u) :
    cvol (fibv (boxCopy F γ u a m) (gv m s (boxSite F u a m) R) j)
      (fibv (boxCopy F γ u a m) (gw m s (boxSite F u a m) R) j) i = ((R : ℝ) ^ 3)⁻¹ := by
  have hR0 : (0 : ℝ) < R := by have := g.R_pos; positivity
  have hm0 : (0 : ℝ) < m := by have := g.m_pos; positivity
  have hR1 : (1 : ℝ) / R ≤ 1 := by rw [div_le_one hR0]; exact_mod_cast g.R_pos
  have hR2 : (0 : ℝ) < 1 / R := by positivity
  have hu := g.u_pos
  obtain ⟨i₀, hi₀, hF⟩ := g.of_near j _ hi'
  rw [g.cvol_eq, ← sum_grid_eq g.R_pos g.m_pos i (a * m)]
  · refine Finset.sum_subset (image_sub j) fun p hp hp' => ?_
    by_contra h
    refine hp' (Finset.mem_image.2 ⟨(i₀, p), Finset.mem_filter.2 ⟨mem_shellN.2 ⟨hp, fun x hx => ?_⟩, hi₀⟩, rfl⟩)
    obtain ⟨h1, h2, h3⟩ := near_corner g.R_pos h
    have e3 : ∀ n : ℤ, ((n : ℝ) + 1 - 0) / m = (n + 0) / m + 1 / m := fun n => by ring
    simp only [box, Set.mem_Icc, Prod.le_def, gridLo, gridHi, e3] at hx
    obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := hx
    simp only [gridLo] at h1 h2 h3
    rw [abs_le] at h1 h2 h3
    have hd : dist x (pos R i) ≤ 2 * u := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le (abs_le.2 ⟨?_, ?_⟩) (max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [g.small]
    have h4 := Metric.cthickening_cthickening_subset (by linarith : 0 ≤ 2 * u) (by linarith : 0 ≤ 2 * u) (F i₀)
      (Metric.mem_cthickening_of_dist_le x (pos R i) (2 * u) _ hF hd)
    rwa [show 2 * u + 2 * u = 4 * u by ring] at h4
  · -- the cell of the site lies in the range of the grid
    have hl := abs_le.1 hi'
    have shift : ∀ t : ℝ, |t| ≤ 1 / R → InCube a ((pos R i).1 + t, (pos R i).2.1 + t, (pos R i).2.2 + t) := by
      intro t ht
      have h1 := g.lip j ((pos R i).1 + t, (pos R i).2.1 + t, (pos R i).2.2 + t) (pos R i) (1 / R)
        (by simpa using ht) (by simpa using ht) (by simpa using ht)
      exact g.bdd j _ (by linarith [(abs_le.1 h1).1, hl.1])
    have s1 := shift (-(1 / 2 * (1 / R))) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have s2 := shift (1 / 2 * (1 / R)) (by rw [abs_of_pos (by positivity)]; linarith)
    simp only [InCube, pos] at s1 s2
    have e1 : ∀ n : ℤ, ((n : ℝ) + 1 / 2) / R = n / R + 1 / 2 * (1 / R) := fun n => by ring
    have e2 : ∀ n : ℤ, ((n : ℝ) - 1 / 2) / R = n / R - 1 / 2 * (1 / R) := fun n => by ring
    have e4 : -((a * m : ℕ) : ℝ) / m = -a := by push_cast; field_simp
    have e5 : (((a * m : ℕ) : ℝ) + 1) / m = a + 1 / m := by push_cast; field_simp
    have hm1 : (0 : ℝ) < 1 / m := by positivity
    intro n hn
    rw [e1, e2, e4, e5]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> constructor <;>
      linarith [s1.1.1, s1.2.1.1, s1.2.2.1, s2.1.2, s2.2.1.2, s2.2.2.2]

theorem sum_gw_le (j : κ) : ∑ i ∈ cube (a * R), ∑ c, fibv (boxCopy F γ u a m) (gw m s (boxSite F u a m) R) j i c ≤
    Fintype.card ι * (6 * s * (2 * a + 1) ^ 3) := by
  have hm0 : (0 : ℝ) < m := by have := g.m_pos; positivity
  have h0 : ∀ i, ∑ c, fibv (boxCopy F γ u a m) (gw m s (boxSite F u a m) R) j i c ≤ ∑ c, gw m s (boxSite F u a m) R i c := by
    intro i
    refine (sum_fib_one (boxCopy F γ u a m) (fun c => gw m s (boxSite F u a m) R i c) j).trans_le (Finset.sum_le_sum fun c _ => ?_)
    split_ifs
    · exact le_rfl
    · exact gw_nonneg g.s_pos.le _ _ i c
  refine (Finset.sum_le_sum fun i _ => h0 i).trans ?_
  rw [Finset.sum_comm]
  have h1 : ∀ c, ∑ i ∈ cube (a * R), gw m s (boxSite F u a m) R i c ≤ 6 * s * (1 / (m : ℝ) ^ 3) := by
    intro c
    obtain ⟨b1, b2⟩ := g.inCube_box (numN_mem _ c)
    unfold gw gv
    rw [Finset.sum_sub_distrib]
    have e1 := sum_boxN (s := 0) g.m_pos g.R_pos le_rfl (by norm_num) b1 b2
    have e2 := sum_boxN (s := s) g.m_pos g.R_pos g.s_pos.le g.s_le b1 b2
    change ∑ i ∈ cube (a * R), cellv R i (gridLo m 0 (numN (shellN F u a m) c).2) (gridHi m 0 (numN (shellN F u a m) c).2) -
      ∑ i ∈ cube (a * R), cellv R i (gridLo m s (numN (shellN F u a m) c).2) (gridHi m s (numN (shellN F u a m) c).2) ≤ _
    rw [e1, e2, div_pow, div_pow, ← sub_div, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [g.s_pos, g.s_le, sq_nonneg s, mul_pos g.s_pos g.s_pos]
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hs := g.s_pos
  calc ((shellN F u a m).card : ℝ) * (6 * s * (1 / (m : ℝ) ^ 3)) ≤
        Fintype.card ι * ((2 * a + 1) * m) ^ 3 * (6 * s * (1 / (m : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_right (shellN_card g.m_pos) (by positivity)
    _ = _ := by field_simp

end

end GridN

end

end ReadingsAux
end IsingCompleteness
