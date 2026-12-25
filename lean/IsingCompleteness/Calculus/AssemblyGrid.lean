-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyNum

/-!
# The geometry of the grids

The lines of different grids are far from each other, so a small ball meets the collars of at most two grids. The number of the cells near a region is bounded.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators
open MeasureTheory Filter

theorem near_line {ℓ ϱ a t : ℝ} (hℓ : 0 < ℓ) (h : ∀ k : ℤ, ℓ / 2 - ϱ < |t - (a + ℓ * (k + 1 / 2))|) : ∃ k : ℤ, |t - (a + ℓ * k)| ≤ ϱ := by
  set k := ⌊(t - a) / ℓ⌋ with hk
  have h1 : (k : ℝ) * ℓ ≤ t - a := (le_div_iff₀ hℓ).1 (Int.floor_le _)
  have h2 : t - a < (k + 1) * ℓ := (div_lt_iff₀ hℓ).1 (Int.lt_floor_add_one _)
  rcases lt_abs.1 (h k) with h3 | h3
  · refine ⟨k + 1, ?_⟩
    push_cast
    rw [abs_le]
    constructor <;> nlinarith
  · refine ⟨k, ?_⟩
    rw [abs_le]
    constructor <;> nlinarith

theorem lines_apart {ℓ : ℝ} (hℓ : 0 < ℓ) {M j j' : ℕ} (hj : j < M) (hj' : j' < M) (hne : j ≠ j') (k k' : ℤ) :
    ℓ / M ≤ |(ℓ * j / M + ℓ * k) - (ℓ * j' / M + ℓ * k')| := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  set n : ℤ := (j : ℤ) - j' + M * (k - k') with hn
  have hn0 : n ≠ 0 := fun h0 => hne <| by
    have h1 : (j : ℤ) = j' + M * (k' - k) := by rw [hn] at h0; linarith
    have h2 : (j : ℤ) % M = (j' : ℤ) % M := by rw [h1, Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj), Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at h2
    exact_mod_cast h2
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have e : (ℓ * j / M + ℓ * k) - (ℓ * j' / M + ℓ * k') = ℓ / M * n := by rw [hn]; push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos (div_pos hℓ hM)]
  exact le_mul_of_one_le_right (div_pos hℓ hM).le h1

/-- The union of the cells. -/
def gd (𝒯 : Cutting) : Set Plane := {x | ∃ c, x ∈ 𝒯.D c}

theorem not_gd {ℓ ϱ : ℝ} {a x : Plane} (hℓ : 0 < ℓ) (h : x ∉ gd (gridCut ℓ ϱ a)) : (∃ k : ℤ, |x.1 - (a.1 + ℓ * k)| ≤ ϱ) ∨ ∃ k : ℤ, |x.2 - (a.2 + ℓ * k)| ≤ ϱ := by
  by_contra hc
  push Not at hc
  have h1 : ∃ k : ℤ, |x.1 - (a.1 + ℓ * (k + 1 / 2))| ≤ ℓ / 2 - ϱ := by
    by_contra h2; push Not at h2
    obtain ⟨k, hk⟩ := near_line hℓ h2
    exact absurd hk (not_le.2 (hc.1 k))
  have h2 : ∃ k : ℤ, |x.2 - (a.2 + ℓ * (k + 1 / 2))| ≤ ℓ / 2 - ϱ := by
    by_contra h2; push Not at h2
    obtain ⟨k, hk⟩ := near_line hℓ h2
    exact absurd hk (not_le.2 (hc.2 k))
  obtain ⟨k₁, h1⟩ := h1
  obtain ⟨k₂, h2⟩ := h2
  refine h ⟨((k₁, k₂) : ℤ × ℤ), ?_⟩
  change dist x (a.1 + ℓ * ((k₁ : ℝ) + 1 / 2), a.2 + ℓ * ((k₂ : ℝ) + 1 / 2)) ≤ ℓ / 2 - ϱ
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨h1, h2⟩

/-- **A small ball meets the collars of at most two grids.** -/
theorem thin {ℓ ϱ r : ℝ} {M q : ℕ} (hℓ : 0 < ℓ) (hq : q ≤ M) (hr : 2 * (r + ϱ) < ℓ / M) (z : Plane) :
    {j : Fin q | ∃ x, x ∉ gd (gridCut ℓ ϱ (ℓ * (j : ℕ) / M, ℓ * (j : ℕ) / M)) ∧ dist x z ≤ r}.ncard ≤ 2 := by
  have one : ∀ t : ℝ, {j : Fin q | ∃ k : ℤ, |t - (ℓ * (j : ℕ) / M + ℓ * k)| ≤ r + ϱ}.ncard ≤ 1 := fun t => by
    rw [Set.ncard_le_one (Set.toFinite _)]
    rintro j ⟨k, hk⟩ j' ⟨k', hk'⟩
    by_contra hne
    have h1 := lines_apart hℓ (j.2.trans_le hq) (j'.2.trans_le hq) (fun h => hne (Fin.ext h)) k k'
    have h2 : |(ℓ * (j : ℕ) / M + ℓ * k) - (ℓ * (j' : ℕ) / M + ℓ * k')| ≤ (r + ϱ) + (r + ϱ) := by
      have e : (ℓ * (j : ℕ) / M + ℓ * k) - (ℓ * (j' : ℕ) / M + ℓ * k') = (t - (ℓ * (j' : ℕ) / M + ℓ * k')) - (t - (ℓ * (j : ℕ) / M + ℓ * k)) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add hk' hk)
    linarith
  have hsub : {j : Fin q | ∃ x, x ∉ gd (gridCut ℓ ϱ (ℓ * (j : ℕ) / M, ℓ * (j : ℕ) / M)) ∧ dist x z ≤ r} ⊆
      {j : Fin q | ∃ k : ℤ, |z.1 - (ℓ * (j : ℕ) / M + ℓ * k)| ≤ r + ϱ} ∪ {j : Fin q | ∃ k : ℤ, |z.2 - (ℓ * (j : ℕ) / M + ℓ * k)| ≤ r + ϱ} := by
    rintro j ⟨x, hx, hxz⟩
    rw [dist_comm, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hxz
    rcases not_gd hℓ hx with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; exact ⟨k, (abs_sub_le _ x.1 _).trans (add_le_add hxz.1 hk)⟩
    · right; exact ⟨k, (abs_sub_le _ x.2 _).trans (add_le_add hxz.2 hk)⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
  have := one z.1
  have := one z.2
  omega

/-! ### The cells near a region -/

section near
variable {ι : Type} [Fintype ι]

theorem icc_card (u v : ℝ) (h : 0 ≤ v - u + 1) : ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) ≤ v - u + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.le_ceil u
  have h2 := Int.floor_le v
  rcases le_total 0 (⌊v⌋ + 1 - ⌈u⌉) with h3 | h3
  · have : (((⌊v⌋ + 1 - ⌈u⌉).toNat : ℤ) : ℝ) = ((⌊v⌋ + 1 - ⌈u⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h3]
    have h4 : ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℝ) = ⌊v⌋ + 1 - ⌈u⌉ := by exact_mod_cast this
    rw [h4]; linarith
  · rw [Int.toNat_of_nonpos h3]; simpa using h

/-- The pairs of a factor and a cell of a grid that meet a region in balls of radius `R` are finitely many. -/
theorem near_fin {ℓ ϱ R : ℝ} {a : Plane} (hℓ : 0 < ℓ) (hϱ : 0 ≤ ϱ) (hR : 0 ≤ R) {A : Set (ι × Plane)} (hA : InBalls R A) :
    ∃ F : Finset (ι × (gridCut ℓ ϱ a).Z), {p : ι × (gridCut ℓ ϱ a).Z | ∃ x ∈ (gridCut ℓ ϱ a).D p.2, (p.1, x) ∈ A} ⊆ F ∧ (F.card : ℝ) ≤ Fintype.card ι * (2 * R / ℓ + 3) ^ 2 := by
  classical
  obtain ⟨z, hz⟩ := hA
  let I₁ : ι → Finset ℤ := fun i => Finset.Icc ⌈((z i).1 - a.1 - R) / ℓ - 1⌉ ⌊((z i).1 - a.1 + R) / ℓ⌋
  let I₂ : ι → Finset ℤ := fun i => Finset.Icc ⌈((z i).2 - a.2 - R) / ℓ - 1⌉ ⌊((z i).2 - a.2 + R) / ℓ⌋
  let F : Finset (ι × (ℤ × ℤ)) := Finset.univ.biUnion fun i => ({i} : Finset ι) ×ˢ (I₁ i ×ˢ I₂ i)
  refine ⟨F, ?_, ?_⟩
  · rintro ⟨i, c⟩ ⟨x, hx, hxA⟩
    change dist x (a.1 + ℓ * ((c.1 : ℝ) + 1 / 2), a.2 + ℓ * ((c.2 : ℝ) + 1 / 2)) ≤ ℓ / 2 - ϱ at hx
    have h1 : dist x (z i) ≤ R := hz hxA
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hx h1
    have key : ∀ (t b w : ℝ) (k : ℤ), -(ℓ / 2 - ϱ) ≤ t - (b + ℓ * ((k : ℝ) + 1 / 2)) ∧ t - (b + ℓ * ((k : ℝ) + 1 / 2)) ≤ ℓ / 2 - ϱ → -R ≤ t - w ∧ t - w ≤ R →
        k ∈ Finset.Icc ⌈(w - b - R) / ℓ - 1⌉ ⌊(w - b + R) / ℓ⌋ := fun t b w k h2 h3 => by
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, sub_le_iff_le_add, div_le_iff₀ hℓ, le_div_iff₀ hℓ]
      constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩)
    exact Finset.mem_product.2 ⟨Finset.mem_singleton_self i, Finset.mem_product.2 ⟨key _ _ _ _ hx.1 h1.1, key _ _ _ _ hx.2 h1.2⟩⟩
  · have hb : 0 ≤ 2 * R / ℓ + 3 := by positivity
    have h1 : ∀ i, ((({i} : Finset ι) ×ˢ (I₁ i ×ˢ I₂ i)).card : ℝ) ≤ (2 * R / ℓ + 3) ^ 2 := fun i => by
      have k : ∀ w b : ℝ, ((Finset.Icc ⌈(w - b - R) / ℓ - 1⌉ ⌊(w - b + R) / ℓ⌋).card : ℝ) ≤ 2 * R / ℓ + 3 := fun w b => by
        have e : (w - b + R) / ℓ - ((w - b - R) / ℓ - 1) + 1 = 2 * R / ℓ + 2 := by field_simp; ring
        have h2 := icc_card ((w - b - R) / ℓ - 1) ((w - b + R) / ℓ) (by rw [e]; positivity)
        rw [e] at h2; linarith
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product, sq]
      push_cast
      exact mul_le_mul (k _ _) (k _ _) (Nat.cast_nonneg _) hb
    calc (F.card : ℝ) ≤ ∑ i : ι, ((({i} : Finset ι) ×ˢ (I₁ i ×ˢ I₂ i)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, (2 * R / ℓ + 3) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
/-- The pairs of a factor and a cell that meet the region; no pair if there are more than `n₁` factors or infinitely many pairs. -/
noncomputable def nr (n₁ : ℕ) (𝒯 : Cutting) (A : Set (ι × Plane)) : Finset (ι × 𝒯.Z) :=
  if h : Fintype.card ι ≤ n₁ ∧ {p : ι × 𝒯.Z | ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A}.Finite then h.2.toFinset else ∅

theorem mem_nr {n₁ : ℕ} {𝒯 : Cutting} {A : Set (ι × Plane)} {p : ι × 𝒯.Z} (h : p ∈ nr n₁ 𝒯 A) : ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A := by
  classical
  unfold nr at h
  split_ifs at h with hc
  · exact (Set.Finite.mem_toFinset hc.2).1 h
  · exact absurd h (Finset.notMem_empty _)

theorem mem_nr_iff {n₁ : ℕ} {𝒯 : Cutting} {A : Set (ι × Plane)} (hι : Fintype.card ι ≤ n₁) (hf : {p : ι × 𝒯.Z | ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A}.Finite) {p : ι × 𝒯.Z} :
    p ∈ nr n₁ 𝒯 A ↔ ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A := by
  classical
  unfold nr
  rw [dite_eq_left ⟨hι, hf⟩]
  exact Set.Finite.mem_toFinset hf

theorem nr_card {n₁ : ℕ} {𝒯 : Cutting} {A : Set (ι × Plane)} {b : ℝ} (hb : 0 ≤ b) (h : Fintype.card ι ≤ n₁ → ∃ F : Finset (ι × 𝒯.Z), {p : ι × 𝒯.Z | ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A} ⊆ F ∧ (F.card : ℝ) ≤ b) :
    ((nr n₁ 𝒯 A).card : ℝ) ≤ b := by
  classical
  unfold nr
  split_ifs with hc
  · obtain ⟨F, hF, hFc⟩ := h hc.1
    refine le_trans ?_ hFc
    exact_mod_cast Finset.card_le_card fun p hp => hF ((Set.Finite.mem_toFinset hc.2).1 hp)
  · simpa using hb

end near

end IsingCompleteness.Asm
