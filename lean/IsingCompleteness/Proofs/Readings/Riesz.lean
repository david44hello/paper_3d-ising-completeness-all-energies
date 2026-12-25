-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import IsingCompleteness.Defs.Screening

/-!
# Sums over cubes of the lattice: powers of the distance, and the variation of functions that are monotone away from a point
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators

theorem mem_cube {n : ℕ} {x : Site} : x ∈ cube n ↔
    (-(n : ℤ) ≤ x.1 ∧ x.1 ≤ n) ∧ (-(n : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ n) ∧ -(n : ℤ) ≤ x.2.2 ∧ x.2.2 ≤ n := by
  simp only [cube, Finset.mem_product, Finset.mem_Icc]

theorem card_cube (n : ℕ) : (cube n).card = (2 * n + 1) ^ 3 := by
  unfold cube
  rw [Finset.card_product, Finset.card_product, Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  ring

theorem cube_subset {m n : ℕ} (h : m ≤ n) : cube m ⊆ cube n := by
  intro x hx
  rw [mem_cube] at *
  omega

theorem siteNorm_le {x : Site} {n : ℕ} : siteNorm x ≤ n ↔ x ∈ cube n := by
  rw [mem_cube]
  unfold siteNorm siteDist
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Int.toNat_le, max_le_iff, abs_le]

/-- The bound for the sum of the powers of the distance. -/
theorem riesz_sum (s : ℝ) (hs2 : 2 ≤ s) (hs3 : s < 3) (N : ℕ) :
    ∑ z ∈ cube N, ((max 1 (siteNorm z) : ℕ) : ℝ) ^ (-s) ≤ 1 + 26 / (3 - s) * (N : ℝ) ^ (3 - s) := by
  have hp : 0 < 3 - s := by linarith
  induction N with
  | zero =>
    have h0 : cube 0 = {0} := by
      ext x
      rw [mem_cube, Finset.mem_singleton]
      constructor
      · rintro h
        exact Prod.ext (by simp only [Prod.fst_zero]; omega) (Prod.ext (by simp only [Prod.snd_zero, Prod.fst_zero]; omega)
          (by simp only [Prod.snd_zero]; omega))
      · rintro rfl; simp
    have h1 : siteNorm 0 = 0 := by simp [siteNorm, siteDist]
    rw [h0, Finset.sum_singleton, h1]
    simp [hp.ne']
  | succ N ih =>
    rw [← Finset.sum_sdiff (cube_subset (Nat.le_succ N))]
    have h1 : ∀ z ∈ cube (N + 1) \ cube N, ((max 1 (siteNorm z) : ℕ) : ℝ) ^ (-s) = ((N + 1 : ℕ) : ℝ) ^ (-s) := by
      intro z hz
      rw [Finset.mem_sdiff, ← siteNorm_le, ← siteNorm_le] at hz
      have : max 1 (siteNorm z) = N + 1 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have h2 : (((cube (N + 1) \ cube N).card : ℕ) : ℝ) ≤ 26 * ((N + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
      rw [Finset.card_sdiff_of_subset (cube_subset (Nat.le_succ N)), card_cube, card_cube, Real.rpow_two]
      have : (2 * (N + 1) + 1) ^ 3 - (2 * N + 1) ^ 3 ≤ 26 * (N + 1) ^ 2 := by
        rw [Nat.sub_le_iff_le_add]
        nlinarith [Nat.zero_le (N ^ 2), Nat.zero_le N]
      exact_mod_cast this
    have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h3 : 26 * ((N + 1 : ℕ) : ℝ) ^ (2 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s) ≤
        26 / (3 - s) * (((N + 1 : ℕ) : ℝ) ^ (3 - s) - (N : ℝ) ^ (3 - s)) := by
      have h4 : (N : ℝ) ^ (3 - s) ≤ ((N + 1 : ℕ) : ℝ) ^ (3 - s) * (1 + (3 - s) * -(1 / ((N + 1 : ℕ) : ℝ))) := by
        have h5 := rpow_one_add_le_one_add_mul_self (s := -(1 / ((N + 1 : ℕ) : ℝ))) (p := 3 - s) (by
          rw [neg_le_neg_iff, div_le_one hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]) hp.le (by linarith)
        have h6 : (N : ℝ) = ((N + 1 : ℕ) : ℝ) * (1 + -(1 / ((N + 1 : ℕ) : ℝ))) := by
          field_simp; push_cast; ring
        have h7 : 0 ≤ 1 + -(1 / ((N + 1 : ℕ) : ℝ)) := by
          have : 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
          linarith
        calc (N : ℝ) ^ (3 - s) = (((N + 1 : ℕ) : ℝ) * (1 + -(1 / ((N + 1 : ℕ) : ℝ)))) ^ (3 - s) := by rw [← h6]
          _ = ((N + 1 : ℕ) : ℝ) ^ (3 - s) * (1 + -(1 / ((N + 1 : ℕ) : ℝ))) ^ (3 - s) := Real.mul_rpow hN.le h7
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hN.le _)
      have h8 : ((N + 1 : ℕ) : ℝ) ^ (2 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s) = ((N + 1 : ℕ) : ℝ) ^ (3 - s) * (1 / ((N + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hN, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hN]
        congr 1; ring
      rw [mul_assoc, h8, div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith
    have h9 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN.le (-s))
    linarith

/-! ### Variation -/

/-- A function between `0` and `H` that increases up to `c` and decreases from there has variation at most `2 H`. -/
theorem variation_line (u : ℤ → ℝ) (H : ℝ) (h0 : ∀ n, 0 ≤ u n) (hH : ∀ n, u n ≤ H) (c : ℤ)
    (h1 : ∀ n, c ≤ n → u (n + 1) ≤ u n) (h2 : ∀ n, n ≤ c → u (n - 1) ≤ u n) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, |u (n + 1) - u n| ≤ 2 * H := by
  let Φ : ℤ → ℝ := fun n => if n ≤ c then u n else 2 * u c - u n
  have hle : ∀ n, c ≤ n → u n ≤ u c := by
    intro n hn
    obtain ⟨k, rfl⟩ := Int.exists_add_of_le hn
    clear hn
    induction k with
    | zero => simp
    | succ k ih =>
      have := h1 (c + k) (by omega)
      push_cast
      rw [← add_assoc]
      exact this.trans ih
  have hΦ : ∀ n, |u (n + 1) - u n| = Φ (n + 1) - Φ n := by
    intro n
    simp only [Φ]
    rcases lt_trichotomy n c with h | h | h
    · have := h2 (n + 1) (by omega)
      rw [add_sub_cancel_right] at this
      rw [ite_eq_left (by omega), ite_eq_left (by omega), abs_of_nonneg (sub_nonneg.2 this)]
    · subst h
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, abs_of_nonpos (sub_nonpos.2 (h1 n le_rfl))]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), abs_of_nonpos (sub_nonpos.2 (h1 n h.le))]
      ring
  have hb : ∀ n, 0 ≤ Φ n ∧ Φ n ≤ 2 * H := by
    intro n
    simp only [Φ]
    split_ifs with h
    · exact ⟨h0 n, by linarith [hH n, h0 n]⟩
    · exact ⟨by linarith [hle n (by omega), h0 c], by linarith [hH c, h0 n]⟩
  have hs : ∑ n ∈ Finset.Icc (-(M : ℤ)) M, |u (n + 1) - u n| =
      ∑ i ∈ Finset.range (2 * M + 1), (Φ (-(M : ℤ) + ((i + 1 : ℕ) : ℤ)) - Φ (-(M : ℤ) + (i : ℤ))) := by
    symm
    refine Finset.sum_bij (fun i _ => -(M : ℤ) + (i : ℤ)) (fun i hi => ?_) (fun i _ j _ h => by omega) (fun n hn => ?_)
      fun i _ => ?_
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hn
      exact ⟨(n + M).toNat, by rw [Finset.mem_range]; omega, by omega⟩
    · rw [hΦ]; push_cast; rw [add_assoc]
  rw [hs, Finset.sum_range_sub fun i : ℕ => Φ (-(M : ℤ) + (i : ℤ))]
  linarith [(hb (-(M : ℤ) + ((2 * M + 1 : ℕ) : ℤ))).2, (hb (-(M : ℤ) + ((0 : ℕ) : ℤ))).1]

/-- The unit vectors of the lattice. -/
def unitVec : Fin 3 → Site := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- The coordinates of a site. -/
def crd (c : Fin 3) (x : Site) : ℤ := ![x.1, x.2.1, x.2.2] c

/-- `f` is monotone away from `y` in every coordinate direction. -/
def AwayMono (y : Site) (f : Site → ℝ) : Prop :=
  ∀ c x, (crd c y ≤ crd c x → f (x + unitVec c) ≤ f x) ∧ (crd c x ≤ crd c y → f (x - unitVec c) ≤ f x)

theorem variation_cube (f : Site → ℝ) (H : ℝ) (h0 : ∀ x, 0 ≤ f x) (hH : ∀ x, f x ≤ H) (y : Site) (hf : AwayMono y f)
    (c : Fin 3) (M : ℕ) : ∑ x ∈ cube M, |f (x + unitVec c) - f x| ≤ (2 * M + 1) ^ 2 * (2 * H) := by
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  have hHnn : 0 ≤ H := (h0 0).trans (hH 0)
  have key : ∀ (g : ℤ → ℤ → ℝ), (∀ a b, g a b ≤ 2 * H) →
      ∑ a ∈ Finset.Icc (-(M : ℤ)) M, ∑ b ∈ Finset.Icc (-(M : ℤ)) M, g a b ≤ (2 * M + 1) ^ 2 * (2 * H) := by
    intro g hg
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hg a b).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  unfold cube
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  fin_cases c
  · rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans_le (key _ fun a b => ?_)
    refine (Finset.sum_congr rfl fun n _ => ?_).trans_le (variation_line (fun n => f (n, a, b)) H (fun _ => h0 _)
      (fun _ => hH _) y.1 (fun n hn => ?_) (fun n hn => ?_) M)
    · simp [unitVec]
    · have := (hf 0 (n, a, b)).1 hn; simpa [unitVec] using this
    · have := (hf 0 (n, a, b)).2 hn; simpa [unitVec] using this
  · refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans_le (key _ fun a b => ?_)
    refine (Finset.sum_congr rfl fun n _ => ?_).trans_le (variation_line (fun n => f (a, n, b)) H (fun _ => h0 _)
      (fun _ => hH _) y.2.1 (fun n hn => ?_) (fun n hn => ?_) M)
    · simp [unitVec]
    · have := (hf 1 (a, n, b)).1 hn; simpa [unitVec] using this
    · have := (hf 1 (a, n, b)).2 hn; simpa [unitVec] using this
  · refine key _ fun a b => ?_
    refine (Finset.sum_congr rfl fun n _ => ?_).trans_le (variation_line (fun n => f (a, b, n)) H (fun _ => h0 _)
      (fun _ => hH _) y.2.2 (fun n hn => ?_) (fun n hn => ?_) M)
    · simp [unitVec]
    · have := (hf 2 (a, b, n)).1 hn; simpa [unitVec] using this
    · have := (hf 2 (a, b, n)).2 hn; simpa [unitVec] using this

/-- The sum of the absolute differences for a shift by `d`. -/
theorem variation_shift (f : Site → ℝ) (H : ℝ) (h0 : ∀ x, 0 ≤ f x) (hH : ∀ x, f x ≤ H) (y : Site) (hf : AwayMono y f)
    (M L : ℕ) (d : Site) (hd : d ∈ cube L) :
    ∑ x ∈ cube M, |f (x + d) - f x| ≤ 3 * L * ((2 * (M + L : ℕ) + 1) ^ 2 * (2 * H)) := by
  set Q : ℝ := (2 * (M + L : ℕ) + 1) ^ 2 * (2 * H) with hQ
  have hQ0 : 0 ≤ Q := by have := (h0 0).trans (hH 0); positivity
  have hcube : ∀ c, ∑ x ∈ cube (M + L), |f (x + unitVec c) - f x| ≤ Q := fun c =>
    variation_cube f H h0 hH y hf c (M + L)
  have step : ∀ c w, w ∈ cube L → ∑ x ∈ cube M, |f (x + w + unitVec c) - f (x + w)| ≤ Q := by
    intro c w hw
    refine le_trans ?_ (hcube c)
    rw [← Finset.sum_image (f := fun x => |f (x + unitVec c) - f x|) (s := cube M) (g := fun x => x + w)
      fun a _ b _ h => add_right_cancel h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => abs_nonneg _
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    rw [mem_cube] at *
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    omega
  let T : Site → ℝ := fun w => ∑ x ∈ cube M, |f (x + w) - f x|
  have hT0 : T 0 = 0 := Finset.sum_eq_zero fun x _ => by rw [add_zero, sub_self, abs_zero]
  have hup : ∀ c w, w ∈ cube L → T (w + unitVec c) ≤ T w + Q := by
    intro c w hw
    refine le_trans ?_ (add_le_add le_rfl (step c w hw))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← add_assoc]
    have : f (x + w + unitVec c) - f x = (f (x + w) - f x) + (f (x + w + unitVec c) - f (x + w)) := by ring
    rw [this]
    exact abs_add_le _ _
  have hdown : ∀ c w, w - unitVec c ∈ cube L → T (w - unitVec c) ≤ T w + Q := by
    intro c w hw
    refine le_trans ?_ (add_le_add le_rfl (step c _ hw))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : x + (w - unitVec c) + unitVec c = x + w := by abel
    rw [e]
    have : f (x + (w - unitVec c)) - f x = (f (x + w) - f x) + -(f (x + w) - f (x + (w - unitVec c))) := by ring
    rw [this]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  -- lines in the three directions
  have line : ∀ c w, (∀ n : ℤ, |n| ≤ L → w + n • unitVec c ∈ cube L) → ∀ n : ℕ, (n : ℤ) ≤ L →
      T (w + (n : ℤ) • unitVec c) ≤ T w + n * Q ∧ T (w + (-(n : ℤ)) • unitVec c) ≤ T w + n * Q := by
    intro c w hw n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have ih' := ih (by push_cast at hn; omega)
      push_cast at hn ⊢
      constructor
      · have h1 := hup c (w + (n : ℤ) • unitVec c) (hw _ (by rw [abs_of_nonneg (by omega)]; omega))
        have e : w + (n : ℤ) • unitVec c + unitVec c = w + ((n : ℤ) + 1) • unitVec c := by rw [add_smul, one_smul, add_assoc]
        rw [e] at h1
        linarith [ih'.1]
      · have e : w + (-(n : ℤ)) • unitVec c - unitVec c = w + (-((n : ℤ) + 1)) • unitVec c := by
          rw [neg_add, add_smul, neg_one_smul]; abel
        have h1 := hdown c (w + (-(n : ℤ)) • unitVec c) (by
          rw [e]; exact hw _ (by rw [abs_neg, abs_of_nonneg (by omega)]; omega))
        rw [e] at h1
        linarith [ih'.2]
  have line' : ∀ c w, (∀ n : ℤ, |n| ≤ L → w + n • unitVec c ∈ cube L) → ∀ n : ℤ, |n| ≤ L →
      T (w + n • unitVec c) ≤ T w + L * Q := by
    intro c w hw n hn
    have hn' := abs_le.1 hn
    have h1 := line c w hw n.natAbs (by omega)
    have h2 : (n.natAbs : ℝ) * Q ≤ L * Q := by
      refine mul_le_mul_of_nonneg_right ?_ hQ0
      have : n.natAbs ≤ L := by omega
      exact_mod_cast this
    rcases le_total 0 n with h | h
    · have e : ((n.natAbs : ℕ) : ℤ) = n := by omega
      rw [e] at h1; linarith [h1.1]
    · have e : (-((n.natAbs : ℕ) : ℤ)) = n := by omega
      rw [e] at h1; linarith [h1.2]
  rw [mem_cube] at hd
  obtain ⟨d1, d2, d3⟩ := d
  dsimp only at hd
  have s1 := line' 0 0 (fun n hn => by rw [abs_le] at hn; rw [mem_cube]; simp [unitVec]; omega) d1 (abs_le.2 (by omega))
  have s2 := line' 1 (0 + d1 • unitVec 0) (fun n hn => by rw [abs_le] at hn; rw [mem_cube]; simp [unitVec]; omega) d2
    (abs_le.2 (by omega))
  have s3 := line' 2 (0 + d1 • unitVec 0 + d2 • unitVec 1)
    (fun n hn => by rw [abs_le] at hn; rw [mem_cube]; simp [unitVec]; omega) d3 (abs_le.2 (by omega))
  have e : (0 : Site) + d1 • unitVec 0 + d2 • unitVec 1 + d3 • unitVec 2 = (d1, d2, d3) := by simp [unitVec]
  rw [e] at s3
  change T (d1, d2, d3) ≤ _
  linarith

end ReadingsAux
end IsingCompleteness
