-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import IsingCompleteness.Proofs.Readings.Riesz

/-!
# The kernel is close to step functions, uniformly in the scale
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open Filter

/-! ### Sums of the squares -/

theorem siteNorm_pos_cast (z : Site) : (0 : ℝ) < ((max 1 (siteNorm z) : ℕ) : ℝ) := by
  have : 1 ≤ max 1 (siteNorm z) := le_max_left _ _
  exact_mod_cast this

/-- The rescaled sum of the powers of the distance has a bound that does not depend on the scale. -/
theorem riesz_scaled (s : ℝ) (hs2 : 2 ≤ s) (hs3 : s < 3) (a R : ℕ) (hR : 1 ≤ R) :
    ∑ z ∈ cube (2 * (a * R)), ((R : ℝ) ^ 3)⁻¹ * (1 + ((R : ℝ) / ((max 1 (siteNorm z) : ℕ) : ℝ)) ^ s) ≤
      (4 * a + 1) ^ 3 + (1 + 26 / (3 - s) * (2 * a : ℝ) ^ (3 - s)) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 < 3 - s := by linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_cube, inv_mul_le_iff₀ (by positivity)]
    push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    nlinarith
  · have h1 : ∀ z : Site, ((R : ℝ) / ((max 1 (siteNorm z) : ℕ) : ℝ)) ^ s =
        (R : ℝ) ^ s * ((max 1 (siteNorm z) : ℕ) : ℝ) ^ (-s) := fun z => by
      rw [Real.div_rpow hR0.le (siteNorm_pos_cast z).le, Real.rpow_neg (siteNorm_pos_cast z).le, div_eq_mul_inv]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_assoc]
    have h2 : ((R : ℝ) ^ 3)⁻¹ * (R : ℝ) ^ s = (R : ℝ) ^ (-(3 - s)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0]
      congr 1; push_cast; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left (riesz_sum s hs2 hs3 (2 * (a * R))) (Real.rpow_nonneg hR0.le (-(3 - s)))
    refine h3.trans ?_
    rw [mul_add, mul_one]
    have h4 : (R : ℝ) ^ (-(3 - s)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
    have h5 : (R : ℝ) ^ (-(3 - s)) * (26 / (3 - s) * ((2 * (a * R) : ℕ) : ℝ) ^ (3 - s)) =
        26 / (3 - s) * (2 * a : ℝ) ^ (3 - s) := by
      have : (((2 * (a * R) : ℕ)) : ℝ) = 2 * a * R := by push_cast; ring
      rw [this, Real.mul_rpow (by positivity) hR0.le, Real.rpow_neg hR0.le]
      have := (Real.rpow_pos_of_pos hR0 (3 - s)).ne'
      field_simp
    rw [h5]
    linarith

theorem sum_shift_le (f : ℝ → ℝ) (g : Site → ℝ) (hg : ∀ z, 0 ≤ g z) (N : ℕ) {y : Site} (hy : y ∈ cube N) :
    ∑ i ∈ cube N, g (i - y) ≤ ∑ z ∈ cube (2 * N), g z := by
  rw [← Finset.sum_image (f := g) (s := cube N) (g := fun i => i - y) fun a _ b _ h => sub_left_injective h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hg x
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  rw [mem_cube] at *
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  omega

/-- A kernel with the bound of the critical correlations. -/
def KernelBound (C₀ pp : ℝ) (R : ℕ) (κ : Site → Site → ℝ) : Prop :=
  ∀ x y, κ x y ≤ C₀ * max 1 (((R : ℝ) / ((max 1 (siteNorm (y - x)) : ℕ) : ℝ)) ^ pp)

/-- Uniform bounds for the squares and for the tails of the squares. -/
theorem kernel_sums (C₀ pp : ℝ) (hC₀ : 1 ≤ C₀) (h1 : 1 < pp) (h2 : pp < 3 / 2) (a : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    (∀ (R : ℕ) (κ : Site → Site → ℝ), 1 ≤ R → (∀ x y, 0 ≤ κ x y) → KernelBound C₀ pp R κ → ∀ y ∈ cube (a * R),
      ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * κ y i ^ 2 ≤ B) ∧
    ∀ η > 0, ∃ H : ℝ, 0 < H ∧ ∀ (R : ℕ) (κ : Site → Site → ℝ), 1 ≤ R → (∀ x y, 0 ≤ κ x y) → KernelBound C₀ pp R κ →
      ∀ y ∈ cube (a * R), ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (κ y i - min (κ y i) H) ^ 2 ≤ η := by
  set s : ℝ := (3 + 2 * pp) / 2 with hs
  have hs2 : 2 ≤ s := by rw [hs]; linarith
  have hs3 : s < 3 := by rw [hs]; linarith
  set S₁ : ℝ := (4 * a + 1) ^ 3 + (1 + 26 / (3 - s) * (2 * a : ℝ) ^ (3 - s)) with hS₁
  have hS₁0 : 0 ≤ S₁ := by
    have : 0 < 3 - s := by linarith
    positivity
  let ρ : ℕ → Site → ℝ := fun R z => (R : ℝ) / ((max 1 (siteNorm z) : ℕ) : ℝ)
  have hρ : ∀ R z, 0 ≤ ρ R z := fun R z => div_nonneg (Nat.cast_nonneg _) (siteNorm_pos_cast z).le
  have hsum : ∀ (R : ℕ), 1 ≤ R → ∀ y ∈ cube (a * R), ∀ (g : Site → ℝ) (c : ℝ), 0 ≤ c →
      (∀ i, g i ≤ c * (1 + ρ R (i - y) ^ s)) → ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * g i ≤ c * S₁ := by
    intro R hR y hy g c hc hg
    calc ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * g i
        ≤ ∑ i ∈ cube (a * R), c * (((R : ℝ) ^ 3)⁻¹ * (1 + ρ R (i - y) ^ s)) :=
          Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hg i) (by positivity)).trans_eq (by ring)
      _ = c * ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (1 + ρ R (i - y) ^ s) := by rw [Finset.mul_sum]
      _ ≤ c * S₁ := mul_le_mul_of_nonneg_left ((sum_shift_le id (fun z => ((R : ℝ) ^ 3)⁻¹ * (1 + ρ R z ^ s))
          (fun z => mul_nonneg (by positivity) (add_nonneg zero_le_one (Real.rpow_nonneg (hρ R z) s))) _ hy).trans
            (riesz_scaled s hs2 hs3 a R hR)) hc
  have hsq : ∀ x : ℝ, 0 ≤ x → (max 1 (x ^ pp)) ^ 2 ≤ 1 + x ^ s := by
    intro x hx
    rcases le_total x 1 with h | h
    · rw [max_eq_left (Real.rpow_le_one hx h (by linarith)), one_pow]
      linarith [Real.rpow_nonneg hx s]
    · rw [max_eq_right (Real.one_le_rpow h (by linarith)), ← Real.rpow_natCast, ← Real.rpow_mul hx]
      have := Real.rpow_le_rpow_of_exponent_le h (by rw [hs]; push_cast; linarith : pp * ((2 : ℕ) : ℝ) ≤ s)
      linarith
  refine ⟨C₀ ^ 2 * S₁, by positivity, fun R κ hR hκ hb y hy => ?_, fun η hη => ?_⟩
  · refine hsum R hR y hy _ (C₀ ^ 2) (by positivity) fun i => ?_
    refine (pow_le_pow_left₀ (hκ y i) (hb y i) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hsq _ (hρ R (i - y))) (by positivity)
  · have hδ : 0 < s - 2 * pp := by rw [hs]; linarith
    have ht : Tendsto (fun x : ℝ => C₀ ^ 2 * x ^ (-(s - 2 * pp)) * S₁) atTop (nhds (C₀ ^ 2 * 0 * S₁)) :=
      ((tendsto_rpow_neg_atTop hδ).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at ht
    obtain ⟨lam, hlam, hlam1⟩ := ((ht.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 1)).exists
    have hlam0 : 0 < lam := one_pos.trans_le hlam1
    refine ⟨C₀ * lam ^ pp, by positivity, fun R κ hR hκ hb y hy => ?_⟩
    refine (hsum R hR y hy _ (C₀ ^ 2 * lam ^ (-(s - 2 * pp))) (by positivity) fun i => ?_).trans hlam.le
    have hρ0 := hρ R (i - y)
    have hnn : 0 ≤ C₀ ^ 2 * lam ^ (-(s - 2 * pp)) * (1 + ρ R (i - y) ^ s) :=
      mul_nonneg (by positivity) (add_nonneg zero_le_one (Real.rpow_nonneg hρ0 s))
    rcases le_total (κ y i) (C₀ * lam ^ pp) with h | h
    · rw [min_eq_left h, sub_self, zero_pow two_ne_zero]; exact hnn
    · rw [min_eq_right h]
      have h3 : (κ y i - C₀ * lam ^ pp) ^ 2 ≤ κ y i ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.2 h) (sub_le_self _ (by positivity)) 2
      have h4 : lam ^ pp ≤ max 1 (ρ R (i - y) ^ pp) := by
        have := h.trans (hb y i)
        exact le_of_mul_le_mul_left this (by linarith)
      by_cases h5 : lam ≤ ρ R (i - y)
      · have hρ1 : 1 ≤ ρ R (i - y) := hlam1.trans h5
        have hρp : 0 < ρ R (i - y) := one_pos.trans_le hρ1
        have h6 : κ y i ^ 2 ≤ C₀ ^ 2 * ρ R (i - y) ^ (2 * pp) := by
          refine (pow_le_pow_left₀ (hκ y i) (hb y i) 2).trans ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          change (max 1 (ρ R (i - y) ^ pp)) ^ 2 ≤ _
          rw [max_eq_right (Real.one_le_rpow hρ1 (by linarith)), ← Real.rpow_natCast, ← Real.rpow_mul hρ0]
          push_cast
          rw [mul_comm]
        have h7 : ρ R (i - y) ^ (2 * pp) ≤ lam ^ (-(s - 2 * pp)) * ρ R (i - y) ^ s := by
          have e : ρ R (i - y) ^ (2 * pp) = ρ R (i - y) ^ (-(s - 2 * pp)) * ρ R (i - y) ^ s := by
            rw [← Real.rpow_add hρp]; congr 1; ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hlam0 h5 (by linarith)) (Real.rpow_nonneg hρ0 s)
        have h8 : 0 ≤ C₀ ^ 2 * lam ^ (-(s - 2 * pp)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ C₀ ^ 2)]
      · push Not at h5
        have h6 : lam ^ pp ≤ 1 := by
          rcases le_max_iff.1 h4 with h7 | h7
          · exact h7
          · exact absurd (Real.rpow_lt_rpow hρ0 h5 (by linarith)) (not_lt.2 h7)
        have h9 : ρ R (i - y) ^ pp < lam ^ pp := Real.rpow_lt_rpow hρ0 h5 (by linarith)
        have h8 : κ y i ≤ C₀ * lam ^ pp := by
          refine (hb y i).trans (mul_le_mul_of_nonneg_left (max_le (Real.one_le_rpow hlam1 (by linarith)) h9.le) (by linarith))
        rw [le_antisymm h8 h, sub_self, zero_pow two_ne_zero]
        exact hnn

/-! ### The residual -/

/-- The variance is smallest about the mean. -/
theorem variance_le {ι : Type*} (s : Finset ι) (v f : ι → ℝ) (V A : ℝ) (hV : V = ∑ i ∈ s, v i) (hV0 : 0 < V) :
    ∑ i ∈ s, v i * f i ^ 2 - (∑ i ∈ s, v i * f i) ^ 2 / V ≤ ∑ i ∈ s, v i * (f i - A) ^ 2 := by
  have e : ∑ i ∈ s, v i * (f i - A) ^ 2 = ∑ i ∈ s, v i * f i ^ 2 - 2 * A * (∑ i ∈ s, v i * f i) + A ^ 2 * V := by
    rw [hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i ∈ s, v i * f i) ^ 2 / V - 2 * A * (∑ i ∈ s, v i * f i) + A ^ 2 * V =
      ((∑ i ∈ s, v i * f i) - A * V) ^ 2 / V := by field_simp; ring
  have h3 : 0 ≤ ((∑ i ∈ s, v i * f i) - A * V) ^ 2 / V := by positivity
  rw [e]
  linarith

theorem residual_point {C : Type} [Fintype C] (R m a L : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hL : (L : ℝ) ≤ 2 * R / m) (v : Site → C → ℝ) (hv : ∀ i c, 0 ≤ v i c) (hsum : ∀ i, ∑ c, v i c ≤ ((R : ℝ) ^ 3)⁻¹)
    (V : C → ℝ) (hV : ∀ c, V c = ∑ i ∈ cube (a * R), v i c) (hVm : ∀ c, 1 / (8 * (m : ℝ) ^ 3) ≤ V c)
    (hvL : ∀ c i i', v i c ≠ 0 → v i' c ≠ 0 → i' - i ∈ cube L) (y : Site) (f : Site → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : AwayMono y f) (H η : ℝ) (hH : 0 < H)
    (htail : ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (f i - min (f i) H) ^ 2 ≤ η) :
    ∑ c, (∑ i ∈ cube (a * R), v i c * f i ^ 2 - (∑ i ∈ cube (a * R), v i c * f i) ^ 2 / V c) ≤
      2 * η + 24000 * (2 * a + 5) ^ 2 * H ^ 2 / m := by
  classical
  have hR0 : (0 : ℝ) < R := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have hV0 : ∀ c, 0 < V c := fun c => lt_of_lt_of_le (by positivity) (hVm c)
  let g : Site → ℝ := fun i => min (f i) H
  have hg0 : ∀ i, 0 ≤ g i := fun i => le_min (hf0 i) hH.le
  have hgH : ∀ i, g i ≤ H := fun i => min_le_right _ _
  have hgm : AwayMono y g := fun c x =>
    ⟨fun h => min_le_min_right H ((hf c x).1 h), fun h => min_le_min_right H ((hf c x).2 h)⟩
  let A : C → ℝ := fun c => (∑ i ∈ cube (a * R), v i c * g i) / V c
  have hAH : ∀ c, 0 ≤ A c ∧ A c ≤ H := by
    intro c
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hv i c) (hg0 i)) (hV0 c).le
    · rw [div_le_iff₀ (hV0 c), hV c, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hgH i) (hv i c)).trans_eq (mul_comm _ _)
  -- the difference to the mean over a cell
  have hdiff : ∀ c i, |g i - A c| ≤ 8 * (m : ℝ) ^ 3 * ∑ i' ∈ cube (a * R), v i' c * |g i - g i'| := by
    intro c i
    have h1 : g i - A c = (∑ i' ∈ cube (a * R), v i' c * (g i - g i')) / V c := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hV c, A]
      rw [sub_div, mul_div_cancel_left₀ _ (hV0 c).ne']
    rw [h1, abs_div, abs_of_pos (hV0 c), div_eq_mul_inv, mul_comm]
    refine mul_le_mul ?_ ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i' _ => by
      rw [abs_mul, abs_of_nonneg (hv i' c)])) (abs_nonneg _) (by positivity)
    rw [inv_le_comm₀ (hV0 c) (by positivity), ← one_div]
    exact hVm c
  have hstep : ∀ c, ∑ i ∈ cube (a * R), v i c * f i ^ 2 - (∑ i ∈ cube (a * R), v i c * f i) ^ 2 / V c ≤
      2 * ∑ i ∈ cube (a * R), v i c * (f i - g i) ^ 2 +
        2 * (H * (8 * (m : ℝ) ^ 3)) * ∑ i ∈ cube (a * R), ∑ i' ∈ cube (a * R), v i c * v i' c * |g i - g i'| := by
    intro c
    refine (variance_le _ _ _ (V c) (A c) (hV c) (hV0 c)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (f i - A c) ^ 2 ≤ 2 * (f i - g i) ^ 2 + 2 * (g i - A c) ^ 2 := by
      nlinarith [sq_nonneg ((f i - g i) - (g i - A c))]
    have h2 : (g i - A c) ^ 2 ≤ H * |g i - A c| := by
      rw [← sq_abs, sq]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [hg0 i, hgH i, (hAH c).1, (hAH c).2]
    have h3 := mul_le_mul_of_nonneg_left (hdiff c i) hH.le
    have h4 : ∑ i' ∈ cube (a * R), v i c * v i' c * |g i - g i'| = v i c * ∑ i' ∈ cube (a * R), v i' c * |g i - g i'| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ 2 * (f i - g i) ^ 2 +
      2 * (H * (8 * (m : ℝ) ^ 3 * ∑ i' ∈ cube (a * R), v i' c * |g i - g i'|)))) (hv i c)
    refine h5.trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun c _ => hstep c).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) htail
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsum i) (sq_nonneg _)
  · -- the variation
    have hcell : ∀ i i', ∑ c, v i c * v i' c ≤ if i' - i ∈ cube L then ((R : ℝ) ^ 3)⁻¹ * ((R : ℝ) ^ 3)⁻¹ else 0 := by
      intro i i'
      split_ifs with h
      · refine (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          ((Finset.single_le_sum (f := fun c => v i' c) (fun c _ => hv i' c) (Finset.mem_univ c)).trans (hsum i')) (hv i c)).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum i) (by positivity)
      · refine le_of_eq (Finset.sum_eq_zero fun c _ => ?_)
        by_contra hne
        exact h (hvL c i i' (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
    have h1 : ∑ c, ∑ i ∈ cube (a * R), ∑ i' ∈ cube (a * R), v i c * v i' c * |g i - g i'| ≤
        ((R : ℝ) ^ 3)⁻¹ * ((R : ℝ) ^ 3)⁻¹ * ∑ d ∈ cube L, ∑ i ∈ cube (a * R), |g (i + d) - g i| := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := (Finset.univ : Finset C))]
      rw [Finset.sum_comm (s := cube L), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc ∑ i' ∈ cube (a * R), ∑ c, v i c * v i' c * |g i - g i'|
          ≤ ∑ i' ∈ cube (a * R), if i' - i ∈ cube L then ((R : ℝ) ^ 3)⁻¹ * ((R : ℝ) ^ 3)⁻¹ * |g i' - g i| else 0 := by
            refine Finset.sum_le_sum fun i' _ => ?_
            rw [← Finset.sum_mul, abs_sub_comm]
            refine (mul_le_mul_of_nonneg_right (hcell i i') (abs_nonneg _)).trans_eq ?_
            split_ifs <;> simp
        _ = ∑ i' ∈ (cube (a * R)).filter (fun i' => i' - i ∈ cube L),
              ((R : ℝ) ^ 3)⁻¹ * ((R : ℝ) ^ 3)⁻¹ * |g i' - g i| := (Finset.sum_filter _ _).symm
        _ ≤ ∑ i' ∈ (cube L).image (fun d => i + d), ((R : ℝ) ^ 3)⁻¹ * ((R : ℝ) ^ 3)⁻¹ * |g i' - g i| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun i' hi' => ?_) fun _ _ _ => by positivity
            exact Finset.mem_image.2 ⟨i' - i, (Finset.mem_filter.1 hi').2, by abel⟩
        _ = ∑ d ∈ cube L, ((R : ℝ) ^ 3)⁻¹ * ((R : ℝ) ^ 3)⁻¹ * |g (i + d) - g i| :=
            Finset.sum_image fun _ _ _ _ h => add_left_cancel h
        _ = _ := by rw [Finset.mul_sum]
    have h2 : ∑ d ∈ cube L, ∑ i ∈ cube (a * R), |g (i + d) - g i| ≤
        (2 * L + 1) ^ 3 * (3 * L * ((2 * (a * R + L : ℕ) + 1) ^ 2 * (2 * H))) := by
      refine (Finset.sum_le_sum fun d hd => variation_shift g H hg0 hgH y hgm (a * R) L d hd).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, card_cube]
      push_cast
      ring
    have h3 : (1 : ℝ) ≤ R / m := by rw [one_le_div hm0]; exact_mod_cast hmR
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h4 : (2 * L + 1 : ℝ) ≤ 5 * (R / m) := by
      have : 2 * (R : ℝ) / m = 2 * (R / m) := by ring
      rw [this] at hL
      linarith
    have h5 : (2 * ((a * R + L : ℕ) : ℝ) + 1) ≤ (2 * a + 5) * R := by
      have : 2 * (R : ℝ) / m ≤ 2 * R := by
        rw [div_le_iff₀ hm0]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      push_cast
      linarith
    have h6 : (3 * L : ℝ) ≤ 6 * (R / m) := by
      have : 2 * (R : ℝ) / m = 2 * (R / m) := by ring
      rw [this] at hL
      linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h7 : (2 * L + 1 : ℝ) ^ 3 * (3 * L * ((2 * ((a * R + L : ℕ) : ℝ) + 1) ^ 2 * (2 * H))) ≤
        (5 * (R / m)) ^ 3 * (6 * (R / m) * (((2 * a + 5) * R) ^ 2 * (2 * H))) := by
      gcongr
    have h8 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h7) (by positivity)))
      (by positivity : 0 ≤ 2 * (H * (8 * (m : ℝ) ^ 3)))
    refine h8.trans_eq ?_
    field_simp
    ring

/-- **The residual is small**, uniformly in the scale. -/
theorem residual_le {C : Type} [Fintype C] (R m a L : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hL : (L : ℝ) ≤ 2 * R / m) (v w : Site → C → ℝ) (hv : ∀ i c, 0 ≤ v i c) (hw : ∀ i c, 0 ≤ w i c)
    (hsum : ∀ i, ∑ c, (v i c + w i c) ≤ ((R : ℝ) ^ 3)⁻¹)
    (V : C → ℝ) (hV : ∀ c, V c = ∑ i ∈ cube (a * R), v i c) (hVm : ∀ c, 1 / (8 * (m : ℝ) ^ 3) ≤ V c)
    (hvL : ∀ c i i', v i c ≠ 0 → v i' c ≠ 0 → i' - i ∈ cube L) (κ : Site → Site → ℝ) (hκ0 : ∀ x y, 0 ≤ κ x y)
    (hκc : ∀ x y, κ x y = κ y x) (hκ : ∀ y, AwayMono y (κ y)) (H η B : ℝ) (hH : 0 < H)
    (htail : ∀ y ∈ cube (a * R), ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (κ y i - min (κ y i) H) ^ 2 ≤ η)
    (hsq : ∀ y ∈ cube (a * R), ∑ i ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * κ y i ^ 2 ≤ B) :
    ∑ y ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (∑ i ∈ cube (a * R), ∑ c, (v i c + w i c) * κ y i ^ 2 -
        ∑ c, (∑ i ∈ cube (a * R), v i c * κ y i) ^ 2 / V c) ≤
      B * ∑ i ∈ cube (a * R), ∑ c, w i c + (2 * a + 1) ^ 3 * (2 * η + 24000 * (2 * a + 5) ^ 2 * H ^ 2 / m) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hsv : ∀ i, ∑ c, v i c ≤ ((R : ℝ) ^ 3)⁻¹ := fun i =>
    (Finset.sum_le_sum fun c _ => le_add_of_nonneg_right (hw i c)).trans (hsum i)
  have h1 : ∀ y ∈ cube (a * R), ∑ i ∈ cube (a * R), ∑ c, (v i c + w i c) * κ y i ^ 2 -
      ∑ c, (∑ i ∈ cube (a * R), v i c * κ y i) ^ 2 / V c ≤
      ∑ i ∈ cube (a * R), (∑ c, w i c) * κ y i ^ 2 + (2 * η + 24000 * (2 * a + 5) ^ 2 * H ^ 2 / m) := by
    intro y hy
    have h2 := residual_point R m a L hR hm hmR hL v hv hsv V hV hVm hvL y (κ y) (hκ0 y) (hκ y) H η hH (htail y hy)
    rw [Finset.sum_sub_distrib, Finset.sum_comm] at h2
    have h3 : ∑ i ∈ cube (a * R), ∑ c, (v i c + w i c) * κ y i ^ 2 =
        ∑ i ∈ cube (a * R), ∑ c, v i c * κ y i ^ 2 + ∑ i ∈ cube (a * R), (∑ c, w i c) * κ y i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h3]
    linarith
  have hη : 0 ≤ 2 * η + 24000 * (2 * a + 5) ^ 2 * H ^ 2 / m := by
    have h0 : (0 : Site) ∈ cube (a * R) := by rw [mem_cube]; simp; positivity
    have : 0 ≤ η := (Finset.sum_nonneg fun i _ => by positivity).trans (htail 0 h0)
    positivity
  calc _ ≤ ∑ y ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * (∑ i ∈ cube (a * R), (∑ c, w i c) * κ y i ^ 2 +
        (2 * η + 24000 * (2 * a + 5) ^ 2 * H ^ 2 / m)) :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h1 y hy) (by positivity)
    _ = ∑ i ∈ cube (a * R), (∑ c, w i c) * (∑ y ∈ cube (a * R), ((R : ℝ) ^ 3)⁻¹ * κ i y ^ 2) +
        ((cube (a * R)).card : ℝ) * ((R : ℝ) ^ 3)⁻¹ * (2 * η + 24000 * (2 * a + 5) ^ 2 * H ^ 2 / m) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1
        · simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hκc y i]; ring
        · ring
    _ ≤ _ := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hη)
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hsq i hi) (Finset.sum_nonneg fun c _ => hw i c)
        · rw [card_cube, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          push_cast
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ 3
          nlinarith

end ReadingsAux
end IsingCompleteness
