-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Counting with projections that almost commute

If the product of any `q` different ones of the projections `a k` is small on the vector `v`, then `∑ ‖a k v‖² ≤ 2 q ‖v‖²` up to a small error, for any number of projections. This is the form in which a bound for the number of the excitations is used.
-/

@[expose] public section

namespace IsingCompleteness.OG
open scoped BigOperators InnerProductSpace

section count
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {K : Type} (a : K → X →L[ℂ] X)

/-- The operators `a k` for the `k` of the list, the first one first. -/
def act : List K → X → X
  | [], v => v
  | k :: l, v => act l (a k v)

/-- The `a k`, for `k` in `s`, are orthogonal projections that commute up to `ε`. -/
structure AlmostProj (s : Finset K) (ε : ℝ) : Prop where
  sa : ∀ k ∈ s, ∀ x y, ⟪a k x, y⟫_ℂ = ⟪x, a k y⟫_ℂ
  idem : ∀ k ∈ s, ∀ x, a k (a k x) = a k x
  comm : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ x, ‖a j (a k x) - a k (a j x)‖ ≤ ε * ‖x‖

variable {a} {s : Finset K} {ε : ℝ}

theorem AlmostProj.mono (h : AlmostProj a s ε) {t : Finset K} (ht : t ⊆ s) : AlmostProj a t ε :=
  ⟨fun k hk => h.sa k (ht hk), fun k hk => h.idem k (ht hk), fun j hj k hk => h.comm j (ht hj) k (ht hk)⟩

theorem AlmostProj.sq (h : AlmostProj a s ε) {k : K} (hk : k ∈ s) (x : X) : ‖a k x‖ ^ 2 = (⟪x, a k x⟫_ℂ).re := by
  have h1 : ⟪a k x, a k x⟫_ℂ = ⟪x, a k x⟫_ℂ := by rw [h.sa k hk, h.idem k hk]
  rw [← h1, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem AlmostProj.le (h : AlmostProj a s ε) {k : K} (hk : k ∈ s) (x : X) : ‖a k x‖ ≤ ‖x‖ := by
  have h1 := h.sq hk x
  have h2 : (⟪x, a k x⟫_ℂ).re ≤ ‖x‖ * ‖a k x‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (a k x)).eq_or_lt with h3 | h3
  · rw [← h3]; exact norm_nonneg x
  · exact le_of_mul_le_mul_right (by nlinarith) h3

/-- Two different projections. -/
theorem AlmostProj.cross (h : AlmostProj a s ε) (hε : 0 ≤ ε) {j k : K} (hj : j ∈ s) (hk : k ∈ s) (hjk : j ≠ k) (v : X) :
    (⟪a k v, a j v⟫_ℂ).re ≤ ‖a k (a j v)‖ ^ 2 + ε * ‖v‖ ^ 2 := by
  have h1 : ⟪a k v, a j v⟫_ℂ = ⟪v, a k (a j (a j v))⟫_ℂ := by rw [h.sa k hk, h.idem j hj]
  have h2 : ‖a k (a j v)‖ ^ 2 = (⟪v, a j (a k (a j v))⟫_ℂ).re := by rw [h.sq hk, h.sa j hj]
  have h3 : (⟪v, a k (a j (a j v)) - a j (a k (a j v))⟫_ℂ).re ≤ ε * ‖v‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h4 := h.comm k hk j hj hjk.symm (a j v)
    have h5 : ε * ‖a j v‖ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_left (h.le hj v) hε
    calc _ ≤ ‖v‖ * (ε * ‖v‖) := mul_le_mul_of_nonneg_left (h4.trans h5) (norm_nonneg v)
      _ = _ := by ring
  rw [inner_sub_right, Complex.sub_re] at h3
  rw [h1, h2]
  linarith

variable [DecidableEq K]

/-- One step of the induction: from the products with one factor in front to the sum. -/
theorem count_step (h : AlmostProj a s ε) (hε : 0 ≤ ε) {M : ℝ} (hM : (s.card : ℝ) ≤ M) (v : X) (q : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hv : ∀ j ∈ s, ∑ k ∈ s.erase j, ‖a k (a j v)‖ ^ 2 ≤ 2 * q * ‖a j v‖ ^ 2 + e) :
    ∑ k ∈ s, ‖a k v‖ ^ 2 ≤ 2 * (q + 1) * ‖v‖ ^ 2 + (M * e + M ^ 2 * (ε * ‖v‖ ^ 2)) := by
  set σ := ∑ k ∈ s, ‖a k v‖ ^ 2 with hσ
  set w := ∑ k ∈ s, a k v with hw
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hεv : 0 ≤ ε * ‖v‖ ^ 2 := by positivity
  have h1 : σ ≤ ‖v‖ * ‖w‖ := by
    have : σ = (⟪v, w⟫_ℂ).re := by
      rw [hw, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k hk => h.sq hk v
    rw [this]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : ‖w‖ ^ 2 ≤ (1 + 2 * q) * σ + (M * e + M ^ 2 * (ε * ‖v‖ ^ 2)) := by
    have e1 : ‖w‖ ^ 2 = ∑ j ∈ s, ∑ k ∈ s, (⟪a k v, a j v⟫_ℂ).re := by
      have : ((‖w‖ : ℂ) ^ 2) = ∑ j ∈ s, ∑ k ∈ s, ⟪a k v, a j v⟫_ℂ := by
        have h3 : ⟪w, w⟫_ℂ = (‖w‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K w
        rw [← h3]
        conv_lhs => rw [hw, inner_sum]
        exact Finset.sum_congr rfl fun j _ => sum_inner _ _ _
      have h4 := congrArg Complex.re this
      rw [Complex.re_sum] at h4
      simp only [Complex.re_sum] at h4
      rw [← h4]; norm_cast
    have e2 : ∀ j ∈ s, ∑ k ∈ s, (⟪a k v, a j v⟫_ℂ).re ≤ (1 + 2 * q) * ‖a j v‖ ^ 2 + (e + M * (ε * ‖v‖ ^ 2)) := fun j hj => by
      rw [← Finset.add_sum_erase s _ hj]
      have k1 : (⟪a j v, a j v⟫_ℂ).re = ‖a j v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have k2 : ∑ k ∈ s.erase j, (⟪a k v, a j v⟫_ℂ).re ≤ ∑ k ∈ s.erase j, (‖a k (a j v)‖ ^ 2 + ε * ‖v‖ ^ 2) :=
        Finset.sum_le_sum fun k hk => h.cross hε hj (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm v
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at k2
      have k3 : ((s.erase j).card : ℝ) * (ε * ‖v‖ ^ 2) ≤ M * (ε * ‖v‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hM) hεv
        exact_mod_cast Finset.card_le_card (Finset.erase_subset j s)
      rw [k1]
      have := hv j hj
      linarith
    rw [e1]
    refine (Finset.sum_le_sum e2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have k4 : (s.card : ℝ) * (e + M * (ε * ‖v‖ ^ 2)) ≤ M * (e + M * (ε * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_right hM (by positivity)
    have k5 : M * (e + M * (ε * ‖v‖ ^ 2)) = M * e + M ^ 2 * (ε * ‖v‖ ^ 2) := by ring
    linarith
  set D := M * e + M ^ 2 * (ε * ‖v‖ ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_total σ D with h3 | h3
  · have : 0 ≤ 2 * ((q : ℝ) + 1) * ‖v‖ ^ 2 := by positivity
    linarith
  · have h4 : σ ^ 2 ≤ ‖v‖ ^ 2 * ((2 + 2 * q) * σ) := by
      calc σ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ hσ0 h1 2
        _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 * ((2 + 2 * q) * σ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    rcases hσ0.eq_or_lt with h5 | h5
    · rw [← h5]; positivity
    · have h6 : σ ≤ 2 * (q + 1) * ‖v‖ ^ 2 := le_of_mul_le_mul_right (by nlinarith) h5
      linarith

/-- **Counting.** -/
theorem count_le {M : ℝ} (hM1 : 1 ≤ M) (hε : 0 ≤ ε) (q : ℕ) : ∀ (s : Finset K) (v : X) (η : ℝ), (s.card : ℝ) ≤ M → AlmostProj a s ε →
    (∀ l : List K, l.Nodup → l.length = q → (∀ k ∈ l, k ∈ s) → ‖act a l v‖ ≤ η) →
      ∑ k ∈ s, ‖a k v‖ ^ 2 ≤ 2 * q * ‖v‖ ^ 2 + (2 * M ^ 2) ^ (q + 1) * (η ^ 2 + ε * ‖v‖ ^ 2) := by
  have hM2 : 1 ≤ 2 * M ^ 2 := by nlinarith
  induction q with
  | zero =>
    intro s v η hs h hl
    have h1 : ‖v‖ ≤ η := hl [] List.nodup_nil rfl (by simp)
    have h2 : ∑ k ∈ s, ‖a k v‖ ^ 2 ≤ ∑ _k ∈ s, ‖v‖ ^ 2 := Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (h.le hk v) 2
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (s.card : ℝ) * ‖v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    have h4 : ‖v‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg v) h1 2
    have h5 : 0 ≤ ε * ‖v‖ ^ 2 := by positivity
    have h6 : M * ‖v‖ ^ 2 ≤ 2 * M ^ 2 * (η ^ 2 + ε * ‖v‖ ^ 2) := by
      calc M * ‖v‖ ^ 2 ≤ (2 * M ^ 2) * (η ^ 2 + ε * ‖v‖ ^ 2) := mul_le_mul (by nlinarith) (by linarith) (sq_nonneg _) (by positivity)
        _ = _ := rfl
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, pow_one]
    linarith
  | succ q ih =>
    intro s v η hs h hl
    set F := η ^ 2 + ε * ‖v‖ ^ 2 with hF
    have hεv : 0 ≤ ε * ‖v‖ ^ 2 := by positivity
    have hF0 : 0 ≤ F := by positivity
    have hP : 1 ≤ (2 * M ^ 2) ^ (q + 1) := one_le_pow₀ hM2
    have step : ∀ j ∈ s, ∑ k ∈ s.erase j, ‖a k (a j v)‖ ^ 2 ≤ 2 * q * ‖a j v‖ ^ 2 + (2 * M ^ 2) ^ (q + 1) * F := fun j hj => by
      have hc : ((s.erase j).card : ℝ) ≤ M := le_trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset j s)) hs
      have h1 := ih (s.erase j) (a j v) η hc (h.mono (Finset.erase_subset j s)) fun l hn hlen hmem => by
        refine hl (j :: l) (List.nodup_cons.2 ⟨fun hjl => Finset.notMem_erase j s (hmem j hjl), hn⟩) (by simp [hlen]) fun k hk => ?_
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hj
        · exact Finset.mem_of_mem_erase (hmem k hk)
      refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have h2 : ‖a j v‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h.le hj v) 2
      rw [hF]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hε)
    have h3 := count_step h hε hs v q (by positivity) step
    refine h3.trans ?_
    push_cast
    refine add_le_add le_rfl ?_
    set Q := (2 * M ^ 2) ^ (q + 1) with hQ
    have h4 : M * (Q * F) ≤ M ^ 2 * (Q * F) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h5 : ε * ‖v‖ ^ 2 ≤ Q * F := by
      have : ε * ‖v‖ ^ 2 ≤ F := by rw [hF]; linarith [sq_nonneg η]
      nlinarith
    have h6 : M ^ 2 * (ε * ‖v‖ ^ 2) ≤ M ^ 2 * (Q * F) := mul_le_mul_of_nonneg_left h5 (by positivity)
    calc M * (Q * F) + M ^ 2 * (ε * ‖v‖ ^ 2) ≤ M ^ 2 * (Q * F) + M ^ 2 * (Q * F) := add_le_add h4 h6
      _ = (2 * M ^ 2) ^ (q + 1 + 1) * F := by rw [pow_succ _ (q + 1), ← hQ]; ring

end count

end IsingCompleteness.OG
