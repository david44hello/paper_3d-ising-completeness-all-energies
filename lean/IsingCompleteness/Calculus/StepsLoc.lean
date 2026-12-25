-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsRows
public import IsingCompleteness.Calculus.StepsTime
public import IsingCompleteness.Calculus.StepsCut

/-!
# Parts and readings of localized vectors with bounded energies

The adjoint of a product map takes a localized vector of bounded energy to a vector of the same kind, up to small errors, and so does the product map itself. The errors are given by the constants of the rows.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

/-! ### Cutoffs of the energy with a small relative width -/

section sharp

theorem iterated_affine (G : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (s t : ℝ) (k : ℕ) (x : ℝ) : iteratedDeriv k (fun x => G (s * x + t)) x = s ^ k * iteratedDeriv k G (s * x + t) := by
  have h1 := iteratedDeriv_comp_const_mul (𝕜 := ℝ) (n := k) (f := fun y => G (y + t)) (hG.of_le (by exact_mod_cast le_top) |>.comp (contDiff_id.add contDiff_const)) s
  have h2 := congrFun h1 x
  simp only [iteratedDeriv_comp_add_const, smul_eq_mul] at h2
  exact h2

/-- Cutoffs that are one up to `Y'` and vanish above `(1 + η) Y'`, with a constant of the order `1 / η`. -/
theorem exists_sharp (m : ℝ) (hm : 0 < m) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ Y' η : ℝ, m ≤ Y' → 0 < η → η ≤ 1 / 2 → ∃ F ∈ Gevrey (A₀ / η) (m / 4) ((1 + η) * Y'), (∀ E, 0 ≤ F E ∧ F E ≤ 1) ∧ ∀ E, m / 2 ≤ E → E ≤ Y' → F E = 1 := by
  obtain ⟨A, G, hA, ⟨hGs, hGt, hGb⟩, hG01, hG1⟩ := exists_gevrey_cutoff 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)
  have hA5 : 1 ≤ A * (1 + 5 / m) := one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right (by positivity))
  refine ⟨A * (1 + 5 / m), hA5, fun Y' η hY hη hη1 => ?_⟩
  have hY0 : 0 < Y' := hm.trans_le hY
  have hG0 : ∀ x ≤ 0, G x = 0 := fun x hx => by
    by_contra hne
    have h2 : ∀ᶠ y in nhds x, G y ≠ 0 := hGs.continuous.continuousAt.eventually_ne hne
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h2
    have h3 := hball (y := x - ε / 2) (by rw [Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith)
    have h4 := (hGt (subset_tsupport G h3)).1
    linarith
  -- the two transitions
  set s₁ : ℝ := 4 / m with hs₁
  set s₂ : ℝ := -(1 / (η * Y')) with hs₂
  set t₂ : ℝ := (1 + η) / η with ht₂
  have hηY : 0 < η * Y' := by positivity
  have e₁ : ∀ E, s₁ * E + -1 = (E - m / 4) / (m / 4) := fun E => by rw [hs₁]; field_simp; ring
  have e₂ : ∀ E, s₂ * E + t₂ = ((1 + η) * Y' - E) / (η * Y') := fun E => by rw [hs₂, ht₂]; field_simp; ring
  set G₁ : ℝ → ℝ := fun E => G (s₁ * E + -1) with hG₁
  set G₂ : ℝ → ℝ := fun E => G (s₂ * E + t₂) with hG₂
  have hG₁s : ContDiff ℝ (⊤ : ℕ∞) G₁ := hGs.comp (by fun_prop)
  have hG₂s : ContDiff ℝ (⊤ : ℕ∞) G₂ := hGs.comp (by fun_prop)
  set c₁ : ℝ := 5 / 8 * m with hc₁
  set c₂ : ℝ := (1 - η / 2) * Y' with hc₂
  have hcc : c₁ < c₂ := by rw [hc₁, hc₂]; nlinarith
  have one₁ : ∀ E, m / 2 ≤ E → E ≤ 3 / 4 * m → G₁ E = 1 := fun E h1 h2 => by
    refine hG1 _ ⟨?_, ?_⟩ <;> rw [e₁]
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  have one₂ : ∀ E, (1 - η) * Y' ≤ E → E ≤ Y' → G₂ E = 1 := fun E h1 h2 => by
    refine hG1 _ ⟨?_, ?_⟩ <;> rw [e₂]
    · rw [le_div_iff₀ hηY]; linarith
    · rw [div_le_iff₀ hηY]; linarith
  set F : ℝ → ℝ := fun E => if E ≤ c₁ then G₁ E else if E ≤ c₂ then 1 else G₂ E with hF
  -- locally the function is one of the three
  have loc : ∀ E, F =ᶠ[nhds E] G₁ ∨ (F =ᶠ[nhds E] fun _ => 1) ∨ F =ᶠ[nhds E] G₂ := fun E => by
    rcases lt_or_ge E c₁ with h | h
    · left
      filter_upwards [Iio_mem_nhds h] with x hx
      exact ite_eq_left (le_of_lt hx)
    rcases lt_or_ge E c₂ with h' | h'
    · right; left
      filter_upwards [Ioo_mem_nhds (show m / 2 < E by rw [hc₁] at h; linarith) h'] with x hx
      rw [hF]; simp only
      split_ifs with h1 h2
      · exact one₁ x hx.1.le (by rw [hc₁] at h1; linarith)
      · rfl
      · exact absurd hx.2.le h2
    · right; right
      filter_upwards [Ioi_mem_nhds (show max c₁ ((1 - η) * Y') < E from max_lt (hcc.trans_le h') (lt_of_lt_of_le (by rw [hc₂]; nlinarith) h'))] with x hx
      have hx1 : c₁ < x := (le_max_left _ _).trans_lt hx
      have hx2 : (1 - η) * Y' < x := (le_max_right _ _).trans_lt hx
      rw [hF]; simp only
      rw [ite_eq_right (not_le.2 hx1)]
      split_ifs with h2
      · exact (one₂ x hx2.le (by rw [hc₂] at h2; nlinarith)).symm
      · rfl
  have hA0 : 0 < A := by linarith
  set Λ := A * (1 + 5 / m) / η with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, le_div_iff₀ hη, one_mul]
    linarith
  have hAΛ : ∀ s : ℝ, |s| ≤ (4 / m + 1 / m) / η → A * (|s| + 1) ≤ Λ := fun s hs => by
    have h1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    calc A * (|s| + 1) ≤ A * ((4 / m + 1 / m) / η + 1 / η) := mul_le_mul_of_nonneg_left (add_le_add hs h1) hA0.le
      _ = Λ := by rw [hΛ]; field_simp; ring
  have hs₁' : |s₁| ≤ (4 / m + 1 / m) / η := by
    rw [hs₁, abs_of_pos (by positivity), le_div_iff₀ hη]
    have h1 : 0 < 1 / m := by positivity
    have h2 : 0 < 4 / m := by positivity
    nlinarith
  have hs₂' : |s₂| ≤ (4 / m + 1 / m) / η := by
    rw [hs₂, abs_neg, abs_of_pos (by positivity)]
    calc 1 / (η * Y') = 1 / Y' / η := by field_simp
      _ ≤ (4 / m + 1 / m) / η := by
        refine div_le_div_of_nonneg_right ?_ hη.le
        have h1 : 1 / Y' ≤ 1 / m := one_div_le_one_div_of_le hm hY
        have h2 : 0 < 4 / m := by positivity
        linarith
  have bd : ∀ (s t : ℝ), |s| ≤ (4 / m + 1 / m) / η → ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k (fun x => G (s * x + t)) x| ≤ Λ ^ (k + 1) * (k.factorial : ℝ) ^ 2 := fun s t hs k x => by
    rw [iterated_affine G hGs, abs_mul, abs_pow]
    calc |s| ^ k * |iteratedDeriv k G (s * x + t)| ≤ (|s| + 1) ^ k * (A ^ (k + 1) * (k.factorial : ℝ) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by linarith) k) (hGb k _) (abs_nonneg _) (by positivity)
      _ ≤ (|s| + 1) ^ (k + 1) * (A ^ (k + 1) * (k.factorial : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [abs_nonneg s]) (Nat.le_succ k)) (by positivity)
      _ = (A * (|s| + 1)) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hAΛ s hs) _) (by positivity)
  refine ⟨F, ⟨?_, ?_, fun k x => ?_⟩, fun E => ?_, fun E h1 h2 => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun E => ?_
    rcases loc E with h | h | h
    · exact hG₁s.contDiffAt.congr_of_eventuallyEq h
    · exact contDiffAt_const.congr_of_eventuallyEq h
    · exact hG₂s.contDiffAt.congr_of_eventuallyEq h
  · refine closure_minimal (fun E hE => ?_) isClosed_Icc
    have hE' : F E ≠ 0 := hE
    constructor
    · by_contra h
      push Not at h
      refine hE' ?_
      rw [hF]; simp only
      rw [ite_eq_left (by rw [hc₁]; linarith)]
      refine hG0 _ ?_
      rw [e₁]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · by_contra h
      push Not at h
      have h1 : c₂ < E := lt_of_le_of_lt (by rw [hc₂]; nlinarith) h
      refine hE' ?_
      rw [hF]; simp only
      rw [ite_eq_right (not_le.2 (hcc.trans h1)), ite_eq_right (not_le.2 h1)]
      refine hG0 _ ?_
      rw [e₂]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hηY.le
  · rcases loc x with h | h | h
    · rw [(h.iteratedDeriv_eq k)]; exact bd _ _ hs₁' k x
    · rw [(h.iteratedDeriv_eq k), iteratedDeriv_const]
      have h1 : 1 ≤ Λ ^ (k + 1) * (k.factorial : ℝ) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ1) (one_le_pow₀ (by exact_mod_cast k.factorial_pos))
      split_ifs
      · simpa using h1
      · rw [abs_zero]; positivity
    · rw [(h.iteratedDeriv_eq k)]; exact bd _ _ hs₂' k x
  · rw [hF]; simp only
    split_ifs
    · exact hG01 _
    · norm_num
    · exact hG01 _
  · rw [hF]; simp only
    split_ifs with h3 h4
    · exact one₁ E h1 (by rw [hc₁] at h3; linarith)
    · rfl
    · exact one₂ E (by rw [hc₂] at h4; nlinarith) h2

end sharp

end Steps
end IsingCompleteness
