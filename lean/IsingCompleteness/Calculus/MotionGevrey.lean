-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import IsingCompleteness.Proofs.GevreyBump

/-!
# Energy cutoffs with explicit constants
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators

/-- The bounds of the Gevrey class at the points of `s`. -/
def GBound (A : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop := ∀ (k : ℕ), ∀ x ∈ s, |iteratedDeriv k f x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2

theorem GBound.mono {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A') {s : Set ℝ} {f : ℝ → ℝ} (hf : GBound A s f) : GBound A' s f := fun k x hx =>
  (hf k x hx).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA h _) (by positivity))

theorem smooth_nat {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) : ContDiff ℝ k f := hf.of_le (mod_cast le_top)

theorem iteratedDeriv_off {F : ℝ → ℝ} {a b : ℝ} (h : tsupport F ⊆ Set.Icc a b) {x : ℝ} (hx : x ∉ Set.Icc a b) (k : ℕ) : iteratedDeriv k F x = 0 := by
  have h1 : F =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun hh => hx (h hh)
  rw [h1.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero]

theorem GBound.mul {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {s : Set ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfb : GBound A s f) (hgb : GBound B s g) : GBound (2 * (A + B + 1) ^ 2) s fun x => f x * g x := by
  intro k x hx
  set M := A + B + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  have h1 := hfb.mono hA (show A ≤ M by linarith)
  have h2 := hgb.mono hB (show B ≤ M by linarith)
  rw [iteratedDeriv_fun_mul (smooth_nat hf k).contDiffAt (smooth_nat hg k).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1), |(k.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x| ≤ M ^ (k + 2) * (k.factorial : ℝ) ^ 2 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have e1 : ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) = k.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have e2 : ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) ≤ k.factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial hik)
    calc (k.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (k - i) g x|
        ≤ (k.choose i : ℝ) * (M ^ (i + 1) * (i.factorial : ℝ) ^ 2) * (M ^ (k - i + 1) * ((k - i).factorial : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h1 i x hx) (Nat.cast_nonneg _)) (h2 (k - i) x hx) (abs_nonneg _) (by positivity)
      _ = M ^ (i + 1 + (k - i + 1)) * (((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) * ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) := by
          rw [pow_add]; ring
      _ = M ^ (k + 2) * ((k.factorial : ℝ) * ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) := by
          rw [e1, show i + 1 + (k - i + 1) = k + 2 by omega]
      _ ≤ M ^ (k + 2) * ((k.factorial : ℝ) * (k.factorial : ℝ)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
  have h4 : M ^ (k + 2) ≤ (M ^ 2) ^ (k + 1) := by rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by omega)
  calc ((k + 1 : ℕ) : ℝ) * (M ^ (k + 2) * (k.factorial : ℝ) ^ 2) ≤ 2 ^ (k + 1) * ((M ^ 2) ^ (k + 1) * (k.factorial : ℝ) ^ 2) := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem gevrey_mul_bound {A B a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {F g : ℝ → ℝ} (hF : F ∈ Gevrey A a b) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgb : GBound B (Set.Icc a b) g) :
    (fun x => F x * g x) ∈ Gevrey (2 * (A + B + 1) ^ 2) a b := by
  have hs : tsupport (fun x => F x * g x) ⊆ Set.Icc a b := (tsupport_mul_subset_left (f := F) (g := g)).trans hF.2.1
  refine ⟨hF.1.mul hg, hs, fun k x => ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · exact GBound.mul hA hB hF.1 hg (fun k x _ => hF.2.2 k x) hgb k x hx
  · rw [iteratedDeriv_off hs hx, abs_zero]
    positivity

theorem gevrey_abs_le {A a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey A a b) (x : ℝ) : |F x| ≤ A := by
  have := hF.2.2 0 x
  simpa using this

/-- The function `e^{sE}`, cut off outside of `[γ, Y]`. -/
theorem exists_exp_cutoff (γ Y s : ℝ) (hγ : 0 < γ) (hY : γ ≤ Y) : ∃ (Λ : ℝ) (F : ℝ → ℝ), 1 ≤ Λ ∧ F ∈ Gevrey Λ (γ / 2) (Y + 1) ∧ ∀ E ∈ Set.Icc γ Y, F E = Real.exp (s * E) := by
  obtain ⟨A, φ, hA, hφ, _, h1⟩ := exists_gevrey_cutoff (γ / 2) γ Y (Y + 1) (by linarith) hY (by linarith)
  have hB : 0 ≤ (|s| + 1) * Real.exp (|s| * (Y + 1)) := by positivity
  have hg : GBound ((|s| + 1) * Real.exp (|s| * (Y + 1))) (Set.Icc (γ / 2) (Y + 1)) fun x => Real.exp (s * x) := by
    intro k x hx
    rw [iteratedDeriv_exp_const_mul, abs_mul, abs_pow, Real.abs_exp, mul_pow]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have h2 : Real.exp (s * x) ≤ Real.exp (|s| * (Y + 1)) := Real.exp_le_exp.2 (mul_le_mul (le_abs_self s) hx.2 hx0 (abs_nonneg s))
    have h3 : (1 : ℝ) ≤ Real.exp (|s| * (Y + 1)) := Real.one_le_exp (mul_nonneg (abs_nonneg s) (by linarith))
    have h4 : |s| ^ k ≤ (|s| + 1) ^ (k + 1) := (pow_le_pow_left₀ (abs_nonneg s) (by linarith) k).trans (pow_le_pow_right₀ (by linarith [abs_nonneg s]) (Nat.le_succ k))
    have h5 : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k))
    calc |s| ^ k * Real.exp (s * x) ≤ (|s| + 1) ^ (k + 1) * Real.exp (|s| * (Y + 1)) := mul_le_mul h4 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ (|s| + 1) ^ (k + 1) * Real.exp (|s| * (Y + 1)) ^ (k + 1) := by gcongr; exact le_self_pow₀ h3 (by omega)
      _ ≤ (|s| + 1) ^ (k + 1) * Real.exp (|s| * (Y + 1)) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) h5
  refine ⟨_, fun x => φ x * Real.exp (s * x), ?_, gevrey_mul_bound (by linarith) hB hφ (by fun_prop) hg, fun E hE => ?_⟩
  · nlinarith
  · simp only
    rw [h1 E hE, one_mul]

end IsingCompleteness.Mot
