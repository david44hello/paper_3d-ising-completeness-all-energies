-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import IsingCompleteness.Defs.Pairs

/-!
# Cutoffs: they exist, and products and polynomials keep the class
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The function `exp (-1/x)` -/

private lemma gb_four_pow (k : ℕ) :
    ((2 * k).factorial : ℝ) ≤ 4 ^ k * (k.factorial : ℝ) ^ 2 := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h2 : 2 * k - k = k := by omega
  rw [h2] at h1
  have h3 := Nat.centralBinom_le_four_pow k
  rw [Nat.centralBinom_eq_two_mul_choose] at h3
  have h4 : (2 * k).factorial ≤ 4 ^ k * k.factorial ^ 2 := by
    calc (2 * k).factorial = (2 * k).choose k * k.factorial * k.factorial := h1.symm
      _ = (2 * k).choose k * k.factorial ^ 2 := by rw [mul_assoc, ← pow_two]
      _ ≤ 4 ^ k * k.factorial ^ 2 := Nat.mul_le_mul_right _ h3
  exact_mod_cast h4

private lemma gb_pow_bound (n : ℕ) (x : ℝ) :
    |(x⁻¹) ^ n * expNegInvGlue x| ≤ (n.factorial : ℝ) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero, abs_zero]
    exact Nat.cast_nonneg _
  · have hu : 0 < x⁻¹ := inv_pos.mpr hx
    have he : expNegInvGlue x = Real.exp (-x⁻¹) := by
      unfold expNegInvGlue
      rw [if_neg (not_le.2 hx)]
    have h := Real.pow_div_factorial_le_exp (x := x⁻¹) (hx := hu.le) (n := n)
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    rw [div_le_iff₀ hf] at h
    have hnn : 0 ≤ (x⁻¹) ^ n * Real.exp (-x⁻¹) :=
      mul_nonneg (pow_nonneg hu.le n) (Real.exp_pos _).le
    rw [he, abs_of_nonneg hnn, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h.trans_eq (mul_comm _ _)

private lemma gb_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ n * expNegInvGlue y)
      ((x⁻¹) ^ (n + 2) * expNegInvGlue x - (n : ℝ) * ((x⁻¹) ^ (n + 1) * expNegInvGlue x)) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ n) x
  have h1 : (fun y : ℝ => (Polynomial.X ^ n : Polynomial ℝ).eval y⁻¹ * expNegInvGlue y) =
      fun y : ℝ => (y⁻¹) ^ n * expNegInvGlue y := by
    funext y
    rw [Polynomial.eval_pow, Polynomial.eval_X]
  have h2 : ((Polynomial.X : Polynomial ℝ) ^ 2 * ((Polynomial.X ^ n : Polynomial ℝ) -
        Polynomial.derivative (R := ℝ) (Polynomial.X ^ n))).eval x⁻¹ * expNegInvGlue x =
      (x⁻¹) ^ (n + 2) * expNegInvGlue x - (n : ℝ) * ((x⁻¹) ^ (n + 1) * expNegInvGlue x) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.derivative_X_pow, Polynomial.eval_C, Nat.add_sub_cancel]
      push_cast
      ring
  rw [h1, h2] at h
  exact h

private lemma gb_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (y⁻¹) ^ n * expNegInvGlue y) := by
  have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := (⊤ : ℕ∞))
    (Polynomial.X ^ n : Polynomial ℝ)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

private lemma gb_cd {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) : ContDiff ℝ k f :=
  hf.of_le (mod_cast le_top)

/-- The `k`-th derivative of `x⁻ⁿ exp (-1/x)` is at most `2 ^ k (n + 2 k)!`. -/
private lemma gb_iter (k : ℕ) : ∀ (n : ℕ) (x : ℝ),
    |iteratedDeriv k (fun y : ℝ => (y⁻¹) ^ n * expNegInvGlue y) x| ≤
      2 ^ k * ((n + 2 * k).factorial : ℝ) := by
  induction k with
  | zero =>
    intro n x
    have h := gb_pow_bound n x
    simpa only [iteratedDeriv_zero, pow_zero, one_mul, mul_zero, add_zero] using h
  | succ k ih =>
    intro n x
    have hd : deriv (fun y : ℝ => (y⁻¹) ^ n * expNegInvGlue y) =
        fun y : ℝ => (y⁻¹) ^ (n + 2) * expNegInvGlue y -
          (n : ℝ) * ((y⁻¹) ^ (n + 1) * expNegInvGlue y) := by
      funext y
      exact (gb_hasDeriv n y).deriv
    have hc : ∀ j : ℕ, ContDiffAt ℝ k (fun y : ℝ => (y⁻¹) ^ j * expNegInvGlue y) x :=
      fun j => (gb_cd (gb_smooth j) k).contDiffAt
    have hc2 : ContDiffAt ℝ k
        (fun y : ℝ => (n : ℝ) * ((y⁻¹) ^ (n + 1) * expNegInvGlue y)) x :=
      contDiffAt_const.mul (hc (n + 1))
    have e3 : iteratedDeriv k
        (fun y : ℝ => (n : ℝ) * ((y⁻¹) ^ (n + 1) * expNegInvGlue y)) x =
        (n : ℝ) * iteratedDeriv k (fun y : ℝ => (y⁻¹) ^ (n + 1) * expNegInvGlue y) x :=
      iteratedDeriv_const_mul_field (n : ℝ) (fun y : ℝ => (y⁻¹) ^ (n + 1) * expNegInvGlue y)
    have e4 : iteratedDeriv k (fun y : ℝ => (y⁻¹) ^ (n + 2) * expNegInvGlue y -
          (n : ℝ) * ((y⁻¹) ^ (n + 1) * expNegInvGlue y)) x =
        iteratedDeriv k (fun y : ℝ => (y⁻¹) ^ (n + 2) * expNegInvGlue y) x -
          (n : ℝ) * iteratedDeriv k (fun y : ℝ => (y⁻¹) ^ (n + 1) * expNegInvGlue y) x := by
      rw [← e3]
      exact iteratedDeriv_fun_sub (hc (n + 2)) hc2
    rw [iteratedDeriv_succ', hd, e4]
    have h1 := ih (n + 2) x
    have h2 := ih (n + 1) x
    have e1 : n + 2 + 2 * k = n + 2 * (k + 1) := by omega
    have e2 : n + 2 * (k + 1) = (n + 1 + 2 * k) + 1 := by omega
    rw [e1] at h1
    have hfN : n * (n + 1 + 2 * k).factorial ≤ (n + 2 * (k + 1)).factorial := by
      rw [e2, Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    have hf : (n : ℝ) * ((n + 1 + 2 * k).factorial : ℝ) ≤ ((n + 2 * (k + 1)).factorial : ℝ) := by
      exact_mod_cast hfN
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h3 : |(n : ℝ) * iteratedDeriv k (fun y : ℝ => (y⁻¹) ^ (n + 1) * expNegInvGlue y) x| ≤
        2 ^ k * ((n + 2 * (k + 1)).factorial : ℝ) := by
      rw [abs_mul, abs_of_nonneg hn]
      calc (n : ℝ) * |iteratedDeriv k (fun y : ℝ => (y⁻¹) ^ (n + 1) * expNegInvGlue y) x|
          ≤ (n : ℝ) * (2 ^ k * ((n + 1 + 2 * k).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hn
        _ = 2 ^ k * ((n : ℝ) * ((n + 1 + 2 * k).factorial : ℝ)) := by ring
        _ ≤ 2 ^ k * ((n + 2 * (k + 1)).factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hf (by positivity)
    have h4 : (2 : ℝ) ^ (k + 1) * ((n + 2 * (k + 1)).factorial : ℝ) =
        2 ^ k * ((n + 2 * (k + 1)).factorial : ℝ) +
          2 ^ k * ((n + 2 * (k + 1)).factorial : ℝ) := by
      rw [pow_succ, mul_two, add_mul]
    rw [h4]
    rw [abs_le] at h1 h3 ⊢
    constructor
    · linarith [h1.1, h3.2]
    · linarith [h1.2, h3.1]

private lemma gb_exp (k : ℕ) (x : ℝ) :
    |iteratedDeriv k expNegInvGlue x| ≤ (8 : ℝ) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
  have h := gb_iter k 0 x
  have he : (fun y : ℝ => (y⁻¹) ^ 0 * expNegInvGlue y) = expNegInvGlue := by
    funext y
    rw [pow_zero, one_mul]
  rw [he, Nat.zero_add] at h
  have h48 : (2 : ℝ) ^ k * 4 ^ k = 8 ^ k := by
    rw [← mul_pow]
    norm_num
  calc |iteratedDeriv k expNegInvGlue x| ≤ 2 ^ k * ((2 * k).factorial : ℝ) := h
    _ ≤ 2 ^ k * (4 ^ k * (k.factorial : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (gb_four_pow k) (by positivity)
    _ = 8 ^ k * (k.factorial : ℝ) ^ 2 := by rw [← mul_assoc, h48]
    _ ≤ 8 ^ (k + 1) * (k.factorial : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
          (by positivity)

/-! ### General estimates -/

private lemma gb_mono {A M : ℝ} (hA : 0 ≤ A) (h : A ≤ M) {f : ℝ → ℝ}
    (hf : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2) :
    ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ M ^ (k + 1) * (k.factorial : ℝ) ^ 2 :=
  fun k x => (hf k x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA h (k + 1)) (by positivity))

private lemma gb_mul_term {M u v : ℝ} (hM0 : 0 ≤ M) {i k : ℕ} (hik : i ≤ k)
    (h1 : |u| ≤ M ^ (i + 1) * (i.factorial : ℝ) ^ 2)
    (h2 : |v| ≤ M ^ (k - i + 1) * ((k - i).factorial : ℝ) ^ 2) :
    |(k.choose i : ℝ) * u * v| ≤ M ^ (k + 2) * (k.factorial : ℝ) ^ 2 := by
  have hcf : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hle : (i.factorial : ℝ) * ((k - i).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd k.factorial_pos (Nat.factorial_mul_factorial_dvd_factorial hik)
  have hp : M ^ (i + 1) * M ^ (k - i + 1) = M ^ (k + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hch : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg hch]
  calc (k.choose i : ℝ) * |u| * |v|
      ≤ (k.choose i : ℝ) * (M ^ (i + 1) * (i.factorial : ℝ) ^ 2) *
          (M ^ (k - i + 1) * ((k - i).factorial : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hch) h2 (abs_nonneg _) (by positivity)
    _ = (M ^ (i + 1) * M ^ (k - i + 1)) *
          (((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) *
            ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) := by ring
    _ = M ^ (k + 2) * ((k.factorial : ℝ) *
          ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) := by rw [hp, hcf]
    _ ≤ M ^ (k + 2) * ((k.factorial : ℝ) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
          (pow_nonneg hM0 _)
    _ = M ^ (k + 2) * (k.factorial : ℝ) ^ 2 := by rw [← pow_two]

private lemma gb_mul_bound {M : ℝ} (hM : 1 ≤ M) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfb : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ M ^ (k + 1) * (k.factorial : ℝ) ^ 2)
    (hgb : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k g x| ≤ M ^ (k + 1) * (k.factorial : ℝ) ^ 2)
    (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (fun y => f y * g y) x| ≤
      (2 * M ^ 2) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hL : iteratedDeriv k (fun y => f y * g y) x = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x :=
    iteratedDeriv_fun_mul (gb_cd hf k).contDiffAt (gb_cd hg k).contDiffAt
  have hterm : ∀ i ∈ Finset.range (k + 1),
      |(k.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x| ≤
        M ^ (k + 2) * (k.factorial : ℝ) ^ 2 := by
    intro i hi
    have hik : i ≤ k := by
      have := Finset.mem_range.mp hi
      omega
    exact gb_mul_term hM0 hik (hfb i x) (hgb (k - i) x)
  have a1 : (k : ℝ) + 1 ≤ 2 ^ (k + 1) := by
    have h : k + 1 ≤ 2 ^ (k + 1) := (k + 1).lt_two_pow_self.le
    exact_mod_cast h
  have a2 : M ^ (k + 2) ≤ M ^ (2 * (k + 1)) := pow_le_pow_right₀ hM (by omega)
  rw [hL]
  calc |∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x|
      ≤ ∑ i ∈ Finset.range (k + 1),
        |(k.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (k + 1), M ^ (k + 2) * (k.factorial : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((k : ℝ) + 1) * (M ^ (k + 2) * (k.factorial : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ 2 ^ (k + 1) * (M ^ (2 * (k + 1)) * (k.factorial : ℝ) ^ 2) :=
        mul_le_mul a1 (mul_le_mul_of_nonneg_right a2 (by positivity)) (by positivity)
          (by positivity)
    _ = (2 * M ^ 2) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_assoc]

private lemma gb_affine {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2)
    (s t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => f (s * x + t)) ∧
      ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k (fun x : ℝ => f (s * x + t)) x| ≤
        (A * (|s| + 1)) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
  have hs0 := abs_nonneg s
  constructor
  · have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => s * x + t) := by fun_prop
    exact hf.comp h
  · intro k x
    have h1 : iteratedDeriv k (fun x : ℝ => f (s * x + t)) x =
        s ^ k * iteratedDeriv k f (s * x + t) := by
      have ha : ContDiff ℝ k (fun y : ℝ => y + t) := by fun_prop
      have hg : ContDiff ℝ k (fun y : ℝ => f (y + t)) := (gb_cd hf k).comp ha
      have h2 := congrFun (iteratedDeriv_comp_const_mul hg s) x
      have h3 := congrFun (iteratedDeriv_comp_add_const k f t) (s * x)
      exact h2.trans (congrArg (fun z => s ^ k * z) h3)
    have h4 := hb k (s * x + t)
    have h5 : |s| ^ k ≤ (|s| + 1) ^ (k + 1) :=
      (pow_le_pow_left₀ hs0 (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    rw [h1, abs_mul, abs_pow]
    calc |s| ^ k * |iteratedDeriv k f (s * x + t)|
        ≤ (|s| + 1) ^ (k + 1) * (A ^ (k + 1) * (k.factorial : ℝ) ^ 2) :=
          mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
      _ = (A * (|s| + 1)) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
          rw [mul_pow]
          ring

private lemma gb_primitive {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) {H h : ℝ → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) h)
    (hb : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k h x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2)
    (hd : ∀ x, HasDerivAt H (r * h x) x) (h01 : ∀ x, 0 ≤ H x ∧ H x ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) H ∧ ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k H x| ≤
      ((A + 1) * (r + 1)) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
  have hder : deriv H = fun x => r * h x := funext fun x => (hd x).deriv
  have hC : 1 ≤ (A + 1) * (r + 1) := by nlinarith [mul_nonneg hA hr]
  constructor
  · refine contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [hder]
    exact contDiff_const.mul hs
  · intro k x
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
        one_pow, mul_one]
      rw [abs_of_nonneg (h01 x).1]
      exact (h01 x).2.trans hC
    | succ k =>
      have e : iteratedDeriv k (fun y => r * h y) x = r * iteratedDeriv k h x :=
        iteratedDeriv_const_mul_field r h
      rw [iteratedDeriv_succ', hder, e, abs_mul, abs_of_nonneg hr]
      have a1 : r ≤ (r + 1) ^ (k + 1 + 1) :=
        (by linarith : r ≤ r + 1).trans (le_self_pow₀ (by linarith) (by omega))
      have a2 : A ^ (k + 1) ≤ (A + 1) ^ (k + 1 + 1) :=
        (pow_le_pow_left₀ hA (by linarith) (k + 1)).trans
          (pow_le_pow_right₀ (by linarith) (Nat.le_succ (k + 1)))
      have a3 : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have a4 : (k.factorial : ℝ) ^ 2 ≤ ((k + 1).factorial : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) a3 2
      calc r * |iteratedDeriv k h x| ≤ r * (A ^ (k + 1) * (k.factorial : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hb k x) hr
        _ ≤ (r + 1) ^ (k + 1 + 1) * ((A + 1) ^ (k + 1 + 1) * ((k + 1).factorial : ℝ) ^ 2) :=
            mul_le_mul a1 (mul_le_mul a2 a4 (by positivity) (by positivity)) (by positivity)
              (by positivity)
        _ = ((A + 1) * (r + 1)) ^ (k + 1 + 1) * ((k + 1).factorial : ℝ) ^ 2 := by
            rw [mul_pow]
            ring

/-! ### The smooth step -/

private lemma gb_bump : ∃ (A : ℝ) (h : ℝ → ℝ), 0 ≤ A ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
    (∀ (k : ℕ) (x : ℝ), |iteratedDeriv k h x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2) ∧
    (∀ x, 0 ≤ h x) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h x) ∧ (∀ x ≤ 0, h x = 0) ∧
    ∀ x, 1 ≤ x → h x = 0 := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
  obtain ⟨h1, h2⟩ := gb_affine (A := 8) (by norm_num) hsm gb_exp (-1) 1
  have hab : (0 : ℝ) ≤ |(-1 : ℝ)| := abs_nonneg _
  have hM : (8 : ℝ) ≤ 8 * (|(-1 : ℝ)| + 1) := by linarith
  refine ⟨2 * (8 * (|(-1 : ℝ)| + 1)) ^ 2,
    fun x => expNegInvGlue x * expNegInvGlue (-1 * x + 1), by positivity, hsm.mul h1,
    gb_mul_bound (by linarith) hsm h1 (gb_mono (by norm_num) hM gb_exp) h2, ?_, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  · intro x hx
    exact mul_pos (expNegInvGlue.pos_of_pos hx.1)
      (expNegInvGlue.pos_of_pos (by linarith [hx.2]))
  · intro x hx
    exact mul_eq_zero_of_left (expNegInvGlue.zero_of_nonpos hx) _
  · intro x hx
    exact mul_eq_zero_of_right _ (expNegInvGlue.zero_of_nonpos (by linarith))

private lemma gb_step : ∃ (A : ℝ) (H : ℝ → ℝ), 0 ≤ A ∧ ContDiff ℝ (⊤ : ℕ∞) H ∧
    (∀ (k : ℕ) (x : ℝ), |iteratedDeriv k H x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2) ∧
    (∀ x, 0 ≤ H x ∧ H x ≤ 1) ∧ (∀ x ≤ 0, H x = 0) ∧ ∀ x, 1 ≤ x → H x = 1 := by
  obtain ⟨A, h, hA, hs, hb, h0, hp, hz, ho⟩ := gb_bump
  have hcont : Continuous h := hs.continuous
  have hI : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b =>
    hcont.intervalIntegrable a b
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ y in (0 : ℝ)..1, h y := ⟨_, rfl⟩
  have hpos : 0 < I := by
    rw [hIdef]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hI 0 1) hp zero_lt_one
  have hJ0 : ∀ x ≤ (0 : ℝ), ∫ y in (0 : ℝ)..x, h y = 0 := by
    intro x hx
    have he : Set.EqOn h (fun _ => (0 : ℝ)) (Set.uIcc 0 x) := by
      intro y hy
      rw [Set.uIcc_of_ge hx] at hy
      exact hz y hy.2
    rw [intervalIntegral.integral_congr he]
    simp
  have hJ1 : ∀ x : ℝ, 1 ≤ x → ∫ y in (0 : ℝ)..x, h y = I := by
    intro x hx
    have he : Set.EqOn h (fun _ => (0 : ℝ)) (Set.uIcc 1 x) := by
      intro y hy
      rw [Set.uIcc_of_le hx] at hy
      exact ho y hy.1
    have hz1 : ∫ y in (1 : ℝ)..x, h y = 0 := by
      rw [intervalIntegral.integral_congr he]
      simp
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hI 0 1) (hI 1 x)
    rw [hz1, add_zero] at hadd
    rw [hIdef]
    exact hadd.symm
  have hJ : ∀ x : ℝ, 0 ≤ (∫ y in (0 : ℝ)..x, h y) ∧ (∫ y in (0 : ℝ)..x, h y) ≤ I := by
    intro x
    rcases le_total x 0 with hx | hx
    · rw [hJ0 x hx]
      exact ⟨le_rfl, hpos.le⟩
    · rcases le_total 1 x with hx1 | hx1
      · rw [hJ1 x hx1]
        exact ⟨hpos.le, le_rfl⟩
      · have hadd := intervalIntegral.integral_add_adjacent_intervals (hI 0 x) (hI x 1)
        have p1 : 0 ≤ ∫ y in (0 : ℝ)..x, h y :=
          intervalIntegral.integral_nonneg_of_forall hx h0
        have p2 : 0 ≤ ∫ y in x..(1 : ℝ), h y :=
          intervalIntegral.integral_nonneg_of_forall hx1 h0
        rw [← hIdef] at hadd
        exact ⟨p1, by linarith⟩
  have hr : 0 ≤ I⁻¹ := inv_nonneg.2 hpos.le
  have hII : I⁻¹ * I = 1 := inv_mul_cancel₀ hpos.ne'
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => I⁻¹ * ∫ y in (0 : ℝ)..x, h y) (I⁻¹ * h x) x :=
    fun x => (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul I⁻¹
  have h01 : ∀ x : ℝ, 0 ≤ I⁻¹ * (∫ y in (0 : ℝ)..x, h y) ∧
      I⁻¹ * (∫ y in (0 : ℝ)..x, h y) ≤ 1 := fun x =>
    ⟨mul_nonneg hr (hJ x).1, (mul_le_mul_of_nonneg_left (hJ x).2 hr).trans_eq hII⟩
  obtain ⟨q1, q2⟩ := gb_primitive hA hr hs hb hd h01
  refine ⟨(A + 1) * (I⁻¹ + 1), fun x : ℝ => I⁻¹ * ∫ y in (0 : ℝ)..x, h y, by positivity,
    q1, q2, h01, ?_, ?_⟩
  · intro x hx
    exact mul_eq_zero_of_right _ (hJ0 x hx)
  · intro x hx
    exact (congrArg (fun z => I⁻¹ * z) (hJ1 x hx)).trans hII

private lemma gb_mk {A a b : ℝ} {F : ℝ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) F)
    (h2 : tsupport F ⊆ Set.Icc a b)
    (h3 : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k F x| ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2) :
    F ∈ Gevrey A a b := by
  unfold Gevrey
  exact ⟨h1, h2, h3⟩

/-- There are cutoffs that are one on a given interval. -/
theorem exists_gevrey_cutoff (a c d b : ℝ) (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    ∃ (A : ℝ) (F : ℝ → ℝ), 1 ≤ A ∧ F ∈ Gevrey A a b ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧ ∀ x ∈ Set.Icc c d, F x = 1 := by
  obtain ⟨A, H, hA, hs, hb, h01, hz, ho⟩ := gb_step
  have hca : 0 < c - a := by linarith
  have hbd : 0 < b - d := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (c - a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = -(a * (c - a)⁻¹) := ⟨_, rfl⟩
  obtain ⟨s', hsdef'⟩ : ∃ s' : ℝ, s' = -(b - d)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t', htdef'⟩ : ∃ t' : ℝ, t' = b * (b - d)⁻¹ := ⟨_, rfl⟩
  have e1 : ∀ x : ℝ, s * x + t = (x - a) / (c - a) := by
    intro x
    rw [hsdef, htdef, div_eq_mul_inv]
    ring
  have e2 : ∀ x : ℝ, s' * x + t' = (b - x) / (b - d) := by
    intro x
    rw [hsdef', htdef', div_eq_mul_inv]
    ring
  obtain ⟨p1, p2⟩ := gb_affine hA hs hb s t
  obtain ⟨q1, q2⟩ := gb_affine hA hs hb s' t'
  have hP : 0 ≤ A * (|s| + 1) := by positivity
  have hQ : 0 ≤ A * (|s'| + 1) := by positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = A * (|s| + 1) + A * (|s'| + 1) + 1 := ⟨_, rfl⟩
  have hM : 1 ≤ M := by linarith
  refine ⟨2 * M ^ 2, fun x => H (s * x + t) * H (s' * x + t'), by nlinarith,
    gb_mk (p1.mul q1) ?_ ?_, ?_, ?_⟩
  · refine closure_minimal (fun x hx => ?_) isClosed_Icc
    have hne : H (s * x + t) * H (s' * x + t') ≠ 0 := hx
    constructor
    · by_contra hlt
      have hlt' : x < a := not_le.1 hlt
      apply hne
      refine mul_eq_zero_of_left (hz _ ?_) _
      rw [e1]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hca.le
    · by_contra hlt
      have hlt' : b < x := not_le.1 hlt
      apply hne
      refine mul_eq_zero_of_right _ (hz _ ?_)
      rw [e2]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hbd.le
  · exact gb_mul_bound hM p1 q1 (gb_mono hP (by linarith) p2) (gb_mono hQ (by linarith) q2)
  · intro x
    exact ⟨mul_nonneg (h01 _).1 (h01 _).1, mul_le_one₀ (h01 _).2 (h01 _).1 (h01 _).2⟩
  · intro x hx
    have r1 : H (s * x + t) = 1 := by
      apply ho
      rw [e1, le_div_iff₀ hca]
      linarith [hx.1]
    have r2 : H (s' * x + t') = 1 := by
      apply ho
      rw [e2, le_div_iff₀ hbd]
      linarith [hx.2]
    show H (s * x + t) * H (s' * x + t') = 1
    rw [r1, r2, mul_one]

end IsingCompleteness
