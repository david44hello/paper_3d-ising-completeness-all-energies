-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import IsingCompleteness.Proofs.Readings.Weights

/-!
# Two copies of the signal: moments of the scalar product, and its change under a projection
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open Finset (sum_congr sum_le_sum sum_mul mul_sum sum_comm sum_add_distrib sum_sub_distrib mem_univ)

/-- Bessel's inequality for finite sums. -/
theorem bessel {C P : Type} [Fintype C] [DecidableEq C] [Fintype P] (u : C → P → ℝ)
    (hu : ∀ c c', ∑ p, u c p * u c' p = if c = c' then 1 else 0) (F : P → ℝ) :
    ∑ c, (∑ p, u c p * F p) ^ 2 ≤ ∑ p, F p ^ 2 := by
  have h1 : 0 ≤ ∑ p, (F p - ∑ c, (∑ p', u c p' * F p') * u c p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h2 : ∑ p, (F p - ∑ c, (∑ p', u c p' * F p') * u c p) ^ 2 =
      ∑ p, F p ^ 2 - ∑ c, (∑ p, u c p * F p) ^ 2 := by
    set a : C → ℝ := fun c => ∑ p', u c p' * F p' with ha
    have e1 : ∀ p, (F p - ∑ c, a c * u c p) ^ 2 =
        F p ^ 2 - 2 * ∑ c, a c * (u c p * F p) + ∑ c, ∑ c', a c * a c' * (u c p * u c' p) := by
      intro p
      have : (∑ c, a c * u c p) ^ 2 = ∑ c, ∑ c', a c * a c' * (u c p * u c' p) := by
        rw [sq, Finset.sum_mul_sum]
        exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by ring
      rw [sub_sq, this, mul_assoc, mul_sum]
      congr 3
      exact sum_congr rfl fun c _ => by ring
    change ∑ p, (F p - ∑ c, a c * u c p) ^ 2 = ∑ p, F p ^ 2 - ∑ c, a c ^ 2
    simp only [e1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have e2 : ∑ p, ∑ c, a c * (u c p * F p) = ∑ c, a c ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← mul_sum, sq]
    have e3 : ∑ p, ∑ c, ∑ c', a c * a c' * (u c p * u c' p) = ∑ c, a c ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
      simp only [← mul_sum, hu]
      simp [sq]
    rw [e2, e3]
    ring
  rw [h2] at h1
  linarith

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mean over two independent copies. -/
noncomputable def mean2 (W : Row V → ℝ) (H : Row V → Row V → ℝ) : ℝ := meanW W fun σ => meanW W fun τ => H σ τ

theorem mean2_mono {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) {H H' : Row V → Row V → ℝ} (h : ∀ σ τ, H σ τ ≤ H' σ τ) :
    mean2 W H ≤ mean2 W H' := meanW_mono h₀ fun σ => meanW_mono h₀ fun τ => h σ τ

theorem mean2_add (W : Row V → ℝ) (H H' : Row V → Row V → ℝ) :
    mean2 W (fun σ τ => H σ τ + H' σ τ) = mean2 W H + mean2 W H' := by
  unfold mean2; simp only [meanW_add]

theorem mean2_sub (W : Row V → ℝ) (H H' : Row V → Row V → ℝ) :
    mean2 W (fun σ τ => H σ τ - H' σ τ) = mean2 W H - mean2 W H' := by
  unfold mean2; simp only [meanW_sub]

theorem mean2_const_mul (W : Row V → ℝ) (H : Row V → Row V → ℝ) (c : ℝ) :
    mean2 W (fun σ τ => c * H σ τ) = c * mean2 W H := by
  unfold mean2; simp only [meanW_const_mul]

theorem mean2_sum {ι : Type*} (s : Finset ι) (W : Row V → ℝ) (H : ι → Row V → Row V → ℝ) :
    mean2 W (fun σ τ => ∑ i ∈ s, H i σ τ) = ∑ i ∈ s, mean2 W (H i) := by
  unfold mean2; simp only [meanW_sum]

theorem mean2_prod (W : Row V → ℝ) (F G : Row V → ℝ) : mean2 W (fun σ τ => F σ * G τ) = meanW W F * meanW W G := by
  unfold mean2; simp only [meanW_const_mul, meanW_mul_const]

theorem mean2_nonneg {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) {H : Row V → Row V → ℝ} (h : ∀ σ τ, 0 ≤ H σ τ) : 0 ≤ mean2 W H :=
  meanW_nonneg h₀ fun σ => meanW_nonneg h₀ fun τ => h σ τ

theorem mean2_const {W : Row V → ℝ} (hz : 0 < ∑ σ, W σ) (c : ℝ) : mean2 W (fun _ _ => c) = c := by
  unfold mean2; simp only [meanW_const hz]

theorem mean2_cauchy {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (f g : Row V → Row V → ℝ) :
    mean2 W (fun σ τ => f σ τ * g σ τ) ≤
      Real.sqrt (mean2 W fun σ τ => f σ τ ^ 2) * Real.sqrt (mean2 W fun σ τ => g σ τ ^ 2) := by
  have hz0 : 0 ≤ ∑ σ, W σ := Finset.sum_nonneg fun σ _ => h₀ σ
  have e : ∀ H : Row V → Row V → ℝ, mean2 W H = (∑ z : Row V × Row V, W z.1 * W z.2 * H z.1 z.2) / (∑ σ, W σ) ^ 2 := by
    intro H
    unfold mean2 meanW
    rw [Fintype.sum_prod_type, sq, ← div_div]
    refine congrArg (fun u : ℝ => u / _) ?_
    rw [Finset.sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_div_assoc, mul_sum]
    exact congrArg (fun u : ℝ => u / _) (sum_congr rfl fun τ _ => by ring)
  rw [← Real.sqrt_mul (mean2_nonneg h₀ fun σ τ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [e, e, e, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Row V × Row V))
    (fun z => Real.sqrt (W z.1 * W z.2) * f z.1 z.2) (fun z => Real.sqrt (W z.1 * W z.2) * g z.1 z.2)
  have hs : ∀ z : Row V × Row V, Real.sqrt (W z.1 * W z.2) * Real.sqrt (W z.1 * W z.2) = W z.1 * W z.2 :=
    fun z => Real.mul_self_sqrt (mul_nonneg (h₀ _) (h₀ _))
  have k1 : ∑ z : Row V × Row V, Real.sqrt (W z.1 * W z.2) * f z.1 z.2 * (Real.sqrt (W z.1 * W z.2) * g z.1 z.2) =
      ∑ z : Row V × Row V, W z.1 * W z.2 * (f z.1 z.2 * g z.1 z.2) :=
    sum_congr rfl fun z _ => by linear_combination (f z.1 z.2 * g z.1 z.2) * hs z
  have k2 : ∀ f : Row V → Row V → ℝ, ∑ z : Row V × Row V, (Real.sqrt (W z.1 * W z.2) * f z.1 z.2) ^ 2 =
      ∑ z : Row V × Row V, W z.1 * W z.2 * f z.1 z.2 ^ 2 :=
    fun f => sum_congr rfl fun z _ => by linear_combination (f z.1 z.2 ^ 2) * hs z
  rw [k1, k2, k2] at h1
  exact h1

/-! ### Powers of the scalar product -/

/-- The scalar product of the signals of two copies. -/
noncomputable def dot2 {κ : Type} [Fintype κ] (χ : Row V → κ → ℝ) (σ τ : Row V) : ℝ := ∑ c, χ σ c * χ τ c

theorem mean2_dot_pow {κ : Type} [Fintype κ] (W : Row V → ℝ) (χ : Row V → κ → ℝ) (j : ℕ) :
    mean2 W (fun σ τ => dot2 χ σ τ ^ j) = ∑ f : Fin j → κ, (meanW W fun σ => ∏ l, χ σ (f l)) ^ 2 := by
  classical
  unfold dot2
  simp only [Fintype.sum_pow, Finset.prod_mul_distrib]
  rw [mean2_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mean2_prod, sq]

theorem mean2_dot_mul {κ κ' : Type} [Fintype κ] [Fintype κ'] (W : Row V → ℝ) (χ : Row V → κ → ℝ) (χ' : Row V → κ' → ℝ) :
    mean2 W (fun σ τ => dot2 χ σ τ * dot2 χ' σ τ) = ∑ p, ∑ c, (meanW W fun σ => χ σ p * χ' σ c) ^ 2 := by
  unfold dot2
  simp only [Finset.sum_mul_sum]
  rw [mean2_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mean2_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sq, ← mean2_prod]
  congr 1
  funext σ τ
  ring

variable {N r : ℕ} (W : Row V → ℝ) (φ : Row V → Fin N → ℝ) (U : Matrix (Fin r) (Fin N) ℝ)

theorem rows_orth (hU : U * U.transpose = 1) (c c' : Fin r) : ∑ p, U c p * U c' p = if c = c' then 1 else 0 := by
  have := congrFun (congrFun hU c) c'
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

/-- The projection lowers the moments. -/
theorem mean2_proj_pow (hU : U * U.transpose = 1) (j : ℕ) :
    mean2 W (fun σ τ => dot2 (fun σ => U.mulVec (φ σ)) σ τ ^ j) ≤ mean2 W fun σ τ => dot2 φ σ τ ^ j := by
  classical
  rw [mean2_dot_pow, mean2_dot_pow]
  have h1 : ∀ f : Fin j → Fin r, (meanW W fun σ => ∏ l, U.mulVec (φ σ) (f l)) =
      ∑ p : Fin j → Fin N, (∏ l, U (f l) (p l)) * meanW W fun σ => ∏ l, φ σ (p l) := by
    intro f
    have h2 : ∀ σ, ∏ l, U.mulVec (φ σ) (f l) = ∑ p : Fin j → Fin N, (∏ l, U (f l) (p l)) * ∏ l, φ σ (p l) := by
      intro σ
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]
    simp only [h2, meanW_sum, meanW_const_mul]
  simp only [h1]
  refine bessel (fun (f : Fin j → Fin r) (p : Fin j → Fin N) => ∏ l, U (f l) (p l)) (fun f f' => ?_) _
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l p => U (f l) p * U (f' l) p)]
  simp only [rows_orth U hU]
  by_cases h : f = f'
  · subst h; simp
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (mem_univ l) (ite_eq_right hl)

/-- The change of the scalar product under the projection, in terms of the two-point function. -/
theorem mean2_proj_diff (hU : U * U.transpose = 1) :
    mean2 W (fun σ τ => (dot2 φ σ τ - dot2 (fun σ => U.mulVec (φ σ)) σ τ) ^ 2) ≤
      ∑ p, (∑ q, (meanW W fun σ => φ σ p * φ σ q) ^ 2 -
        ∑ c, (∑ q, U c q * meanW W fun σ => φ σ p * φ σ q) ^ 2) := by
  set ψ : Row V → Fin r → ℝ := fun σ => U.mulVec (φ σ) with hψ
  have h1 : mean2 W (fun σ τ => (dot2 φ σ τ - dot2 ψ σ τ) ^ 2) =
      mean2 W (fun σ τ => dot2 φ σ τ * dot2 φ σ τ) - 2 * mean2 W (fun σ τ => dot2 φ σ τ * dot2 ψ σ τ) +
        mean2 W (fun σ τ => dot2 ψ σ τ * dot2 ψ σ τ) := by
    rw [← mean2_const_mul, ← mean2_sub, ← mean2_add]
    congr 1
    funext σ τ
    ring
  have h2 : ∀ p c, (meanW W fun σ => φ σ p * ψ σ c) = ∑ q, U c q * meanW W fun σ => φ σ p * φ σ q := by
    intro p c
    simp only [← meanW_const_mul, ← meanW_sum]
    congr 1
    funext σ
    simp only [hψ, Matrix.mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have h3 : mean2 W (fun σ τ => dot2 ψ σ τ * dot2 ψ σ τ) ≤ mean2 W (fun σ τ => dot2 φ σ τ * dot2 ψ σ τ) := by
    rw [mean2_dot_mul, mean2_dot_mul, sum_comm, sum_comm (s := (Finset.univ : Finset (Fin N)))]
    refine sum_le_sum fun c _ => ?_
    have h4 : ∀ c', (meanW W fun σ => ψ σ c' * ψ σ c) = ∑ p, U c' p * meanW W fun σ => φ σ p * ψ σ c := by
      intro c'
      simp only [← meanW_const_mul, ← meanW_sum]
      congr 1
      funext σ
      simp only [hψ, Matrix.mulVec, dotProduct, sum_mul]
      exact sum_congr rfl fun q _ => by ring
    simp only [h4]
    exact bessel (fun c p => U c p) (rows_orth U hU) _
  rw [h1, sum_sub_distrib]
  have h5 : mean2 W (fun σ τ => dot2 φ σ τ * dot2 ψ σ τ) =
      ∑ p, ∑ c, (∑ q, U c q * meanW W fun σ => φ σ p * φ σ q) ^ 2 := by
    rw [mean2_dot_mul]
    simp only [h2]
  rw [← h5, ← mean2_dot_mul]
  linarith

/-! ### Exponential moments -/

theorem pow_div_factorial_le (j : ℕ) : ((2 * j : ℕ) : ℝ) ^ j / ((2 * j).factorial : ℝ) ≤ 2 ^ j / (j.factorial : ℝ) := by
  have h1 : (j.factorial : ℝ) * (j : ℝ) ^ j ≤ ((2 * j).factorial : ℝ) := by
    have h2 := Nat.factorial_mul_pow_le_factorial (m := j) (n := j)
    have h3 : j.factorial * j ^ j ≤ (2 * j).factorial := by
      rw [two_mul]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ j) j)).trans h2
    exact_mod_cast h3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [mul_pow]
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ j)
  linarith

theorem exp_abs_le_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

theorem hasSum_meanW (W : Row V → ℝ) (f : ℕ → Row V → ℝ) (g : Row V → ℝ) (h : ∀ σ, HasSum (fun j => f j σ) (g σ)) :
    HasSum (fun j => meanW W (f j)) (meanW W g) :=
  HasSum.div_const (hasSum_sum fun σ _ => (h σ).mul_left (W σ)) _

variable {W}

/-- Even moments with the growth `(2 j A²)^j` give exponential moments. -/
theorem mean2_exp_le (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) (Z : Row V → Row V → ℝ) (A : ℝ)
    (hA : ∀ j : ℕ, 1 ≤ j → mean2 W (fun σ τ => Z σ τ ^ (2 * j)) ≤ (A * ((2 * j : ℕ) : ℝ)) ^ j) (lam : ℝ) :
    mean2 W (fun σ τ => Real.exp (lam * |Z σ τ|)) ≤ 2 * Real.exp (2 * (lam ^ 2 * A)) := by
  have hA0 : 0 ≤ A := by
    have h1 := (mean2_nonneg h₀ fun σ τ => (even_two_mul 1).pow_nonneg (Z σ τ)).trans (hA 1 le_rfl)
    simp only [mul_one, pow_one] at h1
    push_cast at h1
    linarith
  have h1 : HasSum (fun j : ℕ => mean2 W fun σ τ => (lam * Z σ τ) ^ (2 * j) / ((2 * j).factorial : ℝ))
      (mean2 W fun σ τ => Real.cosh (lam * Z σ τ)) :=
    hasSum_meanW W _ _ fun σ => hasSum_meanW W _ _ fun τ => Real.hasSum_cosh (lam * Z σ τ)
  have h2 : HasSum (fun j : ℕ => (2 * (lam ^ 2 * A)) ^ j / (j.factorial : ℝ)) (Real.exp (2 * (lam ^ 2 * A))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * (lam ^ 2 * A))
  have h3 : mean2 W (fun σ τ => Real.cosh (lam * Z σ τ)) ≤ Real.exp (2 * (lam ^ 2 * A)) := by
    refine hasSum_le (fun j => ?_) h1 h2
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [mean2_const hz]
    have e1 : (mean2 W fun σ τ => (lam * Z σ τ) ^ (2 * j) / ((2 * j).factorial : ℝ)) =
        (lam ^ 2) ^ j / ((2 * j).factorial : ℝ) * mean2 W fun σ τ => Z σ τ ^ (2 * j) := by
      rw [← mean2_const_mul]
      congr 1
      funext σ τ
      rw [mul_pow, pow_mul lam]
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (hA j hj) (by positivity)).trans ?_
    have h4 := mul_le_mul_of_nonneg_left (pow_div_factorial_le j) (by positivity : (0 : ℝ) ≤ (lam ^ 2 * A) ^ j)
    calc (lam ^ 2) ^ j / ((2 * j).factorial : ℝ) * (A * ((2 * j : ℕ) : ℝ)) ^ j
        = (lam ^ 2 * A) ^ j * (((2 * j : ℕ) : ℝ) ^ j / ((2 * j).factorial : ℝ)) := by
          rw [mul_pow A, mul_pow (lam ^ 2)]; ring
      _ ≤ (lam ^ 2 * A) ^ j * (2 ^ j / (j.factorial : ℝ)) := h4
      _ = _ := by rw [mul_pow 2]; ring
  calc mean2 W (fun σ τ => Real.exp (lam * |Z σ τ|)) ≤ mean2 W fun σ τ => 2 * Real.cosh (lam * Z σ τ) := by
        refine mean2_mono h₀ fun σ τ => (Real.exp_le_exp.2 ?_).trans (exp_abs_le_cosh _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = 2 * mean2 W fun σ τ => Real.cosh (lam * Z σ τ) := mean2_const_mul _ _ _
    _ ≤ _ := by linarith

theorem exp_sub_sq_le (a b : ℝ) : (Real.exp a - Real.exp b) ^ 2 ≤ |a - b| * Real.exp (3 * |a| + 3 * |b|) := by
  have h1 : |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp (|a| + |b|) := by
    wlog hab : b ≤ a generalizing a b
    · have := this b a (le_of_not_ge hab)
      rwa [abs_sub_comm, abs_sub_comm b a, add_comm |b|] at this
    have h2 : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
    have h3 : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, ← Real.exp_add]; simp
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)), abs_of_nonneg (sub_nonneg.2 hab), h3, mul_comm]
    have h4 : 0 ≤ 1 - Real.exp (b - a) := by
      have := Real.exp_le_one_iff.2 (sub_nonpos.2 hab); linarith
    exact mul_le_mul h2 (Real.exp_le_exp.2 (by linarith [le_abs_self a, abs_nonneg b])) (Real.exp_pos _).le (by linarith)
  have h5 : |a - b| ≤ Real.exp (|a| + |b|) :=
    (abs_sub a b).trans (by linarith [Real.add_one_le_exp (|a| + |b|)])
  calc (Real.exp a - Real.exp b) ^ 2 = |Real.exp a - Real.exp b| ^ 2 := (sq_abs _).symm
    _ ≤ (|a - b| * Real.exp (|a| + |b|)) ^ 2 := by gcongr
    _ = |a - b| * (|a - b| * Real.exp (|a| + |b|) ^ 2) := by ring
    _ ≤ |a - b| * (Real.exp (|a| + |b|) * Real.exp (|a| + |b|) ^ 2) := by gcongr
    _ = _ := by rw [← pow_succ', ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- The `L²` distance of the exponentials is controlled by the `L²` distance of the scalar products. -/
theorem mean2_exp_diff (h₀ : ∀ σ, 0 ≤ W σ) (Z Z' : Row V → Row V → ℝ) (K : ℝ)
    (hZ : mean2 W (fun σ τ => Real.exp (12 * |Z σ τ|)) ≤ K) (hZ' : mean2 W (fun σ τ => Real.exp (12 * |Z' σ τ|)) ≤ K) :
    mean2 W (fun σ τ => (Real.exp (Z σ τ) - Real.exp (Z' σ τ)) ^ 2) ≤
      Real.sqrt (mean2 W fun σ τ => (Z σ τ - Z' σ τ) ^ 2) * Real.sqrt K := by
  refine (mean2_mono h₀ fun σ τ => exp_sub_sq_le _ _).trans ((mean2_cauchy h₀ _ _).trans ?_)
  simp only [sq_abs]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  calc mean2 W (fun σ τ => Real.exp (3 * |Z σ τ| + 3 * |Z' σ τ|) ^ 2)
      ≤ mean2 W fun σ τ => 1 / 2 * Real.exp (12 * |Z σ τ|) + 1 / 2 * Real.exp (12 * |Z' σ τ|) := by
        refine mean2_mono h₀ fun σ τ => ?_
        have e1 : Real.exp (3 * |Z σ τ| + 3 * |Z' σ τ|) ^ 2 = Real.exp (6 * |Z σ τ|) * Real.exp (6 * |Z' σ τ|) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        have e2 : ∀ x : ℝ, Real.exp (12 * x) = Real.exp (6 * x) ^ 2 := fun x => by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [e1, e2, e2]
        nlinarith [sq_nonneg (Real.exp (6 * |Z σ τ|) - Real.exp (6 * |Z' σ τ|))]
    _ = 1 / 2 * mean2 W (fun σ τ => Real.exp (12 * |Z σ τ|)) + 1 / 2 * mean2 W (fun σ τ => Real.exp (12 * |Z' σ τ|)) := by
        rw [mean2_add, mean2_const_mul, mean2_const_mul]
    _ ≤ K := by linarith

end

end ReadingsAux
end IsingCompleteness
