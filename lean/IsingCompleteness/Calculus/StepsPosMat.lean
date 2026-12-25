-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# The matrix of a symbol at one configuration

Two names of parts are compared only if they stand over the same cells. So the matrix `blkF` at a point `l` is a direct sum over the tuples of cells, and every summand is a compression of the matrix of the symbol at one configuration, times the cutoff, a number between zero and one. Bounds and positivity pass from the symbol to the matrix.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsPos
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps

section fib
variable {𝒯 : Cutting} {I : Idx} {n : ℕ} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)}

/-- The component and the factors of a name. -/
def lab (x : NIx 𝒯 𝒩 n) : Σ w : I.W, (Fin n → I.ι w) := ⟨x.1, x.2.fac⟩

theorem lab_inj {x y : NIx 𝒯 𝒩 n} (h : lab x = lab y) (hi : ids x.2 = ids y.2) : x = y := by
  obtain ⟨w, p⟩ := x
  obtain ⟨w', p'⟩ := y
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  change w = w' at h1
  subst h1
  exact congrArg (Sigma.mk w) (names_ext (eq_of_heq h2) hi)

open Classical in
/-- The values of `a` on the names over the cells `c`, as a function of the components and the factors. -/
noncomputable def fib (X : Finset (NIx 𝒯 𝒩 n)) (a : NIx 𝒯 𝒩 n → ℂ) (c : Fin n → 𝒯.Z) (p : Σ w : I.W, (Fin n → I.ι w)) : ℂ :=
  ∑ x ∈ X.filter (fun x => ids x.2 = c), if lab x = p then a x else 0

theorem fib_star (X : Finset (NIx 𝒯 𝒩 n)) (a : NIx 𝒯 𝒩 n → ℂ) (c : Fin n → 𝒯.Z) (p : Σ w : I.W, (Fin n → I.ι w)) : fib X (fun x => star (a x)) c p = star (fib X a c p) := by
  classical
  unfold fib
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · exact star_zero _ |>.symm

open Classical in
/-- Sums over the names over `c` are sums over the components and the factors. -/
theorem fib_sum (X : Finset (NIx 𝒯 𝒩 n)) (a : NIx 𝒯 𝒩 n → ℂ) (c : Fin n → 𝒯.Z) (g : ∀ w : I.W, (Fin n → I.ι w) → ℂ) :
    ∑ x ∈ X, (if ids x.2 = c then g x.1 x.2.fac * a x else 0) = ∑ w ∈ X.image Sigma.fst, ∑ o, g w o * fib X a c ⟨w, o⟩ := by
  rw [← Finset.sum_filter, Finset.sum_sigma' (X.image Sigma.fst) (fun _ => Finset.univ) fun w o => g w o * fib X a c ⟨w, o⟩]
  unfold fib
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hmem : lab x ∈ (X.image Sigma.fst).sigma fun w : I.W => (Finset.univ : Finset (Fin n → I.ι w)) :=
    Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.1 hx).1, Finset.mem_univ _⟩
  rw [Finset.sum_eq_single (lab x)]
  · have : lab x = ⟨(lab x).1, (lab x).2⟩ := rfl
    rw [ite_eq_left this]; rfl
  · intro p _ hp
    rw [ite_eq_right fun h => hp h.symm, mul_zero]
  · exact fun h => absurd hmem h

open Classical in
theorem fib_norm (X : Finset (NIx 𝒯 𝒩 n)) (a : NIx 𝒯 𝒩 n → ℂ) (c : Fin n → 𝒯.Z) :
    ∑ w ∈ X.image Sigma.fst, ∑ o, ‖fib X a c ⟨w, o⟩‖ ^ 2 ≤ ∑ x ∈ X, if ids x.2 = c then ‖a x‖ ^ 2 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_sigma' (X.image Sigma.fst) (fun _ => Finset.univ) fun w o => ‖fib X a c ⟨w, o⟩‖ ^ 2]
  have h1 : ∀ p : Σ w : I.W, (Fin n → I.ι w), ‖fib X a c p‖ ^ 2 ≤ ∑ x ∈ X.filter (fun x => ids x.2 = c), if lab x = p then ‖a x‖ ^ 2 else 0 := fun p => by
    by_cases h : ∃ x ∈ X.filter (fun x => ids x.2 = c), lab x = p
    · obtain ⟨x, hx, hxp⟩ := h
      have hu : ∀ y ∈ X.filter (fun x => ids x.2 = c), y ≠ x → lab y ≠ p := fun y hy hne hyp =>
        hne (lab_inj (hyp.trans hxp.symm) ((Finset.mem_filter.1 hy).2.trans (Finset.mem_filter.1 hx).2.symm))
      unfold fib
      rw [Finset.sum_eq_single x (fun y hy hne => ite_eq_right (hu y hy hne)) (fun h => absurd hx h), Finset.sum_eq_single x (fun y hy hne => ite_eq_right (hu y hy hne)) (fun h => absurd hx h),
        ite_eq_left hxp, ite_eq_left hxp]
    · push Not at h
      unfold fib
      rw [Finset.sum_eq_zero fun x hx => ite_eq_right (h x hx), norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  refine (Finset.sum_le_sum fun p _ => h1 _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · positivity

end fib

section matrix
variable {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {I J : Idx} {n : ℕ} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)}

/-- The configuration over the cells `c`. -/
noncomputable def cfgC (𝒯 : Cutting) (L : ℝ) (c : Fin n → 𝒯.Z) (l : Fin n → Pt) : Fin n → Pt := cfg L (fun i => 𝒯.z (c i)) l

open Classical in
/-- One row of the matrix, applied to a vector. -/
theorem row_eq (L : ℝ) (Ψ : Sym I J) (X : Finset (NIx 𝒯 𝒩 n)) (a : NIx 𝒯 𝒩 n → ℂ) (l : Fin n → Pt) (y : NIx 𝒯 𝒩' n) :
    ∑ x ∈ X, blkF 𝒟 L Ψ x y l * a x = (cutf 𝒟 n l : ℂ) * ∑ w ∈ X.image Sigma.fst, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L (ids y.2) l) * fib X a (ids y.2) ⟨w, o⟩ := by
  rw [← fib_sum X a (ids y.2) fun w o => Ψ w y.1 n o y.2.fac (cfgC 𝒯 L (ids y.2) l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ids x.2 = ids y.2
  · rw [ite_eq_left h, blkF_eq_blk 𝒟 h, blk_eq]
    have hb : cfg L (nbase x) l = cfgC 𝒯 L (ids y.2) l := by rw [← h]; rfl
    rw [hb, mul_assoc]
  · rw [ite_eq_right h, blkF_eq_zero 𝒟 h, zero_mul, mul_zero]

/-- **The bound of the matrix.** -/
theorem blkF_sup {L s : ℝ} {Ψ : Sym I J} (h : Ψ.SupLE P s) (l : Fin n → Pt) (X : Finset (NIx 𝒯 𝒩 n)) (X' : Finset (NIx 𝒯 𝒩' n)) (a : NIx 𝒯 𝒩 n → ℂ) :
    ∑ y ∈ X', ‖∑ x ∈ X, blkF 𝒟 L Ψ x y l * a x‖ ^ 2 ≤ s ^ 2 * ∑ x ∈ X, ‖a x‖ ^ 2 := by
  classical
  by_cases h0 : cutf 𝒟 n l = 0
  · rw [Finset.sum_eq_zero fun y _ => by rw [row_eq, h0]; simp]
    positivity
  have hr := room_of_cutf 𝒟 n h0
  obtain ⟨hc0, hc1⟩ := cutf_range 𝒟 n l
  have hrow : ∀ y : NIx 𝒯 𝒩' n, ‖∑ x ∈ X, blkF 𝒟 L Ψ x y l * a x‖ ^ 2 ≤ ‖∑ w ∈ X.image Sigma.fst, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L (ids y.2) l) * fib X a (ids y.2) ⟨w, o⟩‖ ^ 2 := fun y => by
    rw [row_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc1) 2
  refine (Finset.sum_le_sum fun y _ => hrow y).trans ?_
  -- the names over one tuple of cells
  have h1 : ∀ c : Fin n → 𝒯.Z, ∑ y ∈ X', (if ids y.2 = c then ‖∑ w ∈ X.image Sigma.fst, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L c l) * fib X a c ⟨w, o⟩‖ ^ 2 else 0) ≤
      s ^ 2 * ∑ x ∈ X, if ids x.2 = c then ‖a x‖ ^ 2 else 0 := fun c => by
    refine (sum_names_le X' c (fun z t => ‖∑ w ∈ X.image Sigma.fst, ∑ o, Ψ w z n o t (cfgC 𝒯 L c l) * fib X a c ⟨w, o⟩‖ ^ 2) (fun _ _ => sq_nonneg _) _ fun s' =>
      h.2 n (cfgC 𝒯 L c l) ((room_cfg n).2 hr) (X.image Sigma.fst) s' fun w o => fib X a c ⟨w, o⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (fib_norm X a c) (sq_nonneg s)
  have h2 : ∀ y ∈ X', ‖∑ w ∈ X.image Sigma.fst, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L (ids y.2) l) * fib X a (ids y.2) ⟨w, o⟩‖ ^ 2 =
      ∑ c ∈ X'.image fun y => ids y.2, if ids y.2 = c then ‖∑ w ∈ X.image Sigma.fst, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L c l) * fib X a c ⟨w, o⟩‖ ^ 2 else 0 := fun y hy => by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem (fun y : NIx 𝒯 𝒩' n => ids y.2) hy)]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg s)
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · positivity

/-- **The matrix is positive semidefinite** if the symbol is. -/
theorem blkF_nonneg {L : ℝ} {Ψ : Sym I I} (h : Ψ.Nonneg P) (l : Fin n → Pt) (X : Finset (NIx 𝒯 𝒩 n)) (a : NIx 𝒯 𝒩 n → ℂ) :
    0 ≤ (∑ x ∈ X, ∑ y ∈ X, star (a y) * blkF 𝒟 L Ψ x y l * a x).re := by
  classical
  by_cases h0 : cutf 𝒟 n l = 0
  · have h1 : ∀ x y : NIx 𝒯 𝒩 n, blkF 𝒟 L Ψ x y l = 0 := fun x y => by
      by_cases hi : ids x.2 = ids y.2
      · rw [blkF_eq_blk 𝒟 hi, blk_eq, h0]; simp
      · rw [blkF_eq_zero 𝒟 hi]
    simp [h1]
  have hr := room_of_cutf 𝒟 n h0
  obtain ⟨hc0, -⟩ := cutf_range 𝒟 n l
  set W := X.image Sigma.fst with hW
  have e1 : ∑ x ∈ X, ∑ y ∈ X, star (a y) * blkF 𝒟 L Ψ x y l * a x = ∑ y ∈ X, (cutf 𝒟 n l : ℂ) * ((∑ w ∈ W, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L (ids y.2) l) * fib X a (ids y.2) ⟨w, o⟩) * star (a y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← row_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∀ y ∈ X, (∑ w ∈ W, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L (ids y.2) l) * fib X a (ids y.2) ⟨w, o⟩) * star (a y) =
      ∑ c ∈ X.image fun y => ids y.2, if ids y.2 = c then (∑ w ∈ W, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L c l) * fib X a c ⟨w, o⟩) * star (a y) else 0 := fun y hy => by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem (fun y : NIx 𝒯 𝒩 n => ids y.2) hy)]
  have e3 : ∀ c : Fin n → 𝒯.Z, ∑ y ∈ X, (if ids y.2 = c then (∑ w ∈ W, ∑ o, Ψ w y.1 n o y.2.fac (cfgC 𝒯 L c l) * fib X a c ⟨w, o⟩) * star (a y) else 0) =
      ∑ z ∈ W, ∑ t, ∑ w ∈ W, ∑ o, star (fib X a c ⟨z, t⟩) * Ψ w z n o t (cfgC 𝒯 L c l) * fib X a c ⟨w, o⟩ := fun c => by
    refine (fib_sum X (fun y => star (a y)) c fun z t => ∑ w ∈ W, ∑ o, Ψ w z n o t (cfgC 𝒯 L c l) * fib X a c ⟨w, o⟩).trans ?_
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
    rw [fib_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun o _ => by ring
  rw [e1, ← Finset.mul_sum, Finset.sum_congr rfl e2, Finset.sum_comm, Finset.sum_congr rfl fun c _ => e3 c, Complex.re_ofReal_mul, Complex.re_sum]
  exact mul_nonneg hc0 (Finset.sum_nonneg fun c _ => h n (cfgC 𝒯 L c l) ((room_cfg n).2 hr) W fun w o => fib X a c ⟨w, o⟩)

end matrix

end StepsPos
end IsingCompleteness
