-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-!
# Matrices of numbers that act on families of vectors

A bound for the norm of a matrix, or its positivity, carries over from families of numbers to families of vectors of a Hilbert space.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace

namespace Blk

section lift
variable {H W W' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An orthonormal basis that is large enough for finitely many vectors. -/
theorem exists_coords (X : Finset W) (x : W → H) : ∃ (d : ℕ) (b : Fin d → H), (∀ c : W → ℂ, ‖∑ w ∈ X, c w • x w‖ ^ 2 = ∑ k, ‖∑ w ∈ X, c w * ⟪b k, x w⟫_ℂ‖ ^ 2) ∧
    ∀ w ∈ X, ∀ w' ∈ X, ⟪x w', x w⟫_ℂ = ∑ k, ⟪x w', b k⟫_ℂ * ⟪b k, x w⟫_ℂ := by
  classical
  let U : Submodule ℂ H := Submodule.span ℂ (X.image x : Set H)
  have hf : FiniteDimensional ℂ U := FiniteDimensional.span_finset ℂ _
  let e := stdOrthonormalBasis ℂ U
  have hx : ∀ w ∈ X, x w ∈ U := fun w hw => Submodule.subset_span (by exact_mod_cast Finset.mem_image_of_mem x hw)
  refine ⟨_, fun k => (e k : H), fun c => ?_, fun w hw w' hw' => ?_⟩
  · have hu : ∑ w ∈ X, c w • x w ∈ U := Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (hx w hw)
    have h1 := e.sum_sq_norm_inner_right ⟨_, hu⟩
    have h2 : ‖(⟨∑ w ∈ X, c w • x w, hu⟩ : U)‖ = ‖∑ w ∈ X, c w • x w‖ := rfl
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_inner, inner_sum]
    congr 2
    exact Finset.sum_congr rfl fun w _ => inner_smul_right _ _ _
  · exact (e.sum_inner_mul_inner ⟨x w', hx w' hw'⟩ ⟨x w, hx w hw⟩).symm

theorem lift_norm (c : W → W' → ℂ) (X : Finset W) (X' : Finset W') (s : ℝ) (h : ∀ a : W → ℂ, ∑ w' ∈ X', ‖∑ w ∈ X, c w w' * a w‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ‖a w‖ ^ 2) (x : W → H) :
    ∑ w' ∈ X', ‖∑ w ∈ X, c w w' • x w‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ‖x w‖ ^ 2 := by
  classical
  obtain ⟨d, b, h1, -⟩ := exists_coords X x
  have h2 : ∀ w ∈ X, ‖x w‖ ^ 2 = ∑ k, ‖⟪b k, x w⟫_ℂ‖ ^ 2 := fun w hw => by
    have h3 := h1 (Pi.single w 1)
    simpa [Pi.single_apply, hw, Finset.sum_ite_eq'] using h3
  calc _ = ∑ w' ∈ X', ∑ k, ‖∑ w ∈ X, c w w' * ⟪b k, x w⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun w' _ => h1 _
    _ = ∑ k, ∑ w' ∈ X', ‖∑ w ∈ X, c w w' * ⟪b k, x w⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k, s ^ 2 * ∑ w ∈ X, ‖⟪b k, x w⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun k _ => h _
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun w hw => (h2 w hw).symm

/-- The sesquilinear form of a matrix of norm `s`. -/
theorem lift_form (c : W → W' → ℂ) (X : Finset W) (X' : Finset W') (s : ℝ) (hs : 0 ≤ s) (h : ∀ a : W → ℂ, ∑ w' ∈ X', ‖∑ w ∈ X, c w w' * a w‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ‖a w‖ ^ 2)
    (x : W → H) (y : W' → H) : ‖∑ w ∈ X, ∑ w' ∈ X', c w w' * ⟪y w', x w⟫_ℂ‖ ≤ s / 2 * (∑ w' ∈ X', ‖y w'‖ ^ 2 + ∑ w ∈ X, ‖x w‖ ^ 2) := by
  have h1 : ∑ w ∈ X, ∑ w' ∈ X', c w w' * ⟪y w', x w⟫_ℂ = ∑ w' ∈ X', ⟪y w', ∑ w ∈ X, c w w' • x w⟫_ℂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun w _ => (inner_smul_right _ _ _).symm
  rw [h1]
  have h2 := lift_norm c X X' s h x
  set P := ∑ w' ∈ X', ‖y w'‖ ^ 2 with hP
  set Q := ∑ w ∈ X, ‖x w‖ ^ 2 with hQ
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ‖∑ w' ∈ X', ⟪y w', ∑ w ∈ X, c w w' • x w⟫_ℂ‖ ≤ ∑ w' ∈ X', ‖y w'‖ * ‖∑ w ∈ X, c w w' • x w‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => norm_inner_le_norm _ _)
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq X' (fun w' => ‖y w'‖) fun w' => ‖∑ w ∈ X, c w w' • x w‖
  have h5 : (∑ w' ∈ X', ‖y w'‖ * ‖∑ w ∈ X, c w w' • x w‖) ^ 2 ≤ (s / 2 * (P + Q)) ^ 2 := by
    refine h4.trans ((mul_le_mul_of_nonneg_left h2 hP0).trans ?_)
    nlinarith [sq_nonneg (P - Q), mul_nonneg (sq_nonneg s) (sq_nonneg (P - Q))]
  exact h3.trans (abs_le_of_sq_le_sq h5 (by positivity) |> le_of_abs_le)

theorem lift_pos (c : W → W → ℂ) (X : Finset W) (h : ∀ a : W → ℂ, 0 ≤ (∑ w ∈ X, ∑ w' ∈ X, star (a w') * c w w' * a w).re) (x : W → H) :
    0 ≤ (∑ w ∈ X, ∑ w' ∈ X, c w w' * ⟪x w', x w⟫_ℂ).re := by
  obtain ⟨d, b, -, h1⟩ := exists_coords X x
  have h2 : ∑ w ∈ X, ∑ w' ∈ X, c w w' * ⟪x w', x w⟫_ℂ = ∑ k, ∑ w ∈ X, ∑ w' ∈ X, star ⟪b k, x w'⟫_ℂ * c w w' * ⟪b k, x w⟫_ℂ := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (Finset.sum_comm).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    refine Eq.trans ?_ (Finset.sum_comm).symm
    refine Finset.sum_congr rfl fun w' hw' => ?_
    rw [h1 w hw w' hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← starRingEnd_apply, inner_conj_symm]; ring
  rw [h2, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => h _

end lift

end Blk

end IsingCompleteness
