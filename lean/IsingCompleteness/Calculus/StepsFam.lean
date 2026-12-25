-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Block

/-!
# Operators between square summable families

Tools for the spaces `T.Fam I`: an operator is given by its components, if the squares of the norms of the components add up to a bounded number.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section lpTools
variable {α β : Type} {E : α → Type} {F : β → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]

theorem two_toReal : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num

omit [∀ i, InnerProductSpace ℂ (E i)] in
theorem fam_sum_sq_le (f : lp E 2) (s : Finset α) : ∑ i ∈ s, ‖f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
  simpa only [two_toReal, Real.rpow_natCast] using h

omit [∀ i, InnerProductSpace ℂ (E i)] in
theorem fam_hasSum_sq (f : lp E 2) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa only [two_toReal, Real.rpow_natCast] using h

omit [∀ i, InnerProductSpace ℂ (E i)] in
theorem fam_norm_le {f : lp E 2} {C : ℝ} (hC : 0 ≤ C) (h : ∀ s : Finset α, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C ^ 2) : ‖f‖ ≤ C := by
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) hC fun s => ?_
  simpa only [two_toReal, Real.rpow_natCast] using h s

omit [∀ i, InnerProductSpace ℂ (E i)] in
theorem fam_mem {f : ∀ i, E i} {C : ℝ} (h : ∀ s : Finset α, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C) : Memℓp f 2 := by
  refine memℓp_gen' (C := C) fun s => ?_
  simpa only [two_toReal, Real.rpow_natCast] using h s

/-- The operator with the components `f j`. -/
noncomputable def famOp (f : ∀ j, lp E 2 →ₗ[ℂ] F j) (C : ℝ) (h : ∀ v (s : Finset β), ∑ j ∈ s, ‖f j v‖ ^ 2 ≤ (C * ‖v‖) ^ 2) (hC : 0 ≤ C) : lp E 2 →L[ℂ] lp F 2 :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun j => f j v, fam_mem (h v)⟩
      map_add' := fun u v => Subtype.ext (funext fun j => map_add (f j) u v)
      map_smul' := fun c v => Subtype.ext (funext fun j => map_smul (f j) c v) } C fun v => fam_norm_le (by positivity) (h v)

theorem famOp_norm (f : ∀ j, lp E 2 →ₗ[ℂ] F j) (C : ℝ) (h : ∀ v (s : Finset β), ∑ j ∈ s, ‖f j v‖ ^ 2 ≤ (C * ‖v‖) ^ 2) (hC : 0 ≤ C) : ‖famOp f C h hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end lpTools

section mat
variable {S : ScalingSequence} {T : ScalingLimit S} {I J : Idx}

/-- The operator of a matrix is the only one that is given by the sums. -/
theorem matOp_eq {M : ∀ (w : I.W) (z : J.W), T.HH (I.ι w) →L[ℂ] T.HH (J.ι z)} {A : T.Fam I →L[ℂ] T.Fam J}
    (h : ∀ v z, (Summable fun w => M w z (v w)) ∧ A v z = ∑' w, M w z (v w)) : matOp T M = A := by
  have hex : ∃ A : T.Fam I →L[ℂ] T.Fam J, ∀ v z, (Summable fun w => M w z (v w)) ∧ A v z = ∑' w, M w z (v w) := ⟨A, h⟩
  have e : matOp T M = hex.choose := by unfold matOp; exact dif_pos hex
  rw [e]
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun z => ?_)
  rw [(hex.choose_spec v z).2, (h v z).2]

/-- A bounded family of operators acts in every component. -/
theorem famMap_apply {A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ w x, ‖A w x‖ ≤ C * ‖x‖) (v : T.Fam I) (w : I.W) : famMap T A v w = A w (v w) := by
  have hex : ∃ B : T.Fam I →L[ℂ] T.Fam I, ∀ v w, B v w = A w (v w) := by
    refine ⟨famOp (fun w => (A w).toLinearMap ∘ₗ (lp.evalCLM ℂ (fun w : I.W => T.HH (I.ι w)) 2 w).toLinearMap) C (fun v s => ?_) hC, fun v w => rfl⟩
    calc ∑ w ∈ s, ‖A w (v w)‖ ^ 2 ≤ ∑ w ∈ s, C ^ 2 * ‖v w‖ ^ 2 :=
          Finset.sum_le_sum fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA w _) 2
      _ ≤ (C * ‖v‖) ^ 2 := by rw [← Finset.mul_sum, mul_pow]; exact mul_le_mul_of_nonneg_left (fam_sum_sq_le v s) (sq_nonneg _)
  have e : famMap T A = hex.choose := by unfold famMap; exact dif_pos hex
  rw [e, hex.choose_spec]

end mat

end Steps
end IsingCompleteness
