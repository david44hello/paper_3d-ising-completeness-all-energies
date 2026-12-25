-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockDefs

/-!
# The Schur test for matrices of operators between Hilbert sums
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

namespace Blk

section schur
variable {W Z : Type} {E : W → Type} {F : Z → Type} [∀ w, NormedAddCommGroup (E w)] [∀ w, NormedSpace ℂ (E w)] [∀ w, NormedAddCommGroup (F w)] [∀ w, NormedSpace ℂ (F w)]
  [∀ w, CompleteSpace (F w)]

theorem lp_summable_sq (v : lp E 2) : Summable fun w => ‖v w‖ ^ 2 := by
  have h := lp.memℓp v
  rw [memℓp_gen_iff (by norm_num)] at h
  simpa using h

theorem lp_norm_sq (v : lp E 2) : ‖v‖ ^ 2 = ∑' w, ‖v w‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  simpa using h

/-- A square summable family is an element of the Hilbert sum. -/
theorem exists_lp (g : ∀ z, F z) (B : ℝ) (h : ∀ s : Finset Z, ∑ z ∈ s, ‖g z‖ ^ 2 ≤ B) : ∃ y : lp F 2, (∀ z, y z = g z) ∧ ‖y‖ ^ 2 ≤ B := by
  have hs : Summable fun z => ‖g z‖ ^ 2 := summable_of_sum_le (fun _ => sq_nonneg _) h
  have hm : Memℓp g 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hs
  refine ⟨⟨g, hm⟩, fun z => rfl, ?_⟩
  rw [lp_norm_sq]
  exact hs.tsum_le_of_sum_le h

/-- **The Schur test.** -/
theorem schur (M : ∀ w z, E w →L[ℂ] F z) (b : W → Z → ℝ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ w z x, ‖M w z x‖ ≤ b w z * ‖x‖) (hb0 : ∀ w z, 0 ≤ b w z) (hr : ∀ w, ∀ s : Finset Z, ∑ z ∈ s, b w z ≤ B)
    (hc : ∀ z, ∀ s : Finset W, ∑ w ∈ s, b w z ≤ B) :
    ∃ A : lp E 2 →L[ℂ] lp F 2, ‖A‖ ≤ B ∧ ∀ v z, (Summable fun w => ‖M w z (v w)‖) ∧ A v z = ∑' w, M w z (v w) := by
  have hbs : ∀ z, Summable fun w => b w z := fun z => summable_of_sum_le (hb0 · z) (hc z)
  -- the finite sums
  have hfin : ∀ (v : lp E 2) (z : Z) (s : Finset W), (∑ w ∈ s, ‖M w z (v w)‖) ^ 2 ≤ B * ∑ w ∈ s, b w z * ‖v w‖ ^ 2 := fun v z s => by
    have h1 : ∑ w ∈ s, ‖M w z (v w)‖ ≤ ∑ w ∈ s, √(b w z) * (√(b w z) * ‖v w‖) := Finset.sum_le_sum fun w _ => by
      rw [← mul_assoc, Real.mul_self_sqrt (hb0 w z)]; exact hb w z _
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans ?_)
    have h2 : ∑ w ∈ s, √(b w z) ^ 2 ≤ B := by
      rw [Finset.sum_congr rfl fun w _ => Real.sq_sqrt (hb0 w z)]; exact hc z s
    have h3 : ∑ w ∈ s, (√(b w z) * ‖v w‖) ^ 2 = ∑ w ∈ s, b w z * ‖v w‖ ^ 2 := Finset.sum_congr rfl fun w _ => by
      rw [mul_pow, Real.sq_sqrt (hb0 w z)]
    rw [h3]
    exact mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun w _ => mul_nonneg (hb0 w z) (sq_nonneg _))
  have hbB : ∀ w z, b w z ≤ B := fun w z => by simpa using hr w {z}
  have hsum2 : ∀ (v : lp E 2) z, Summable fun w => b w z * ‖v w‖ ^ 2 := fun v z =>
    Summable.of_nonneg_of_le (fun w => mul_nonneg (hb0 w z) (sq_nonneg _)) (fun w => mul_le_mul_of_nonneg_right (hbB w z) (sq_nonneg _)) ((lp_summable_sq v).mul_left B)
  have hsum : ∀ (v : lp E 2) z, Summable fun w => ‖M w z (v w)‖ := fun v z => by
    refine summable_of_sum_le (c := √(B * ∑' w, b w z * ‖v w‖ ^ 2)) (fun _ => norm_nonneg _) fun s => ?_
    refine Real.le_sqrt_of_sq_le ((hfin v z s).trans (mul_le_mul_of_nonneg_left ?_ hB))
    exact (hsum2 v z).sum_le_tsum s fun w _ => mul_nonneg (hb0 w z) (sq_nonneg _)
  have hrow : ∀ (v : lp E 2) (z : Z), ‖∑' w, M w z (v w)‖ ^ 2 ≤ B * ∑' w, b w z * ‖v w‖ ^ 2 := fun v z => by
    have h1 : ‖∑' w, M w z (v w)‖ ≤ ∑' w, ‖M w z (v w)‖ := norm_tsum_le_tsum_norm (hsum v z)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine le_of_tendsto ((hsum v z).hasSum.pow 2) (Eventually.of_forall fun s => (hfin v z s).trans (mul_le_mul_of_nonneg_left ?_ hB))
    exact (hsum2 v z).sum_le_tsum s fun w _ => mul_nonneg (hb0 w z) (sq_nonneg _)
  have htot : ∀ (v : lp E 2) (s : Finset Z), ∑ z ∈ s, ‖∑' w, M w z (v w)‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := fun v s => by
    refine (Finset.sum_le_sum fun z _ => hrow v z).trans ?_
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun z _ => hsum2 v z, mul_pow, sq B, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [lp_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun w => ?_) (summable_sum fun z _ => hsum2 v z) ((lp_summable_sq v).mul_left B)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr w s) (sq_nonneg _)
  choose y hy hyn using fun v : lp E 2 => exists_lp (F := F) (fun z => ∑' w, M w z (v w)) _ (htot v)
  have hsum' : ∀ (v : lp E 2) z, Summable fun w => M w z (v w) := fun v z => (hsum v z).of_norm
  let A : lp E 2 →ₗ[ℂ] lp F 2 :=
    { toFun := y
      map_add' := fun v v' => by
        ext z
        rw [lp.coeFn_add, Pi.add_apply, hy, hy, hy, ← (hsum' v z).tsum_add (hsum' v' z)]
        exact tsum_congr fun w => by rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c v => by
        ext z
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, hy, hy, ← (hsum' v z).tsum_const_smul c]
        exact tsum_congr fun w => by rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
  refine ⟨A.mkContinuous B fun v => abs_le_of_sq_le_sq (hyn v) (mul_nonneg hB (norm_nonneg _)) |> le_of_abs_le, LinearMap.mkContinuous_norm_le _ hB _, fun v z => ⟨hsum v z, hy v z⟩⟩

end schur

section matOp
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The values of the operator of a matrix, if there is one. -/
theorem matOp_spec {I J : Idx} (M : ∀ (w : I.W) (z : J.W), T.HH (I.ι w) →L[ℂ] T.HH (J.ι z)) (A : T.Fam I →L[ℂ] T.Fam J)
    (hA : ∀ v z, (Summable fun w => M w z (v w)) ∧ A v z = ∑' w, M w z (v w)) : matOp T M = A := by
  have h : ∃ A : T.Fam I →L[ℂ] T.Fam J, ∀ v z, (Summable fun w => M w z (v w)) ∧ A v z = ∑' w, M w z (v w) := ⟨A, hA⟩
  have h1 : matOp T M = h.choose := by unfold matOp; exact dite_eq_left h
  rw [h1]
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun z => ?_)
  rw [(h.choose_spec v z).2, (hA v z).2]

/-- The operator of a matrix that satisfies the Schur test. -/
theorem matOp_schur {I J : Idx} (M : ∀ (w : I.W) (z : J.W), T.HH (I.ι w) →L[ℂ] T.HH (J.ι z)) (b : I.W → J.W → ℝ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ w z x, ‖M w z x‖ ≤ b w z * ‖x‖)
    (hb0 : ∀ w z, 0 ≤ b w z) (hr : ∀ w, ∀ s : Finset J.W, ∑ z ∈ s, b w z ≤ B) (hc : ∀ z, ∀ s : Finset I.W, ∑ w ∈ s, b w z ≤ B) :
    ‖matOp T M‖ ≤ B ∧ ∀ v z, (Summable fun w => ‖M w z (v w)‖) ∧ matOp T M v z = ∑' w, M w z (v w) := by
  obtain ⟨A, h1, h2⟩ := schur M b B hB hb hb0 hr hc
  have h3 := matOp_spec T M A fun v z => ⟨(h2 v z).1.of_norm, (h2 v z).2⟩
  rw [h3]
  exact ⟨h1, h2⟩

end matOp

end Blk

end IsingCompleteness
