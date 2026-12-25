-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockFam

/-!
# The cut integral of a block

`cutS r U F v` is the integral of `hatS F a (motS U a v)` over the parameters `‖a‖ ≤ r`. The rest is small by the decay of the densities. A family of bounded operators `D w` that depends only on the members
connected by `F` passes through the integral, so everything that holds for the moved vectors with `‖a‖ ≤ r` (energies, occupied factors, localization) holds for the integral.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace BlkSt
open Blk

section diag
variable {W H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

theorem exists_diagX (D : W → H →L[ℂ] X) {C : ℝ} (hC : 0 ≤ C) (hD : ∀ w x, ‖D w x‖ ≤ C * ‖x‖) : ∃ B : Sq W H →L[ℂ] Sq W X, ∀ v w, B v w = D w (v w) := by
  classical
  obtain ⟨B, -, h⟩ := schur (E := fun _ : W => H) (F := fun _ : W => X) (fun w w' => if w = w' then D w else 0) (fun w w' => if w = w' then C else 0) C hC
    (fun w w' x => by
      by_cases e : w = w'
      · rw [ite_eq_left e, ite_eq_left e]; exact hD w x
      · rw [ite_eq_right e, ite_eq_right e, zero_mul, zero_apply, norm_zero])
    (fun w w' => by split_ifs <;> simp [hC]) (fun w s => by
      rw [Finset.sum_ite_eq]; split_ifs <;> simp [hC]) (fun w s => by
      rw [Finset.sum_ite_eq']; split_ifs <;> simp [hC])
  refine ⟨B, fun v w' => ?_⟩
  rw [(h v w').2, tsum_eq_single w' fun u hu => by rw [ite_eq_right hu]; rfl, ite_eq_left rfl]

end diag

section cut
variable {H X W W' : Type} {n : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {R lam A : ℝ} {K : ℕ → ℝ} {F : W → W' → (Fin n → Pt) → ℂ}

/-- The integral over the small motions. -/
noncomputable def cutS (r : ℝ) (U : W → Mots (Fin n) H) (F : W → W' → (Fin n → Pt) → ℂ) (v : Sq W H) : Sq W' H := ∫ a in Metric.closedBall 0 r, hatS H F a (motS U a v)

/-- Operators in the members pass through the matrix of the densities. -/
theorem diag_hatS (h : IsMat R K lam A z z' F) {D : W → H →L[ℂ] X} {D' : W' → H →L[ℂ] X} (hDD : ∀ w w', F w w' ≠ 0 → D w = D' w') {B : Sq W H →L[ℂ] Sq W X} (hB : ∀ v w, B v w = D w (v w))
    {B' : Sq W' H →L[ℂ] Sq W' X} (hB' : ∀ v w, B' v w = D' w (v w)) (a : Fin n → Par) (v : Sq W H) : B' (hatS H F a v) = hatS X F a (B v) := by
  refine lp.ext (funext fun w' => ?_)
  rw [hB', (h.hatS_spec a v w').2, (h.hatS_spec a (B v) w').2, (D' w').map_tsum (h.hatS_spec a v w').1.of_norm]
  refine tsum_congr fun w => ?_
  rw [map_smul, hB]
  by_cases h0 : F w w' = 0
  · have e : hatF (F w w') a = 0 := by simp [hatF, h0]
    rw [e, zero_smul, zero_smul]
  · rw [hDD w w' h0]

/-- **What the small motions do to a vector, the cut integral does.** -/
theorem diag_cutS_le (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (r : ℝ) {D : W → H →L[ℂ] X} {D' : W' → H →L[ℂ] X} (hDD : ∀ w w', F w w' ≠ 0 → D w = D' w')
    {B : Sq W H →L[ℂ] Sq W X} (hB : ∀ v w, B v w = D w (v w)) {B' : Sq W' H →L[ℂ] Sq W' X} (hB' : ∀ v w, B' v w = D' w (v w)) (v : Sq W H) {e : ℝ} (he : 0 ≤ e)
    (hv : ∀ a : Fin n → Par, ‖a‖ ≤ r → ‖B (motS U a v)‖ ≤ e) : ‖B' (cutS r U F v)‖ ≤ massC R K n * A * lam ^ (5 * n) * e := by
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) h.lam_pos
  have hC : 0 ≤ hatC R K n (5 * n + 1) * A := mul_nonneg (hatC_nonneg _ _ _ _) h.amp
  have hg : Integrable (fun a : Fin n → Par => hatC R K n (5 * n + 1) * A * prof (5 * n + 1) lam a * e) := (hp.const_mul _).mul_const e
  unfold cutS
  rw [← B'.integral_comp_comm (h.opS_integrable U v).integrableOn]
  refine (norm_integral_le_of_norm_le hg.integrableOn (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet fun a ha => ?_)).trans
    ((setIntegral_le_integral hg (Eventually.of_forall fun a => mul_nonneg (mul_nonneg hC (prof_nonneg _ _ _)) he)).trans (le_of_eq ?_))
  · rw [diag_hatS h hDD hB hB']
    exact (h.hatS_apply_le (5 * n + 1) a _).trans (mul_le_mul_of_nonneg_left (hv a (by simpa using ha)) (h.rho_nonneg _ a))
  · rw [integral_mul_const, integral_const_mul, prof_integral _ h.lam_pos, Fintype.card_fin]
    unfold massC; ring

/-- If the small motions of a vector lie in the kernels, the cut integral does. -/
theorem diag_cutS_zero (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (r : ℝ) (D : H →L[ℂ] X) (v : Sq W H) (hv : ∀ a : Fin n → Par, ‖a‖ ≤ r → ∀ w, D ((U w).G a (v w)) = 0) (w' : W') :
    D (cutS r U F v w') = 0 := by
  obtain ⟨B, hB⟩ := exists_diagX (fun _ : W => D) (norm_nonneg D) fun _ x => D.le_opNorm x
  obtain ⟨B', hB'⟩ := exists_diagX (fun _ : W' => D) (norm_nonneg D) fun _ x => D.le_opNorm x
  have h1 := diag_cutS_le h U r (D := fun _ => D) (D' := fun _ => D) (fun _ _ _ => rfl) hB hB' v le_rfl fun a ha => by
    have : B (motS U a v) = 0 := lp.ext (funext fun w => by rw [hB, motS_apply, hv a ha w]; rfl)
    rw [this, norm_zero]
  rw [mul_zero] at h1
  rw [← hB', norm_le_zero_iff.1 h1]; rfl

theorem cutS_norm (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (r : ℝ) (v : Sq W H) : ‖cutS r U F v‖ ≤ massC R K n * A * lam ^ (5 * n) * ‖v‖ :=
  diag_cutS_le h U r (D := fun _ => ContinuousLinearMap.id ℂ H) (D' := fun _ => ContinuousLinearMap.id ℂ H) (fun _ _ _ => rfl) (B := ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    (B' := ContinuousLinearMap.id ℂ _) (fun _ _ => rfl) v (norm_nonneg _) fun a _ => (motS_norm U a v).le

theorem cutS_sub (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (r : ℝ) (v u : Sq W H) : cutS r U F (v - u) = cutS r U F v - cutS r U F u := by
  unfold cutS
  rw [← integral_sub (h.opS_integrable U v).integrableOn (h.opS_integrable U u).integrableOn]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_sub])

theorem prof_split (M k : ℕ) {r : ℝ} (hl : 0 < lam) (hr : 0 < r) {a : Fin n → Par} (ha : r < ‖a‖) : prof (M + k) lam a ≤ (lam / r) ^ M * prof k lam a := by
  have h1 : 0 < 1 + ‖lam⁻¹ • a‖ := by positivity
  have h2 : r / lam ≤ 1 + ‖lam⁻¹ • a‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, div_eq_inv_mul]
    have := mul_le_mul_of_nonneg_left ha.le (inv_nonneg.2 hl.le)
    linarith
  unfold prof
  rw [Real.rpow_neg h1.le, Real.rpow_neg h1.le, Real.rpow_natCast, Real.rpow_natCast, pow_add, mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ M
  rw [← inv_div]
  exact inv_anti₀ (by positivity) h2

/-- **The large motions are negligible.** -/
theorem opS_sub_cutS (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) {r : ℝ} (hr : 0 < r) (M : ℕ) (v : Sq W H) :
    ‖opS U F v - cutS r U F v‖ ≤ hatC R K n (M + (5 * n + 1)) * profC (Fin n) (5 * n + 1) * A * (lam / r) ^ M * lam ^ (5 * n) * ‖v‖ := by
  have hl := h.lam_pos
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) hl
  have hC : 0 ≤ hatC R K n (M + (5 * n + 1)) * A := mul_nonneg (hatC_nonneg _ _ _ _) h.amp
  have hg : Integrable (fun a : Fin n → Par => hatC R K n (M + (5 * n + 1)) * A * ((lam / r) ^ M * prof (5 * n + 1) lam a) * ‖v‖) := ((hp.const_mul _).const_mul _).mul_const _
  have e : opS U F v - cutS r U F v = ∫ a in (Metric.closedBall 0 r)ᶜ, hatS H F a (motS U a v) := by
    unfold opS cutS
    rw [← integral_add_compl (s := Metric.closedBall (0 : Fin n → Par) r) Metric.isClosed_closedBall.measurableSet (h.opS_integrable U v), add_sub_cancel_left]
  rw [e]
  refine (norm_integral_le_of_norm_le hg.integrableOn (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet.compl fun a ha => ?_)).trans
    ((setIntegral_le_integral hg (Eventually.of_forall fun a => ?_)).trans (le_of_eq ?_))
  · refine (h.hatS_apply_le (M + (5 * n + 1)) a _).trans ?_
    rw [motS_norm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (prof_split M _ hl hr ?_) hC) (norm_nonneg _)
    simpa using ha
  · have := prof_nonneg (5 * n + 1) lam a
    change 0 ≤ hatC R K n (M + (5 * n + 1)) * A * ((lam / r) ^ M * prof (5 * n + 1) lam a) * ‖v‖
    positivity
  · rw [integral_mul_const, integral_const_mul, integral_const_mul, prof_integral _ hl, Fintype.card_fin]; ring

/-- The Schur test for a matrix of numbers with finitely many members. -/
theorem schur_num {f : W → W' → ℂ} {b : ℝ} (hb : 0 ≤ b) (hr : ∀ w, ∀ s : Finset W', ∑ w' ∈ s, ‖f w w'‖ ≤ b) (hc : ∀ w', ∀ s : Finset W, ∑ w ∈ s, ‖f w w'‖ ≤ b) (X : Finset W) (X' : Finset W') (a : W → ℂ) :
    ∑ w' ∈ X', ‖∑ w ∈ X, f w w' * a w‖ ^ 2 ≤ b ^ 2 * ∑ w ∈ X, ‖a w‖ ^ 2 := by
  have h1 : ∀ w', ‖∑ w ∈ X, f w w' * a w‖ ^ 2 ≤ b * ∑ w ∈ X, ‖f w w'‖ * ‖a w‖ ^ 2 := fun w' => by
    have h2 : ‖∑ w ∈ X, f w w' * a w‖ ≤ ∑ w ∈ X, ‖f w w'‖ * ‖a w‖ := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun w _ => norm_mul _ _))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X (f := fun w => ‖f w w'‖) (g := fun w => ‖f w w'‖ * ‖a w‖ ^ 2) (fun _ _ => norm_nonneg _) (fun _ _ => by positivity) fun w _ => le_of_eq (by ring)).trans ?_
    exact mul_le_mul_of_nonneg_right (hc w' X) (Finset.sum_nonneg fun _ _ => by positivity)
  refine (Finset.sum_le_sum fun w' _ => h1 w').trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hr w X') (sq_nonneg _)

end cut

end BlkSt

end IsingCompleteness
