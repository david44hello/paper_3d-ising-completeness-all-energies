-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockClose

/-!
# Positivity and norms of the operators of blocks

The bounds of `Calculus/BlockBox.lean` hold for families with finitely many members, with constants that do not depend on their number. So they hold for all families.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section trunc
variable {ν H W : Type} [Fintype ν] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Classical in
theorem exists_trS (X : Finset W) : ∃ B : Sq W H →L[ℂ] Sq W H, ∀ v w, B v w = (if w ∈ X then ContinuousLinearMap.id ℂ H else 0) (v w) :=
  exists_diag (fun w => if w ∈ X then ContinuousLinearMap.id ℂ H else 0) fun w x => by
    split_ifs
    · exact le_rfl
    · rw [zero_apply, norm_zero]; exact norm_nonneg _

/-- The part of a family with the members in a finite set. -/
noncomputable def trS (X : Finset W) : Sq W H →L[ℂ] Sq W H := (exists_trS X).choose

theorem trS_mem {X : Finset W} {w : W} (hw : w ∈ X) (v : Sq W H) : trS X v w = v w := by
  rw [trS, (exists_trS X).choose_spec v w, ite_eq_left hw]; rfl

theorem trS_not_mem {X : Finset W} {w : W} (hw : w ∉ X) (v : Sq W H) : trS X v w = 0 := by
  rw [trS, (exists_trS X).choose_spec v w, ite_eq_right hw]; rfl

theorem trS_norm (X : Finset W) (v : Sq W H) : ‖trS X v‖ ≤ ‖v‖ := by
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (norm_nonneg v))
  rw [lp_norm_sq, lp_norm_sq]
  refine Summable.tsum_le_tsum (fun w => ?_) (lp_summable_sq _) (lp_summable_sq _)
  by_cases hw : w ∈ X
  · rw [trS_mem hw]
  · rw [trS_not_mem hw, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _

theorem trS_tendsto (v : Sq W H) : Tendsto (fun X => trS X v) atTop (nhds v) := by
  classical
  have h := lp.hasSum_single (E := fun _ : W => H) (p := 2) (by norm_num) v
  refine h.congr fun X => ?_
  refine lp.ext (funext fun w => ?_)
  have h1 : (∑ i ∈ X, lp.single (E := fun _ : W => H) 2 i (v i)) w = ∑ i ∈ X, (lp.single (E := fun _ : W => H) 2 i (v i)) w := by
    rw [lp.coeFn_sum, Finset.sum_apply]
  rw [h1]
  by_cases hw : w ∈ X
  · rw [trS_mem hw, Finset.sum_eq_single w (fun i _ hi => lp.single_apply_ne _ _ _ hi.symm) fun h => absurd hw h, lp.single_apply_self]
  · rw [trS_not_mem hw, Finset.sum_eq_zero fun i hi => lp.single_apply_ne _ _ _ fun e : w = i => hw (by rw [e]; exact hi)]

theorem trS_motS (U : W → Mots ν H) (X : Finset W) (a : ν → Par) (v : Sq W H) : motS U a (trS X v) = trS X (motS U a v) := by
  refine lp.ext (funext fun w => ?_)
  by_cases hw : w ∈ X
  · rw [motS_apply, trS_mem hw, trS_mem hw, motS_apply]
  · rw [motS_apply, trS_not_mem hw, trS_not_mem hw, map_zero]

end trunc

section main
variable {H W W' : Type} {n : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {R lam A : ℝ} {K : ℕ → ℝ}
  {F : W → W' → (Fin n → Pt) → ℂ} {U : W → Mots (Fin n) H} {U' : W' → Mots (Fin n) H}

theorem IsMat.opS_sub (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (v v' : Sq W H) : opS U F (v - v') = opS U F v - opS U F v' := by
  unfold opS
  rw [← integral_sub (h.opS_integrable U v) (h.opS_integrable U v')]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_sub])

theorem IsMat.opS_norm (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (v : Sq W H) : ‖opS U F v‖ ≤ massC R K n * A * lam ^ (5 * n) * ‖v‖ := by
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) h.lam_pos
  refine (norm_integral_le_of_norm_le ((hp.const_mul (hatC R K n (5 * n + 1) * A)).mul_const ‖v‖) (Eventually.of_forall fun a => ?_)).trans (le_of_eq ?_)
  · exact (h.hatS_apply_le _ a _).trans (by rw [motS_norm])
  · rw [integral_mul_const, integral_const_mul, prof_integral _ h.lam_pos, Fintype.card_fin]
    unfold massC; ring

theorem IsMat.opS_continuous (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) : Continuous (opS U F) := by
  have hC : 0 ≤ massC R K n * A * lam ^ (5 * n) := mul_nonneg (mul_nonneg (massC_nonneg _ _ _) h.amp) (pow_nonneg h.lam_pos.le _)
  have hl : LipschitzWith (massC R K n * A * lam ^ (5 * n)).toNNReal (opS U F) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC, ← h.opS_sub]
    exact h.opS_norm U _
  exact hl.continuous

/-- The error in the bounds. -/
noncomputable def boxE (R : ℝ) (K : ℕ → ℝ) (n : ℕ) (A lam r ε q : ℝ) : ℝ := boxC R K n * A * lam ^ (5 * n) * (ε + lam / r * q)

theorem IsMat.boxE_nonneg (h : IsMat R K lam A z z' F) {r ε q : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hq : 0 ≤ q) : 0 ≤ boxE R K n A lam r ε q := by
  have h1 := boxC_nonneg R K n
  have h2 := h.amp
  have h3 := h.lam_pos
  unfold boxE; positivity

theorem defect_trS {r ε : ℝ} (v : Sq W H) (hd : ∀ a a', ‖a‖ ≤ r → ‖a'‖ ≤ r → ‖motS U (-a') (motS U a v) - motS U (a - a') v‖ ≤ ε) (X : Finset W) :
    ∀ a a', ‖a‖ ≤ r → ‖a'‖ ≤ r → ‖motS U (-a') (motS U a (trS X v)) - motS U (a - a') (trS X v)‖ ≤ ε := fun a a' ha ha' => by
  rw [trS_motS, trS_motS, trS_motS, ← map_sub]
  exact (trS_norm X _).trans (hd a a' ha ha')

/-- **The norm of the operator** on a vector on which the motions almost commute. -/
theorem IsMat.opS_le (h : IsMat R K lam A z z' F) (hU : ∀ w w', z w = z' w' → U w = U' w') {r : ℝ} (hr : 0 < r) (v : Sq W H) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ a a', ‖a‖ ≤ r → ‖a'‖ ≤ r → ‖motS U (-a') (motS U a v) - motS U (a - a') v‖ ≤ ε) {s : ℝ} (hs : 0 ≤ s)
    (hF : ∀ l (X : Finset W) (X' : Finset W') (a : W → ℂ), ∑ w' ∈ X', ‖∑ w ∈ X, F w w' l * a w‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ‖a w‖ ^ 2) :
    ‖opS U F v‖ ≤ s * ‖v‖ + boxE R K n A lam r ε ‖v‖ := by
  set e := boxE R K n A lam r ε ‖v‖ with he
  have he0 : 0 ≤ e := h.boxE_nonneg hr hε (norm_nonneg _)
  -- finitely many members
  have h1 : ∀ (X : Finset W) (X' : Finset W') (y : Sq W' H), ‖⟪trS X' y, opS U F (trS X v)⟫_ℂ‖ ≤ s / 2 * (‖y‖ ^ 2 + ‖v‖ ^ 2) + ‖y‖ * e := fun X X' y => by
    have h2 := h.box_close hU hr (trS X v) (trS X' y) hε (defect_trS v hd X)
    have h3 := h.boxForm_le (U := U) (U' := U') hr X X' (trS X' y) (trS X v) (fun w hw => trS_not_mem hw v) (fun w hw => trS_not_mem hw y) hs fun l a => hF l X X' a
    have h4 := trS_norm X v
    have h5 := trS_norm X' y
    have h6 : boxC R K n * A * lam ^ (5 * n) * (ε + lam / r * ‖trS X v‖) ≤ e := by
      have h7 := boxC_nonneg R K n
      have h8 := h.amp
      have h9 := h.lam_pos
      rw [he, boxE]; gcongr
    have h7 : ‖trS X' y‖ * (boxC R K n * A * lam ^ (5 * n) * (ε + lam / r * ‖trS X v‖)) ≤ ‖y‖ * e :=
      mul_le_mul h5 h6 (h.boxE_nonneg hr hε (norm_nonneg _)) (norm_nonneg _)
    have h8 : s / 2 * (‖trS X' y‖ ^ 2 + ‖trS X v‖ ^ 2) ≤ s / 2 * (‖y‖ ^ 2 + ‖v‖ ^ 2) := by gcongr
    have h9 := norm_sub_norm_le (⟪trS X' y, opS U F (trS X v)⟫_ℂ) (boxForm r U U' F (trS X' y) (trS X v))
    linarith
  -- all members
  have h2 : ∀ y : Sq W' H, ‖⟪y, opS U F v⟫_ℂ‖ ≤ s / 2 * (‖y‖ ^ 2 + ‖v‖ ^ 2) + ‖y‖ * e := fun y => by
    have t1 : Tendsto (fun X : Finset W => opS U F (trS X v)) atTop (nhds (opS U F v)) := ((h.opS_continuous U).tendsto v).comp (trS_tendsto v)
    have h3 : ∀ X' : Finset W', ‖⟪trS X' y, opS U F v⟫_ℂ‖ ≤ s / 2 * (‖y‖ ^ 2 + ‖v‖ ^ 2) + ‖y‖ * e := fun X' =>
      le_of_tendsto (tendsto_const_nhds.inner t1).norm (Eventually.of_forall fun X => h1 X X' y)
    exact le_of_tendsto ((trS_tendsto y).inner tendsto_const_nhds).norm (Eventually.of_forall h3)
  set x := opS U F v with hx
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · have hv0 : v = 0 := norm_eq_zero.1 hv.symm
    have h3 := h.opS_norm U v
    rw [← hv, mul_zero] at h3
    rw [← hv, mul_zero, zero_add]
    exact h3.trans he0
  rcases (norm_nonneg x).eq_or_lt with hx0 | hx0
  · rw [← hx0]; positivity
  have h3 := h2 (((‖v‖ / ‖x‖ : ℝ) : ℂ) • x)
  have hc : 0 ≤ ‖v‖ / ‖x‖ := by positivity
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, div_mul_cancel₀ _ hx0.ne', inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖((‖x‖ : ℝ) : ℂ) ^ 2‖ = ‖x‖ ^ 2 := by rw [norm_pow, Complex.norm_real, norm_norm]
  have h5 : ‖v‖ / ‖x‖ * ‖x‖ ^ 2 = ‖v‖ * ‖x‖ := by field_simp
  have h6 : ‖v‖ * ‖x‖ ≤ ‖v‖ * (s * ‖v‖ + e) := by
    have h7 : ‖v‖ / ‖x‖ * ‖((‖x‖ : ℝ) : ℂ) ^ 2‖ ≤ s / 2 * (‖v‖ ^ 2 + ‖v‖ ^ 2) + ‖v‖ * e := h3
    rw [h4, h5] at h7
    linarith
  exact le_of_mul_le_mul_left h6 hv

/-- **Positivity of the operator** on a vector on which the motions almost commute. -/
theorem IsMat.opS_nonneg {F : W → W → (Fin n → Pt) → ℂ} (h : IsMat R K lam A z z F) (hU : ∀ w w', z w = z w' → U w = U w') {r : ℝ} (hr : 0 < r) (v : Sq W H) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ a a', ‖a‖ ≤ r → ‖a'‖ ≤ r → ‖motS U (-a') (motS U a v) - motS U (a - a') v‖ ≤ ε)
    (hF : ∀ l (X : Finset W) (a : W → ℂ), 0 ≤ (∑ w ∈ X, ∑ w' ∈ X, star (a w') * F w w' l * a w).re) :
    -(‖v‖ * boxE R K n A lam r ε ‖v‖) ≤ (⟪v, opS U F v⟫_ℂ).re := by
  set e := boxE R K n A lam r ε ‖v‖ with he
  have h1 : ∀ X : Finset W, -(‖v‖ * e) ≤ (⟪trS X v, opS U F (trS X v)⟫_ℂ).re := fun X => by
    have h2 := h.box_close hU hr (trS X v) (trS X v) hε (defect_trS v hd X)
    have h3 := h.boxForm_nonneg (U := U) hr X (trS X v) (fun w hw => trS_not_mem hw v) fun l a => hF l X a
    have h4 := trS_norm X v
    have h6 : boxC R K n * A * lam ^ (5 * n) * (ε + lam / r * ‖trS X v‖) ≤ e := by
      have h7 := boxC_nonneg R K n
      have h8 := h.amp
      have h9 := h.lam_pos
      rw [he, boxE]; gcongr
    have h7 : ‖trS X v‖ * (boxC R K n * A * lam ^ (5 * n) * (ε + lam / r * ‖trS X v‖)) ≤ ‖v‖ * e :=
      mul_le_mul h4 h6 (h.boxE_nonneg hr hε (norm_nonneg _)) (norm_nonneg _)
    have h8 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (h2.trans h7))).1
    rw [Complex.sub_re] at h8
    linarith
  have t1 : Tendsto (fun X : Finset W => opS U F (trS X v)) atTop (nhds (opS U F v)) := ((h.opS_continuous U).tendsto v).comp (trS_tendsto v)
  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ((trS_tendsto v).inner t1)) (Eventually.of_forall h1)

end main

end Blk

end IsingCompleteness
