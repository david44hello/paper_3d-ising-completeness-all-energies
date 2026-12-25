-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockApply

/-!
# The operator of a block as one integral of motions of the family

Here the space of `n` clusters is any Hilbert space `H` with unitary motions `U a`. `hatS F a` is the matrix of the densities as an operator between the Hilbert sums `Sq W H`, `motS U a` moves every component.
Then the operator of `F` is `opS U F v = ∫ hatS F a (motS U a v) da`, a Bochner integral in the Hilbert sum. The last theorem says that `blkOp` is of this form.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

/-- Square summable families of vectors of one Hilbert space. -/
abbrev Sq (W H : Type) [NormedAddCommGroup H] : Type := lp (fun _ : W => H) 2

/-- A strongly continuous family of unitary motions. -/
structure Mots (ν H : Type) [Fintype ν] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  G : (ν → Par) → H →L[ℂ] H
  norm : ∀ a x, ‖G a x‖ = ‖x‖
  cont : ∀ x, Continuous fun a => G a x
  adj : ∀ a x y, ⟪G a x, y⟫_ℂ = ⟪x, G (-a) y⟫_ℂ

section
variable {ν H W W' W'' : Type} [Fintype ν] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_diag (A : W → H →L[ℂ] H) (hC : ∀ w x, ‖A w x‖ ≤ ‖x‖) : ∃ B : Sq W H →L[ℂ] Sq W H, ∀ v w, B v w = A w (v w) := by
  classical
  obtain ⟨B, -, h⟩ := schur (E := fun _ : W => H) (F := fun _ : W => H) (fun w w' => if w = w' then A w else 0) (fun w w' => if w = w' then 1 else 0) 1 zero_le_one
    (fun w w' x => by
      by_cases e : w = w'
      · rw [ite_eq_left e, ite_eq_left e, one_mul]; exact hC w x
      · rw [ite_eq_right e, ite_eq_right e, zero_mul, zero_apply, norm_zero])
    (fun w w' => by split_ifs <;> norm_num) (fun w s => by
      rw [Finset.sum_ite_eq]; split_ifs <;> norm_num) (fun w s => by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
  refine ⟨B, fun v w' => ?_⟩
  rw [(h v w').2, tsum_eq_single w' fun u hu => by rw [ite_eq_right hu]; rfl, ite_eq_left rfl]

/-- The motions of a family. -/
noncomputable def motS (U : W → Mots ν H) (a : ν → Par) : Sq W H →L[ℂ] Sq W H := (exists_diag (fun w => (U w).G a) fun w x => ((U w).norm a x).le).choose

theorem motS_apply (U : W → Mots ν H) (a : ν → Par) (v : Sq W H) (w : W) : motS U a v w = (U w).G a (v w) :=
  (exists_diag (fun w => (U w).G a) fun w x => ((U w).norm a x).le).choose_spec v w

theorem motS_norm (U : W → Mots ν H) (a : ν → Par) (v : Sq W H) : ‖motS U a v‖ = ‖v‖ := by
  have h : ‖motS U a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [lp_norm_sq, lp_norm_sq]
    exact tsum_congr fun w => by rw [motS_apply, (U w).norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem motS_adj (U : W → Mots ν H) (a : ν → Par) (v y : Sq W H) : ⟪motS U a v, y⟫_ℂ = ⟪v, motS U (-a) y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun w => by rw [motS_apply, motS_apply, (U w).adj]

theorem motS_continuous (U : W → Mots ν H) (v : Sq W H) : Continuous fun a => motS U a v := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun a => ‖motS U a v - motS U a₀ v‖ ^ 2) (nhds a₀) (nhds 0) := by
    have h1 : ∀ a, ‖motS U a v - motS U a₀ v‖ ^ 2 = ∑' w, ‖(U w).G a (v w) - (U w).G a₀ (v w)‖ ^ 2 := fun a => by
      rw [lp_norm_sq]
      exact tsum_congr fun w => by rw [lp.coeFn_sub, Pi.sub_apply, motS_apply, motS_apply]
    simp only [h1]
    have h2 : (0 : ℝ) = ∑' _ : W, 0 := tsum_zero.symm
    rw [h2]
    refine tendsto_tsum_of_dominated_convergence (bound := fun w => (2 * ‖v w‖) ^ 2) ?_ (fun w => ?_) (Eventually.of_forall fun a w => ?_)
    · simp only [mul_pow]; exact (lp_summable_sq v).mul_left _
    · have h3 := (((U w).cont (v w)).tendsto a₀)
      rw [tendsto_iff_norm_sub_tendsto_zero] at h3
      simpa using h3.pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      rw [(U w).norm, (U w).norm]; linarith
  have h2 := h.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2

/-- The motions act jointly continuously. -/
theorem motS_continuous₂ (U : W → Mots ν H) {X : Type} [TopologicalSpace X] {f : X → ν → Par} {g : X → Sq W H} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => motS U (f x) (g x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (((motS_continuous U (g x₀)).comp hf).tendsto x₀)
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1
  have h2 := hg.tendsto x₀
  rw [tendsto_iff_norm_sub_tendsto_zero] at h2
  have h3 := h2.add h1
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h3
  have e : motS U (f x) (g x) - motS U (f x₀) (g x₀) = motS U (f x) (g x - g x₀) + (motS U (f x) (g x₀) - motS U (f x₀) (g x₀)) := by rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [motS_norm]
  exact le_rfl

/-! ### Scalar matrices -/

/-- The bounds of the rows and the columns. -/
def RowCol (c : W → W' → ℂ) (B : ℝ) : Prop := (∀ w, ∀ s : Finset W', ∑ w' ∈ s, ‖c w w'‖ ≤ B) ∧ ∀ w', ∀ s : Finset W, ∑ w ∈ s, ‖c w w'‖ ≤ B

theorem exists_num {c : W → W' → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : RowCol c B) :
    ∃ M : Sq W H →L[ℂ] Sq W' H, ‖M‖ ≤ B ∧ ∀ v w', (Summable fun w => ‖c w w' • v w‖) ∧ M v w' = ∑' w, c w w' • v w :=
  schur (E := fun _ : W => H) (F := fun _ : W' => H) (fun w w' => c w w' • ContinuousLinearMap.id ℂ H) (fun w w' => ‖c w w'‖) B hB
    (fun w w' x => by rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul]) (fun _ _ => norm_nonneg _) h.1 h.2

open Classical in
/-- The operator of a matrix of numbers. -/
noncomputable def numS (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (c : W → W' → ℂ) : Sq W H →L[ℂ] Sq W' H :=
  if h : ∃ M : Sq W H →L[ℂ] Sq W' H, ∀ v w', (Summable fun w => ‖c w w' • v w‖) ∧ M v w' = ∑' w, c w w' • v w then h.choose else 0

theorem numS_spec {c : W → W' → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : RowCol c B) :
    ‖numS H c‖ ≤ B ∧ ∀ (v : Sq W H) (w' : W'), (Summable fun w => ‖c w w' • v w‖) ∧ numS H c v w' = ∑' w, c w w' • v w := by
  obtain ⟨M, h1, h2⟩ := exists_num (H := H) hB h
  have h3 : ∃ M : Sq W H →L[ℂ] Sq W' H, ∀ v w', (Summable fun w => ‖c w w' • v w‖) ∧ M v w' = ∑' w, c w w' • v w := ⟨M, h2⟩
  have h4 : numS H c = M := by
    unfold numS
    rw [dite_eq_left h3]
    refine ContinuousLinearMap.ext fun v => lp.ext (funext fun w' => ?_)
    rw [(h3.choose_spec v w').2, (h2 v w').2]
  rw [h4]
  exact ⟨h1, h2⟩

theorem RowCol.sub {c d : W → W' → ℂ} {B C : ℝ} (h : RowCol c B) (h' : RowCol d C) : RowCol (fun w w' => c w w' - d w w') (B + C) := by
  constructor
  · intro w s
    refine (Finset.sum_le_sum fun w' _ => norm_sub_le _ _).trans ?_
    rw [Finset.sum_add_distrib]; exact add_le_add (h.1 w s) (h'.1 w s)
  · intro w s
    refine (Finset.sum_le_sum fun w' _ => norm_sub_le _ _).trans ?_
    rw [Finset.sum_add_distrib]; exact add_le_add (h.2 w s) (h'.2 w s)

theorem numS_sub {c d : W → W' → ℂ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (h : RowCol c B) (h' : RowCol d C) : numS H (fun w w' => c w w' - d w w') = numS H c - numS H d := by
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun w' => ?_)
  rw [((numS_spec (add_nonneg hB hC) (h.sub h')).2 v w').2, sub_apply, lp.coeFn_sub, Pi.sub_apply, ((numS_spec hB h).2 v w').2, ((numS_spec hC h').2 v w').2,
    ← ((numS_spec hB h).2 v w').1.of_norm.tsum_sub ((numS_spec hC h').2 v w').1.of_norm]
  exact tsum_congr fun w => sub_smul _ _ _

/-- Matrices of numbers commute with the motions, if they connect only members with the same motions. -/
theorem numS_motS {U : W → Mots ν H} {U' : W' → Mots ν H} {c : W → W' → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : RowCol c B) (hc : ∀ w w', c w w' ≠ 0 → U w = U' w') (a : ν → Par) (v : Sq W H) :
    numS H c (motS U a v) = motS U' a (numS H c v) := by
  refine lp.ext (funext fun w' => ?_)
  rw [((numS_spec hB h).2 _ w').2, motS_apply, ((numS_spec hB h).2 v w').2, ((U' w').G a).map_tsum ((numS_spec hB h).2 v w').1.of_norm]
  refine tsum_congr fun w => ?_
  rw [motS_apply, map_smul]
  by_cases h0 : c w w' = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [hc w w' h0]

theorem hatF_sub_le {F : (ν → Pt) → ℂ} (hF : Integrable F) (R : ℝ) (hR : ∀ l, F l ≠ 0 → ‖l‖ ≤ R) (a b : ν → Par) :
    ‖hatF F a - hatF F b‖ ≤ cF ν * (5 * Fintype.card ν * |R| * ‖a - b‖) * ∫ l, ‖F l‖ := by
  have hi : ∀ a : ν → Par, Integrable fun l => F l * Complex.exp (-(Complex.I * (phase l a : ℂ))) := fun a => by
    refine hF.norm.mono' (hF.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)) (Eventually.of_forall fun l => ?_)
    · have := continuous_phase.comp (Continuous.prodMk (continuous_id (X := ν → Pt)) (continuous_const (y := a)))
      exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp this)).neg)
    · rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have e : ∀ a : ν → Par, hatF F a = (cF ν : ℂ) * ∫ l, F l * Complex.exp (-(Complex.I * (phase l a : ℂ))) := fun a => by
    unfold hatF cF; push_cast; rfl
  rw [e a, e b, ← mul_sub, ← integral_sub (hi a) (hi b), norm_mul, Complex.norm_real, Real.norm_of_nonneg cF_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cF_pos.le
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul _) (Eventually.of_forall fun l => ?_)
  rw [← mul_sub, norm_mul, mul_comm]
  by_cases h0 : F l = 0
  · rw [h0, norm_zero, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ∀ x y : ℝ, ‖Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (-(Complex.I * (y : ℂ)))‖ ≤ |x - y| := fun x y => by
    have h2 : Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (-(Complex.I * (y : ℂ))) = Complex.exp (((-y : ℝ) : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((y - x : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2 <;> · push_cast; ring
    rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, abs_sub_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (h1 _ _).trans ?_
  rw [← phase_sub_right]
  refine (abs_phase_le l (a - b)).trans ?_
  have := (hR l h0).trans (le_abs_self R)
  gcongr

/-! ### The densities as operators -/

variable {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {R lam A : ℝ} {K : ℕ → ℝ} {F : W → W' → (Fin n → Pt) → ℂ}

/-- The density of the matrix `F` as an operator. -/
noncomputable def hatS (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : W → W' → (Fin n → Pt) → ℂ) (a : Fin n → Par) : Sq W H →L[ℂ] Sq W' H :=
  numS H fun w w' => hatF (F w w') a

theorem IsMat.hat_rowCol (h : IsMat R K lam A z z' F) (M : ℕ) (a : Fin n → Par) : RowCol (fun w w' => hatF (F w w') a) (hatC R K n M * A * prof M lam a) :=
  ⟨fun w s => h.hat_row M w s a, fun w' s => h.hat_col M w' s a⟩

theorem IsMat.rho_nonneg (h : IsMat R K lam A z z' F) (M : ℕ) (a : Fin n → Par) : 0 ≤ hatC R K n M * A * prof M lam a :=
  mul_nonneg (mul_nonneg (hatC_nonneg _ _ _ _) h.amp) (prof_nonneg _ _ _)

theorem IsMat.hatS_spec (h : IsMat R K lam A z z' F) (a : Fin n → Par) (v : Sq W H) (w' : W') :
    (Summable fun w => ‖hatF (F w w') a • v w‖) ∧ hatS H F a v w' = ∑' w, hatF (F w w') a • v w := (numS_spec (h.rho_nonneg 0 a) (h.hat_rowCol 0 a)).2 v w'

theorem IsMat.hatS_norm (h : IsMat R K lam A z z' F) (M : ℕ) (a : Fin n → Par) : ‖hatS H F a‖ ≤ hatC R K n M * A * prof M lam a :=
  (numS_spec (h.rho_nonneg M a) (h.hat_rowCol M a)).1

theorem IsMat.hatS_motS (h : IsMat R K lam A z z' F) {U : W → Mots (Fin n) H} {U' : W' → Mots (Fin n) H} (hU : ∀ w w', z w = z' w' → U w = U' w') (a b : Fin n → Par) (v : Sq W H) :
    hatS H F a (motS U b v) = motS U' b (hatS H F a v) :=
  numS_motS (h.rho_nonneg 0 a) (h.hat_rowCol 0 a) (fun w w' h0 => hU w w' (h.base w w' fun e => h0 (by simp [hatF, e]))) b v

/-- The densities are continuous in the operator norm. -/
theorem IsMat.hatS_continuous (h : IsMat R K lam A z z' F) : Continuous (hatS H F) := by
  set V := volume.real (Metric.closedBall (0 : Fin n → Pt) R) with hV
  set C := cF (Fin n) * (5 * Fintype.card (Fin n) * |R|) * (V * (K 0 * A)) with hC
  -- the mass of the rows
  have hm : ∀ {J : Type} (f : J → (Fin n → Pt) → ℂ) (s : Finset J), (∀ j, Integrable (f j)) → (∀ j l, f j l ≠ 0 → ‖l‖ ≤ R) → (∀ l, ∑ j ∈ s, ‖f j l‖ ≤ K 0 * A) →
      ∑ j ∈ s, ∫ l, ‖f j l‖ ≤ V * (K 0 * A) := by
    intro J f s hf hs hb
    rw [← integral_finsetSum _ fun j _ => (hf j).norm]
    have h1 : ∫ l, ∑ j ∈ s, ‖f j l‖ = ∫ l in Metric.closedBall (0 : Fin n → Pt) R, ∑ j ∈ s, ‖f j l‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun l hl => Finset.sum_eq_zero fun j _ => by
        rw [norm_eq_zero]; by_contra h0; exact hl (by simpa using hs j l h0)).symm
    rw [h1]
    refine (setIntegral_mono_on ((integrable_finsetSum _ fun j _ => (hf j).norm).integrableOn) (integrableOn_const (measure_closedBall_lt_top).ne)
      Metric.isClosed_closedBall.measurableSet fun l _ => hb l).trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul]
  have hrow : ∀ w l, ∀ s : Finset W', ∑ w' ∈ s, ‖F w w' l‖ ≤ K 0 * A := fun w l s => by simpa using h.row 0 w l s
  have hcol : ∀ w' l, ∀ s : Finset W, ∑ w ∈ s, ‖F w w' l‖ ≤ K 0 * A := fun w l s => by simpa using h.col 0 w l s
  have hrc : ∀ a b : Fin n → Par, RowCol (fun w w' => hatF (F w w') a - hatF (F w w') b) (C * ‖a - b‖) := fun a b => by
    have hc := (cF_pos (ν := Fin n)).le
    constructor
    · intro w s
      refine (Finset.sum_le_sum fun w' _ => hatF_sub_le (h.integrable w w') R (h.supp w w') a b).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hm (F w) s (h.integrable w) (h.supp w) fun l => hrow w l s) (by positivity)).trans (le_of_eq ?_)
      rw [hC]; ring
    · intro w' s
      refine (Finset.sum_le_sum fun w _ => hatF_sub_le (h.integrable w w') R (h.supp w w') a b).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hm (fun w => F w w') s (fun w => h.integrable w w') (fun w => h.supp w w') fun l => hcol w' l s) (by positivity)).trans (le_of_eq ?_)
      rw [hC]; ring
  rcases isEmpty_or_nonempty W with hW | hW
  · refine continuous_of_const fun a b => ContinuousLinearMap.ext fun v => ?_
    have hv : v = 0 := lp.ext (funext fun w => hW.elim w)
    rw [hv, map_zero, map_zero]
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ K 0 * A := by simpa using hrow (Classical.arbitrary W) 0 ∅
    have := (cF_pos (ν := Fin n)).le
    positivity
  have hd : ∀ a b, ‖hatS H F a - hatS H F b‖ ≤ C * ‖a - b‖ := fun a b => by
    unfold hatS
    rw [← numS_sub (h.rho_nonneg 0 a) (h.rho_nonneg 0 b) (h.hat_rowCol 0 a) (h.hat_rowCol 0 b)]
    exact (numS_spec (mul_nonneg hC0 (norm_nonneg _)) (hrc a b)).1
  have hl : LipschitzWith C.toNNReal (hatS H F) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0]
    exact hd a b
  exact hl.continuous

theorem IsMat.hatS_apply_le (h : IsMat R K lam A z z' F) (M : ℕ) (a : Fin n → Par) (v : Sq W H) : ‖hatS H F a v‖ ≤ hatC R K n M * A * prof M lam a * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h.hatS_norm M a) (norm_nonneg _))

theorem IsMat.hatS_integrable (h : IsMat R K lam A z z' F) {g : (Fin n → Par) → Sq W H} (hg : Continuous g) {C : ℝ} (hC : ∀ a, ‖g a‖ ≤ C) : Integrable fun a => hatS H F a (g a) := by
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) h.lam_pos
  refine ((hp.const_mul (hatC R K n (5 * n + 1) * A)).mul_const C).mono' ((h.hatS_continuous (H := H)).clm_apply hg).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  exact (h.hatS_apply_le _ a _).trans (mul_le_mul_of_nonneg_left (hC a) (h.rho_nonneg _ a))

/-- The operator of a matrix of functions. -/
noncomputable def opS (U : W → Mots (Fin n) H) (F : W → W' → (Fin n → Pt) → ℂ) (v : Sq W H) : Sq W' H := ∫ a, hatS H F a (motS U a v)

theorem IsMat.opS_integrable (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (v : Sq W H) : Integrable fun a => hatS H F a (motS U a v) :=
  h.hatS_integrable (motS_continuous U v) fun a => (motS_norm U a v).le

/-- The components of the operator. -/
theorem IsMat.opS_apply (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) H) (v : Sq W H) (w' : W') :
    (Summable fun w => ‖∫ a, hatF (F w w') a • (U w).G a (v w)‖) ∧ opS U F v w' = ∑' w, ∫ a, hatF (F w w') a • (U w).G a (v w) := by
  have hi : ∀ w, Integrable fun a => hatF (F w w') a • (U w).G a (v w) := fun w =>
    ((h.hat_integrable w w').norm.mul_const ‖v w‖).mono' ((h.hat_continuous w w').smul ((U w).cont (v w))).aestronglyMeasurable (Eventually.of_forall fun a => by rw [norm_smul, (U w).norm])
  have hs : Summable fun w => ∫ a, ‖hatF (F w w') a • (U w).G a (v w)‖ := by
    obtain ⟨A₀, -, hA⟩ := schur (E := fun _ : W => H) (F := fun _ : W' => H) (fun w w' => ((∫ a, ‖hatF (F w w') a‖ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) (fun w w' => ∫ a, ‖hatF (F w w') a‖) _
      (mul_nonneg (mul_nonneg (massC_nonneg _ _ _) h.amp) (pow_nonneg h.lam_pos.le _)) (fun w w' x => by
        rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)])
      (fun w w' => integral_nonneg fun _ => norm_nonneg _) h.mass_row h.mass_col
    refine (hA v w').1.congr fun w => ?_
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, (U w).norm])
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => norm_integral_le_integral_norm _) hs, ?_⟩
  have h1 := ((lp.evalCLM ℂ (fun _ : W' => H) (p := 2) w').integral_comp_comm (h.opS_integrable U v))
  have h2 : ∀ y : Sq W' H, lp.evalCLM ℂ (fun _ : W' => H) (p := 2) w' y = y w' := fun y => rfl
  rw [h2] at h1
  unfold opS
  -- only countably many components do not vanish
  set s : Set W := {w | v w ≠ 0} with hsdef
  have hc : s.Countable := (lp_summable_sq v).countable_support.mono fun w hw => pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have hc' : Countable s := hc.to_subtype
  have e1 : ∀ X : W → H, (∀ w, v w = 0 → X w = 0) → ∑' w, X w = ∑' w : s, X w := fun X hX =>
    (tsum_subtype_eq_of_support_subset fun w hw h0 => hw (hX w h0)).symm
  rw [← h1, e1 _ fun w hw => by simp [hw], integral_tsum_of_summable_integral_norm (fun w : s => hi w) (hs.subtype s)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [h2]
  rw [(h.hatS_spec a _ w').2, e1 _ fun w hw => by rw [motS_apply, hw, map_zero, smul_zero]]
  exact tsum_congr fun w => by rw [motS_apply]

end

/-! ### The operators of blocks -/

section
variable {S : ScalingSequence} (T : ScalingLimit S) {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {R lam A : ℝ} {K : ℕ → ℝ} {F : W → W' → (Fin n → Pt) → ℂ}

/-- The motions about the base points. -/
noncomputable def motT (n : ℕ) (L : ℝ) (z : Fin n → Plane) : Mots (Fin n) (T.HH (Fin n)) where
  G := T.expoN z L
  norm := expoN_norm T z L
  cont := expoN_continuous T z L
  adj a x y := by rw [← expoN_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **The operator of a block is one integral.** -/
theorem IsMat.blkOp_eq (h : IsMat R K lam A z z' F) (L : ℝ) (v : T.Fam (Idx.pts W n)) : blkOp T z L F v = opS (fun w => motT T n L (z w)) F v := by
  refine lp.ext (funext fun (w' : W') => ?_)
  refine ((blk_apply_aux T h (L := L)).2 v w').2.trans (Eq.trans ?_ (h.opS_apply (fun w => motT T n L (z w)) v w').2.symm)
  exact tsum_congr fun w => quant_spec T (h.hat_integrable w w') _ _ _

end

end Blk

end IsingCompleteness
