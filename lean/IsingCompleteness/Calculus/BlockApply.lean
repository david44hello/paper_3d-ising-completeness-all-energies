-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockFourier
public import IsingCompleteness.Calculus.BlockSchur

/-!
# The operators of matrices of functions: values, norms and adjoints
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk
variable {ν : Type} [Fintype ν]

/-! ### The motions -/

section
variable {S : ScalingSequence} (T : ScalingLimit S)

theorem expoN_norm (z : ν → Plane) (L : ℝ) (a : ν → Par) (x : T.HH ν) : ‖T.expoN z L a x‖ = ‖x‖ :=
  HT.norm_map_of_isometry _ (fun i ψ => T.expo_norm (z i) L (a i) ψ) x

theorem expoN_continuous (z : ν → Plane) (L : ℝ) (x : T.HH ν) : Continuous fun a : ν → Par => T.expoN z L a x := by
  refine HT.continuous_map_apply (fun i (a : ν → Par) => T.expo (z i) L (a i)) 1 (fun i a => ?_) (fun i ψ => ?_) x
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [T.expo_norm, one_mul]
  · exact (T.expo_continuous (z i) L ψ).comp (continuous_apply i)

theorem expoN_adjoint (z : ν → Plane) (L : ℝ) (a : ν → Par) : ContinuousLinearMap.adjoint (T.expoN z L a) = T.expoN z L (-a) := by
  unfold ScalingLimit.expoN
  rw [HT.adjoint_map]
  exact congrArg HT.map (funext fun i => T.expo_adjoint (z i) L (a i))

/-- The integral of a family of motions against an integrable density. -/
theorem integrable_expoN {D : (ν → Par) → ℂ} (hD : Integrable D) (z : ν → Plane) (L : ℝ) (x : T.HH ν) : Integrable fun a => D a • T.expoN z L a x := by
  refine hD.norm.mul_const ‖x‖ |>.mono' (hD.aestronglyMeasurable.smul (expoN_continuous T z L x).aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
  rw [norm_smul, expoN_norm]

theorem quant_spec {F : (ν → Pt) → ℂ} (hD : Integrable (hatF F)) (z : ν → Plane) (L : ℝ) (x : T.HH ν) : T.quant z L F x = ∫ a, hatF F a • T.expoN z L a x := by
  let A : T.HH ν →ₗ[ℂ] T.HH ν :=
    { toFun := fun x => ∫ a, hatF F a • T.expoN z L a x
      map_add' := fun x y => by
        rw [← integral_add (integrable_expoN T hD z L x) (integrable_expoN T hD z L y)]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_add, smul_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul]; rw [smul_comm]) }
  have h : ∃ A : T.HH ν →L[ℂ] T.HH ν, ∀ x, A x = ∫ a, hatF F a • T.expoN z L a x := by
    refine ⟨A.mkContinuous (∫ a, ‖hatF F a‖) fun x => ?_, fun x => rfl⟩
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, expoN_norm])
  have h1 : T.quant z L F = h.choose := by unfold ScalingLimit.quant; exact dite_eq_left h
  rw [h1]
  exact h.choose_spec x

theorem quant_norm_le {F : (ν → Pt) → ℂ} (hD : Integrable (hatF F)) (z : ν → Plane) (L : ℝ) (x : T.HH ν) : ‖T.quant z L F x‖ ≤ (∫ a, ‖hatF F a‖) * ‖x‖ := by
  rw [quant_spec T hD]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, expoN_norm])

end

/-! ### Densities -/

theorem hatF_continuous {F : (ν → Pt) → ℂ} (hF : Integrable F) : Continuous (hatF F) := by
  have h : hatF F = fun a => (cF ν : ℂ) * VectorFourier.fourierIntegral Real.fourierChar volume (phaseL ν).toLinearMap₁₂ F a := funext (hatF_eq F)
  rw [h]
  exact continuous_const.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (phaseL ν).continuous₂ hF)

theorem hatF_star (F : (ν → Pt) → ℂ) (a : ν → Par) : hatF (fun l => star (F l)) a = star (hatF F (-a)) := by
  unfold hatF
  rw [star_mul', ← starRingEnd_apply (∫ l, _), ← integral_conj]
  congr 1
  · simp
  · refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    have e : ∀ x : ℝ, Complex.exp (-(Complex.I * (x : ℂ))) = (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((-x : ℝ) : ℂ)))) := fun x => by
      rw [← Complex.exp_conj]; congr 1; simp
    simp only
    rw [phase_neg_right, map_mul, ← e, starRingEnd_apply]

/-- The profile of the densities: it decreases like a power, at the scale `lam`. -/
noncomputable def prof (M : ℕ) (lam : ℝ) (a : ν → Par) : ℝ := (1 + ‖lam⁻¹ • a‖) ^ (-(M : ℝ))

theorem prof_nonneg (M : ℕ) (lam : ℝ) (a : ν → Par) : 0 ≤ prof M lam a := Real.rpow_nonneg (by positivity) _

theorem finrank_par : Module.finrank ℝ (ν → Par) = 5 * Fintype.card ν := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- The integral of the profile at the scale one. -/
noncomputable def profC (ν : Type) [Fintype ν] (M : ℕ) : ℝ := ∫ a : ν → Par, (1 + ‖a‖) ^ (-(M : ℝ))

theorem profC_nonneg (M : ℕ) : 0 ≤ profC ν M := integral_nonneg fun a => Real.rpow_nonneg (by positivity) _

theorem prof_integrable {M : ℕ} (hM : 5 * Fintype.card ν < M) {lam : ℝ} (hl : 0 < lam) : Integrable (prof (ν := ν) M lam) := by
  have h1 : Integrable fun a : ν → Par => (1 + ‖a‖) ^ (-(M : ℝ)) := integrable_one_add_norm (by rw [finrank_par]; exact_mod_cast hM)
  exact (integrable_comp_smul_iff volume (fun a : ν → Par => (1 + ‖a‖) ^ (-(M : ℝ))) (inv_ne_zero hl.ne')).2 h1

theorem prof_integral (M : ℕ) {lam : ℝ} (hl : 0 < lam) : ∫ a : ν → Par, prof M lam a = lam ^ (5 * Fintype.card ν) * profC ν M := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (fun a : ν → Par => (1 + ‖a‖) ^ (-(M : ℝ))) hl.le
  rw [finrank_par, smul_eq_mul] at h
  exact h

theorem prof_bound {M : ℕ} {lam x t B B' : ℝ} (hl : 0 < lam) (ht : 0 ≤ t) (hx : 0 ≤ x) (h0 : x ≤ B) (hM : t ^ M * x ≤ B' * lam ^ M) : x ≤ 2 ^ M * (B + B') * (1 + lam⁻¹ * t) ^ (-(M : ℝ)) := by
  have hu : 0 ≤ lam⁻¹ * t := by positivity
  have hp : 0 < (1 + lam⁻¹ * t) ^ M := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
  have h1 : (lam⁻¹ * t) ^ M * x ≤ B' := by
    rw [mul_pow, inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hB' : 0 ≤ B' := le_trans (by positivity) h1
  rcases le_total (lam⁻¹ * t) 1 with h | h
  · calc x * (1 + lam⁻¹ * t) ^ M ≤ x * 2 ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M) hx
      _ ≤ (B + B') * 2 ^ M := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := mul_comm _ _
  · calc x * (1 + lam⁻¹ * t) ^ M ≤ x * (2 * (lam⁻¹ * t)) ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M) hx
      _ = 2 ^ M * ((lam⁻¹ * t) ^ M * x) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.trans h0]) (by positivity)

/-! ### Matrices of functions -/

/-- A matrix of functions as in `IsBlk`, with the support in a ball of radius `R` and with derivatives that grow by the factor `lam` for every order. The derivatives of such functions are of the same kind. -/
structure IsMat (R : ℝ) (K : ℕ → ℝ) (lam A : ℝ) {W W' : Type} {n : ℕ} (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) : Prop where
  lam_pos : 0 < lam
  amp : 0 ≤ A
  base : ∀ w w', F w w' ≠ 0 → z w = z' w'
  smooth : ∀ w w', ContDiff ℝ (⊤ : ℕ∞) (F w w')
  supp : ∀ w w' l, F w w' l ≠ 0 → ‖l‖ ≤ R
  row : ∀ N w l, ∀ s : Finset W', ∑ w' ∈ s, ‖iteratedFDeriv ℝ N (F w w') l‖ ≤ K N * A * lam ^ N
  col : ∀ N w' l, ∀ s : Finset W, ∑ w ∈ s, ‖iteratedFDeriv ℝ N (F w w') l‖ ≤ K N * A * lam ^ N

/-- The radius of the support. -/
noncomputable def radB (P : CalcParam) (K : ℕ → ℝ) : ℝ := 2 * P.Y + |K 0|

theorem Y_pos (P : CalcParam) : 0 < P.Y := P.m_pos.trans_le P.Y_large

theorem radB_pos (P : CalcParam) (K : ℕ → ℝ) : 0 < radB P K := by
  have := Y_pos P
  unfold radB; positivity

theorem room_bound {P : CalcParam} {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 6) l) (i : Fin n) : |(l i).1| ≤ 2 * P.Y ∧ ‖(l i).2.1‖ ≤ 2 * P.Y := by
  have hm := P.m_pos
  have hY := Y_pos P
  have h1 : (l i).1 ≤ ∑ c, (l c).1 := Finset.single_le_sum (f := fun c => (l c).1) (fun c _ => by have := (h.1 c).1; linarith) (Finset.mem_univ i)
  have h2 := h.2
  have h3 := h.1 i
  constructor
  · rw [abs_le]; constructor <;> linarith
  · linarith

theorem _root_.IsingCompleteness.IsBlk.mat {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ}
    (h : IsBlk P K L A z z' F) : IsMat (radB P K) K (L ^ P.δ) A z z' F where
  lam_pos := Real.rpow_pos_of_pos h.scale_pos _
  amp := h.amp
  base := h.base
  smooth := h.smooth
  supp w w' l hl := by
    obtain ⟨h1, h2⟩ := h.supp w w' l hl
    have hY := Y_pos P
    refine (pi_norm_le_iff_of_nonneg (radB_pos P K).le).2 fun i => ?_
    obtain ⟨h3, h4⟩ := room_bound h1 i
    have h5 := (h2 i).trans (le_abs_self _)
    rw [Prod.norm_def, Prod.norm_def]
    unfold radB
    exact max_le (h3.trans (by linarith [abs_nonneg (K 0)])) (max_le (h4.trans (by linarith [abs_nonneg (K 0)])) (h5.trans (by linarith)))
  row N w l s := by rw [← Real.rpow_mul_natCast h.scale_pos.le]; exact h.row N w l s
  col N w l s := by rw [← Real.rpow_mul_natCast h.scale_pos.le]; exact h.col N w l s

/-- The constant in the bound of the densities. -/
noncomputable def hatC (R : ℝ) (K : ℕ → ℝ) (n M : ℕ) : ℝ := 2 ^ M * (cF (Fin n) * volume.real (Metric.closedBall (0 : Fin n → Pt) R) * (|K 0| + |K M|))

theorem hatC_nonneg (R : ℝ) (K : ℕ → ℝ) (n M : ℕ) : 0 ≤ hatC R K n M := by
  have := (cF_pos (ν := Fin n)).le
  unfold hatC; positivity

section
variable {R lam A : ℝ} {K : ℕ → ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ}

theorem IsMat.compact (h : IsMat R K lam A z z' F) (w : W) (w' : W') : HasCompactSupport (F w w') :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → Pt) R) fun l hl => by
    simpa using h.supp w w' l hl

theorem IsMat.integrable (h : IsMat R K lam A z z' F) (w : W) (w' : W') : Integrable (F w w') :=
  (h.smooth w w').continuous.integrable_of_hasCompactSupport (h.compact w w')

theorem IsMat.symm (h : IsMat R K lam A z z' F) : IsMat R K lam A z' z fun w' w l => star (F w w' l) where
  lam_pos := h.lam_pos
  amp := h.amp
  base w' w hw := (h.base w w' fun e => hw (by funext l; simp [e])).symm
  smooth w' w := (Complex.conjCLE.contDiff).comp (h.smooth w w')
  supp w' w l hl := h.supp w w' l fun e => hl (by simp [e])
  row N w' l s := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) (h.col N w' l s)
    exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (F w w') l N
  col N w l s := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w' _ => ?_)) (h.row N w l s)
    exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (F w w') l N

/-- The densities have sums over the rows with the profile. -/
theorem IsMat.hat_row (h : IsMat R K lam A z z' F) (M : ℕ) (w : W) (s : Finset W') (a : Fin n → Par) :
    ∑ w' ∈ s, ‖hatF (F w w') a‖ ≤ hatC R K n M * A * prof M lam a := by
  have hV : 0 ≤ cF (Fin n) * volume.real (Metric.closedBall (0 : Fin n → Pt) (R)) := mul_nonneg cF_pos.le measureReal_nonneg
  have key : ∀ N : ℕ, ‖a‖ ^ N * ∑ w' ∈ s, ‖hatF (F w w') a‖ ≤ cF (Fin n) * volume.real (Metric.closedBall (0 : Fin n → Pt) (R)) * (|K N| * A) * lam ^ N := fun N => by
    refine (sum_hatF_le (F w) s (h.smooth w) (R) (fun w' l hl => h.supp _ _ l hl) N _ (fun l => h.row N w l s) a).trans ?_
    rw [mul_assoc _ (|K N| * A)]
    refine mul_le_mul_of_nonneg_left ?_ hV
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) h.amp) (pow_nonneg h.lam_pos.le _)
  have h0 := key 0
  rw [pow_zero, one_mul, pow_zero, mul_one] at h0
  have h1 := prof_bound h.lam_pos (norm_nonneg a) (Finset.sum_nonneg fun w' _ => norm_nonneg _) h0 (key M)
  refine h1.trans (le_of_eq ?_)
  unfold hatC prof
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.lam_pos.le]
  ring

theorem hatF_star_norm (F : (ν → Pt) → ℂ) (a : ν → Par) : ‖hatF (fun l => star (F l)) a‖ = ‖hatF F (-a)‖ := by
  rw [hatF_star, norm_star]

theorem prof_neg (M : ℕ) (lam : ℝ) (a : ν → Par) : prof M lam (-a) = prof M lam a := by
  unfold prof; rw [smul_neg, norm_neg]

theorem IsMat.hat_col (h : IsMat R K lam A z z' F) (M : ℕ) (w' : W') (s : Finset W) (a : Fin n → Par) :
    ∑ w ∈ s, ‖hatF (F w w') a‖ ≤ hatC R K n M * A * prof M lam a := by
  have h1 := h.symm.hat_row M w' s (-a)
  rw [prof_neg] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) h1
  rw [hatF_star_norm, neg_neg]

theorem IsMat.hat_continuous (h : IsMat R K lam A z z' F) (w : W) (w' : W') : Continuous (hatF (F w w')) := hatF_continuous (h.integrable w w')

theorem IsMat.hat_le (h : IsMat R K lam A z z' F) (M : ℕ) (w : W) (w' : W') (a : Fin n → Par) : ‖hatF (F w w') a‖ ≤ hatC R K n M * A * prof M lam a := by
  simpa using h.hat_row M w {w'} a

theorem IsMat.hat_integrable (h : IsMat R K lam A z z' F) (w : W) (w' : W') : Integrable (hatF (F w w')) := by
  refine Integrable.mono' ((prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) h.lam_pos).const_mul (hatC R K n (5 * n + 1) * A)) (h.hat_continuous w w').aestronglyMeasurable
    (Eventually.of_forall fun a => h.hat_le _ w w' a)

/-- The bound of the mass of the densities. -/
noncomputable def massC (R : ℝ) (K : ℕ → ℝ) (n : ℕ) : ℝ := hatC R K n (5 * n + 1) * profC (Fin n) (5 * n + 1)

theorem massC_nonneg (R : ℝ) (K : ℕ → ℝ) (n : ℕ) : 0 ≤ massC R K n := mul_nonneg (hatC_nonneg _ _ _ _) (profC_nonneg _)

theorem IsMat.mass_row (h : IsMat R K lam A z z' F) (w : W) (s : Finset W') : ∑ w' ∈ s, ∫ a, ‖hatF (F w w') a‖ ≤ massC R K n * A * lam ^ (5 * n) := by
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) h.lam_pos
  rw [← integral_finsetSum _ fun w' _ => (h.hat_integrable w w').norm]
  refine (integral_mono (integrable_finsetSum _ fun w' _ => (h.hat_integrable w w').norm) (hp.const_mul (hatC R K n (5 * n + 1) * A)) fun a => h.hat_row _ w s a).trans (le_of_eq ?_)
  rw [integral_const_mul, prof_integral _ h.lam_pos, Fintype.card_fin]
  unfold massC; ring

theorem IsMat.mass_col (h : IsMat R K lam A z z' F) (w' : W') (s : Finset W) : ∑ w ∈ s, ∫ a, ‖hatF (F w w') a‖ ≤ massC R K n * A * lam ^ (5 * n) := by
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) h.lam_pos
  rw [← integral_finsetSum _ fun w _ => (h.hat_integrable w w').norm]
  refine (integral_mono (integrable_finsetSum _ fun w _ => (h.hat_integrable w w').norm) (hp.const_mul (hatC R K n (5 * n + 1) * A)) fun a => h.hat_col _ w' s a).trans (le_of_eq ?_)
  rw [integral_const_mul, prof_integral _ h.lam_pos, Fintype.card_fin]
  unfold massC; ring

section
variable {S : ScalingSequence} (T : ScalingLimit S) {L : ℝ}

/-- The values of the operator of a block. -/
theorem blk_apply_aux (h : IsMat R K lam A z z' F) : ‖blkOp T z L F‖ ≤ massC R K n * A * lam ^ (5 * n) ∧
    ∀ (v : T.Fam (Idx.pts W n)) (w' : W'), (Summable fun w => ‖T.quant (z w) L (F w w') (v w)‖) ∧ (blkOp T z L F v) w' = ∑' w, T.quant (z w) L (F w w') (v w) :=
  matOp_schur T (I := Idx.pts W n) (J := Idx.pts W' n) (fun w w' => T.quant (z w) L (F w w')) (fun w w' => ∫ a, ‖hatF (F w w') a‖) _
    (mul_nonneg (mul_nonneg (massC_nonneg _ _ _) h.amp) (pow_nonneg h.lam_pos.le _)) (fun w w' x => quant_norm_le T (h.hat_integrable w w') _ _ x)
    (fun w w' => integral_nonneg fun _ => norm_nonneg _) h.mass_row h.mass_col

theorem blk_apply_proof (P : CalcParam) (K : ℕ → ℝ) (n₁ : ℕ) : ∃ C : ℝ, ∀ L ≥ 1, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (A : ℝ), n ≤ n₁ → IsBlk P K L A z z' F →
    ‖blkOp T z L F‖ ≤ C * A * L ^ (5 * n₁ * P.δ) ∧ ∀ (v : T.Fam (Idx.pts W n)) (w' : W'), (Summable fun w => T.quant (z w) L (F w w') (v w)) ∧ (blkOp T z L F v) w' = ∑' w, T.quant (z w) L (F w w') (v w) ∧
      ∀ w (x : T.HH (Fin n)), T.quant (z w) L (F w w') x = ∫ a, hatF (F w w') a • T.expoN (z w) L a x := by
  refine ⟨∑ n ∈ Finset.range (n₁ + 1), massC (radB P K) K n, fun L hL W W' n z z' F A hn h => ⟨?_, fun v w' => ?_⟩⟩
  · refine (blk_apply_aux T h.mat).1.trans ?_
    have h1 : massC (radB P K) K n ≤ ∑ n ∈ Finset.range (n₁ + 1), massC (radB P K) K n :=
      Finset.single_le_sum (f := fun n => massC (radB P K) K n) (fun n _ => massC_nonneg _ K n) (Finset.mem_range.2 (by omega))
    have h2 : (L ^ P.δ) ^ (5 * n) ≤ L ^ (5 * n₁ * P.δ) := by
      rw [← Real.rpow_mul_natCast (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hL ?_
      have hd := P.δ_pos
      have : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
      push_cast
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 h.amp) h2 (pow_nonneg h.mat.lam_pos.le _) (mul_nonneg ((massC_nonneg _ _ _).trans h1) h.amp)
  · exact ⟨((blk_apply_aux T h.mat).2 v w').1.of_norm, ((blk_apply_aux T h.mat).2 v w').2, fun w x => quant_spec T (h.mat.hat_integrable w w') _ _ x⟩

/-- The adjoint of a quantized function. -/
theorem quant_adjoint {F : (ν → Pt) → ℂ} (hF : Integrable (hatF F)) (z : ν → Plane) (L : ℝ) :
    ContinuousLinearMap.adjoint (T.quant z L F) = T.quant z L fun l => star (F l) := by
  have hF' : Integrable (hatF fun l => star (F l)) := by
    have h1 : (hatF fun l => star (F l)) = fun a => star (hatF F (-a)) := funext (hatF_star F)
    rw [h1]
    exact (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hF.comp_neg
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, quant_spec T hF, quant_spec T hF', ← integral_inner (integrable_expoN T hF' z L x), ← inner_conj_symm,
    ← integral_inner (integrable_expoN T hF z L y), ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only
  rw [inner_conj_symm, inner_smul_left, inner_smul_right, hatF_star, starRingEnd_apply, ← expoN_adjoint T z L a, ContinuousLinearMap.adjoint_inner_left]

theorem blk_adj_proof (h : IsMat R K lam A z z' F) :
    ContinuousLinearMap.adjoint (blkOp T z L F) = blkOp T z' L fun w' w l => star (F w w' l) := by
  classical
  have h1 := blk_apply_aux T h (L := L)
  have h2 := blk_apply_aux T h.symm (L := L)
  have hq : ∀ w w', ContinuousLinearMap.adjoint (T.quant (z w) L (F w w')) = T.quant (z' w') L fun l => star (F w w' l) := fun w w' => by
    rw [quant_adjoint T (h.hat_integrable w w')]
    by_cases h0 : F w w' = 0
    · have e : (fun l => star (F w w' l)) = 0 := by funext l; simp [h0]
      have e1 : hatF (0 : (Fin n → Pt) → ℂ) = 0 := by funext a; simp [hatF]
      refine ContinuousLinearMap.ext fun x => ?_
      have e2 : Integrable (hatF (0 : (Fin n → Pt) → ℂ)) := by rw [e1]; exact integrable_zero _ _ _
      rw [e, quant_spec T e2, quant_spec T e2, e1]
      simp
    · rw [h.base w w' h0]
  -- both sides agree on vectors with one component
  refine ContinuousLinearMap.ext fun y => lp.ext (funext fun (w : W) => ext_inner_left ℂ fun (x : T.HH (Fin n)) => ?_)
  have h3 : ⟪x, (ContinuousLinearMap.adjoint (blkOp T z L F) y) w⟫_ℂ = ⟪T.famSingle (Idx.pts W n) w x, ContinuousLinearMap.adjoint (blkOp T z L F) y⟫_ℂ :=
    (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : W => T.HH (Fin n)) w x _).symm
  have h4 : ∀ w' : W', (blkOp T z L F (T.famSingle (Idx.pts W n) w x)) w' = T.quant (z w) L (F w w') x := fun w' => by
    refine ((h1.2 (T.famSingle (Idx.pts W n) w x) w').2.trans (tsum_eq_single (β := W) w fun u hu => ?_)).trans ?_
    · have h6 : (T.famSingle (Idx.pts W n) w x) u = 0 := lp.single_apply_ne (E := fun _ : W => T.HH (Fin n)) 2 w x hu
      exact (congrArg (T.quant (z u) L (F u w')) h6).trans (map_zero _)
    · exact congrArg (T.quant (z w) L (F w w')) (lp.single_apply_self (E := fun _ : W => T.HH (Fin n)) 2 w x)
  have h5 : ⟪x, ∑' w' : W', (T.quant (z' w') L fun l => star (F w w' l)) (y w')⟫_ℂ = ∑' w' : W', ⟪x, (T.quant (z' w') L fun l => star (F w w' l)) (y w')⟫_ℂ :=
    (innerSL ℂ x).map_tsum (h2.2 y w).1.of_norm
  have h6 : ⟪T.famSingle (Idx.pts W n) w x, ContinuousLinearMap.adjoint (blkOp T z L F) y⟫_ℂ = ∑' w' : W', ⟪T.quant (z w) L (F w w') x, y w'⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    refine (lp.inner_eq_tsum _ _).trans (tsum_congr fun w' => ?_)
    exact congrArg (fun u => ⟪u, y w'⟫_ℂ) (h4 w')
  refine h3.trans (h6.trans (Eq.trans ?_ ((congrArg (fun u => ⟪x, u⟫_ℂ) (h2.2 y w).2).trans h5).symm))
  refine tsum_congr fun w' => ?_
  rw [← hq w w']
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

end
end

end Blk

end IsingCompleteness
