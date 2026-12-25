-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockConv
public import IsingCompleteness.Calculus.BlockNorm

/-!
# The product of two operators and the operator of the product

Both are double integrals of the densities of the factors, one with the motions `G(a) G(b)`, the other one with the motion `G(a + b)`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section
variable {H W W' W'' : Type} {n : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {z'' : W'' → Fin n → Plane}
  {R lam A A' : ℝ} {K : ℕ → ℝ} {F : W → W' → (Fin n → Pt) → ℂ} {G : W' → W'' → (Fin n → Pt) → ℂ}

/-- The product of two densities, applied to a vector. -/
theorem pair_le (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (M : ℕ) (a b : Fin n → Par) (y : Sq W H) :
    ‖hatS H G a (hatS H F b y)‖ ≤ rhoP R K n M A' lam a * rhoP R K n M A lam b * ‖y‖ := by
  refine (hG.hatS_apply_le M a _).trans ?_
  rw [mul_assoc (rhoP R K n M A' lam a)]
  exact mul_le_mul_of_nonneg_left (hF.hatS_apply_le M b y) (hG.rho_nonneg M a)

/-- The double integrals exist. -/
theorem pair_int (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) {g : (Fin n → Par) × (Fin n → Par) → Sq W H} (hg : Continuous g) {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) :
    Integrable (fun p => hatS H G p.1 (hatS H F p.2 (g p))) (volume.prod volume) := by
  have h1 := (rhoP_int (n := n) (M := 5 * n + 1) R K (by omega) A' hG.lam_pos).mul_prod (rhoP_int (n := n) (M := 5 * n + 1) R K (by omega) A hF.lam_pos)
  have hc : Continuous fun p : (Fin n → Par) × (Fin n → Par) => hatS H G p.1 (hatS H F p.2 (g p)) :=
    ((hG.hatS_continuous (H := H)).comp continuous_fst).clm_apply (((hF.hatS_continuous (H := H)).comp continuous_snd).clm_apply hg)
  refine (h1.mul_const C).mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  exact (pair_le hF hG (5 * n + 1) p.1 p.2 (g p)).trans (mul_le_mul_of_nonneg_left (hC p) (mul_nonneg (hG.rho_nonneg _ _) (hF.rho_nonneg _ _)))

/-- **The product of two operators.** -/
theorem opS_comp (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) {U : W → Mots (Fin n) H} {U' : W' → Mots (Fin n) H} (hU : ∀ w w', z w = z' w' → U w = U' w') (v : Sq W H) :
    opS U' G (opS U F v) = ∫ p, hatS H G p.1 (hatS H F p.2 (motS U p.1 (motS U p.2 v))) ∂((volume : Measure (Fin n → Par)).prod volume) := by
  have hc : Continuous fun p : (Fin n → Par) × (Fin n → Par) => motS U p.1 (motS U p.2 v) := motS_continuous₂ U continuous_fst ((motS_continuous U v).comp continuous_snd)
  rw [integral_prod _ (pair_int hF hG hc fun p => by rw [motS_norm, motS_norm])]
  unfold opS
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have h1 := ((hatS H G a).comp (motS U' a)).integral_comp_comm (hF.opS_integrable U v)
  simp only
  refine Eq.trans h1.symm (integral_congr_ae (Eventually.of_forall fun b => ?_))
  simp only [ContinuousLinearMap.comp_apply]
  rw [hF.hatS_motS hU b a]

/-! ### The operator of the product -/

theorem motS_single [DecidableEq W] (U : W → Mots (Fin n) H) (c : Fin n → Par) (w : W) (x : H) : motS U c (lp.single 2 w x) = lp.single 2 w ((U w).G c x) := by
  refine lp.ext (funext fun w₁ => ?_)
  rw [motS_apply]
  by_cases h : w₁ = w
  · subst h; rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

theorem pair_summable (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (a b : Fin n → Par) (w : W) (w'' : W'') : Summable fun w' => ‖hatF (G w' w'') a * hatF (F w w') b‖ := by
  refine summable_of_sum_le (c := rhoP R K n 0 A' lam a * rhoP R K n 0 A lam b) (fun _ => norm_nonneg _) fun t => ?_
  calc ∑ w' ∈ t, ‖hatF (G w' w'') a * hatF (F w w') b‖ ≤ ∑ w' ∈ t, rhoP R K n 0 A' lam a * ‖hatF (F w w') b‖ := Finset.sum_le_sum fun w' _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hG.hat_le 0 w' w'' a) (norm_nonneg _)
    _ = rhoP R K n 0 A' lam a * ∑ w' ∈ t, ‖hatF (F w w') b‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hF.hat_row 0 w t b) (hG.rho_nonneg _ _)

/-- The matrix elements of the product of two densities. -/
theorem pair_single [DecidableEq W] (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (a b : Fin n → Par) (w : W) (w'' : W'') (y : H) :
    (hatS H G a (hatS H F b (lp.single 2 w y))) w'' = (∑' w', hatF (G w' w'') a * hatF (F w w') b) • y := by
  rw [(hG.hatS_spec a _ w'').2, ← (pair_summable hF hG a b w w'').of_norm.tsum_smul_const]
  refine tsum_congr fun w' => ?_
  rw [(hF.hatS_spec b _ w').2, tsum_eq_single w fun w₁ h => by rw [lp.single_apply_ne _ _ _ h, smul_zero], lp.single_apply_self, smul_smul]

/-- The convolution of the densities is the density of the product. -/
theorem pair_conv (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (w : W) (w'' : W'') (c : Fin n → Par) :
    ∫ b, ∑' w', hatF (G w' w'') (c - b) * hatF (F w w') b = hatF (blkMul G F w w'') c := by
  have hcont : ∀ w', Continuous fun b => hatF (G w' w'') (c - b) * hatF (F w w') b := fun w' => ((hG.hat_continuous w' w'').comp (continuous_const.sub continuous_id)).mul (hF.hat_continuous w w')
  have hi : ∀ w', Integrable fun b => hatF (G w' w'') (c - b) * hatF (F w w') b := fun w' => by
    refine ((hF.hat_integrable w w').norm.const_mul (rhoP R K n 0 A' lam 0)).mono' (hcont w').aestronglyMeasurable (Eventually.of_forall fun b => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((hG.hat_le 0 w' w'' (c - b)).trans (le_of_eq ?_)) (norm_nonneg _)
    unfold rhoP prof
    simp
  rw [(hat_blkMul hF hG w w'').2 c]
  refine (integral_tsum_any (μ := volume) (fun w' b => hatF (G w' w'') (c - b) * hatF (F w w') b) hi ?_ fun w' h b => ?_).symm
  · refine summable_of_sum_le (c := ∫ b, rhoP R K n (5 * n + 1) A' lam (c - b) * rhoP R K n (5 * n + 1) A lam b) (fun _ => integral_nonneg fun _ => norm_nonneg _) fun t => ?_
    simpa using sum_conv_le hF hG c w t {w''}
  · have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hi w').norm).1 h
    have h2 := (Continuous.ae_eq_iff_eq (μ := volume) (hcont w').norm continuous_zero).1 h1
    exact norm_eq_zero.1 (congrFun h2 b)

/-- The matrix elements of the operator of the product. -/
theorem mul_single [DecidableEq W] (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (U : W → Mots (Fin n) H) (w : W) (w'' : W'') (x : H) : Integrable (hatF (blkMul G F w w'')) ∧
    (∫ p, hatS H G p.1 (hatS H F p.2 (motS U (p.1 + p.2) (lp.single 2 w x))) ∂((volume : Measure (Fin n → Par)).prod volume) : Sq W'' H) w'' = ∫ c, hatF (blkMul G F w w'') c • (U w).G c x := by
  set k : (Fin n → Par) × (Fin n → Par) → ℂ := fun p => ∑' w', hatF (G w' w'') p.1 * hatF (F w w') p.2 with hk
  have hki : Integrable k (volume.prod volume) := by
    have h1 := pair_int (H := ℂ) hF hG (g := fun _ => lp.single 2 w (1 : ℂ)) continuous_const (C := ‖(lp.single 2 w (1 : ℂ) : Sq W ℂ)‖) fun _ => le_rfl
    have h2 := (lp.evalCLM ℂ (fun _ : W'' => ℂ) (p := 2) w'').integrable_comp h1
    refine h2.congr (Eventually.of_forall fun p => ?_)
    change (hatS ℂ G p.1 (hatS ℂ F p.2 (lp.single 2 w (1 : ℂ)))) w'' = _
    rw [pair_single hF hG, smul_eq_mul, mul_one]
  have hs : ∀ c, ∫ b, k (c - b, b) = hatF (blkMul G F w w'') c := fun c => pair_conv hF hG w w'' c
  have hkh : Integrable (hatF (blkMul G F w w'')) := by
    refine ((shift_int hki).1.integral_prod_left).congr (Eventually.of_forall fun c => ?_)
    exact hs c
  refine ⟨hkh, ?_⟩
  set Gf : (Fin n → Par) × (Fin n → Par) → H := fun p => k p • (U w).G (p.1 + p.2) x with hGf
  have hc : Continuous fun p : (Fin n → Par) × (Fin n → Par) => motS U (p.1 + p.2) (lp.single 2 w x) := (motS_continuous U _).comp (continuous_fst.add continuous_snd)
  have hpi := pair_int hF hG hc fun p => (motS_norm U _ _).le
  have e1 : ∀ p : (Fin n → Par) × (Fin n → Par), (hatS H G p.1 (hatS H F p.2 (motS U (p.1 + p.2) (lp.single 2 w x)))) w'' = Gf p := fun p => by rw [motS_single, pair_single hF hG]
  have hGi : Integrable Gf (volume.prod volume) := ((lp.evalCLM ℂ (fun _ : W'' => H) (p := 2) w'').integrable_comp hpi).congr (Eventually.of_forall e1)
  have h1 := (lp.evalCLM ℂ (fun _ : W'' => H) (p := 2) w'').integral_comp_comm hpi
  have h2 : ∀ y : Sq W'' H, lp.evalCLM ℂ (fun _ : W'' => H) (p := 2) w'' y = y w'' := fun y => rfl
  rw [h2] at h1
  rw [← h1]
  simp only [h2, e1]
  obtain ⟨g1, g2⟩ := shift_int hGi
  rw [← g2, integral_prod _ g1]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  simp only [hGf, sub_add_cancel]
  rw [integral_smul_const, hs]

/-- The operator of the product as a bounded operator. -/
theorem mul_clm (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (U : W → Mots (Fin n) H) : ∃ B : Sq W H →L[ℂ] Sq W'' H, ∀ v,
    B v = ∫ p, hatS H G p.1 (hatS H F p.2 (motS U (p.1 + p.2) v)) ∂((volume : Measure (Fin n → Par)).prod volume) := by
  have hi : ∀ v, Integrable (fun p : (Fin n → Par) × (Fin n → Par) => hatS H G p.1 (hatS H F p.2 (motS U (p.1 + p.2) v))) (volume.prod volume) := fun v =>
    pair_int hF hG ((motS_continuous U v).comp (continuous_fst.add continuous_snd)) fun p => (motS_norm U _ _).le
  let B : Sq W H →ₗ[ℂ] Sq W'' H :=
    { toFun := fun v => ∫ p, hatS H G p.1 (hatS H F p.2 (motS U (p.1 + p.2) v)) ∂((volume : Measure (Fin n → Par)).prod volume)
      map_add' := fun v v' => by
        rw [← integral_add (hi v) (hi v')]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_add])
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul]) }
  have h1 := (rhoP_int (n := n) (M := 5 * n + 1) R K (by omega) A' hG.lam_pos).mul_prod (rhoP_int (n := n) (M := 5 * n + 1) R K (by omega) A hF.lam_pos)
  refine ⟨B.mkContinuous (∫ p : (Fin n → Par) × (Fin n → Par), rhoP R K n (5 * n + 1) A' lam p.1 * rhoP R K n (5 * n + 1) A lam p.2 ∂(volume.prod volume)) fun v => ?_, fun v => rfl⟩
  refine (norm_integral_le_of_norm_le (h1.mul_const ‖v‖) (Eventually.of_forall fun p => ?_)).trans (le_of_eq (integral_mul_const _ _))
  have h2 := pair_le hF hG (5 * n + 1) p.1 p.2 (motS U (p.1 + p.2) v)
  rwa [motS_norm] at h2

/-- An operator is given by its matrix elements. -/
theorem clm_single [DecidableEq W] (B : Sq W H →L[ℂ] Sq W'' H) (v : Sq W H) (w'' : W'') : HasSum (fun w => (B (lp.single 2 w (v w))) w'') (B v w'') := by
  have h1 := lp.hasSum_single (E := fun _ : W => H) (p := 2) (by norm_num) v
  exact (lp.evalCLM ℂ (fun _ : W'' => H) (p := 2) w'').hasSum (B.hasSum h1)

/-! ### The difference -/

theorem prof_mono (M j : ℕ) (lam : ℝ) (a : Fin n → Par) : prof (M + j) lam a ≤ prof M lam a := by
  unfold prof
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (lam⁻¹ • a)]) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])

theorem norm_pow_prof (M : ℕ) {lam : ℝ} (hl : 0 < lam) (a : Fin n → Par) (s : ℕ) : ‖a‖ ^ s * prof (M + s) lam a ≤ lam ^ s * prof M lam a := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := norm_mul_prof (M + s) hl a
    calc ‖a‖ ^ (s + 1) * prof (M + (s + 1)) lam a = ‖a‖ ^ s * (‖a‖ * prof (M + s + 1) lam a) := by rw [pow_succ, add_assoc]; ring
      _ ≤ ‖a‖ ^ s * (lam * prof (M + s) lam a) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = lam * (‖a‖ ^ s * prof (M + s) lam a) := by ring
      _ ≤ lam * (lam ^ s * prof M lam a) := mul_le_mul_of_nonneg_left ih hl.le
      _ = _ := by ring

theorem norm_pow_prof' (M : ℕ) {lam : ℝ} (hl : 0 < lam) (a : Fin n → Par) {s k : ℕ} (hs : s ≤ k) : ‖a‖ ^ s * prof (M + k) lam a ≤ lam ^ s * prof M lam a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_pow_prof M hl a s)
  rw [← add_assoc]
  exact prof_mono (M + s) j lam a

/-- **The double integral of a vector that grows with the parameters.** -/
theorem pair_bound (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (D : (Fin n → Par) × (Fin n → Par) → Sq W H) {e₀ e₂ e₃ : ℝ} (h0 : 0 ≤ e₀) (h2 : 0 ≤ e₂) (h3 : 0 ≤ e₃) (k : ℕ) (hk : 2 ≤ k)
    (hD : ∀ p, ‖D p‖ ≤ e₀ + e₂ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) + e₃ * (‖p.1‖ ^ k + ‖p.2‖ ^ k)) :
    ‖∫ p, hatS H G p.1 (hatS H F p.2 (D p)) ∂((volume : Measure (Fin n → Par)).prod volume)‖ ≤ (hatC R K n (5 * n + 1 + k) * profC (Fin n) (5 * n + 1)) ^ 2 * (A * A') * (lam ^ (5 * n)) ^ 2 * (e₀ + 2 * e₂ * lam ^ 2 + 2 * e₃ * lam ^ k) := by
  have hl := hF.lam_pos
  set c := hatC R K n (5 * n + 1 + k) with hc
  have hc0 : 0 ≤ c := hatC_nonneg _ _ _ _
  have hA := hF.amp
  have hA' := hG.amp
  set P : (Fin n → Par) → ℝ := prof (5 * n + 1) lam with hP
  set Q : (Fin n → Par) → ℝ := prof (5 * n + 1 + k) lam with hQ
  have hP0 : ∀ a, 0 ≤ P a := fun a => prof_nonneg _ _ _
  have hQ0 : ∀ a, 0 ≤ Q a := fun a => prof_nonneg _ _ _
  have hQP : ∀ a, Q a ≤ P a := fun a => prof_mono _ _ _ _
  have hPi : Integrable P := prof_integrable (by rw [Fintype.card_fin]; omega) hl
  set X := e₀ + 2 * e₂ * lam ^ 2 + 2 * e₃ * lam ^ k with hX
  have hpt : ∀ p : (Fin n → Par) × (Fin n → Par), Q p.1 * Q p.2 * ‖D p‖ ≤ X * (P p.1 * P p.2) := fun p => by
    have a1 := norm_pow_prof' (5 * n + 1) hl p.1 hk
    have a2 := norm_pow_prof' (5 * n + 1) hl p.2 hk
    have b1 := norm_pow_prof' (5 * n + 1) hl p.1 (le_refl k)
    have b2 := norm_pow_prof' (5 * n + 1) hl p.2 (le_refl k)
    have q1 := hQP p.1
    have q2 := hQP p.2
    have r1 := hQ0 p.1
    have r2 := hQ0 p.2
    have s1 := hP0 p.1
    have s2 := hP0 p.2
    have c0 : Q p.1 * Q p.2 ≤ P p.1 * P p.2 := mul_le_mul q1 q2 r2 s1
    have c1 : ‖p.1‖ ^ 2 * Q p.1 * Q p.2 ≤ lam ^ 2 * P p.1 * P p.2 := mul_le_mul a1 q2 r2 (by positivity)
    have c2 : ‖p.2‖ ^ 2 * Q p.2 * Q p.1 ≤ lam ^ 2 * P p.2 * P p.1 := mul_le_mul a2 q1 r1 (by positivity)
    have d1 : ‖p.1‖ ^ k * Q p.1 * Q p.2 ≤ lam ^ k * P p.1 * P p.2 := mul_le_mul b1 q2 r2 (by positivity)
    have d2 : ‖p.2‖ ^ k * Q p.2 * Q p.1 ≤ lam ^ k * P p.2 * P p.1 := mul_le_mul b2 q1 r1 (by positivity)
    calc Q p.1 * Q p.2 * ‖D p‖ ≤ Q p.1 * Q p.2 * (e₀ + e₂ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) + e₃ * (‖p.1‖ ^ k + ‖p.2‖ ^ k)) := mul_le_mul_of_nonneg_left (hD p) (mul_nonneg r1 r2)
      _ = e₀ * (Q p.1 * Q p.2) + e₂ * (‖p.1‖ ^ 2 * Q p.1 * Q p.2 + ‖p.2‖ ^ 2 * Q p.2 * Q p.1) + e₃ * (‖p.1‖ ^ k * Q p.1 * Q p.2 + ‖p.2‖ ^ k * Q p.2 * Q p.1) := by ring
      _ ≤ e₀ * (P p.1 * P p.2) + e₂ * (lam ^ 2 * P p.1 * P p.2 + lam ^ 2 * P p.2 * P p.1) + e₃ * (lam ^ k * P p.1 * P p.2 + lam ^ k * P p.2 * P p.1) := by gcongr
      _ = _ := by rw [hX]; ring
  refine (norm_integral_le_of_norm_le ((hPi.mul_prod hPi).const_mul (c * A' * (c * A) * X)) (Eventually.of_forall fun p => ?_)).trans (le_of_eq ?_)
  · refine (pair_le hF hG (5 * n + 1 + k) p.1 p.2 (D p)).trans ?_
    unfold rhoP
    calc c * A' * Q p.1 * (c * A * Q p.2) * ‖D p‖ = c * A' * (c * A) * (Q p.1 * Q p.2 * ‖D p‖) := by ring
      _ ≤ c * A' * (c * A) * (X * (P p.1 * P p.2)) := mul_le_mul_of_nonneg_left (hpt p) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul, integral_prod_mul P P, hP, prof_integral _ hl, Fintype.card_fin]
    ring

end

section
variable {S : ScalingSequence} (T : ScalingLimit S) {W W' W'' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {z'' : W'' → Fin n → Plane} {R lam A A' : ℝ} {K : ℕ → ℝ}
  {F : W → W' → (Fin n → Pt) → ℂ} {G : W' → W'' → (Fin n → Pt) → ℂ}

/-- **The operator of the product.** -/
theorem blkOp_mul (hF : IsMat R K lam A z z' F) (hG : IsMat R K lam A' z' z'' G) (L : ℝ) (v : T.Fam (Idx.pts W n)) :
    blkOp T z L (blkMul G F) v = ∫ p, hatS (T.HH (Fin n)) G p.1 (hatS (T.HH (Fin n)) F p.2 (motS (fun w => motT T n L (z w)) (p.1 + p.2) v)) ∂((volume : Measure (Fin n → Par)).prod volume) := by
  classical
  obtain ⟨B, hB⟩ := mul_clm (H := T.HH (Fin n)) hF hG fun w => motT T n L (z w)
  have h1 : ∀ (w : W) (w'' : W'') (x : T.HH (Fin n)), (B (lp.single 2 w x)) w'' = T.quant (z w) L (blkMul G F w w'') x := fun w w'' x => by
    obtain ⟨g1, g2⟩ := mul_single hF hG (fun w => motT T n L (z w)) w w'' x
    rw [hB, g2, quant_spec T g1]; rfl
  have h2 : blkOp T z L (blkMul G F) = B := by
    refine matOp_spec T (I := Idx.pts W n) (J := Idx.pts W'' n) (fun w w' => T.quant (z w) L (blkMul G F w w')) B fun (v : Sq W (T.HH (Fin n))) (w'' : W'') => ?_
    have h3 := clm_single B v w''
    simp only [h1] at h3
    exact ⟨h3.summable, h3.tsum_eq.symm⟩
  rw [h2]
  exact hB v

end

end Blk

end IsingCompleteness
