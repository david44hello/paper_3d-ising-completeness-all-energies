-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsCompSharp

/-!
# The energies of the image of a state under a block

A block consists of small motions up to a negligible part, and small motions change the energies by a factor `1 + L^{-1/2}` only (`expo_state`). The cutoff `φ` is smooth and equal to one up to the energy `41 / 40 Y`, so `1 - φ` is flat there: it is negligible at energies that are larger by a
small power of the scale only. So the last step of an operator does not change the image of a state, up to negligible vectors.

The first part is about the cut integral of a block.
-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps LimB Blk

/-! ### The cut integral of a block -/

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
    ‖Blk.opS U F v - cutS r U F v‖ ≤ hatC R K n (M + (5 * n + 1)) * profC (Fin n) (5 * n + 1) * A * (lam / r) ^ M * lam ^ (5 * n) * ‖v‖ := by
  have hl := h.lam_pos
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) hl
  have hC : 0 ≤ hatC R K n (M + (5 * n + 1)) * A := mul_nonneg (hatC_nonneg _ _ _ _) h.amp
  have hg : Integrable (fun a : Fin n → Par => hatC R K n (M + (5 * n + 1)) * A * ((lam / r) ^ M * prof (5 * n + 1) lam a) * ‖v‖) := ((hp.const_mul _).const_mul _).mul_const _
  have e : Blk.opS U F v - cutS r U F v = ∫ a in (Metric.closedBall 0 r)ᶜ, hatS H F a (motS U a v) := by
    unfold Blk.opS cutS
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

end cut

/-! ### Flat functions -/

section flat

/-- A smooth function that is one on an interval is flat at its end. -/
theorem flat_end {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {a b : ℝ} (hab : a < b) (h1 : ∀ E, a ≤ E → E ≤ b → φ E = 1) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ E, b ≤ E → E ≤ b + 1 → |φ E - 1| ≤ C * (E - b) ^ (M + 1) := by
  have hb1 : b < b + 1 := by linarith
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (f := φ) (n := M) hb1.le (hφ.contDiffOn.of_le (by exact_mod_cast le_top))
  have hφb : φ b = 1 := h1 b hab.le le_rfl
  have hd : ∀ k, 0 < k → iteratedDerivWithin k φ (Set.Icc b (b + 1)) b = 0 := fun k hk => by
    have hk' : ContDiffAt ℝ k φ b := hφ.contDiffAt.of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb1) hk' (Set.left_mem_Icc.2 hb1.le), ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hk' (Set.right_mem_Icc.2 hab.le),
      iteratedDerivWithin_congr (g := fun _ => (1 : ℝ)) (fun E hE => h1 E hE.1 hE.2) (Set.right_mem_Icc.2 hab.le), iteratedDerivWithin_const, if_neg hk.ne']
  have ht : ∀ x, taylorWithinEval φ M (Set.Icc b (b + 1)) b x = 1 := fun x => by
    rw [taylor_within_apply, Finset.sum_eq_single 0]
    · simp [hφb]
    · intro k _ hk
      rw [hd k (Nat.pos_of_ne_zero hk), smul_zero]
    · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos M)) h
  refine ⟨max C 0, le_max_right _ _, fun E hE hE1 => ?_⟩
  have h2 := hC E ⟨hE, hE1⟩
  rw [ht, Real.norm_eq_abs] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _))

end flat

section close
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι]

/-- A cutoff that is nearly one between the gap and `Y'` nearly does not change occupied vectors with energies at most `Y'`. -/
theorem funOf_close [Nonempty ι] {F : ℝ → ℝ} {Λ a b Y' ε : ℝ} (ha : 0 < a) (hF : F ∈ Gevrey Λ a b) (hε : 0 ≤ ε) (h1 : ∀ E, T.m / 2 ≤ E → E ≤ Y' → |F E - 1| ≤ ε) {y : T.HH ι} (ho : T.Occupied y) (hy : EnergiesIn (T.stepH ι) (Set.Iic Y') y) :
    ‖funOf F (T.stepH ι) y - y‖ ≤ ε * ‖y‖ := by
  have hm := T.m_pos
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  by_cases hY : Y' < T.m / 2
  · have : y = 0 := eq_zero_of_energies ho hy (by nlinarith)
    rw [this, map_zero]; simp
  push Not at hY
  have hsa := stepH_isSelfAdjoint T ι
  set g : ℝ → ℝ := fun x => ofEnergy F x - 1 with hg
  have hgc : Continuous g := (Clus.continuous_ofEnergy ha hF).sub continuous_const
  set x₀ := Real.exp (-(T.m / 2)) with hx₀
  set x₁ := Real.exp (-Y') with hx₁
  have hx01 : x₁ ≤ x₀ := Real.exp_le_exp.2 (neg_le_neg hY)
  set k : ℝ → ℝ := fun x => max x₁ (min x x₀) with hk
  have hkc : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  set g₀ : ℝ → ℝ := fun x => g (k x) with hg₀
  set g₁ : ℝ → ℝ := fun x => g (min x x₀) - g (k x) with hg₁
  set g₂ : ℝ → ℝ := fun x => g (max x x₀) - g x₀ with hg₂
  have hc₀ : Continuous g₀ := hgc.comp hkc
  have hc₁ : Continuous g₁ := (hgc.comp (continuous_id.min continuous_const)).sub hc₀
  have hc₂ : Continuous g₂ := (hgc.comp (continuous_id.max continuous_const)).sub continuous_const
  have e : g = fun x => g₀ x + (g₁ x + g₂ x) := by
    funext x
    rcases le_total x x₀ with h | h
    · simp only [hg₀, hg₁, hg₂, min_eq_left h, max_eq_right h]; ring
    · simp only [hg₀, hg₁, hg₂, min_eq_right h, max_eq_left h]; ring
  have z₁ : cfc g₁ (T.stepH ι) y = 0 := hy g₁ hc₁ fun E hE => by
    have h2 : x₁ ≤ min (Real.exp (-E)) x₀ := le_min (Real.exp_le_exp.2 (neg_le_neg hE)) hx01
    simp only [hg₁, hk, max_eq_right h2, sub_self]
  have z₂ : cfc g₂ (T.stepH ι) y = 0 := by
    rw [show y = T.occ y from ho.symm]
    have hcm : T.m / 2 < Fintype.card ι * T.m := by have := mul_le_mul_of_nonneg_right hcard hm.le; linarith
    refine cfc_occ_eq_zero T ι (Real.exp_lt_exp.2 (neg_lt_neg hcm)) hc₂ (fun x hx => ?_) y
    have hx' : x ≤ x₀ := hx
    simp only [hg₂]
    rw [max_eq_right hx', sub_self]
  have b₀ : ∀ x, ‖g₀ x‖ ≤ ε := fun x => by
    have hk1 : x₁ ≤ k x := le_max_left _ _
    have hk2 : k x ≤ x₀ := max_le hx01 (min_le_right _ _)
    have hk0 : 0 < k x := (Real.exp_pos _).trans_le hk1
    have h3 : g₀ x = F (-Real.log (k x)) - 1 := by
      simp only [hg₀, hg, ofEnergy]
      rw [ite_eq_right (not_le.2 hk0)]
    rw [h3, Real.norm_eq_abs]
    refine h1 _ ?_ ?_
    · have := Real.log_le_log hk0 hk2
      rw [hx₀, Real.log_exp] at this; linarith
    · have := Real.log_le_log (Real.exp_pos _) hk1
      rw [Real.log_exp] at this; linarith
  have h3 : cfc g (T.stepH ι) y = cfc g₀ (T.stepH ι) y := by
    conv_lhs => rw [e]
    rw [cfc_add (T.stepH ι) g₀ (fun x => g₁ x + g₂ x) hc₀.continuousOn (hc₁.add hc₂).continuousOn, cfc_add (T.stepH ι) g₁ g₂ hc₁.continuousOn hc₂.continuousOn, _root_.add_apply, _root_.add_apply, z₁, z₂, add_zero, add_zero]
  have h4 : cfc g (T.stepH ι) = funOf F (T.stepH ι) - 1 := by
    rw [hg, cfc_sub (ofEnergy F) (fun _ => 1) (T.stepH ι) (Clus.continuous_ofEnergy ha hF).continuousOn continuous_const.continuousOn, cfc_const_one ℝ (T.stepH ι) hsa]
    rfl
  have h5 : funOf F (T.stepH ι) y - y = cfc g₀ (T.stepH ι) y := by
    rw [← h3, h4]; rfl
  rw [h5]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le hε fun x _ => b₀ x) y

end close

/-! ### The last step and the image -/

section image
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

theorem delta_small (P : CalcParam) : P.δ ≤ 1 / 1000 := by
  have h1 : 0 ≤ P.Y / P.m := div_nonneg (Steps.Y_pos P).le P.m_pos.le
  have h2 : 1 ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
  have h3 := P.δ_small
  have h4 := P.δ_pos
  nlinarith

/-- The last step in every member of a family of clusters. -/
noncomputable def endsF (T : ScalingLimit S) (W : Type) (n : ℕ) : lp (fun _ : W => T.HH (Fin n)) 2 →L[ℂ] lp (fun _ : W => T.HH (Fin n)) 2 := famMap T (I := Idx.pts W n) fun _ => 𝒟.ends T (Fin n)

theorem endsF_apply {W : Type} {n : ℕ} (y : lp (fun _ : W => T.HH (Fin n)) 2) (w : W) : endsF 𝒟 T W n y w = 𝒟.ends T (Fin n) (y w) :=
  famMap_apply (I := Idx.pts W n) zero_le_one (fun _ x => by rw [one_mul]; exact ends_norm_le 𝒟 _ x) y w

theorem endsF_norm {W : Type} {n : ℕ} (y : lp (fun _ : W => T.HH (Fin n)) 2) : ‖endsF 𝒟 T W n y‖ ≤ ‖y‖ := by
  refine fam_norm_le (norm_nonneg _) fun s => (Finset.sum_le_sum fun w _ => ?_).trans (fam_sum_sq_le y s)
  rw [endsF_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (ends_norm_le 𝒟 _ _) 2

/-- What a state of the blocks gives for plain families. -/
theorem pts_approx {W : Type} {n : ℕ} {c L Y q : ℝ} {B : W → Set (Fin n × Plane)} {y : lp (fun _ : W => T.HH (Fin n)) 2} (hc : 0 ≤ c * L ^ (1 / 20 : ℝ)) (h : IsState Em c L Y q (I := Idx.pts W n) B y) :
    ∃ u : lp (fun _ : W => T.HH (Fin n)) 2, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (u w)) ∧ ‖y - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ ‖y‖ ≤ q ∧ ‖u‖ ≤ 2 * q := by
  obtain ⟨u, hu, hyu⟩ : ∃ u : lp (fun _ : W => T.HH (Fin n)) 2, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (u w)) ∧ ‖y - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := state_low Em h
  have hyq : ‖y‖ ≤ q := h.norm
  have hq : 0 ≤ q := (norm_nonneg _).trans hyq
  refine ⟨u, hu, hyu, hyq, ?_⟩
  have h1 : ‖u‖ ≤ ‖y‖ + ‖y - u‖ := by
    have h2 := norm_sub_le y (y - u)
    rwa [sub_sub_cancel] at h2
  have h3 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hc)
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  linarith

/-- Exponentially small numbers are negligible, also with a power as a factor. -/
theorem ev_neglC (c : ℝ) (hc : 0 < c) (N : ℕ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (1 / 50 : ℝ) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(N : ℝ)) := by
  filter_upwards [ev_dom ((N + 1) / c) (1 / 20) 0 le_rfl (by norm_num)] with L h
  have hL := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  refine ⟨hL, ?_⟩
  have h1 : (N + 1) * Real.log L ≤ c * L ^ (1 / 20 : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left h.2 hc.le
    rw [Real.rpow_zero] at h2
    have e : c * ((N + 1) / c * (1 + Real.log L + 1)) = (N + 1) * (1 + Real.log L + 1) := by field_simp
    rw [e] at h2
    refine le_trans ?_ h2
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.rpow_def_of_pos hL0 (1 / 50 : ℝ), Real.rpow_def_of_pos hL0 (-(N : ℝ)), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith

/-- The decay of the densities beyond `L^{2δ}`. -/
theorem cut_num {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) {n n₁ M N : ℕ} (hn : n ≤ n₁) (hM : (N : ℝ) + 5 * n₁ * δ ≤ δ * M) : (L ^ δ / L ^ (2 * δ)) ^ M * (L ^ δ) ^ (5 * n) ≤ L ^ (-(N : ℝ)) := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_sub hL0, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0]
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  have h1 : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
  push_cast
  nlinarith

/-- A little more energy than the cutoff allows. -/
theorem ev_flat (b : ℝ) (hb : 0 < b) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ b + 3 * b * L ^ (-(1 / 100) : ℝ) ≤ 42 / 41 * b ∧ 3 * b * L ^ (-(1 / 100) : ℝ) ≤ 1 ∧ (1 + L ^ (-(1 / 2) : ℝ)) * (gainS L * b) ≤ b + 3 * b * L ^ (-(1 / 100) : ℝ) ∧ gainS L * b ≤ b + 3 * b * L ^ (-(1 / 100) : ℝ) := by
  have h1 : Tendsto (fun L : ℝ => L ^ (-(1 / 100) : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
  have h2 := h1.eventually_le_const (show (0 : ℝ) < min (1 / 123) (1 / (3 * b)) by positivity)
  filter_upwards [h2, eventually_ge_atTop 1] with L h3 hL
  have hL0 : 0 < L := by linarith
  set t := L ^ (-(1 / 100) : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have h4 : t ≤ 1 / 123 := h3.trans (min_le_left _ _)
  have h5 : t ≤ 1 / (3 * b) := h3.trans (min_le_right _ _)
  have h6 : L ^ (-(1 / 2) : ℝ) ≤ t := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have e : gainS L = 1 + t := rfl
  refine ⟨hL, by nlinarith, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h5; linarith
  · rw [e]
    calc (1 + L ^ (-(1 / 2) : ℝ)) * ((1 + t) * b) ≤ (1 + t) * ((1 + t) * b) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos ht0 hb]
  · rw [e]; nlinarith [mul_pos ht0 hb]

set_option maxHeartbeats 1600000 in
/-- **The last step does not change the image of the parts of a state**, up to a negligible vector. -/
theorem blk_ends (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane)
    (F : W → W' → (Fin n → Pt) → ℂ) (A q Y' : ℝ) (B : W → Set (Fin n × Plane)) (u : lp (fun _ : W => T.HH (Fin n)) 2) (y : lp (fun _ : W' => T.HH (Fin n)) 2), n ≤ P.n₀ → IsBlk P K L A z z' F → Y' ≤ 41 / 40 * P.Y →
      IsState Em c L (gainS L * Y') q (I := Idx.pts W n) B u → y = blkOp T z L F u → ‖endsF 𝒟 T W' n y - y‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hY0 := Steps.Y_pos P
  have hδ := P.δ_pos
  have hm0 := P.m_pos
  have hmY := P.Y_large
  set b := 41 / 40 * P.Y with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨Cb, hCb⟩ := blk_apply (T := T) (P := P) K P.n₀
  obtain ⟨ce, Le, hce, hexpo⟩ := expo_state Em hIn hω (21 / 20 * P.Y) P.n₀ P.δ hδ (delta_small P)
  set M : ℕ := ⌈((N : ℝ) + 5 * P.n₀ * P.δ) / P.δ⌉₊ with hM
  have hMδ : (N : ℝ) + 5 * P.n₀ * P.δ ≤ P.δ * M := by
    have h1 : ((N : ℝ) + 5 * P.n₀ * P.δ) / P.δ ≤ M := Nat.le_ceil _
    rw [div_le_iff₀ hδ] at h1
    linarith
  set f : ℕ → ℝ := fun n => hatC (radB P K) K n (M + (5 * n + 1)) * profC (Fin n) (5 * n + 1) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (hatC_nonneg _ _ _ _) (profC_nonneg _)
  set Ct := ∑ n ∈ Finset.range (P.n₀ + 1), f n with hCt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun n _ => hf0 n
  obtain ⟨Cf, hCf0, hCf⟩ := flat_end 𝒟.φ_smooth (show P.m / 2 < b by rw [hb]; linarith) 𝒟.φ_one (100 * (N + 1))
  set Cg := Cf * (3 * b) ^ (100 * (N + 1) + 1) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  set C := 2 * (|Cb| + 2 * Ct) + Cg * (2 * |Cb| + 2 * Ct) with hC
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((ev_neglC c hc N).and (ev_flat b hb0))
  refine ⟨C, max Le L₁, by positivity, fun L hL W W' n z z' F A q Y' B u y hn hF hY hu hy => ?_⟩
  obtain ⟨⟨hL1, hnegl⟩, -, hb1, hb2, hb3, hb4⟩ := hL₁ L ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hexpo := hexpo L ((le_max_left _ _).trans hL)
  have hA := hF.amp
  have hg0 : 0 ≤ gainS L := zero_le_one.trans (gainS_ge hL1)
  obtain ⟨u₀, hu₀, huu, hun, hu₀n⟩ := pts_approx Em (by positivity) hu
  have hq : 0 ≤ q := (norm_nonneg _).trans hun
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  set X := L ^ (1 / 50 : ℝ) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hL1 (by norm_num)
  -- the norm of the block
  let Op : lp (fun _ : W => T.HH (Fin n)) 2 →L[ℂ] lp (fun _ : W' => T.HH (Fin n)) 2 := blkOp T z L F
  have hOp : ∀ x, ‖Op x‖ ≤ |Cb| * A * X * ‖x‖ := fun x => by
    have h1 := (hCb L hL1 W W' n z z' F A hn hF).1
    refine ContinuousLinearMap.le_of_opNorm_le _ (h1.trans ?_) x
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (Real.rpow_le_rpow_of_exponent_le hL1 (growth_le P)) (by positivity) (by positivity)
  -- the cut integral
  set r := L ^ (2 * P.δ) with hr
  have hr0 : 0 < r := by positivity
  set U : W → Mots (Fin n) (T.HH (Fin n)) := fun w => motT T n L (z w) with hU
  set x : lp (fun _ : W' => T.HH (Fin n)) 2 := cutS r U F u₀ with hx
  have hx1 : ‖Op u₀ - x‖ ≤ Ct * A * (2 * q) * L ^ (-(N : ℝ)) := by
    have h1 : Op u₀ = Blk.opS U F u₀ := hF.mat.blkOp_eq T L u₀
    rw [h1]
    refine (opS_sub_cutS hF.mat U hr0 M u₀).trans ?_
    have h2 : f n ≤ Ct := Finset.single_le_sum (fun n _ => hf0 n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    have h3 := cut_num hL1 hδ hn hMδ
    calc _ = f n * A * ((L ^ P.δ / r) ^ M * (L ^ P.δ) ^ (5 * n)) * ‖u₀‖ := by rw [hf]; ring
      _ ≤ Ct * A * L ^ (-(N : ℝ)) * (2 * q) := by have := hf0 n; gcongr
      _ = _ := by ring
  -- the energies of the cut integral
  set E₁ := (1 + L ^ (-(1 / 2) : ℝ)) * (gainS L * b) with hE₁
  have hmove : ∀ a : Fin n → Par, ‖a‖ ≤ r → ∀ w, T.Occupied ((U w).G a (u₀ w)) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic E₁) ((U w).G a (u₀ w)) := fun a ha w => by
    have h1 := hexpo (Fin n) ∅ (z w) a (u₀ w) _ (gainS L * b) (by rw [Fintype.card_fin]; exact hn) (fun i => (norm_le_pi_norm a i).trans ha) (Set.empty_subset _) (hu₀ w).1
      (hb4.trans (hb1.trans (by rw [hb]; linarith))) (energiesIn_mono (Set.Iic_subset_Iic.2 (mul_le_mul_of_nonneg_left hY hg0)) (hu₀ w).2) le_rfl
    exact ⟨h1.1, h1.2.1⟩
  have hxo : ∀ w', T.Occupied (x w') := fun w' => by
    have h1 := diag_cutS_zero hF.mat U r (ContinuousLinearMap.id ℂ _ - T.occ) u₀ (fun a ha w => sub_eq_zero.2 (hmove a ha w).1.symm) w'
    exact (sub_eq_zero.1 h1).symm
  have hxE : ∀ w', EnergiesIn (T.stepH (Fin n)) (Set.Iic E₁) (x w') := fun w' g hg h0 =>
    diag_cutS_zero hF.mat U r (cfc g (T.stepH (Fin n))) u₀ (fun a ha w => (hmove a ha w).2 g hg h0) w'
  -- the cutoff is flat
  set ε := Cg * L ^ (-((N : ℝ) + 1)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hφ : ∀ E, T.m / 2 ≤ E → E ≤ E₁ → |𝒟.φ E - 1| ≤ ε := fun E h1 h2 => by
    rcases le_total E b with h3 | h3
    · rw [𝒟.φ_one E (by rw [hm]; exact h1) h3, sub_self, abs_zero]; exact hε0
    · have h4 : E - b ≤ 3 * b * L ^ (-(1 / 100) : ℝ) := by linarith
      refine (hCf E h3 (by linarith)).trans ?_
      calc Cf * (E - b) ^ (100 * (N + 1) + 1) ≤ Cf * (3 * b * L ^ (-(1 / 100) : ℝ)) ^ (100 * (N + 1) + 1) := by
            have : 0 ≤ E - b := by linarith
            gcongr
        _ = Cg * L ^ (-(1 / 100) * ((100 * (N + 1) + 1 : ℕ) : ℝ)) := by rw [mul_pow, ← Real.rpow_mul_natCast hL0.le]; rw [hCg]; ring
        _ ≤ ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)) hCg0
  have hxw : ∀ w', ‖𝒟.ends T (Fin n) (x w') - x w'‖ ≤ ε * ‖x w'‖ := fun w' => by
    obtain ⟨Λ, hΛ⟩ := 𝒟.φ_gevrey
    unfold OpData.ends ScalingLimit.ecut
    rw [ContinuousLinearMap.comp_apply, show T.occ (x w') = x w' from hxo w']
    split_ifs with h
    · rw [ContinuousLinearMap.id_apply, sub_self, norm_zero]; positivity
    · have hne : Nonempty (Fin n) := not_isEmpty_iff.1 h
      exact funOf_close (by positivity) hΛ hε0 hφ (hxo w') (hxE w')
  have hxs : ‖endsF 𝒟 T W' n x - x‖ ≤ ε * ‖x‖ := by
    refine fam_norm_le (by positivity) fun s => ?_
    calc ∑ w ∈ s, ‖(endsF 𝒟 T W' n x - x) w‖ ^ 2 ≤ ∑ w ∈ s, ε ^ 2 * ‖x w‖ ^ 2 := Finset.sum_le_sum fun w _ => by
          rw [lp.coeFn_sub, Pi.sub_apply, endsF_apply, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hxw w) 2
      _ = ε ^ 2 * ∑ w ∈ s, ‖x w‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ε ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (fam_sum_sq_le x s) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  -- together
  have hyx : ‖y - x‖ ≤ (|Cb| + 2 * Ct) * A * q * L ^ (-(N : ℝ)) := by
    have h1 : y - x = Op (u - u₀) + (Op u₀ - x) := by
      have h2 : y = Op u := hy
      rw [h2, map_sub]; abel
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add (hOp _) hx1).trans ?_)
    calc _ ≤ |Cb| * A * X * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) + Ct * A * (2 * q) * L ^ (-(N : ℝ)) := by gcongr
      _ = |Cb| * A * q * (X * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) + Ct * A * (2 * q) * L ^ (-(N : ℝ)) := by ring
      _ ≤ |Cb| * A * q * L ^ (-(N : ℝ)) + Ct * A * (2 * q) * L ^ (-(N : ℝ)) := by gcongr
      _ = _ := by ring
  have hLN1 : L ^ (-(N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.2 (Nat.cast_nonneg _))
  have hxn : ‖x‖ ≤ (2 * |Cb| + 2 * Ct) * A * q * X := by
    have h1 : x = Op u₀ - (Op u₀ - x) := by abel
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add (hOp _) hx1).trans ?_)
    calc _ ≤ |Cb| * A * X * (2 * q) + Ct * A * (2 * q) * X := by
          have := hLN1.trans hX1
          gcongr
      _ = _ := by ring
  have hεX : L ^ (-((N : ℝ) + 1)) * X ≤ L ^ (-(N : ℝ)) := by
    rw [hX, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have e : endsF 𝒟 T W' n y - y = endsF 𝒟 T W' n (y - x) - (y - x) + (endsF 𝒟 T W' n x - x) := by rw [map_sub]; abel
  rw [e]
  have h1 := (norm_sub_le (endsF 𝒟 T W' n (y - x)) (y - x)).trans (add_le_add (endsF_norm 𝒟 (y - x)) le_rfl)
  calc _ ≤ (‖y - x‖ + ‖y - x‖) + ε * ‖x‖ := (norm_add_le _ _).trans (add_le_add h1 hxs)
    _ ≤ ((|Cb| + 2 * Ct) * A * q * L ^ (-(N : ℝ)) + (|Cb| + 2 * Ct) * A * q * L ^ (-(N : ℝ))) + ε * ((2 * |Cb| + 2 * Ct) * A * q * X) := by gcongr
    _ = 2 * (|Cb| + 2 * Ct) * A * q * L ^ (-(N : ℝ)) + Cg * (2 * |Cb| + 2 * Ct) * A * q * (L ^ (-((N : ℝ) + 1)) * X) := by rw [hε]; ring
    _ ≤ 2 * (|Cb| + 2 * Ct) * A * q * L ^ (-(N : ℝ)) + Cg * (2 * |Cb| + 2 * Ct) * A * q * L ^ (-(N : ℝ)) := by gcongr
    _ = _ := by rw [hC]; ring

end image

end IsingCompleteness.StepsComp
