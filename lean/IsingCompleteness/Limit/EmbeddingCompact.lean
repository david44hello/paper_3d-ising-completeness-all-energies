-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingKernel
public import IsingCompleteness.Limit.EmbeddingBoxes
public import IsingCompleteness.Limit.EmbeddingGeo

/-!
# Localized states: compactness and the approximation by functionals
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section compact
variable {S : ScalingSequence} {ι : Type} [Fintype ι]

/-- A probability that is positive everywhere has a positive mean, uniformly in the scale. -/
theorem prob_lower {r : ℕ} {v : Fin r → NNReal} (hv : ∀ l, 0 < v l) {A : Set (Fin r → ℝ)} (hA : MeasurableSet A) (hpos : ∀ y, 0 < gp v A y) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (e : Fin r → ι) (Y : Fin r → Spins → ℝ), (∀ l, Nice (Y l)) → (∀ l, ∫ σ, Y l σ ^ 2 ∂(S.μ k) ≤ M) →
      c ≤ ∫ σ, gp v A (fun l => Y l (σ (e l))) ∂(S.lawN ι k) := by
  set ρ := Real.sqrt (2 * (r * M + 1)) with hρ
  have hρ2 : ρ ^ 2 = 2 * (r * M + 1) := Real.sq_sqrt (by positivity)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨y₀, -, hmin⟩ := (isCompact_closedBall (0 : Fin r → ℝ) ρ).exists_isMinOn ⟨0, Metric.mem_closedBall_self hρ0.le⟩ (gp_continuous v hv hA).continuousOn
  set c := gp v A y₀ with hc
  have hc0 : 0 < c := hpos y₀
  refine ⟨c / 2, half_pos hc0, fun k e Y hY hYM => ?_⟩
  have hYm : Measurable fun σ : ι → Spins => fun l => Y l (σ (e l)) := measurable_pi_iff.2 fun l => (hY l).1.comp (measurable_pi_apply (e l))
  have hgi : Integrable (fun σ : ι → Spins => gp v A fun l => Y l (σ (e l))) (S.lawN ι k) :=
    Integrable.of_bound ((gp_continuous v hv hA).measurable.comp hYm).aestronglyMeasurable 1 (Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gp_nonneg _ _ _)]; exact gp_le_one _ _ _)
  have h0 : Nice fun _ : Spins => (0 : ℝ) := ⟨measurable_const, 0, fun _ => by simp⟩
  have hpt : ∀ y : Fin r → ℝ, max 0 (c - gp v A y) ≤ c / ρ ^ 2 * ∑ l, y l ^ 2 := by
    intro y
    have hs : 0 ≤ ∑ l, y l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
    by_cases hy : ‖y‖ ≤ ρ
    · have h1 : c ≤ gp v A y := hmin (mem_closedBall_zero_iff.2 hy)
      rw [max_eq_left (by linarith)]
      positivity
    · obtain ⟨l, hl⟩ : ∃ l, ρ < |y l| := by
        by_contra h
        push Not at h
        exact hy ((pi_norm_le_iff_of_nonneg hρ0.le).2 fun l => by rw [Real.norm_eq_abs]; exact h l)
      have h1 : ρ ^ 2 ≤ ∑ l, y l ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun l => y l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l))
        rw [← sq_abs (y l)]
        exact pow_le_pow_left₀ hρ0.le hl.le 2
      have h2 : c ≤ c / ρ ^ 2 * ∑ l, y l ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 hc0.le
      exact max_le (hc0.le.trans h2) (by linarith [gp_nonneg v A y])
  have h1 := integral_sum_sq (S := S) (k := k) (ε := 0) (B := 0) (δ := 0) (Z := fun _ _ => 0) e (X := fun σ => max 0 (c - gp v A fun l => Y l (σ (e l))))
    (fun σ => le_max_left _ _) hY (fun _ => h0) (A := c / ρ ^ 2) (by positivity) le_rfl (fun σ => by simpa using hpt fun l => Y l (σ (e l))) hYM (fun l => by simp)
  have hXi : Integrable (fun σ : ι → Spins => max 0 (c - gp v A fun l => Y l (σ (e l)))) (S.lawN ι k) := (integrable_zero _ _ _).sup ((integrable_const c).sub hgi)
  have h2 : c - ∫ σ, gp v A (fun l => Y l (σ (e l))) ∂(S.lawN ι k) ≤ ∫ σ : ι → Spins, max 0 (c - gp v A fun l => Y l (σ (e l))) ∂(S.lawN ι k) := by
    have h3 := integral_sub (integrable_const c) hgi
    rw [integral_const, probReal_univ, one_smul] at h3
    rw [← h3]
    exact integral_mono ((integrable_const c).sub hgi) hXi fun σ => le_max_right _ _
  have h4 : c / ρ ^ 2 * (r * M) ≤ c / 2 := by
    rw [hρ2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    have : 0 ≤ (r : ℝ) * M := by positivity
    nlinarith
  linarith

/-- The arguments of the readings. -/
noncomputable def readY (S : ScalingSequence) (W : ReadingsN ι) (k : ℕ) (σ : ι → Spins) (l : Fin W.r) : ℝ := stepIntegral S k (W.lo l) (W.hi l) (σ (W.c l))

theorem readY_moment (W : ReadingsN ι) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, 1 ≤ S.R k → ∀ l, Nice (stepIntegral S k (W.lo l) (W.hi l)) ∧
    ∫ σ, stepIntegral S k (W.lo l) (W.hi l) σ ^ 2 ∂(S.μ k) ≤ M := by
  choose M hM0 hM using fun l => step_moment (S := S) (W.lo l) (W.hi l)
  exact ⟨∑ l, M l, Finset.sum_nonneg fun l _ => hM0 l, fun k hR l => ⟨(hM l k hR).1, (hM l k hR).2.trans
    (Finset.single_le_sum (f := M) (fun l _ => hM0 l) (Finset.mem_univ l))⟩⟩

theorem readY_measurable (W : ReadingsN ι) {k : ℕ} (hR : 1 ≤ S.R k) : Measurable (readY S W k) := by
  obtain ⟨M, -, hM⟩ := readY_moment (S := S) W
  exact measurable_pi_iff.2 fun l => (hM k hR l).1.1.comp (measurable_pi_apply (W.c l))

theorem probFam (W : ReadingsN ι) {k : ℕ} (hR : 1 ≤ S.R k) : ProbFam S ι fun x σ => W.prob id S k x σ where
  meas x := (gp_continuous W.var W.var_pos (W.measurable (measurableSet_singleton x))).measurable.comp (readY_measurable W hR)
  nonneg x σ := gp_nonneg _ _ _
  sum_one σ := gp_sum W.var W.measurable (readY S W k σ)

variable (T : ScalingLimit S)

include T in
theorem ceil_tendsto' {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun k => (⌈t * S.R k⌉₊ : ℝ) / S.R k) atTop (nhds t) :=
  (tendsto_nat_ceil_mul_div_atTop ht).comp (tendsto_natCast_atTop_atTop.comp T.R_tendsto)

include T in
/-- **The readings around the region `B` at the time `s`.** -/
theorem readings_exist (hScr : ScreeningInputs S) (s : ℝ) (hs : 0 < s) (B : Set (ι × Plane)) (hB : Bornology.IsBounded (Prod.snd '' B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ReadingsN ι, (∀ l, ∃ O : Set Vec3, IsOpen O ∧ box (W.lo l) (W.hi l) ⊆ O ∧
        ∀ x ∈ O, (W.c l, (x.1, x.2.1)) ∈ nbhd (min s 1 / 4) B ∧ x.2.2 ∈ Set.Ioo (s / 2) (3 * s / 2)) ∧
      ∀ᶠ k in atTop, ∀ f : S.L2 ι k, ‖S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B f) -
        S.EB k Set.univ (vec S k (stepF S k (fun x σ => W.prob id S k x σ) (S.compL2 k (shiftTime fun _ => ⌈s * S.R k⌉₊) (S.EB k B f))))‖ ≤ 4 * ε * ‖f‖ := by
  obtain ⟨G, O, ρ, hρ, hO, hsub, hNn, hreg⟩ := exists_geometry s hs B hB
  obtain ⟨W, k₀, hWC, hW⟩ := lem_readingsN hScr G id G (fun j => by simp) (fun i i' h h' => absurd h' h) ε hε
  refine ⟨W, fun l => ⟨O (W.c l), hO _, (hWC l).trans (Set.subset_union_right.trans (hsub _)), hreg _⟩, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, T.R_tendsto.eventually_ge_atTop 1, (Metric.tendsto_nhds.1 (ceil_tendsto' T hs.le) ρ hρ)] with k hk hR hd f
  refine kernel_close (probFam W hR) _ B (sitesN S k G.Nn) (sitesN S k fun i => (G.body i ∪ G.Cc i)ᶜ) (fun z hz => ?_) (fun z hz => ?_) hε.le (fun u v hu hv hui hvi => ?_) f
  · obtain ⟨h0, hzB⟩ := hz
    have h1 := hNn z.1 _ hzB ((⌈s * S.R k⌉₊ : ℝ) / S.R k) (by rw [← Real.dist_eq]; exact hd.le)
    change ((z.2.1 : ℝ) / S.R k, (z.2.2.1 : ℝ) / S.R k, ((z.2.2.2 + (⌈s * S.R k⌉₊ : ℤ) : ℤ) : ℝ) / S.R k) ∈ G.Nn z.1
    rw [h0, zero_add, Int.cast_natCast]
    exact h1
  · intro hin
    have h1 := (hreg z.1 _ (hsub z.1 hin)).2.1
    have h2 : z.2.2.2 = 0 := hz.1
    simp only [h2] at h1
    norm_num at h1
    linarith
  · exact (hW k hk).1 u v hu hv hui hvi

theorem opBdd_ceil (s : ℝ) : Ultra.OpBdd fun k => S.heatN (ι := ι) k fun _ => ⌈s * S.R k⌉₊ := opBdd_heat fun k _ => ⌈s * S.R k⌉₊

include T in
/-- The operator `e^{-sH} E_B` is compact. -/
theorem heat_EB_compact (hScr : ScreeningInputs S) {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop) (s : ℝ) (hs : 0 < s) (B : Set (ι × Plane))
    (hB : Bornology.IsBounded (Prod.snd '' B)) : IsCompactOperator ((S.Kheat ω fun _ : ι => s).comp (S.KE ω B)) := by
  have e : (S.Kheat ω fun _ : ι => s).comp (S.KE ω B) = Ultra.map ω fun k => (S.heatN k fun _ : ι => ⌈s * S.R k⌉₊).comp (S.EB k B) :=
    Ultra.map_comp _ _ (opBdd_ceil s) (opBdd_EB B)
  rw [e]
  refine Ultra.compact_of_finiteRank _ ((opBdd_ceil s).comp (opBdd_EB B)) fun ε hε => ?_
  obtain ⟨W, -, hW⟩ := readings_exist T hScr s hs B hB (ε := ε / 4) (by positivity)
  refine ⟨W.q, hω ?_⟩
  filter_upwards [hW, T.R_tendsto.eventually_ge_atTop 1] with k hk hR
  refine ⟨finOp S k (fun x σ => W.prob id S k x σ) (fun _ => ⌈s * S.R k⌉₊) B, ContinuousLinearMap.opNorm_le_bound _ hε.le fun f => ?_, finOp_rank _ _⟩
  rw [_root_.sub_apply, finOp_apply (probFam W hR)]
  refine (hk f).trans_eq ?_
  ring

theorem ultra_heat {ω : Ultrafilter ℕ} (s : ℝ) (B : Set (ι × Plane)) (x : ∀ k, S.L2 ι k) (hx : Ultra.Bdd x) :
    S.Kheat ω (fun _ => s) (S.KE ω B (Ultra.mk ω x)) = Ultra.mk ω (fun k => S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k))) ∧
      Ultra.Bdd fun k => S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k)) := by
  refine ⟨?_, (opBdd_ceil s).apply ((opBdd_EB B).apply hx)⟩
  rw [ScalingSequence.KE, Ultra.map_mk _ (opBdd_EB B) x hx, ScalingSequence.Kheat, Ultra.map_mk _ (opBdd_ceil s) _ ((opBdd_EB B).apply hx)]

include T in
/-- **Localized states are close to functionals** over the neighborhood of the region, with the bound of the second moment. -/
theorem local_approx (hScr : ScreeningInputs S) {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop) (s : ℝ) (hs : 0 < s) (B : Set (ι × Plane))
    (hB : Bornology.IsBounded (Prod.snd '' B)) (f : S.KK ω ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : CopyFunctional ι, (A.Over (nbhd (min s 1 / 4) B) (Set.Ioo (s / 2) (3 * s / 2)) ∧ A.MomentLE S (‖f‖ ^ 2)) ∧
      ‖Ultra.mk ω (A.rowVec S) - S.Kheat ω (fun _ => s) (S.KE ω B f)‖ ≤ ε := by
  classical
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  obtain ⟨Cx, hCx⟩ := hx
  have hx : Ultra.Bdd x := ⟨Cx, hCx⟩
  set nf := ‖Ultra.mk ω x‖ with hnf
  have hnf0 : 0 ≤ nf := norm_nonneg _
  by_cases hz : nf = 0
  · -- the zero vector
    have hf0 : Ultra.mk ω x = 0 := norm_eq_zero.1 hz
    let A : CopyFunctional ι := ⟨0, fun l => l.elim0, fun l => l.elim0, fun _ => 0, fun l => l.elim0, continuous_const, 0, fun _ => by simp⟩
    refine ⟨A, ⟨fun l => l.elim0, Eventually.of_forall fun k => ?_⟩, ?_⟩
    · have : ∀ σ, A.onLattice S k σ = 0 := fun σ => rfl
      simp only [this, norm_zero]
      simpa using sq_nonneg nf
    · have h1 : ‖Ultra.mk ω (A.rowVec S)‖ ≤ 0 := le_of_tendsto (Ultra.norm_mk _ (rowVec_bdd A)) (Eventually.of_forall fun k => by
        rw [rowVec_eq]; exact (norm_EB_apply _ _).trans (norm_vec_le fun σ => by simp [A, CopyFunctional.onLattice]))
      rw [hf0, _root_.map_zero, _root_.map_zero, sub_zero]
      exact h1.trans hε.le
  have hnfp : 0 < nf := lt_of_le_of_ne hnf0 (Ne.symm hz)
  set ε₁ := ε / 6 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set ε₀ := ε / (8 * (nf + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  obtain ⟨W, hWO, hWk⟩ := readings_exist T hScr s hs B hB hε₀0
  choose O hO hbO hreg using hWO
  obtain ⟨M₀, hM₀, hM⟩ := readY_moment (S := S) W
  let P : ∀ k, Fin W.q → (ι → Spins) → ℝ := fun k j σ => W.prob id S k j σ
  let hh : ∀ k, S.L2 ι k := fun k => S.compL2 k (shiftTime fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k))
  have hhx : ∀ k, ‖hh k‖ ≤ ‖x k‖ := fun k => (norm_shift _ _).trans (norm_EB_apply _ _)
  let c : ∀ _ : ℕ, Fin W.q → ℂ := fun k j => cval S k (P k) (hh k) j
  have hPn : ∀ k j, ‖vec S k fun σ => (P k j σ : ℂ)‖ ≤ 1 := fun k j => norm_vec_le fun σ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P k j σ from gp_nonneg _ _ _)]; exact gp_le_one _ _ _
  -- the coefficients are bounded and converge
  have hcb : ∀ j, ∃ Mj : ℝ, ∀ᶠ k in atTop, ‖c k j‖ ≤ Mj := by
    intro j
    have hAj := W.measurable (measurableSet_singleton j)
    rcases gp_zero_or_pos W.var W.var_pos hAj with h0 | hpos
    · refine ⟨0, Eventually.of_forall fun k => ?_⟩
      have h1 : ∀ σ, P k j σ = 0 := fun σ => h0 _
      have : c k j = 0 := by simp only [c, cval, h1, integral_zero, Complex.ofReal_zero, inv_zero, zero_mul]
      rw [this, norm_zero]
    · obtain ⟨c₀, hc₀, hlow⟩ := prob_lower (S := S) (ι := ι) W.var_pos hAj hpos hM₀
      refine ⟨c₀⁻¹ * (1 * Cx), ?_⟩
      filter_upwards [T.R_tendsto.eventually_ge_atTop 1] with k hR
      have h1 := hlow k W.c (fun l => stepIntegral S k (W.lo l) (W.hi l)) (fun l => (hM k hR l).1) fun l => (hM k hR l).2
      change c₀ ≤ ∫ σ, P k j σ ∂(S.lawN ι k) at h1
      have h2 : ‖((∫ σ, P k j σ ∂(S.lawN ι k) : ℝ) : ℂ)⁻¹‖ ≤ c₀⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc₀.trans_le h1)]
        exact inv_anti₀ hc₀ h1
      have h3 : ‖⟪vec S k fun σ => (P k j σ : ℂ), hh k⟫_ℂ‖ ≤ 1 * Cx :=
        (norm_inner_le_norm _ _).trans (mul_le_mul (hPn k j) ((hhx k).trans (hCx k)) (norm_nonneg _) zero_le_one)
      change ‖_ * _‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul h2 h3 (norm_nonneg _) (inv_nonneg.2 hc₀.le)
  have hcl : ∀ j, ∃ cl : ℂ, Tendsto (fun k => c k j) ω (nhds cl) := by
    intro j
    obtain ⟨Mj, hMj⟩ := hcb j
    let c' : ℕ → ℂ := fun k => if ‖c k j‖ ≤ Mj then c k j else 0
    have hb : ∃ C : ℝ, ∀ k, ‖c' k‖ ≤ C := ⟨max Mj 0, fun k => by
      by_cases h : ‖c k j‖ ≤ Mj
      · simp only [c', h, if_true]; exact h.trans (le_max_left _ _)
      · simp only [c', h, if_false, norm_zero]; exact le_max_right _ _⟩
    refine ⟨_, (UltraCore.tendsto_limUnder_of_bdd ω c' hb).congr' ?_⟩
    filter_upwards [hω hMj] with k hk
    simp only [c', hk, if_true]
  choose cl hcl using hcl
  -- the function of the readings with the limits of the coefficients
  let F₀ : (Fin W.r → ℝ) → ℂ := fun y => ∑ j, cl j * (gp W.var (W.bin ⁻¹' {j}) y : ℂ)
  have hF₀c : Continuous F₀ := continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp
    (gp_continuous W.var W.var_pos (W.measurable (measurableSet_singleton j))))
  have hF₀b : ∀ y, ‖F₀ y‖ ≤ ∑ j, ‖cl j‖ := fun y => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gp_nonneg _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (gp_le_one _ _ _))
  obtain ⟨δ, hδ, hclose⟩ := close_ms (S := S) (ι := ι) hF₀c hF₀b (ε := ε₁ ^ 2) (by positivity) M₀
  choose fl hfl hflO hflδ using fun l => step_smooth (S := S) T.R_tendsto (W.lo l) (W.hi l) (hO l) (hbO l) hδ
  have hpt : ∀ l, IsPosTest (fl l) := fun l => ⟨hfl l, fun y hy => by
    have h1 := (hreg l y (hflO l hy)).2.1
    change 0 < y.2.2
    linarith⟩
  set θ : ℝ := nf / (nf + 2 * ε₁) with hθ
  have hden : 0 < nf + 2 * ε₁ := by positivity
  have hθ0 : 0 < θ := div_pos hnfp hden
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hden]; linarith
  let A₀ : CopyFunctional ι := ⟨W.r, W.c, fl, F₀, hpt, hF₀c, _, hF₀b⟩
  let A : CopyFunctional ι := ⟨W.r, W.c, fl, fun y => (θ : ℂ) * F₀ y, hpt, continuous_const.mul hF₀c, θ * ∑ j, ‖cl j‖, fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ0]; exact mul_le_mul_of_nonneg_left (hF₀b y) hθ0.le⟩
  let sc : ℕ → ℝ := fun k => ∑ j, ‖c k j - cl j‖
  have hsc : Tendsto sc ω (nhds 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Fin W.q)) fun j _ => tendsto_iff_norm_sub_tendsto_zero.1 (hcl j)
    simpa using this
  have hxn : Tendsto (fun k => ‖x k‖) ω (nhds nf) := Ultra.norm_mk x hx
  -- the estimates at one scale
  have hest : ∀ᶠ k in atTop, ‖vec S k (A₀.onLattice S k)‖ ≤ ‖x k‖ + sc k + ε₁ ∧
      ‖A₀.rowVec S k - S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k))‖ ≤ 4 * ε₀ * ‖x k‖ + sc k + ε₁ := by
    filter_upwards [hWk, T.R_tendsto.eventually_ge_atTop 1, eventually_all.2 hflδ] with k hk hR hsm
    have hp : ProbFam S ι (P k) := probFam W hR
    set Z : (ι → Spins) → ℂ := stepF S k (P k) (hh k) with hZ
    set V : (ι → Spins) → ℂ := fun σ => F₀ (readY S W k σ) with hV
    have hZm : MemLp Z 2 (S.lawN ι k) := stepF_memLp hp _
    have hVm : MemLp V 2 (S.lawN ι k) := memLp_of_bdd (hF₀c.measurable.comp (readY_measurable W hR)) ⟨_, fun σ => hF₀b _⟩
    have hXm : MemLp (A₀.onLattice S k) 2 (S.lawN ι k) := onLattice_memLp A₀ hR
    have e1 : ‖vec S k Z - vec S k V‖ ≤ sc k := by
      rw [vec_sub hZm hVm]
      refine norm_vec_le fun σ => ?_
      have : Z σ - V σ = ∑ j, (c k j - cl j) * (P k j σ : ℂ) := by
        change ∑ j, c k j * (P k j σ : ℂ) - ∑ j, cl j * (P k j σ : ℂ) = _
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg j σ)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hp.le_one j σ)
    have e2 : ‖vec S k V - vec S k (A₀.onLattice S k)‖ ≤ ε₁ := by
      rw [vec_sub hVm hXm]
      have hVX : MemLp (fun σ => V σ - A₀.onLattice S k σ) 2 (S.lawN ι k) := hVm.sub hXm
      have h1 := hclose k W.c (fun l => stepIntegral S k (W.lo l) (W.hi l)) (fun l => S.field k (fl l)) (fun l => (hM k hR l).1) (fun l => nice_field (hpt l) hR)
        (fun l => (hM k hR l).2) hsm
      have h2 : ‖vec S k fun σ => V σ - A₀.onLattice S k σ‖ ^ 2 ≤ ε₁ ^ 2 := by rw [norm_vec_sq hVX]; exact h1
      exact le_of_abs_le (abs_le_of_sq_le_sq h2 hε₁0.le)
    have e3 : ‖vec S k Z‖ ≤ ‖x k‖ := (norm_stepF_le hp _).trans (hhx k)
    constructor
    · have a1 : vec S k (A₀.onLattice S k) = vec S k Z - (vec S k Z - vec S k V) - (vec S k V - vec S k (A₀.onLattice S k)) := by abel
      rw [a1]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add e3 e1)) e2)
    · have a1 : A₀.rowVec S k - S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k)) =
          (S.EB k Set.univ (vec S k Z) - S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k))) - S.EB k Set.univ (vec S k Z - vec S k V) -
            S.EB k Set.univ (vec S k V - vec S k (A₀.onLattice S k)) := by
        rw [rowVec_eq, _root_.map_sub, _root_.map_sub]; abel
      rw [a1]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ((norm_EB_apply _ _).trans e1))) ((norm_EB_apply _ _).trans e2))
      rw [norm_sub_rev]
      exact hk (x k)
  have hAX : ∀ k σ, A.onLattice S k σ = (θ : ℂ) * A₀.onLattice S k σ := fun k σ => rfl
  refine ⟨A, ⟨fun l y hy => ?_, ?_⟩, ?_⟩
  · exact hreg l y (hflO l hy)
  · -- the second moment
    let N : CopyFunctional ι := ⟨W.r, W.c, fl, fun y => ((‖(θ : ℂ) * F₀ y‖ ^ 2 : ℝ) : ℂ), hpt, by fun_prop, (θ * ∑ j, ‖cl j‖) ^ 2, fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ0]; exact mul_le_mul_of_nonneg_left (hF₀b y) hθ0.le⟩
    obtain ⟨L, hL⟩ := mean_copy_tendsto T N
    have h1 : ∀ k, ∫ σ, N.onLattice S k σ ∂(S.lawN ι k) = ((∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) : ℝ) : ℂ) := fun k => integral_complex_ofReal
    simp only [h1] at hL
    have h2 : Tendsto (fun k => ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k)) atTop (nhds L.re) := (Complex.continuous_re.tendsto L).comp hL
    have h3 : L.re ≤ (θ * (nf + 0 + ε₁)) ^ 2 := by
      refine le_of_tendsto_of_tendsto (h2.mono_left hω) ((((hxn.add hsc).add_const ε₁).const_mul θ).pow 2) (hω ?_)
      filter_upwards [hest, T.R_tendsto.eventually_ge_atTop 1] with k hk hR
      have hXm : MemLp (A₀.onLattice S k) 2 (S.lawN ι k) := onLattice_memLp A₀ hR
      have a1 : ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) = (θ * ‖vec S k (A₀.onLattice S k)‖) ^ 2 := by
        rw [mul_pow, norm_vec_sq hXm, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        simp only [hAX]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ0, mul_pow]
      rw [a1]
      exact pow_le_pow_left₀ (mul_nonneg hθ0.le (norm_nonneg _)) (mul_le_mul_of_nonneg_left hk.1 hθ0.le) 2
    have h4 : (θ * (nf + 0 + ε₁)) ^ 2 < nf ^ 2 := by
      refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
      rw [add_zero, hθ, div_mul_eq_mul_div, div_lt_iff₀ hden]
      exact mul_lt_mul_of_pos_left (by linarith) hnfp
    exact (h2.eventually_lt_const (h3.trans_lt h4)).mono fun k hk => hk.le
  · -- the distance
    obtain ⟨he, heb⟩ := ultra_heat (S := S) (ω := ω) s B x hx
    rw [he, ← Ultra.mk_sub _ _ (rowVec_bdd A) heb]
    have h1 : Tendsto (fun k => (1 - θ) * (‖x k‖ + sc k + ε₁) + (4 * ε₀ * ‖x k‖ + sc k + ε₁)) ω (nhds ((1 - θ) * (nf + 0 + ε₁) + (4 * ε₀ * nf + 0 + ε₁))) :=
      (((hxn.add hsc).add_const ε₁).const_mul (1 - θ)).add (((hxn.const_mul (4 * ε₀)).add hsc).add_const ε₁)
    have h2 : ‖Ultra.mk ω fun k => A.rowVec S k - S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k))‖ ≤ (1 - θ) * (nf + 0 + ε₁) + (4 * ε₀ * nf + 0 + ε₁) := by
      refine le_of_tendsto_of_tendsto (Ultra.norm_mk _ ((rowVec_bdd A).sub heb)) h1 (hω ?_)
      filter_upwards [hest, T.R_tendsto.eventually_ge_atTop 1] with k hk hR
      have hXm : MemLp (A₀.onLattice S k) 2 (S.lawN ι k) := onLattice_memLp A₀ hR
      have a1 : A.rowVec S k = (θ : ℂ) • A₀.rowVec S k := by
        rw [rowVec_eq, rowVec_eq, ← _root_.map_smul, vec_smul _ hXm]
        rfl
      have a2 : A.rowVec S k - S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k)) =
          (A₀.rowVec S k - S.heatN k (fun _ => ⌈s * S.R k⌉₊) (S.EB k B (x k))) - ((1 - θ : ℝ) : ℂ) • A₀.rowVec S k := by
        rw [a1]; push_cast; rw [sub_smul, one_smul]; abel
      rw [a2, add_comm]
      refine (norm_sub_le _ _).trans (add_le_add hk.2 ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hk.1) (by linarith)
      rw [rowVec_eq]; exact norm_EB_apply _ _
    refine h2.trans ?_
    have h3 : (1 - θ) * (nf + 0 + ε₁) ≤ 2 * ε₁ := by
      have : 1 - θ = 2 * ε₁ / (nf + 2 * ε₁) := by rw [hθ]; field_simp; ring
      rw [this, add_zero, div_mul_eq_mul_div, div_le_iff₀ hden]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 4 * ε₀ * nf ≤ ε / 2 := by
      rw [hε₀, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [hε₁] at h3 ⊢
    linarith

end compact

end IsingCompleteness.Emb
