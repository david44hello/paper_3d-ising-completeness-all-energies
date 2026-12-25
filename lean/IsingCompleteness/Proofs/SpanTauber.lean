-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Defs.Theory
public import IsingCompleteness.Proofs.SpanAverage

/-!
# A functional that kills translates with enough Fourier support vanishes
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators Topology SchwartzMap ContDiff FourierTransform InnerProductSpace ComplexConjugate
open MeasureTheory Filter

section euclidean
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

lemma integrable_schwartz_weight (h : 𝓢(W, ℂ)) (N : ℕ) : Integrable fun u => ‖h u‖ * (1 + ‖u‖) ^ N := by
  obtain ⟨K, hK, hb⟩ := exists_weight_bound h (N + (Module.finrank ℝ W + 1)) 0
  have hi : Integrable fun u : W => (1 + ‖u‖) ^ (-((Module.finrank ℝ W + 1 : ℕ) : ℝ)) :=
    integrable_one_add_norm (by push_cast; linarith)
  refine (hi.const_mul K).mono' (h.continuous.norm.mul ((continuous_const.add continuous_norm).pow N)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have hp : (0 : ℝ) < 1 + ‖u‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have := hb u
  rw [norm_iteratedFDeriv_zero, pow_add] at this
  calc ‖h u‖ * (1 + ‖u‖) ^ N * (1 + ‖u‖) ^ (Module.finrank ℝ W + 1)
      = (1 + ‖u‖) ^ N * (1 + ‖u‖) ^ (Module.finrank ℝ W + 1) * ‖h u‖ := by ring
    _ ≤ K := this

/-- The convolution of Schwartz functions. -/
noncomputable abbrev conv (h g : 𝓢(W, ℂ)) : 𝓢(W, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) h g

lemma conv_apply (h g : 𝓢(W, ℂ)) (x : W) : conv h g x = ∫ u, h u * g (x - u) := by
  rw [conv, SchwartzMap.convolution_apply]
  rfl

lemma fourier_conv (h g : 𝓢(W, ℂ)) (x : W) : 𝓕 (conv h g) x = 𝓕 h x * 𝓕 g x := by
  rw [conv, SchwartzMap.fourier_convolution]
  rfl

lemma schwartz_fourier_injective {f g : 𝓢(W, ℂ)} (h : ∀ x, 𝓕 f x = 𝓕 g x) : f = g := by
  have h1 : 𝓕 f = 𝓕 g := SchwartzMap.ext h
  have h2 := congrArg (fun u : 𝓢(W, ℂ) => 𝓕⁻ u) h1
  simpa using h2

variable (S : 𝓢(W, ℂ) →L[ℂ] ℂ)

lemma conv_eq_integral : ∃ N : ℕ, (∀ g, Continuous fun c => S (tr c g)) ∧
    (∀ g, ∃ K : ℝ, 0 ≤ K ∧ ∀ c, ‖S (tr c g)‖ ≤ K * (1 + ‖c‖) ^ N) ∧ ∀ h g, S (conv h g) = ∫ u, h u * S (tr u g) := by
  obtain ⟨N, h1, h2, h3⟩ := average S
  refine ⟨N, h1, h2, fun h g => ?_⟩
  exact h3 volume (ContinuousLinearMap.id ℝ W) h g (conv h g) h.continuous (integrable_schwartz_weight h N) (conv_apply h g)

/-- Functions with compact Fourier support are combinations of convolutions. -/
lemma tauber_compact (hS : ∀ w : W, ∃ g : 𝓢(W, ℂ), 𝓕 g w ≠ 0 ∧ ∀ c, S (tr c g) = 0) (f : 𝓢(W, ℂ))
    (hf : HasCompactSupport (𝓕 f : 𝓢(W, ℂ))) : S f = 0 := by
  classical
  choose g hg0 hgS using hS
  obtain ⟨N, -, -, hconv⟩ := conv_eq_integral S
  obtain ⟨t, ht⟩ := hf.isCompact.elim_finite_subcover (fun w => {k | 𝓕 (g w) k ≠ 0})
    (fun w => isOpen_ne_fun (𝓕 (g w)).continuous continuous_const) (fun w _ => Set.mem_iUnion.mpr ⟨w, hg0 w⟩)
  let D : W → ℂ := fun k => ∑ w ∈ t, conj (𝓕 (g w) k) * 𝓕 (g w) k
  have hDc : ContDiff ℝ (⊤ : ℕ∞) D := ContDiff.sum fun w _ =>
    (Complex.conjCLE.contDiff.comp ((𝓕 (g w)).smooth ⊤)).mul ((𝓕 (g w)).smooth ⊤)
  have hD0 : ∀ k ∈ tsupport (𝓕 f : 𝓢(W, ℂ)), D k ≠ 0 := by
    intro k hk
    obtain ⟨w, hw, hkw⟩ : ∃ w ∈ t, 𝓕 (g w) k ≠ 0 := by
      have := ht hk
      simp only [Set.mem_iUnion] at this
      obtain ⟨w, hw, h⟩ := this
      exact ⟨w, hw, h⟩
    have h1 : D k = ((∑ w ∈ t, Complex.normSq (𝓕 (g w) k) : ℝ) : ℂ) := by
      simp only [D]
      push_cast
      exact Finset.sum_congr rfl fun w _ => by rw [mul_comm, Complex.mul_conj]
    rw [h1, Complex.ofReal_ne_zero]
    refine (lt_of_lt_of_le (Complex.normSq_pos.mpr hkw) ?_).ne'
    exact Finset.single_le_sum (f := fun w => Complex.normSq (𝓕 (g w) k)) (fun w _ => Complex.normSq_nonneg _) hw
  let u : W → ℂ := fun k => 𝓕 f k * (D k)⁻¹
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ tsupport (𝓕 f : 𝓢(W, ℂ))
    · exact ((𝓕 f).smooth ⊤).contDiffAt.mul (hDc.contDiffAt.inv (hD0 k hk))
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hk] with k' hk'
      simp only [u, image_eq_zero_of_notMem_tsupport hk', zero_mul]
  have huc : HasCompactSupport u := hf.mul_right
  have hq : ∀ w, ∃ h : 𝓢(W, ℂ), ∀ k, 𝓕 h k = conj (𝓕 (g w) k) * u k := by
    intro w
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun k => conj (𝓕 (g w) k) * u k := (Complex.conjCLE.contDiff.comp ((𝓕 (g w)).smooth ⊤)).mul hu
    have h2 : HasCompactSupport fun k => conj (𝓕 (g w) k) * u k := huc.mul_left
    refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun k => ?_⟩
    have : 𝓕 (𝓕⁻ (h2.toSchwartzMap h1)) = h2.toSchwartzMap h1 := by simp
    rw [this]
    rfl
  choose h hh using hq
  have hsum : f = ∑ w ∈ t, conv (h w) (g w) := by
    refine schwartz_fourier_injective fun k => ?_
    have h1 : 𝓕 (∑ w ∈ t, conv (h w) (g w)) = ∑ w ∈ t, 𝓕 (conv (h w) (g w)) :=
      map_sum (FourierTransform.fourierCLM ℂ 𝓢(W, ℂ)) _ _
    rw [h1, SchwartzMap.sum_apply]
    simp only [fourier_conv, hh]
    have h2 : ∑ w ∈ t, conj (𝓕 (g w) k) * u k * 𝓕 (g w) k = D k * u k := by
      simp only [D, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [h2]
    by_cases hk : k ∈ tsupport (𝓕 f : 𝓢(W, ℂ))
    · simp only [u]
      field_simp [hD0 k hk]
    · simp only [u, image_eq_zero_of_notMem_tsupport hk, zero_mul, mul_zero]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [hconv]
  simp [hgS]

/-- **A Tauberian theorem.** If the functional kills all translates of functions whose Fourier transforms have no common zero, it is
zero. -/
theorem tauber (hS : ∀ w : W, ∃ g : 𝓢(W, ℂ), 𝓕 g w ≠ 0 ∧ ∀ c, S (tr c g) = 0) (f : 𝓢(W, ℂ)) : S f = 0 := by
  obtain ⟨N, hcont, hbd, hconv⟩ := conv_eq_integral S
  let β : ContDiffBump (0 : W) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ (⊤ : ℕ∞) fun k => (β k : ℂ) := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hβc : HasCompactSupport fun k => (β k : ℂ) := β.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let κ : 𝓢(W, ℂ) := hβc.toSchwartzMap hβ
  let h : 𝓢(W, ℂ) := 𝓕⁻ κ
  let r : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hr : ∀ n, 0 < r n := fun n => by positivity
  have hsm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) fun k => (β ((r n)⁻¹ • k) : ℂ) := fun n => hβ.comp (contDiff_const_smul _)
  have hsc : ∀ n, HasCompactSupport fun k => (β ((r n)⁻¹ • k) : ℂ) := fun n =>
    hβc.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero (hr n).ne'))
  let κn : ℕ → 𝓢(W, ℂ) := fun n => (hsc n).toSchwartzMap (hsm n)
  let hn : ℕ → 𝓢(W, ℂ) := fun n => 𝓕⁻ (κn n)
  have hF : ∀ n, 𝓕 (hn n) = κn n := fun n => by simp [hn]
  have hzero : ∀ n, S (conv (hn n) f) = 0 := by
    intro n
    refine tauber_compact S hS _ ?_
    have h1 : (⇑(𝓕 (conv (hn n) f) : 𝓢(W, ℂ)) : W → ℂ) = fun k => (β ((r n)⁻¹ • k) : ℂ) * 𝓕 f k := by
      funext k
      rw [fourier_conv, hF]
      rfl
    rw [h1]
    exact (hsc n).mul_right
  have hscale : ∀ n t, hn n t = ((r n) ^ Module.finrank ℝ W : ℝ) • h (r n • t) := by
    intro n t
    simp only [hn, h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have h1 := Measure.integral_comp_inv_smul (volume : Measure W)
      (fun k : W => Complex.exp ((2 * Real.pi * ⟪k, r n • t⟫_ℝ : ℝ) * Complex.I) • (β k : ℂ)) (r n)
    rw [abs_of_pos (pow_pos (hr n) _)] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun k => ?_)) h1
    change Complex.exp _ • (β ((r n)⁻¹ • k) : ℂ) = Complex.exp _ • (β ((r n)⁻¹ • k) : ℂ)
    congr 4
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [(hr n).ne']
  have hint : ∀ n, S (conv (hn n) f) = ∫ v, h v * S (tr ((r n)⁻¹ • v) f) := by
    intro n
    rw [hconv]
    have h1 := Measure.integral_comp_smul (volume : Measure W) (fun v : W => h v * S (tr ((r n)⁻¹ • v) f)) (r n)
    rw [abs_of_nonneg (by positivity)] at h1
    have h2 : ∫ v, h v * S (tr ((r n)⁻¹ • v) f) =
        ((r n) ^ Module.finrank ℝ W : ℝ) • ∫ v, h (r n • v) * S (tr ((r n)⁻¹ • r n • v) f) := by
      rw [h1, smul_smul, mul_inv_cancel₀ (pow_pos (hr n) _).ne', one_smul]
    rw [h2, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hscale]
    rw [smul_smul, inv_mul_cancel₀ (hr n).ne', one_smul, smul_mul_assoc]
  have hlim : Tendsto (fun n => ∫ v, h v * S (tr ((r n)⁻¹ • v) f)) atTop (𝓝 (∫ v, h v * S (tr (0 : W) f))) := by
    obtain ⟨K, hK, hb⟩ := hbd f
    refine tendsto_integral_of_dominated_convergence (fun v => K * (‖h v‖ * (1 + ‖v‖) ^ N)) (fun n => ?_)
      ((integrable_schwartz_weight h N).const_mul K) (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · exact (h.continuous.mul ((hcont f).comp (continuous_const_smul _))).aestronglyMeasurable
    · rw [norm_mul]
      have h1 : ‖(r n)⁻¹ • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr n))]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp [r]))
      calc ‖h v‖ * ‖S (tr ((r n)⁻¹ • v) f)‖ ≤ ‖h v‖ * (K * (1 + ‖(r n)⁻¹ • v‖) ^ N) :=
            mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
        _ ≤ ‖h v‖ * (K * (1 + ‖v‖) ^ N) := by gcongr
        _ = _ := by ring
    · refine Tendsto.const_mul _ (((hcont f).tendsto 0).comp ?_)
      have h1 : Tendsto (fun n : ℕ => (r n)⁻¹) atTop (𝓝 0) := by
        simpa [r, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h1.smul_const v
  have h0 : ∫ v, h v = 1 := by
    have h1 : 𝓕 h 0 = κ 0 := by simp [h]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h1
    have h2 : κ 0 = 1 := by
      change (β 0 : ℂ) = 1
      rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), Complex.ofReal_one]
    rw [h2] at h1
    simpa using h1
  have h1 : ∫ v, h v * S (tr (0 : W) f) = S f := by
    rw [integral_mul_const, h0, one_mul]
    congr 1
    ext x
    simp
  rw [h1] at hlim
  simp only [← hint, hzero] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end euclidean

/-! ### The Minkowski pairing -/

section minkowski
variable {n : ℕ}

/-- Points of space-time for all fields. -/
abbrev EE (n : ℕ) := Fin n → Vec3

/-- The Minkowski pairing of all momenta with all points. -/
def pr (k x : EE n) : ℝ := ∑ i, mink (k i) (x i)

/-- The character of the pairing. -/
noncomputable def ch (k x : EE n) : ℂ := Complex.exp (-(Complex.I * (pr k x : ℂ)))

lemma norm_ch (k x : EE n) : ‖ch k x‖ = 1 := by
  rw [ch, show -(Complex.I * (pr k x : ℂ)) = ((-pr k x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The Euclidean space with the same coordinates. -/
abbrev WW (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

/-- Coordinates with weights. -/
noncomputable def coor (n : ℕ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : WW n ≃L[ℝ] EE n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w i => (a * w (i, 0), a * w (i, 1), b * w (i, 2))
      map_add' := by intro x y; funext i; simp [mul_add]
      map_smul' := by intro c x; funext i; simp [mul_left_comm]
      invFun := fun x => WithLp.toLp 2 fun q => if q.2 = 0 then a⁻¹ * (x q.1).1 else if q.2 = 1 then a⁻¹ * (x q.1).2.1 else b⁻¹ * (x q.1).2.2
      left_inv := by
        intro w
        ext q
        obtain ⟨i, j⟩ := q
        fin_cases j <;> simp [ha, hb]
      right_inv := by
        intro x
        funext i
        simp [ha, hb] }

lemma coor_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (w : WW n) (i : Fin n) :
    coor n a b ha hb w i = (a * w (i, 0), a * w (i, 1), b * w (i, 2)) := rfl

/-- The coordinates of points. -/
noncomputable def ptC (n : ℕ) : WW n ≃L[ℝ] EE n := coor n 1 1 one_ne_zero one_ne_zero

/-- The coordinates of momenta. -/
noncomputable def moC (n : ℕ) : WW n ≃L[ℝ] EE n :=
  coor n (-(2 * Real.pi)) (2 * Real.pi) (by simp [Real.pi_ne_zero]) (by simp [Real.pi_ne_zero])

lemma pr_coor (w v : WW n) : pr (moC n w) (ptC n v) = 2 * Real.pi * ⟪w, v⟫_ℝ := by
  rw [pr, PiLp.inner_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moC, ptC, coor_apply, coor_apply, mink, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

instance haarVec3 : (volume : Measure Vec3).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure

instance haarEE : (volume : Measure (EE n)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (α := fun _ : Fin n => Vec3) (fun _ : Fin n => (volume : Measure Vec3))

/-- Lebesgue measures in linear coordinates are proportional. -/
lemma exists_haar (e : WW n ≃L[ℝ] EE n) : ∃ c : ℝ, 0 < c ∧ (∀ F : EE n → ℂ, ∫ k, F k = c * ∫ w, F (e w)) ∧
    ∀ F : EE n → ℂ, Integrable F ↔ Integrable fun w => F (e w) := by
  have h1 : (Measure.map e (volume : Measure (WW n))).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  obtain ⟨c, hc0, hct, hc⟩ : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
      (volume : Measure (EE n)) = c • Measure.map e (volume : Measure (WW n)) := by
    refine ⟨(Measure.addHaarScalarFactor (volume : Measure (EE n)) (Measure.map e (volume : Measure (WW n))) : ENNReal), ?_,
      ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul _ _⟩
    exact ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨c.toReal, ENNReal.toReal_pos hc0 hct, fun F => ?_, fun F => ?_⟩
  · rw [hc, integral_smul_measure, hemb.integral_map, Complex.real_smul]
  · conv_lhs => rw [hc]
    rw [integrable_smul_measure hc0 hct, hemb.integrable_map_iff]
    rfl

/-- The transform with the Minkowski pairing is a Fourier transform. -/
lemma exists_fourier (n : ℕ) : ∃ c : ℝ, 0 < c ∧ (∀ (M : EE n → ℂ) (v : WW n),
    ∫ k, M k * ch k (ptC n v) = c * 𝓕 (fun w => M (moC n w)) v) ∧
    ∀ M : EE n → ℂ, Integrable M ↔ Integrable fun w => M (moC n w) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_haar (moC n)
  refine ⟨c, hc, fun M v => ?_, h2⟩
  rw [h1, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ch, pr_coor, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- The transforms of smooth functions of compact support are Schwartz functions. -/
lemma exists_transform {M : EE n → ℂ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hMc : HasCompactSupport M) :
    ∃ G : 𝓢(EE n, ℂ), ∀ x, G x = ∫ k, M k * ch k x := by
  obtain ⟨c, hc, h1, -⟩ := exists_fourier n
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun w => M (moC n w) := hM.comp (moC n).contDiff
  have h3 : HasCompactSupport fun w => M (moC n w) := hMc.comp_homeomorph (moC n).toHomeomorph
  let G₀ : 𝓢(WW n, ℂ) := (c : ℂ) • 𝓕 (h3.toSchwartzMap h2)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ptC n).symm G₀, fun x => ?_⟩
  have h4 := h1 M ((ptC n).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h4
  rw [h4]
  rfl

/-- **The Tauberian theorem with the Minkowski pairing.** -/
theorem tauber_mink (S : 𝓢(EE n, ℂ) →L[ℂ] ℂ) (hS : ∀ k₀ : EE n, ∃ (g : 𝓢(EE n, ℂ)) (M : EE n → ℂ), Integrable M ∧ Continuous M ∧
    M k₀ ≠ 0 ∧ (∀ x, g x = ∫ k, M k * ch k x) ∧ ∀ c, S (tr c g) = 0) (f : 𝓢(EE n, ℂ)) : S f = 0 := by
  obtain ⟨c, hc, h1, h2⟩ := exists_fourier n
  let e := ptC n
  let S' : 𝓢(WW n, ℂ) →L[ℂ] ℂ := S.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm)
  have key : ∀ u : 𝓢(WW n, ℂ), S' u = 0 := by
    refine tauber S' fun w => ?_
    obtain ⟨g, M, hMi, hMc, hM0, hg, hgS⟩ := hS (moC n (-w))
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g, ?_, fun a => ?_⟩
    · set g' := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g
      have h3 : ∀ v, g' v = c * 𝓕 (fun w => M (moC n w)) v := fun v => by rw [← h1, ← hg]; rfl
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have h4 : 𝓕 (fun w => M (moC n w)) = fun v => (c : ℂ)⁻¹ * g' v := by
        funext v
        rw [h3, inv_mul_cancel_left₀ hc']
      have h5 : Integrable (𝓕 fun w => M (moC n w)) := by rw [h4]; exact g'.integrable.const_mul _
      have h6 := congrFun (Continuous.fourierInv_fourier_eq (hMc.comp (moC n).continuous) ((h2 M).mp hMi) h5) (-w)
      rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h6
      have h7 : 𝓕 g' w = c * M (moC n (-w)) := by
        rw [SchwartzMap.fourier_coe]
        have : (g' : WW n → ℂ) = fun v => (c : ℂ) • 𝓕 (fun w => M (moC n w)) v := funext h3
        rw [this, Real.fourier_eq']
        change _ = c * (M ∘ moC n) (-w)
        rw [← h6, Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only [smul_eq_mul]
        exact mul_left_comm _ _ _
      rw [h7]
      exact mul_ne_zero hc' hM0
    · have h8 : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm (tr a (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g)) =
          tr (e a) g := by
        ext x
        change g (e (e.symm x - a)) = g (x - e a)
        rw [map_sub, e.apply_symm_apply]
      exact (congrArg S h8).trans (hgS _)
  have h9 := key (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f)
  have h10 : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f) = f := by
    ext x
    change f (e (e.symm x)) = f x
    rw [e.apply_symm_apply]
  exact (congrArg S h10).symm.trans h9

end minkowski

end IsingCompleteness.Span
