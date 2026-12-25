-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutBoostTail

/-!
# Cutoffs of energy and momentum as superpositions of translations

`∫ G(a) U(a) w da` is `f(H, P) w` for the transform `f` of `G`. It has bounded energies, and a boost maps it to `∫ G(a) U(Λ a) e^{iηK} w da`. Such vectors are dense, with `w = e^{-s H} E_B x`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The superposition of the translates of `w` with the weight `G`. -/
noncomputable def smear (G : Vec3 → ℂ) (w : T.H) : T.H := ∫ a, G a • T.U a w

variable {G : Vec3 → ℂ}

lemma smear_sub (hG : HR.RD G) (v w : T.H) : smear G (v - w) = smear G v - smear G w := by
  unfold smear
  rw [← integral_sub (HR.integrable_orbit T hG v) (HR.integrable_orbit T hG w)]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_sub, smul_sub])

lemma norm_smear_le (w : T.H) : ‖smear G w‖ ≤ (∫ a, ‖G a‖) * ‖w‖ := by
  unfold smear
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, T.U_norm])

/-- If the transform of `G` is a constant on the spectrum of `x`, the superposition is a multiple of `x`. -/
lemma smear_fix (hG : HR.RD G) (x : T.H) {c : ℂ} (h : ∀ᵐ k ∂(T.spec x), ∫ a, G a * HR.ph (mink k a) = c) : smear G x = c • x := by
  have hint := HR.integrable_orbit T hG x
  have hfin := T.spec_finite x
  have hun : (T.spec x).real Set.univ = ‖x‖ ^ 2 := HR.spec_univ T x
  have h1 : ⟪x, smear G x⟫_ℂ = c * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    have hK : Integrable (Function.uncurry fun (a : Vec3) (k : Vec3) => G a * HR.ph (mink k a)) ((volume : Measure Vec3).prod (T.spec x)) := by
      have e1 : Integrable (fun p : Vec3 × Vec3 => G p.1 * (1 : ℂ)) ((volume : Measure Vec3).prod (T.spec x)) := hG.integrable.mul_prod (integrable_const (1 : ℂ))
      refine e1.mono (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => ?_)
      · have e2 : Continuous fun p : Vec3 × Vec3 => HR.ph (mink p.2 p.1) := HR.continuous_ph.comp (HR.continuous_mink.comp (by fun_prop : Continuous fun p : Vec3 × Vec3 => ((p.2, p.1) : Vec3 × Vec3)))
        exact (hG.1.comp continuous_fst).mul e2
      · simp only [Function.uncurry, norm_mul, HR.norm_ph, norm_one, le_refl]
    unfold smear
    rw [← integral_inner hint x]
    have e3 : ∀ a, ⟪x, G a • T.U a x⟫_ℂ = ∫ k, G a * HR.ph (mink k a) ∂(T.spec x) := fun a => by
      rw [inner_smul_right, HR.spec_ph, integral_const_mul]
    simp only [e3]
    rw [integral_integral_swap hK, integral_congr_ae h, integral_const, hun, Complex.real_smul, mul_comm]
  have h2 : ‖smear G x‖ ^ 2 = ‖c‖ ^ 2 * ‖x‖ ^ 2 := by
    have e1 := HR.norm_sq_smear T hG x
    rw [integral_congr_ae (g := fun _ => ‖c‖ ^ 2) (h.mono fun k hk => by simp only [hk]), integral_const, hun, smul_eq_mul, mul_comm] at e1
    exact e1
  have h3 := @norm_sub_sq ℂ _ _ _ _ (smear G x) (c • x)
  have h4 : ⟪smear G x, c • x⟫_ℂ = ((‖c‖ ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, h1, map_mul, Complex.conj_ofReal, ← mul_assoc, Complex.mul_conj']
    push_cast; rfl
  rw [h4, h2, norm_smul, mul_pow] at h3
  have h5 : ‖smear G x - c • x‖ ^ 2 = 0 := by
    rw [h3]
    have e1 : RCLike.re (((‖c‖ ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ)) = ‖c‖ ^ 2 * ‖x‖ ^ 2 := Complex.ofReal_re _
    rw [e1]; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))

/-- The spectrum of the superposition lies where the transform of `G` does not vanish. -/
lemma smear_spec (hG : HR.RD G) (w : T.H) {A : Set Vec3} (hA : MeasurableSet A) (h : ∀ k ∈ A, ∫ a, G a * HR.ph (mink k a) = 0) : T.spec (smear G w) A = 0 := by
  refine HR.spec_eq_zero T hA ?_
  have h1 : T.E A (smear G w) = smear G (T.E A w) := by
    unfold smear
    rw [← ContinuousLinearMap.integral_comp_comm _ (HR.integrable_orbit T hG w)]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul, HR.E_U T hA])
  rw [h1]
  refine HR.smear_eq_zero T hG _ ?_
  have h2 : T.spec (T.E A w) Aᶜ = 0 := by rw [HR.spec_E_apply T hA hA.compl, Set.compl_inter_self, measure_empty]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with k hk using h k (not_not.1 hk)

lemma smear_vac (hG : HR.RD G) (w : T.H) (h : ∫ a, G a * HR.ph (mink 0 a) = 0) : ⟪T.vac, smear G w⟫_ℂ = 0 := by
  unfold smear
  rw [← integral_inner (HR.integrable_orbit T hG w) T.vac]
  have h1 : ∀ a, ⟪T.vac, G a • T.U a w⟫_ℂ = G a * ⟪T.vac, w⟫_ℂ := fun a => by
    conv_lhs => rw [inner_smul_right, ← HR.U_vac T a, HR.U_inner]
  simp only [h1]
  rw [integral_mul_const]
  have h2 : ∀ a, G a * HR.ph (mink 0 a) = G a := fun a => by
    have : mink 0 a = 0 := by simp [mink]
    rw [this, HR.ph_zero, mul_one]
  simp only [h2] at h
  rw [h, zero_mul]

/-- A bounded operator of a boosted and translated superposition. -/
lemma clm_boost_smear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (L : T.H →L[ℂ] Y) (hG : HR.RD G) (w : T.H) (j : Fin 2) (η : ℝ) (b : Vec3) :
    L (T.U b (T.boost j η (smear G w))) = ∫ a, G a • L (T.U (b + boostMap j η a) (T.boost j η w)) := by
  unfold smear
  have h1 := ContinuousLinearMap.integral_comp_comm (L.comp ((T.U b).comp (T.boost j η))) (HR.integrable_orbit T hG w)
  refine h1.symm.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
  change L (T.U b (T.boost j η (G a • T.U a w))) = G a • L (T.U (b + boostMap j η a) (T.boost j η w))
  rw [map_smul, map_smul, map_smul, T.boost_U, T.U_add]

/-! ### Cutoffs and density -/

lemma exists_cutfun {m y : ℝ} (hm : 0 < m) (hy : m ≤ y) : ∃ f : Vec3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ f 0 = 0 ∧ (∀ k, m ≤ ‖k‖ → ‖k‖ ≤ y → f k = 1) ∧
    ∀ k, 2 * y ≤ ‖k‖ → f k = 0 := by
  let χ₁ : ContDiffBump (0 : Vec3) := ⟨y, 2 * y, by linarith, by linarith⟩
  let χ₂ : ContDiffBump (0 : Vec3) := ⟨m / 4, m / 2, by linarith, by linarith⟩
  have h2 : χ₂ (0 : Vec3) = 1 := χ₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0 ≤ m / 4; linarith))
  refine ⟨fun k => ((χ₁ k * (1 - χ₂ k) : ℝ) : ℂ), ?_, ?_, ?_, fun k h3 h4 => ?_, fun k h3 => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (χ₁.contDiff.mul (contDiff_const.sub χ₂.contDiff))
  · have h3 : HasCompactSupport fun k => χ₁ k * (1 - χ₂ k) := χ₁.hasCompactSupport.mul_right
    exact h3.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  · simp only [h2, sub_self, mul_zero, Complex.ofReal_zero]
  · have e1 : χ₁ k = 1 := χ₁.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact h4)
    have e2 : χ₂ k = 0 := χ₂.zero_of_le_dist (by rw [dist_zero_right]; change m / 2 ≤ ‖k‖; linarith)
    simp only [e1, e2, sub_zero, mul_one, Complex.ofReal_one]
  · have e1 : χ₁ k = 0 := χ₁.zero_of_le_dist (by rw [dist_zero_right]; exact h3)
    simp only [e1, zero_mul, Complex.ofReal_zero]

/-- The energy-momentum vectors of a state of bounded energy. -/
lemma cut_norm {y : ℝ} {x : T.H} (hx : Fib.Cut T y x) : ∀ᵐ k ∂(T.spec x), T.m ≤ ‖k‖ ∧ ‖k‖ ≤ y := by
  filter_upwards [Fib.energy_ge hx.1, measure_eq_zero_iff_ae_notMem.1 hx.2] with k h1 h2
  have h3 : k.2.2 ≤ y := not_lt.1 h2
  obtain ⟨-, h4, h5, h6⟩ := h1
  have e1 : |k.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.2.1]) h6
  have e2 : |k.2.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.1]) h6
  constructor
  · refine h4.trans ((le_abs_self _).trans ?_)
    exact (norm_snd_le k.2).trans (norm_snd_le k)
  · refine (max_le (e1.trans h3) (max_le (e2.trans h3) ?_) : ‖k‖ ≤ y)
    rw [Real.norm_of_nonneg h6]; exact h3

lemma cut_boost {y : ℝ} {x : T.H} (hx : Fib.Cut T y x) (j : Fin 2) {η : ℝ} (hη : |η| ≤ 1) : Fib.Cut T (3 * y) (T.boost j η x) := by
  have hmeas : MeasurableSet {k : Vec3 | 3 * y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  refine ⟨by rw [← Fib.boost_vac j η, HR.boost_inner, hx.1], ?_⟩
  rw [HR.spec_boost_apply T j η x hmeas]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [Fib.energy_ge hx.1, measure_eq_zero_iff_ae_notMem.1 hx.2] with k h1 h2
  have h3 : k.2.2 ≤ y := not_lt.1 h2
  obtain ⟨-, h4, h5, h6⟩ := h1
  have e1 : |k.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.2.1]) h6
  have e2 : |k.2.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.1]) h6
  have e3 : Real.exp |η| ≤ 3 := (Real.exp_le_exp.2 hη).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have key : ∀ q : ℝ, |q| ≤ k.2.2 → Real.sinh η * q + Real.cosh η * k.2.2 ≤ 3 * y := fun q hq => by
    have a1 : Real.sinh η * q ≤ Real.sinh |η| * k.2.2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, Real.abs_sinh]
      exact mul_le_mul_of_nonneg_left hq (Real.sinh_nonneg_iff.2 (abs_nonneg _))
    have a2 : Real.cosh η = Real.cosh |η| := (Real.cosh_abs η).symm
    have a3 : Real.sinh |η| + Real.cosh |η| = Real.exp |η| := Real.sinh_add_cosh _
    rw [a2]
    nlinarith
  change ¬ 3 * y < (boostMap j η k).2.2
  rw [not_lt]
  unfold boostMap
  split_ifs
  · exact key _ e1
  · exact key _ e2

lemma cut_U {y : ℝ} {x : T.H} (hx : Fib.Cut T y x) (a : Vec3) : Fib.Cut T y (T.U a x) := ⟨vac_translate hx.1 a, by rw [HR.spec_U_eq]; exact hx.2⟩

/-- Vectors `e^{-sH} E_B x` are close to `x`. -/
lemma exists_near (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (x : T.H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s r : ℝ) (w : T.H), 0 < s ∧ s ≤ 1 ∧ 1 ≤ r ∧ Fib.inj Em w = S.Kheat ω (fun _ => s) (S.KE ω (disc r) (Fib.inj Em x)) ∧ ‖x - w‖ ≤ ε := by
  have hheat : ∀ s : ℝ, 0 ≤ s → Fib.inj Em (T.heat s x) = S.Kheat ω (fun _ => s) (Fib.inj Em x) := fun s hs => by
    rw [inj_eq, inj_eq, ← Em.emb_heat Unit (fun _ => s) _ fun _ => hs]
    exact congrArg _ (map_up _ _).symm
  -- strong continuity
  have h1 : Tendsto (fun n : ℕ => 2 * ‖x‖ ^ 2 - 2 * (⟪x, T.heat (1 / ((n : ℝ) + 1)) x⟫_ℂ).re) atTop (nhds 0) := by
    have e1 := ((Complex.continuous_re.tendsto _).comp (LimB.heat_tendsto x x)).const_mul 2 |>.const_sub (2 * ‖x‖ ^ 2)
    have e2 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [e2, sub_self] at e1
    exact e1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (show (0 : ℝ) < (ε / 2) ^ 2 by positivity)).exists
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : ‖x - T.heat s x‖ ≤ ε / 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (le_trans ?_ hn.le)
    rw [@norm_sub_sq ℂ]
    have e1 : ‖T.heat s x‖ ≤ ‖x‖ := by
      rw [← (Fib.inj Em).norm_map, ← (Fib.inj Em).norm_map x, hheat s hs0.le]; exact LimB.norm_Kheat_apply_le S _ _
    have e2 : ‖T.heat s x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    change ‖x‖ ^ 2 - 2 * (⟪x, T.heat s x⟫_ℂ).re + ‖T.heat s x‖ ^ 2 ≤ _
    linarith
  obtain ⟨r₀, hr₀⟩ := near_all Em hIn.lattice hω x (half_pos hε)
  set r := max r₀ 1
  obtain ⟨w, hw⟩ := exists_ball_vec Em hIn hω s r hs0 (Fib.inj Em x)
  refine ⟨s, r, w, hs0, hs1, le_max_right _ _, hw, ?_⟩
  have h3 : ‖T.heat s x - w‖ ≤ ε / 2 := by
    rw [← (Fib.inj Em).norm_map, map_sub, hheat s hs0.le, hw, ← map_sub]
    exact (LimB.norm_Kheat_apply_le S _ _).trans (hr₀ r (le_max_left _ _))
  calc ‖x - w‖ = ‖(x - T.heat s x) + (T.heat s x - w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add h2 h3)
    _ = ε := add_halves ε

/-- Functions of the energy in a class of cutoffs give vectors of bounded energy that are orthogonal to the vacuum. -/
lemma cut_funOf {Λ a b : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) (w : T.H) : Fib.Cut T b (funOf F (T.heat 1) w) := by
  have hFo := Fib.gevrey_ofEnergy hF
  constructor
  · have h1 : funOf F (T.heat 1) T.vac = 0 := by
      refine cfc_heat_ae hFo ?_
      rw [spec_vac]
      refine (ae_dirac_iff (measurableSet_eq_fun ((hFo.comp (by fun_prop : Continuous fun k : Vec3 => Real.exp (-k.2.2))).measurable) measurable_const)).2 ?_
      change ofEnergy F (Real.exp (-(0 : Vec3).2.2)) = 0
      rw [ofEnergy_exp]
      exact Fib.gevrey_zero hF fun h => absurd h.1 (not_le.2 ha)
    have hsa : IsSelfAdjoint (funOf F (T.heat 1)) := cfc_predicate _ _
    have h2 := hsa.isSymmetric T.vac w
    refine h2.symm.trans ?_
    change ⟪funOf F (T.heat 1) T.vac, w⟫_ℂ = 0
    rw [h1, inner_zero_left]
  · refine spec_of_cfc fun g hg h1 => ?_
    have h2 : cfc g (T.heat 1) * funOf F (T.heat 1) = 0 := by
      unfold funOf
      rw [← cfc_mul g (ofEnergy F) (T.heat 1) hg.continuousOn hFo.continuousOn]
      have h3 : (fun t => g t * ofEnergy F t) = fun _ => (0 : ℝ) := funext fun t => by
        by_cases ht : t ≤ 0
        · unfold ofEnergy; rw [ite_eq_left ht, mul_zero]
        · have ht' := not_le.1 ht
          by_cases hE : -Real.log t ≤ b
          · have h4 := h1 _ hE
            rw [neg_neg, Real.exp_log ht'] at h4
            rw [h4, zero_mul]
          · unfold ofEnergy; rw [ite_eq_right ht, Fib.gevrey_zero hF fun h => hE h.2, mul_zero]
      rw [h3, cfc_const_zero ℝ (T.heat 1)]
    exact congrArg (fun L : T.H →L[ℂ] T.H => L w) h2

/-- A cutoff of a vector of a ball is localized near the ball. -/
lemma cut_tail (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) :
    ∃ C c D : ℝ, 0 < C ∧ 0 < c ∧ 0 < D ∧ ∀ (g : S.KK ω Unit) (w : T.H) (R s : ℝ), 0 ≤ R → D ≤ s → Fib.inj Em w = S.Kheat ω (fun _ => 1) (S.KE ω (disc R) g) →
      tl Em (R + 2 * s) (funOf F (T.heat 1) w) ≤ C * (1 + R + s) ^ 2 * Real.exp (-(c * Real.sqrt s)) * ‖g‖ := by
  have hm := T.m_pos
  obtain ⟨C₂, d₀, hC₂, hd₀, hql⟩ := LimB.K_ql T hIn hω (T.m / 2) (half_pos hm) (by linarith)
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hfun⟩ := Fib.funOf_local (ω := ω) hIn.lattice hω ha hab hΛ hF
  set B := ‖funOf F (Fib.KH S ω)‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  set c := min (T.m / 2) c₁ with hc
  have hc0 : 0 < c := lt_min (half_pos hm) hc₁
  refine ⟨9 * C₁ + 9 * (B * C₂), c, max 1 (max d₀ d₁), by positivity, hc0, lt_max_of_lt_left one_pos, fun g w R s hR hs hw => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hsd₀ : d₀ ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsd₁ : d₁ ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  set u := Fib.inj Em w with hu
  have hun : ‖u‖ ≤ ‖g‖ := by rw [hw]; exact (LimB.norm_Kheat_apply_le S _ _).trans (LimB.norm_KE_apply_le S _ _)
  have h1 : ‖u - S.KE ω (disc (R + s)) u‖ ≤ C₂ * Fib.cnt R * Real.exp (-(T.m / 2 * s)) * ‖g‖ := by
    rw [hw]
    exact (LimB.norm_sub_KE_mono S (nbhd_disc R s) _).trans (hql Unit (Fib.cnt R) s (disc R) hsd₀ (Fib.covered_dsk R) (fun _ => 1) g)
  have h2 : tl Em (R + 2 * s) (funOf F (T.heat 1) w) ≤ C₁ * Fib.cnt (R + s) * Real.exp (-(c₁ * Real.sqrt s)) * ‖u‖ + B * (C₂ * Fib.cnt R * Real.exp (-(T.m / 2 * s)) * ‖g‖) := by
    have e1 : funOf F (Fib.KH S ω) u = funOf F (Fib.KH S ω) (S.KE ω (disc (R + s)) u) + funOf F (Fib.KH S ω) (u - S.KE ω (disc (R + s)) u) := by rw [← map_add, add_sub_cancel]
    have e2 : R + 2 * s = R + s + s := by ring
    unfold tl
    rw [Fib.inj_funOf Em ha hF, ← hu, e1, map_add, add_sub_add_comm, e2]
    refine (norm_add_le _ _).trans (add_le_add (hfun (R + s) s hsd₁ u) ?_)
    exact (LimB.norm_sub_KE_le S _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h1 hB0))
  refine h2.trans ?_
  have hsq : Real.sqrt s ≤ s := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h3 : Real.exp (-(c₁ * Real.sqrt s)) ≤ Real.exp (-(c * Real.sqrt s)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
  have h4 : Real.exp (-(T.m / 2 * s)) ≤ Real.exp (-(c * Real.sqrt s)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul (min_le_left _ _) hsq (Real.sqrt_nonneg _) (half_pos hm).le))
  have h5 : (Fib.cnt (R + s) : ℝ) ≤ 9 * (1 + R + s) ^ 2 := (Fib.cnt_le (by linarith)).trans (le_of_eq (by ring))
  have h6 : (Fib.cnt R : ℝ) ≤ 9 * (1 + R + s) ^ 2 := (Fib.cnt_le hR).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num))
  calc C₁ * Fib.cnt (R + s) * Real.exp (-(c₁ * Real.sqrt s)) * ‖u‖ + B * (C₂ * Fib.cnt R * Real.exp (-(T.m / 2 * s)) * ‖g‖)
      ≤ C₁ * (9 * (1 + R + s) ^ 2) * Real.exp (-(c * Real.sqrt s)) * ‖g‖ + B * (C₂ * (9 * (1 + R + s) ^ 2) * Real.exp (-(c * Real.sqrt s)) * ‖g‖) := by gcongr
    _ = _ := by ring

end

end IsingCompleteness.VelMain.OutBoost
