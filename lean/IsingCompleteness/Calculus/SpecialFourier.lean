-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Op

/-!
# Densities of quantized functions

The density `hatF F` of a smooth function with compact support decays faster than every power. If a symbol is `F` times `∫ h(a) e^{i phase(l, σ a)} da`, its quantization is an integral over `h` and over the density of `F`.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace FourierTransform
open MeasureTheory Filter

/-! ### The measures on the parameters are Haar measures -/

instance haar_r2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)

instance haar_vec3 : (volume : Measure Vec3).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure)

instance haar_mv : (volume : Measure (Vec3 × (ℝ × ℝ))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure Vec3) (volume : Measure (ℝ × ℝ))

instance haar_v2 : (volume : Measure (Graf.V2 × Graf.V2)).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure Graf.V2).prod (volume : Measure Graf.V2)).IsAddHaarMeasure)

instance haar_pt : (volume : Measure Pt).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (Graf.V2 × Graf.V2))

instance sf_mv : SigmaFinite (volume : Measure (Vec3 × (ℝ × ℝ))) :=
  inferInstanceAs (SigmaFinite ((volume : Measure Vec3).prod (volume : Measure (ℝ × ℝ))))

instance sf_pt : SigmaFinite (volume : Measure Pt) :=
  inferInstanceAs (SigmaFinite ((volume : Measure ℝ).prod ((volume : Measure Graf.V2).prod (volume : Measure Graf.V2))))

instance add_mv : MeasurableAdd (Vec3 × (ℝ × ℝ)) :=
  ⟨fun c => (continuous_const.add continuous_id).measurable, fun c => (continuous_id.add continuous_const).measurable⟩

instance haar_mvs {ν : Type} [Fintype ν] : (volume : Measure (ν → Vec3 × (ℝ × ℝ))).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure (Vec3 × (ℝ × ℝ)))

instance haar_pts {ν : Type} [Fintype ν] : (volume : Measure (ν → Pt)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure Pt)

/-- The parameters of the motions of one cluster. -/
abbrev Mv := Vec3 × (ℝ × ℝ)

section phase
variable {ν : Type} [Fintype ν]

lemma phase_add_left (l l' : ν → Pt) (a : ν → Mv) : phase (l + l') a = phase l a + phase l' a := by
  unfold phase; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring

lemma phase_smul_left (c : ℝ) (l : ν → Pt) (a : ν → Mv) : phase (c • l) a = c * phase l a := by
  unfold phase; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring

lemma phase_add_right (l : ν → Pt) (a a' : ν → Mv) : phase l (a + a') = phase l a + phase l a' := by
  unfold phase; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

lemma phase_smul_right (c : ℝ) (l : ν → Pt) (a : ν → Mv) : phase l (c • a) = c * phase l a := by
  unfold phase; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

variable (ν) in
/-- The phase as a bilinear form. -/
noncomputable def phaseB : (ν → Pt) →L[ℝ] (ν → Mv) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (phase (ν := ν)) phase_add_left phase_smul_left phase_add_right phase_smul_right).toContinuousBilinearMap

lemma phase_continuous : Continuous fun p : (ν → Pt) × (ν → Mv) => phase p.1 p.2 := by
  have h : (fun p : (ν → Pt) × (ν → Mv) => phase p.1 p.2) = fun p => phaseB ν p.1 p.2 := rfl
  rw [h]; fun_prop

/-- The parameters are controlled by the phases. -/
lemma norm_le_of_phase (a : ν → Mv) {t : ℝ} (ht : 0 ≤ t) (h : ∀ v : ν → Pt, ‖v‖ ≤ 1 → |phase v a| ≤ t) : ‖a‖ ≤ t := by
  classical
  rw [pi_norm_le_iff_of_nonneg ht]
  intro i
  have key : ∀ w : Pt, ‖w‖ ≤ 1 → |w.1 * (a i).1.2.2 - w.2.1 0 * (a i).1.1 - w.2.1 1 * (a i).1.2.1 + w.2.2 0 * (a i).2.1 + w.2.2 1 * (a i).2.2| ≤ t := fun w hw => by
    have h1 := h (Pi.single i w) (by rw [Pi.norm_single]; exact hw)
    have h2 : phase (Pi.single i w) a = w.1 * (a i).1.2.2 - w.2.1 0 * (a i).1.1 - w.2.1 1 * (a i).1.2.1 + w.2.2 0 * (a i).2.1 + w.2.2 1 * (a i).2.2 := by
      unfold phase
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj]; simp
      · exact fun h => absurd (Finset.mem_univ i) h
    rwa [h2] at h1
  have e0 : ‖(EuclideanSpace.single 0 1 : Graf.V2)‖ ≤ 1 := by simp
  have e1 : ‖(EuclideanSpace.single 1 1 : Graf.V2)‖ ≤ 1 := by simp
  have k1 := key (1, 0, 0) (by rw [Prod.norm_def, Prod.norm_def]; simp)
  have k2 := key (0, EuclideanSpace.single 0 1, 0) (by rw [Prod.norm_def, Prod.norm_def]; simp)
  have k3 := key (0, EuclideanSpace.single 1 1, 0) (by rw [Prod.norm_def, Prod.norm_def]; simp)
  have k4 := key (0, 0, EuclideanSpace.single 0 1) (by rw [Prod.norm_def, Prod.norm_def]; simp)
  have k5 := key (0, 0, EuclideanSpace.single 1 1) (by rw [Prod.norm_def, Prod.norm_def]; simp)
  simp at k1 k2 k3 k4 k5
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le (max_le k2 (max_le k3 k1)) (max_le k4 k5)

end phase

/-! ### The decay of the density -/

section decay
variable {ν : Type} [Fintype ν] {F : (ν → Pt) → ℂ}

/-- The density is a Fourier integral. -/
lemma hatF_eq (F : (ν → Pt) → ℂ) (a : ν → Mv) : hatF F a = ((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹ * VectorFourier.fourierIntegral 𝐞 volume ((2 * Real.pi)⁻¹ • phaseB ν).toLinearMap₁₂ F a := by
  unfold hatF VectorFourier.fourierIntegral
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  beta_reduce
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
  congr 2
  change -(Complex.I * (phase l a : ℂ)) = ((2 * Real.pi * -((2 * Real.pi)⁻¹ * phase l a) : ℝ) : ℂ) * Complex.I
  have : 2 * Real.pi * -((2 * Real.pi)⁻¹ * phase l a) = -phase l a := by
    have := Real.pi_pos; field_simp
  rw [this]; push_cast; ring

lemma hatF_continuous (hF : Continuous F) (hs : HasCompactSupport F) : Continuous (hatF F) := by
  have h : hatF F = fun a => ((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹ * VectorFourier.fourierIntegral 𝐞 volume ((2 * Real.pi)⁻¹ • phaseB ν).toLinearMap₁₂ F a := funext (hatF_eq F)
  rw [h]
  refine continuous_const.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar ?_ (hF.integrable_of_hasCompactSupport hs))
  exact ((2 * Real.pi)⁻¹ • phaseB ν).continuous₂

/-- The density decays faster than every power. -/
lemma hatF_decay (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (n : ℕ) : ∃ C : ℝ, ∀ a, ‖a‖ ^ n * ‖hatF F a‖ ≤ C := by
  have hint : ∀ (k n : ℕ), (k : ℕ∞) ≤ (0 : ℕ∞) → (n : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖) (volume : Measure (ν → Pt)) := fun k n _ _ => by
    have h1 : Continuous fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖ := (continuous_norm.pow k).mul (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    exact h1.integrable_of_hasCompactSupport ((hs.iteratedFDeriv n).norm.mul_left)
  set C₀ := (2 * (0 : ℕ) + 2 : ℝ) ^ n * ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1), ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖ with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => integral_nonneg fun v => by positivity)
  have h1 : ∀ (v : ν → Pt) (a : ν → Mv), ‖v‖ ≤ 1 → |phase v a| ^ n * ‖hatF F a‖ ≤ (2 * Real.pi) ^ n * (‖((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹‖ * C₀) := fun v a hv => by
    have h2 := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le ((2 * Real.pi)⁻¹ • phaseB ν) (μ := volume) (K := 0) (N := ⊤) hF hint (k := 0) (n := n) le_rfl le_top v a
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h2
    have h3 : ((2 * Real.pi)⁻¹ • phaseB ν) v a = (2 * Real.pi)⁻¹ * phase v a := rfl
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [h3, abs_mul, abs_of_pos (inv_pos.2 hpi), mul_pow] at h2
    have h4 : ‖v‖ ^ n * (2 * ((0 : ℕ) : ℝ) + 2) ^ n * ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1), ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖ ≤ C₀ := by
      rw [hC₀, mul_assoc]
      exact mul_le_of_le_one_left hC₀0 (pow_le_one₀ (norm_nonneg _) hv)
    have h5 := h2.trans h4
    rw [hatF_eq, norm_mul]
    calc |phase v a| ^ n * (‖((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹‖ * ‖VectorFourier.fourierIntegral 𝐞 volume ((2 * Real.pi)⁻¹ • phaseB ν).toLinearMap₁₂ F a‖)
        = (2 * Real.pi) ^ n * (‖((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹‖ * (((2 * Real.pi)⁻¹) ^ n * |phase v a| ^ n * ‖VectorFourier.fourierIntegral 𝐞 volume ((2 * Real.pi)⁻¹ • phaseB ν).toLinearMap₁₂ F a‖)) := by
          rw [inv_pow]; field_simp
      _ ≤ _ := by gcongr
  set C := (2 * Real.pi) ^ n * (‖((2 * Real.pi : ℂ) ^ (5 * Fintype.card ν))⁻¹‖ * C₀) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, fun a => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simpa using h1 0 a (by simp)
  rcases (norm_nonneg (hatF F a)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hC0
  have h6 : ‖a‖ ≤ (C / ‖hatF F a‖) ^ (1 / (n : ℝ)) := by
    refine norm_le_of_phase a (by positivity) fun v hv => ?_
    have h7 : |phase v a| ^ n ≤ C / ‖hatF F a‖ := (le_div_iff₀ h0).2 (h1 v a hv)
    calc |phase v a| = (|phase v a| ^ n) ^ (1 / (n : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (abs_nonneg _) hn.ne']
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h7 (by positivity)
  have h8 : ‖a‖ ^ n ≤ C / ‖hatF F a‖ := by
    calc ‖a‖ ^ n ≤ ((C / ‖hatF F a‖) ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (norm_nonneg _) h6 n
      _ = _ := by rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  exact (le_div_iff₀ h0).1 h8

/-- All moments of the density are finite. -/
lemma hatF_moment (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (M : ℕ) : Integrable fun a : ν → Mv => (1 + ‖a‖) ^ M * ‖hatF F a‖ := by
  set r : ℕ := Module.finrank ℝ (ν → Mv) + 1 with hr
  obtain ⟨C₁, h1⟩ := hatF_decay hF hs 0
  obtain ⟨C₂, h2⟩ := hatF_decay hF hs (M + r)
  have h3 : Integrable (fun a : ν → Mv => (1 + ‖a‖) ^ (-(r : ℝ))) := integrable_one_add_norm (by rw [hr]; push_cast; linarith)
  refine (h3.const_mul (2 ^ (M + r) * (C₁ + C₂))).mono' (((continuous_const.add continuous_norm).pow M).mul (hatF_continuous hF.continuous hs).norm).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  have ha := norm_nonneg a
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.rpow_natCast]
  have h4 : (1 + ‖a‖) ^ (M + r) ≤ 2 ^ (M + r) * (1 + ‖a‖ ^ (M + r)) := by
    rcases le_total ‖a‖ 1 with h | h
    · calc (1 + ‖a‖) ^ (M + r) ≤ 2 ^ (M + r) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha (M + r)])
    · calc (1 + ‖a‖) ^ (M + r) ≤ (2 * ‖a‖) ^ (M + r) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (M + r) * ‖a‖ ^ (M + r) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 := h1 a
  rw [pow_zero, one_mul] at h5
  calc (1 + ‖a‖) ^ M * ‖hatF F a‖ * (1 + ‖a‖) ^ r = (1 + ‖a‖) ^ (M + r) * ‖hatF F a‖ := by rw [pow_add]; ring
    _ ≤ 2 ^ (M + r) * (1 + ‖a‖ ^ (M + r)) * ‖hatF F a‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = 2 ^ (M + r) * (‖hatF F a‖ + ‖a‖ ^ (M + r) * ‖hatF F a‖) := by ring
    _ ≤ _ := by gcongr; exact h2 a

lemma hatF_integrable (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : Integrable (hatF F) := by
  have h := hatF_moment hF hs 0
  simp only [pow_zero, one_mul] at h
  exact (integrable_norm_iff (hatF_continuous hF.continuous hs).aestronglyMeasurable).1 h

end decay

/-! ### Quantization -/

section quant
variable {S : ScalingSequence} {T : ScalingLimit S} {ν : Type} [Fintype ν]

lemma expoN_norm (z : ν → Plane) (L : ℝ) (a : ν → Mv) (x : T.HH ν) : ‖T.expoN z L a x‖ = ‖x‖ :=
  HT.norm_map_of_isometry _ (fun i => T.expo_norm (z i) L (a i)) x

lemma expoN_continuous (z : ν → Plane) (L : ℝ) (x : T.HH ν) : Continuous fun a : ν → Mv => T.expoN z L a x :=
  HT.continuous_map_apply (fun i (a : ν → Mv) => T.expo (z i) L (a i)) 1
    (fun i a => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [T.expo_norm, one_mul]) (fun i v => (T.expo_continuous (z i) L v).comp (continuous_apply i)) x

lemma expoN_integrable (z : ν → Plane) (L : ℝ) {g : (ν → Mv) → ℂ} (hg : Integrable g) (x : T.HH ν) : Integrable fun a => g a • T.expoN z L a x :=
  hg.smul_bdd ‖x‖ (expoN_continuous z L x).aestronglyMeasurable (Eventually.of_forall fun a => (expoN_norm z L a x).le)

/-- The quantized function is given by the integral if the density is integrable. -/
lemma quant_apply (z : ν → Plane) (L : ℝ) {G : (ν → Pt) → ℂ} (h : Integrable (hatF G)) (x : T.HH ν) : T.quant z L G x = ∫ a, hatF G a • T.expoN z L a x := by
  let A₀ : T.HH ν →ₗ[ℂ] T.HH ν :=
    { toFun := fun x => ∫ a, hatF G a • T.expoN z L a x
      map_add' := fun x y => by
        rw [← integral_add (expoN_integrable z L h x) (expoN_integrable z L h y)]
        exact integral_congr_ae (Eventually.of_forall fun a => by beta_reduce; rw [map_add, smul_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun a => by beta_reduce; rw [map_smul, smul_comm]) }
  have hn : ∀ x, ‖A₀ x‖ ≤ (∫ a, ‖hatF G a‖) * ‖x‖ := fun x => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun a => by beta_reduce; rw [norm_smul, expoN_norm])
  have hex : ∃ A : T.HH ν →L[ℂ] T.HH ν, ∀ x, A x = ∫ a, hatF G a • T.expoN z L a x := ⟨A₀.mkContinuous _ hn, fun x => rfl⟩
  have e : T.quant z L G = hex.choose := by unfold ScalingLimit.quant; exact dite_eq_left hex
  rw [e]; exact hex.choose_spec x

lemma quant_norm_int (z : ν → Plane) (L : ℝ) {G : (ν → Pt) → ℂ} (h : Integrable (hatF G)) (x : T.HH ν) : ‖T.quant z L G x‖ ≤ (∫ a, ‖hatF G a‖) * ‖x‖ := by
  rw [quant_apply z L h]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun a => by beta_reduce; rw [norm_smul, expoN_norm])

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure]

/-- The product of `F` with the Fourier transform of `h`. -/
noncomputable def symG (F : (ν → Pt) → ℂ) (h : X → ℂ) (σ : X → ν → Mv) (l : ν → Pt) : ℂ := F l * ∫ a, h a * Complex.exp (Complex.I * (phase l (σ a) : ℂ))

variable {F : (ν → Pt) → ℂ} {h : X → ℂ} {σ : X → ν → Mv}

/-- The shifted density on the product space. -/
lemma shift_integrable (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hh : Integrable h) (hhc : Continuous h) (hσ : Continuous σ) :
    Integrable (fun p : (ν → Mv) × X => h p.2 * hatF F (p.1 - σ p.2)) (volume.prod volume) := by
  have := FiniteDimensional.proper ℝ X
  have hc : Continuous fun p : (ν → Mv) × X => h p.2 * hatF F (p.1 - σ p.2) := (hhc.comp continuous_snd).mul ((hatF_continuous hF.continuous hs).comp (continuous_fst.sub (hσ.comp continuous_snd)))
  have hi := hatF_integrable hF hs
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun a => (hi.comp_sub_right (σ a)).const_mul (h a), ?_⟩
  have e : (fun a : X => ∫ a' : ν → Mv, ‖h a * hatF F (a' - σ a)‖) = fun a => ‖h a‖ * ∫ a', ‖hatF F a'‖ := by
    funext a
    simp only [norm_mul]
    rw [integral_const_mul, integral_sub_right_eq_self (fun a' => ‖hatF F a'‖) (σ a)]
  rw [e]
  exact hh.norm.mul_const _

/-- **The density of a product with a Fourier transform** is a mean of shifted densities. -/
lemma hatF_symG (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hh : Integrable h) (hhc : Continuous h) (hσ : Continuous σ) (a' : ν → Mv) :
    hatF (symG F h σ) a' = ∫ a, h a * hatF F (a' - σ a) := by
  have := FiniteDimensional.proper ℝ X
  have hFi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hs
  have hph : Continuous fun p : (ν → Pt) × X => Complex.exp (-(Complex.I * (phase p.1 (a' - σ p.2) : ℂ))) := by
    have h1 : Continuous fun p : (ν → Pt) × X => phase p.1 (a' - σ p.2) := phase_continuous.comp (continuous_fst.prodMk (continuous_const.sub (hσ.comp continuous_snd)))
    fun_prop
  have hint : Integrable (Function.uncurry fun (l : ν → Pt) (a : X) => F l * h a * Complex.exp (-(Complex.I * (phase l (a' - σ a) : ℂ)))) (volume.prod volume) := by
    refine Integrable.mul_bdd (c := 1) (hFi.mul_prod hh) hph.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Complex.norm_exp]; simp
  have e1 : ∀ l : ν → Pt, symG F h σ l * Complex.exp (-(Complex.I * (phase l a' : ℂ))) = ∫ a, F l * h a * Complex.exp (-(Complex.I * (phase l (a' - σ a) : ℂ))) := fun l => by
    unfold symG
    rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    beta_reduce
    have h2 : phase l (a' - σ a) = phase l a' - phase l (σ a) := by
      have := phase_add_right l (a' - σ a) (σ a)
      rw [sub_add_cancel] at this; linarith
    rw [h2, mul_assoc (h a), ← Complex.exp_add, mul_assoc]
    congr 3; push_cast; ring
  unfold hatF
  simp only [e1]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [mul_left_comm, ← integral_const_mul (h a)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  beta_reduce; ring

lemma hatF_symG_integrable (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hh : Integrable h) (hhc : Continuous h) (hσ : Continuous σ) : Integrable (hatF (symG F h σ)) := by
  have h1 := (shift_integrable hF hs hh hhc hσ).integral_prod_left
  rwa [← funext (hatF_symG hF hs hh hhc hσ)] at h1

/-- **The quantization of a product with a Fourier transform.** -/
theorem quant_symG (z : ν → Plane) (L : ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hh : Integrable h) (hhc : Continuous h) (hσ : Continuous σ) (x : T.HH ν) :
    T.quant z L (symG F h σ) x = ∫ a, h a • ∫ a', hatF F a' • T.expoN z L (a' + σ a) x := by
  have := FiniteDimensional.proper ℝ X
  rw [quant_apply z L (hatF_symG_integrable hF hs hh hhc hσ)]
  have hint : Integrable (Function.uncurry fun (a' : ν → Mv) (a : X) => (h a * hatF F (a' - σ a)) • T.expoN z L a' x) (volume.prod volume) :=
    (shift_integrable hF hs hh hhc hσ).smul_bdd ‖x‖ (((expoN_continuous z L x).comp continuous_fst).aestronglyMeasurable) (Eventually.of_forall fun p => (expoN_norm z L p.1 x).le)
  have e1 : ∀ a', hatF (symG F h σ) a' • T.expoN z L a' x = ∫ a, (h a * hatF F (a' - σ a)) • T.expoN z L a' x := fun a' => by
    rw [hatF_symG hF hs hh hhc hσ, integral_smul_const]
  simp only [e1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [← integral_add_right_eq_self (fun a' => (h a * hatF F (a' - σ a)) • T.expoN z L a' x) (σ a), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun a' => ?_)
  beta_reduce
  rw [add_sub_cancel_right, mul_smul]

end quant

end IsingCompleteness.Spc
