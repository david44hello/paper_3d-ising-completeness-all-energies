-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Op

/-!
# The Fourier integrals of the calculus

The phase is a pairing of the space of the configurations `ν → Pt` with the space of the parameters `ν → Par` of the motions. The densities `hatF F` decrease fast, with bounds for sums over families, and `F` is the integral of its density.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace FourierTransform
open MeasureTheory Filter

/-- The parameters of the motion of one cluster. -/
abbrev Par := Vec3 × (ℝ × ℝ)

namespace Blk

instance haar_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddHaarMeasure
instance haar_vec3 : (volume : Measure Vec3).IsAddHaarMeasure := inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure
instance haar_par : (volume : Measure Par).IsAddHaarMeasure := inferInstanceAs ((volume : Measure Vec3).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure
instance haar_v2 : (volume : Measure (Graf.V2 × Graf.V2)).IsAddHaarMeasure := by
  have h1 : (volume : Measure Graf.V2).IsAddHaarMeasure := inferInstance
  have h2 : SFinite (volume : Measure Graf.V2) := inferInstance
  exact Measure.prod.instIsAddHaarMeasure volume volume
instance haar_pt : (volume : Measure Pt).IsAddHaarMeasure := by
  have h2 : SFinite (volume : Measure (Graf.V2 × Graf.V2)) := inferInstance
  exact Measure.prod.instIsAddHaarMeasure volume volume
instance sf_pt : SigmaFinite (volume : Measure Pt) := Measure.IsAddHaarMeasure.sigmaFinite volume
instance sf_par : SigmaFinite (volume : Measure Par) := Measure.IsAddHaarMeasure.sigmaFinite volume
instance borel_par : BorelSpace Par := inferInstanceAs (BorelSpace (Vec3 × (ℝ × ℝ)))
instance add_par : MeasurableAdd Par := ⟨fun c => (continuous_const.add continuous_id).measurable, fun c => (continuous_id.add continuous_const).measurable⟩
instance haar_conf {κ : Type} [Fintype κ] : (volume : Measure (κ → Pt)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : κ => (volume : Measure Pt)
instance haar_pars {κ : Type} [Fintype κ] : (volume : Measure (κ → Par)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : κ => (volume : Measure Par)
instance sf_conf {κ : Type} [Fintype κ] : SigmaFinite (volume : Measure (κ → Pt)) := Measure.IsAddHaarMeasure.sigmaFinite volume
instance sf_pars {κ : Type} [Fintype κ] : SigmaFinite (volume : Measure (κ → Par)) := Measure.IsAddHaarMeasure.sigmaFinite volume

instance borel_pars {κ : Type} [Fintype κ] : BorelSpace (κ → Par) := by
  have h1 : SecondCountableTopology Par := inferInstance
  exact Pi.borelSpace
instance neg_pars {κ : Type} [Fintype κ] : (volume : Measure (κ → Par)).IsNegInvariant := by
  have h1 : (volume : Measure (κ → Par)).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume

variable {ν : Type} [Fintype ν]

theorem abs_coord_le (x : Graf.V2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem abs_phase_le (l : ν → Pt) (a : ν → Par) : |phase l a| ≤ 5 * Fintype.card ν * ‖l‖ * ‖a‖ := by
  unfold phase
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i, |(l i).1 * (a i).1.2.2 - (l i).2.1 0 * (a i).1.1 - (l i).2.1 1 * (a i).1.2.1 + (l i).2.2 0 * (a i).2.1 + (l i).2.2 1 * (a i).2.2| ≤ 5 * (‖l‖ * ‖a‖) := fun i => by
    have hl := norm_le_pi_norm l i
    have ha := norm_le_pi_norm a i
    have l1 : |(l i).1| ≤ ‖l‖ := (norm_fst_le (l i)).trans hl
    have l2 : ‖(l i).2‖ ≤ ‖l‖ := (norm_snd_le (l i)).trans hl
    have l3 : ‖(l i).2.1‖ ≤ ‖l‖ := (norm_fst_le (l i).2).trans l2
    have l4 : ‖(l i).2.2‖ ≤ ‖l‖ := (norm_snd_le (l i).2).trans l2
    have a1 : ‖(a i).1‖ ≤ ‖a‖ := (norm_fst_le (a i)).trans ha
    have a2 : ‖(a i).2‖ ≤ ‖a‖ := (norm_snd_le (a i)).trans ha
    have a3 : |(a i).1.1| ≤ ‖a‖ := (norm_fst_le (a i).1).trans a1
    have a4 : ‖(a i).1.2‖ ≤ ‖a‖ := (norm_snd_le (a i).1).trans a1
    have a5 : |(a i).1.2.1| ≤ ‖a‖ := (norm_fst_le (a i).1.2).trans a4
    have a6 : |(a i).1.2.2| ≤ ‖a‖ := (norm_snd_le (a i).1.2).trans a4
    have a7 : |(a i).2.1| ≤ ‖a‖ := (norm_fst_le (a i).2).trans a2
    have a8 : |(a i).2.2| ≤ ‖a‖ := (norm_snd_le (a i).2).trans a2
    have key : ∀ x y : ℝ, |x| ≤ ‖l‖ → |y| ≤ ‖a‖ → |x * y| ≤ ‖l‖ * ‖a‖ := fun x y hx hy => by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
    have k1 := key _ _ l1 a6
    have k2 := key _ _ ((abs_coord_le _ 0).trans l3) a3
    have k3 := key _ _ ((abs_coord_le _ 1).trans l3) a5
    have k4 := key _ _ ((abs_coord_le _ 0).trans l4) a7
    have k5 := key _ _ ((abs_coord_le _ 1).trans l4) a8
    rw [abs_le] at *
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem phase_add_left (l l' : ν → Pt) (a : ν → Par) : phase (l + l') a = phase l a + phase l' a := by
  unfold phase
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply]
  ring

theorem phase_smul_left (c : ℝ) (l : ν → Pt) (a : ν → Par) : phase (c • l) a = c * phase l a := by
  unfold phase
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
  ring

theorem phase_add_right (l : ν → Pt) (a a' : ν → Par) : phase l (a + a') = phase l a + phase l a' := by
  unfold phase
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem phase_smul_right (c : ℝ) (l : ν → Pt) (a : ν → Par) : phase l (c • a) = c * phase l a := by
  unfold phase
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem phase_neg_right (l : ν → Pt) (a : ν → Par) : phase l (-a) = -phase l a := by
  have h := phase_smul_right (-1) l a
  rwa [neg_one_smul, neg_one_mul] at h

theorem phase_sub_right (l : ν → Pt) (a a' : ν → Par) : phase l (a - a') = phase l a - phase l a' := by
  rw [sub_eq_add_neg, phase_add_right, phase_neg_right, sub_eq_add_neg]

/-- The phase, divided by `2π`, as a continuous bilinear map. -/
noncomputable def phaseL (ν : Type) [Fintype ν] : (ν → Pt) →L[ℝ] (ν → Par) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun l a => (2 * Real.pi)⁻¹ * phase l a) (fun l l' a => by rw [phase_add_left, mul_add]) (fun c l a => by rw [phase_smul_left, smul_eq_mul]; ring)
    (fun l a a' => by rw [phase_add_right, mul_add]) (fun c l a => by rw [phase_smul_right, smul_eq_mul]; ring)) ((2 * Real.pi)⁻¹ * (5 * Fintype.card ν)) fun l a => by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← mul_assoc]; exact abs_phase_le l a

theorem phaseL_apply (l : ν → Pt) (a : ν → Par) : phaseL ν l a = (2 * Real.pi)⁻¹ * phase l a := rfl

theorem continuous_phase : Continuous fun p : (ν → Pt) × (ν → Par) => phase p.1 p.2 := by
  have h : (fun p : (ν → Pt) × (ν → Par) => phase p.1 p.2) = fun p => (2 * Real.pi) * phaseL ν p.1 p.2 := by
    funext p
    rw [phaseL_apply, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h]
  exact continuous_const.mul ((phaseL ν).continuous₂)

theorem char_phase (l : ν → Pt) (a : ν → Par) : ((Real.fourierChar (-(phaseL ν l a)) : Circle) : ℂ) = Complex.exp (-(Complex.I * (phase l a : ℂ))) := by
  rw [Real.fourierChar_apply, phaseL_apply]
  congr 1
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The constant in the density. -/
noncomputable def cF (ν : Type) [Fintype ν] : ℝ := ((2 * Real.pi) ^ (5 * Fintype.card ν))⁻¹

theorem cF_pos : 0 < cF ν := by unfold cF; positivity

theorem hatF_eq (F : (ν → Pt) → ℂ) (a : ν → Par) : hatF F a = (cF ν : ℂ) * VectorFourier.fourierIntegral Real.fourierChar volume (phaseL ν).toLinearMap₁₂ F a := by
  unfold hatF cF VectorFourier.fourierIntegral
  push_cast
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  change F l * _ = Real.fourierChar (-(phaseL ν l a)) • F l
  rw [Circle.smul_def, char_phase, smul_eq_mul, mul_comm]

/-- The unit vectors of the configurations that see the size of a parameter. -/
theorem exists_dir (a : ν → Par) : a = 0 ∨ ∃ e : ν → Pt, ‖e‖ ≤ 1 ∧ |phase e a| = ‖a‖ := by
  classical
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hne : Nonempty ν := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ha (Subsingleton.elim _ _)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖a i‖) Finset.univ_nonempty
  have h1 : ‖a‖ = ‖a i‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ _)) (norm_le_pi_norm a i)
  -- one of the five coordinates has the size of the vector
  have key : ∀ e : Pt, ‖e‖ ≤ 1 → |e.1 * (a i).1.2.2 - e.2.1 0 * (a i).1.1 - e.2.1 1 * (a i).1.2.1 + e.2.2 0 * (a i).2.1 + e.2.2 1 * (a i).2.2| = ‖a i‖ →
      ∃ e : ν → Pt, ‖e‖ ≤ 1 ∧ |phase e a| = ‖a‖ := fun e he h => by
    refine ⟨Pi.single i e, ?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      by_cases hj : j = i
      · subst hj; rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, norm_zero]; exact zero_le_one
    · unfold phase
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, h, h1]
  have hs : ∀ j : Fin 2, ‖(EuclideanSpace.single j (1 : ℝ) : Graf.V2)‖ ≤ 1 := fun j => by simp
  have h0 : ‖(0 : Graf.V2)‖ ≤ 1 := by simp
  have hp : ∀ (x : ℝ) (y z : Graf.V2), |x| ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖((x, y, z) : Pt)‖ ≤ 1 := fun x y z hx hy hz => by
    rw [Prod.norm_def, Prod.norm_def]; exact max_le hx (max_le hy hz)
  have hn : ‖a i‖ = |(a i).1.1| ∨ ‖a i‖ = |(a i).1.2.1| ∨ ‖a i‖ = |(a i).1.2.2| ∨ ‖a i‖ = |(a i).2.1| ∨ ‖a i‖ = |(a i).2.2| := by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    rcases max_choice (max |(a i).1.1| (max |(a i).1.2.1| |(a i).1.2.2|)) (max |(a i).2.1| |(a i).2.2|) with h | h <;> rw [h]
    · rcases max_choice |(a i).1.1| (max |(a i).1.2.1| |(a i).1.2.2|) with h | h <;> rw [h]
      · exact Or.inl rfl
      · rcases max_choice |(a i).1.2.1| |(a i).1.2.2| with h | h <;> rw [h] <;> simp
    · rcases max_choice |(a i).2.1| |(a i).2.2| with h | h <;> rw [h] <;> simp
  rcases hn with h | h | h | h | h
  · exact key (0, EuclideanSpace.single 0 1, 0) (hp _ _ _ (by simp) (hs 0) h0) (by rw [h]; simp)
  · exact key (0, EuclideanSpace.single 1 1, 0) (hp _ _ _ (by simp) (hs 1) h0) (by rw [h]; simp)
  · exact key (1, 0, 0) (hp _ _ _ (by simp) h0 h0) (by rw [h]; simp)
  · exact key (0, 0, EuclideanSpace.single 0 1) (hp _ _ _ (by simp) h0 (hs 0)) (by rw [h]; simp)
  · exact key (0, 0, EuclideanSpace.single 1 1) (hp _ _ _ (by simp) h0 (hs 1)) (by rw [h]; simp)

/-- One integration by parts for every power of the parameter. -/
theorem pow_mul_hatF_le {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (N : ℕ) (a : ν → Par) :
    ‖a‖ ^ N * ‖hatF F a‖ ≤ cF ν * ∫ l, ‖iteratedFDeriv ℝ N F l‖ := by
  have hint : ∀ n : ℕ, Integrable (iteratedFDeriv ℝ n F) volume := fun n =>
    (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport (hs.iteratedFDeriv n)
  have h0 : ∀ e : ν → Pt, ‖e‖ ≤ 1 → |phase e a| ^ N * ‖hatF F a‖ ≤ cF ν * ∫ l, ‖iteratedFDeriv ℝ N F l‖ := fun e he => by
    have h1 := congrFun (VectorFourier.fourierIntegral_iteratedFDeriv (phaseL ν) (μ := volume) (N := ⊤) hF (fun n _ => hint n) (n := N) (by exact_mod_cast le_top)) a
    have h2 := congrArg (fun A => A fun _ => e) h1
    simp only [VectorFourier.fourierPowSMulRight_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h3 : ‖(VectorFourier.fourierIntegral Real.fourierChar volume (phaseL ν).toLinearMap₁₂ (iteratedFDeriv ℝ N F) a) fun _ => e‖ ≤ ∫ l, ‖iteratedFDeriv ℝ N F l‖ := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans ?_
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    rw [h2] at h3
    rw [hatF_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg cF_pos.le]
    rw [norm_smul, norm_smul, norm_pow, norm_pow] at h3
    have h4 : ‖-(2 * (Real.pi : ℂ) * Complex.I)‖ ^ N * ‖(-(phaseL ν).flip) a e‖ ^ N = |phase e a| ^ N := by
      rw [← mul_pow]
      congr 1
      have : (-(phaseL ν).flip) a e = -((2 * Real.pi)⁻¹ * phase e a) := rfl
      rw [this, norm_neg, norm_neg, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, Real.norm_eq_abs, abs_mul,
        abs_of_pos (a := (2 * Real.pi)⁻¹) (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [← mul_assoc, h4] at h3
    calc _ = cF ν * (|phase e a| ^ N * ‖VectorFourier.fourierIntegral Real.fourierChar volume (phaseL ν).toLinearMap₁₂ F a‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 cF_pos.le
  rcases exists_dir a with ha | ⟨e, he, h⟩
  · subst ha
    have h1 := h0 0 (by simp)
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simpa using h1
    · rw [norm_zero, zero_pow hN.ne', zero_mul]
      exact mul_nonneg cF_pos.le (integral_nonneg fun _ => norm_nonneg _)
  · rw [← h]; exact h0 e he

/-- The densities of a family decrease fast, with one bound for the sum. -/
theorem sum_hatF_le {J : Type} (F : J → (ν → Pt) → ℂ) (s : Finset J) (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (R : ℝ) (hR : ∀ j l, F j l ≠ 0 → ‖l‖ ≤ R) (N : ℕ) (B : ℝ)
    (hB : ∀ l, ∑ j ∈ s, ‖iteratedFDeriv ℝ N (F j) l‖ ≤ B) (a : ν → Par) :
    ‖a‖ ^ N * ∑ j ∈ s, ‖hatF (F j) a‖ ≤ cF ν * volume.real (Metric.closedBall (0 : ν → Pt) R) * B := by
  have hts : ∀ j, tsupport (F j) ⊆ Metric.closedBall 0 R := fun j => closure_minimal (fun l hl => by simpa using hR j l hl) Metric.isClosed_closedBall
  have hs : ∀ j, HasCompactSupport (F j) := fun j => (isCompact_closedBall (0 : ν → Pt) R).of_isClosed_subset (isClosed_tsupport _) (hts j)
  have hint : ∀ j, Integrable (fun l => ‖iteratedFDeriv ℝ N (F j) l‖) volume := fun j =>
    (((hF j).continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport ((hs j).iteratedFDeriv N)).norm
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => pow_mul_hatF_le (hF j) (hs j) N a).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hint j, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cF_pos.le
  have h1 : ∫ l, ∑ j ∈ s, ‖iteratedFDeriv ℝ N (F j) l‖ = ∫ l in Metric.closedBall (0 : ν → Pt) R, ∑ j ∈ s, ‖iteratedFDeriv ℝ N (F j) l‖ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun l hl => ?_).symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have : l ∉ tsupport (iteratedFDeriv ℝ N (F j)) := fun h => hl (hts j (tsupport_iteratedFDeriv_subset N h))
    rw [image_eq_zero_of_notMem_tsupport this, norm_zero]
  rw [h1]
  have h2 := setIntegral_mono_on (μ := volume) (s := Metric.closedBall (0 : ν → Pt) R) (f := fun l => ∑ j ∈ s, ‖iteratedFDeriv ℝ N (F j) l‖) (g := fun _ => B)
    ((integrable_finsetSum _ fun j _ => hint j).integrableOn) (by
      refine integrableOn_const ?_
      exact (measure_closedBall_lt_top).ne) Metric.isClosed_closedBall.measurableSet fun l _ => hB l
  refine h2.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul]

end Blk

end IsingCompleteness
