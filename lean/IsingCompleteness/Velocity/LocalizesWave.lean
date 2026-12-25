-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Real.Pi.Bounds
public import IsingCompleteness.Velocity.MainWave

/-!
# The evolution of a particle with velocities in a compact set

The wave function of `exists_wave` with a cutoff in the velocities: it is one on the velocities in `K` and vanishes outside of a small neighborhood of `K`. Then the wave function at the time `t` is smaller than
every power outside of a neighborhood of `t K` (`HR.good_pkt`, integration by parts).
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace ContDiff FourierTransform
open MeasureTheory Filter HR

/-! ### The cutoff -/

lemma om_pos {μ : ℝ} (hμ : 0 < μ) (ξ : Graf.V2) : 0 < om μ ξ := Real.sqrt_pos.2 (by positivity)

lemma om_eq_omega (μ : ℝ) (ξ : Graf.V2) : om μ ξ = omega μ (2 * Real.pi * ξ 0, 2 * Real.pi * ξ 1) := by
  unfold om omega
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- The velocity of the momentum `2π ξ`. -/
noncomputable def vq (μ : ℝ) (ξ : Graf.V2) : ℝ × ℝ := (2 * Real.pi * ξ 0 / om μ ξ, 2 * Real.pi * ξ 1 / om μ ξ)

lemma continuous_vq {μ : ℝ} (hμ : 0 < μ) : Continuous (vq μ) := by
  have h1 := (om_smooth hμ).continuous
  have h2 : ∀ ξ, om μ ξ ≠ 0 := fun ξ => (om_pos hμ ξ).ne'
  unfold vq
  exact ((by fun_prop : Continuous fun ξ : Graf.V2 => 2 * Real.pi * ξ 0).div h1 h2).prodMk ((by fun_prop : Continuous fun ξ : Graf.V2 => 2 * Real.pi * ξ 1).div h1 h2)

/-- A smooth cutoff in the momenta that is one on the velocities in `K` and vanishes unless the velocity is close to `K`. -/
lemma exists_velocity_cut {μ : ℝ} (hμ : 0 < μ) (Y : ℝ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : Graf.V2 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) ∧ (∀ ξ, ‖ξ‖ ≤ Y → vq μ ξ ∈ K → χ ξ = 1) ∧
      ∀ ξ ∈ tsupport χ, vq μ ξ ∈ Metric.cthickening δ K := by
  have hv := continuous_vq hμ
  have hs : IsOpen (Metric.ball (0 : Graf.V2) (|Y| + 1) ∩ vq μ ⁻¹' Metric.thickening δ K) := Metric.isOpen_ball.inter (Metric.isOpen_thickening.preimage hv)
  have ht : IsClosed (Metric.closedBall (0 : Graf.V2) |Y| ∩ vq μ ⁻¹' K) := Metric.isClosed_closedBall.inter (hK.isClosed.preimage hv)
  have hts : Metric.closedBall (0 : Graf.V2) |Y| ∩ vq μ ⁻¹' K ⊆ Metric.ball (0 : Graf.V2) (|Y| + 1) ∩ vq μ ⁻¹' Metric.thickening δ K :=
    Set.inter_subset_inter (Metric.closedBall_subset_ball (by linarith)) (Set.preimage_mono (Metric.self_subset_thickening hδ K))
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hs ht hts
  have hsub : tsupport χ ⊆ Metric.closedBall (0 : Graf.V2) (|Y| + 1) ∩ vq μ ⁻¹' Metric.cthickening δ K := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.inter (Metric.isClosed_cthickening.preimage hv))
    rw [h3]
    exact Set.inter_subset_inter Metric.ball_subset_closedBall (Set.preimage_mono (Metric.thickening_subset_cthickening δ K))
  refine ⟨χ, h1, (isCompact_closedBall (0 : Graf.V2) (|Y| + 1)).of_isClosed_subset (isClosed_tsupport _) (hsub.trans Set.inter_subset_left), fun ξ => h2 ⟨ξ, rfl⟩,
    fun ξ hξ hξ' => (h4 ξ).1 ⟨mem_closedBall_zero_iff.2 (hξ.trans (le_abs_self Y)), hξ'⟩, fun ξ hξ => (hsub hξ).2⟩

/-! ### The transform of the wave -/

/-- The momentum of `k`, divided by `2π`. -/
noncomputable def xi (k : Vec3) : Graf.V2 := !₂[k.1 / (2 * Real.pi), k.2.1 / (2 * Real.pi)]

lemma xi_zero (k : Vec3) : 2 * Real.pi * xi k 0 = k.1 := by
  have : 2 * Real.pi ≠ 0 := by positivity
  simp only [xi, PiLp.toLp_apply, Matrix.cons_val_zero]
  field_simp

lemma xi_one (k : Vec3) : 2 * Real.pi * xi k 1 = k.2.1 := by
  have : 2 * Real.pi ≠ 0 := by positivity
  have h1 : xi k 1 = k.2.1 / (2 * Real.pi) := rfl
  rw [h1]
  field_simp

lemma om_xi (μ : ℝ) (k : Vec3) : om μ (xi k) = omega μ (k.1, k.2.1) := by
  rw [om_eq_omega, xi_zero, xi_one]

lemma vq_xi (μ : ℝ) (k : Vec3) : vq μ (xi k) = velocity μ k := by
  rw [vq, om_xi, xi_zero, xi_one, velocity]

lemma norm_xi_le {k : Vec3} {Y : ℝ} (h : k.1 ^ 2 + k.2.1 ^ 2 ≤ Y ^ 2) : ‖xi k‖ ≤ |Y| := by
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
  rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h1 := xi_zero k
  have h2 := xi_one k
  have h3 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  rw [← h1, ← h2] at h
  nlinarith [sq_nonneg (xi k 0), sq_nonneg (xi k 1)]

section wave
variable {χ : Graf.V2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {μ : ℝ} (hμ : 0 < μ)
include hχ hc hμ

lemma hat_wG (t : ℝ) (k : Vec3) : hat (wG χ μ t) k = wv χ μ t (xi k) := by
  obtain ⟨g, f, hf, hg, hgf⟩ := wG_schwartz hχ hc hμ t
  rw [← hf, ← hgf, Real.fourier_eq']
  unfold hat
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only
  rw [← hg, smul_eq_mul, mul_comm]
  congr 1
  unfold ph
  congr 1
  have h2 : -2 * Real.pi * ⟪b, xi k⟫_ℝ = mink k (sp b) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, mink, sp]
    rw [← xi_zero k, ← xi_one k]
    ring
  rw [h2]; ring

/-! ### The wave as a packet in space-time -/

/-- The phase, with the momenta in units of `2π`. -/
noncomputable def hq (μ : ℝ) (k : Vec3) : ℝ := hr μ (2 * Real.pi * k.1, 2 * Real.pi * k.2.1, k.2.2)

/-- The scaling of the momenta. -/
noncomputable def scl : Vec3 →L[ℝ] Vec3 :=
  ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((2 * Real.pi) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

omit hχ hc hμ in
lemma scl_apply (k : Vec3) : scl k = (2 * Real.pi * k.1, 2 * Real.pi * k.2.1, k.2.2) := rfl

omit hχ hc in
lemma hq_smooth : ContDiff ℝ ∞ (hq μ) := (contDiff_hr hμ).comp scl.contDiff

omit hχ hc in
lemma vel_hq (k : Vec3) : vel (hq μ) k = (2 * Real.pi * (vq μ !₂[k.1, k.2.1]).1, 2 * Real.pi * (vq μ !₂[k.1, k.2.1]).2, (1 : ℝ)) := by
  have h1 : fderiv ℝ (hq μ) k = (fderiv ℝ (hr μ) (scl k)).comp scl := by
    have h2 : DifferentiableAt ℝ (hr μ) (scl k) := ((contDiff_hr hμ).differentiable (by simp)).differentiableAt
    have h3 := h2.hasFDerivAt.comp k scl.hasFDerivAt
    exact h3.fderiv
  have h4 := vel_hr hμ (scl k)
  have h5 : velocity μ (scl k) = vq μ !₂[k.1, k.2.1] := by
    rw [vq, om_eq_omega, velocity]
    simp only [scl_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h5] at h4
  have a1 := congrArg (fun p : Vec3 => p.1) h4
  have a2 := congrArg (fun p : Vec3 => p.2.1) h4
  have a3 := congrArg (fun p : Vec3 => p.2.2) h4
  simp only [vel] at a1 a2 a3
  have e1 : scl (1, 0, 0) = (2 * Real.pi) • ((1, 0, 0) : Vec3) := by simp [scl_apply]
  have e2 : scl (0, 1, 0) = (2 * Real.pi) • ((0, 1, 0) : Vec3) := by simp [scl_apply]
  have e3 : scl (0, 0, 1) = ((0, 0, 1) : Vec3) := by simp [scl_apply]
  unfold vel
  rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2, e3, map_smul, map_smul, a3, ← a1, ← a2, smul_eq_mul, smul_eq_mul, mul_neg, mul_neg]

/-- The momenta and the energy as coordinates of space-time. -/
noncomputable def coordE : Graf.V2 × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc

omit hχ hc hμ in
lemma coordE_apply (p : Graf.V2 × ℝ) : coordE p = (p.1 0, p.1 1, p.2) := rfl

omit hχ hc hμ in
lemma coordE_mp : MeasurePreserving coordE volume volume := by
  have h1 : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow) (volume : Measure Graf.V2) (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have h2 := h1.prod (MeasurePreserving.id (volume : Measure ℝ))
  exact (measurePreserving_prodAssoc volume volume volume).comp h2

/-- A smooth function of the energy with compact support and the integral one. -/
noncomputable def bmp : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The amplitude of the packet. -/
noncomputable def ampl (χ : Graf.V2 → ℝ) (k : Vec3) : ℂ := (χ !₂[k.1, k.2.1] : ℂ) * ((bmp.normed volume k.2.2 : ℝ) : ℂ)

omit hχ hc hμ in
lemma continuous_plane : Continuous fun k : Vec3 => (!₂[k.1, k.2.1] : Graf.V2) := by fun_prop

omit hc hμ in
lemma ampl_smooth : ContDiff ℝ ∞ (ampl χ) := by
  have h1 : ContDiff ℝ ∞ fun k : Vec3 => (!₂[k.1, k.2.1] : Graf.V2) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun k : Vec3 => bmp.normed volume k.2.2 := (bmp.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_snd.comp contDiff_snd)
  exact (Complex.ofRealCLM.contDiff.comp (hχ.comp h1)).mul (Complex.ofRealCLM.contDiff.comp h2)

omit hχ hc hμ in
lemma ampl_tsupport : tsupport (ampl χ) ⊆ {k : Vec3 | !₂[k.1, k.2.1] ∈ tsupport χ ∧ k.2.2 ∈ Metric.closedBall (0 : ℝ) 2} := by
  refine closure_minimal (fun k hk => ?_) (((isClosed_tsupport χ).preimage continuous_plane).inter (Metric.isClosed_closedBall.preimage (by fun_prop : Continuous fun k : Vec3 => k.2.2)))
  have h1 : (χ !₂[k.1, k.2.1] : ℂ) ≠ 0 := left_ne_zero_of_mul hk
  have h2 : ((bmp.normed volume k.2.2 : ℝ) : ℂ) ≠ 0 := right_ne_zero_of_mul hk
  refine ⟨subset_tsupport _ (by exact_mod_cast h1), ?_⟩
  have h3 : k.2.2 ∈ Function.support (bmp.normed volume) := by exact_mod_cast h2
  rw [bmp.support_normed_eq] at h3
  exact Metric.ball_subset_closedBall h3

omit hχ hμ in
lemma ampl_compact : HasCompactSupport (ampl χ) := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : Vec3) (max r 2)).of_isClosed_subset (isClosed_tsupport _) fun k hk => ?_
  obtain ⟨h1, h2⟩ := ampl_tsupport hk
  have h3 := mem_closedBall_zero_iff.1 (hr h1)
  have h4 := PiLp.norm_apply_le (!₂[k.1, k.2.1] : Graf.V2) 0
  have h5 := PiLp.norm_apply_le (!₂[k.1, k.2.1] : Graf.V2) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4 h5
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
  exact max_le ((h4.trans h3).trans (le_max_left _ _)) (max_le ((h5.trans h3).trans (le_max_left _ _)) ((mem_closedBall_zero_iff.1 h2).trans (le_max_right _ _)))

omit hχ hc hμ in
/-- **The wave function is a packet** at the space-time point `(2π b, t)`. -/
lemma wG_eq_pkt (t : ℝ) (b : Graf.V2) : wG χ μ t b = pkt (hq μ) (ampl χ) t (2 * Real.pi * b 0, 2 * Real.pi * b 1, t) := by
  unfold wG pkt
  rw [Real.fourierInv_eq', ← coordE_mp.integral_comp' (fun k : Vec3 => ampl χ k * Complex.exp (Complex.I * ((t * hq μ k - mink k (2 * Real.pi * b 0, 2 * Real.pi * b 1, t) : ℝ) : ℂ)))]
  have h1 : ∀ p : Graf.V2 × ℝ, ampl χ (coordE p) * Complex.exp (Complex.I * ((t * hq μ (coordE p) - mink (coordE p) (2 * Real.pi * b 0, 2 * Real.pi * b 1, t) : ℝ) : ℂ)) =
      (Complex.exp (((2 * Real.pi * ⟪p.1, b⟫_ℝ : ℝ) : ℂ) * Complex.I) • wv χ μ t p.1) * ((bmp.normed volume p.2 : ℝ) : ℂ) := fun p => by
    have e0 : (!₂[p.1 0, p.1 1] : Graf.V2) = p.1 := by
      ext i; fin_cases i <;> rfl
    rw [coordE_apply, ampl]
    simp only [e0]
    have e1 : t * hq μ (p.1 0, p.1 1, p.2) - mink (p.1 0, p.1 1, p.2) (2 * Real.pi * b 0, 2 * Real.pi * b 1, t) = 2 * Real.pi * ⟪p.1, b⟫_ℝ + -(t * om μ p.1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, om_eq_omega]
      simp only [RCLike.inner_apply, conj_trivial, mink, hq, hr]
      ring
    rw [e1, wv, ph, smul_eq_mul, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I ((2 * Real.pi * ⟪p.1, b⟫_ℝ : ℝ) : ℂ)]
    ring
  rw [integral_congr_ae (Eventually.of_forall h1)]
  have h2 := integral_prod_mul (μ := (volume : Measure Graf.V2)) (ν := (volume : Measure ℝ)) (fun v : Graf.V2 => Complex.exp (((2 * Real.pi * ⟪v, b⟫_ℝ : ℝ) : ℂ) * Complex.I) • wv χ μ t v)
    (fun s : ℝ => ((bmp.normed volume s : ℝ) : ℂ))
  have h3 : ∫ s : ℝ, ((bmp.normed volume s : ℝ) : ℂ) = 1 := by
    rw [integral_complex_ofReal, bmp.integral_normed, Complex.ofReal_one]
  rw [h3, mul_one] at h2
  exact h2.symm

/-- **Decay away from the velocities of the cutoff.** -/
lemma wG_far {K : Set (ℝ × ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (hsupp : ∀ ξ ∈ tsupport χ, vq μ ξ ∈ Metric.cthickening δ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b : Graf.V2, (¬ ∃ v ∈ K, dist ((b 0, b 1) : ℝ × ℝ) (t • v) ≤ 2 * δ * t) → ‖wG χ μ t b‖ ≤ C / (1 + t + ‖b‖) ^ 4 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hgood := good_pkt (hq_smooth hμ) (ampl_smooth hχ) (ampl_compact hc)
  obtain ⟨C, hC⟩ := hgood.decay (2 * Real.pi * δ) 4 (by positivity)
  refine ⟨|C|, abs_nonneg _, fun t ht b hb => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hfar : Far (vel (hq μ) '' tsupport (ampl χ)) (2 * Real.pi * δ) t (2 * Real.pi * b 0, 2 * Real.pi * b 1, t) := by
    rintro ⟨w, hw, hwt⟩
    rw [hgood.cpt.cthickening_eq_biUnion_closedBall (by positivity)] at hw
    obtain ⟨q, ⟨k, hk, rfl⟩, hwq⟩ := Set.mem_iUnion₂.1 hw
    have h1 := hsupp _ (ampl_tsupport hk).1
    rw [hK.cthickening_eq_biUnion_closedBall hδ.le] at h1
    obtain ⟨v, hv, hvq⟩ := Set.mem_iUnion₂.1 h1
    refine hb ⟨v, hv, ?_⟩
    rw [vel_hq hμ, Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hwq
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hvq
    have a1 : 2 * Real.pi * b 0 = t * w.1 := congrArg (fun p : Vec3 => p.1) hwt
    have a2 : 2 * Real.pi * b 1 = t * w.2.1 := congrArg (fun p : Vec3 => p.2.1) hwt
    have key : ∀ β ω' q' v' : ℝ, 2 * Real.pi * β = t * ω' → |ω' - 2 * Real.pi * q'| ≤ 2 * Real.pi * δ → |q' - v'| ≤ δ → |β - t * v'| ≤ 2 * δ * t := fun β ω' q' v' c1 c2 c3 => by
      have d1 : 2 * Real.pi * (β - t * v') = t * (ω' - 2 * Real.pi * q') + 2 * Real.pi * (t * (q' - v')) := by linear_combination c1
      have d2 : 2 * Real.pi * |β - t * v'| ≤ 2 * Real.pi * (2 * δ * t) := by
        have d0 : 2 * Real.pi * |β - t * v'| = |2 * Real.pi * (β - t * v')| := by rw [abs_mul (2 * Real.pi), abs_of_pos hpi]
        have d3 : |t * (ω' - 2 * Real.pi * q')| ≤ t * (2 * Real.pi * δ) := by
          rw [abs_mul, abs_of_pos ht0]
          exact mul_le_mul_of_nonneg_left c2 ht0.le
        have d4 : |2 * Real.pi * (t * (q' - v'))| ≤ 2 * Real.pi * (t * δ) := by
          rw [abs_mul (2 * Real.pi), abs_of_pos hpi, abs_mul, abs_of_pos ht0]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c3 ht0.le) hpi.le
        rw [d0, d1]
        refine ((abs_add_le _ _).trans (add_le_add d3 d4)).trans (le_of_eq ?_)
        ring
      exact le_of_mul_le_mul_left d2 hpi
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (key _ _ _ _ a1 hwq.1 hvq.1) (key _ _ _ _ a2 hwq.2.1 hvq.2)
  rw [wG_eq_pkt]
  refine (hC t _ hfar).trans ?_
  have h2 : ‖b‖ ≤ ‖((2 * Real.pi * b 0, 2 * Real.pi * b 1, t) : Vec3)‖ := by
    set N := ‖((2 * Real.pi * b 0, 2 * Real.pi * b 1, t) : Vec3)‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have e1 : ‖2 * Real.pi * b 0‖ ≤ N := by rw [hN, Prod.norm_def]; exact le_max_left _ _
    have e2 : ‖2 * Real.pi * b 1‖ ≤ N := by rw [hN, Prod.norm_def, Prod.norm_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    refine (sq_le_sq₀ (norm_nonneg _) hN0).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [Real.norm_eq_abs] at e1 e2
    have e3 := sq_le_sq' (by linarith [neg_abs_le (2 * Real.pi * b 0)]) ((le_abs_self _).trans e1)
    have e4 := sq_le_sq' (by linarith [neg_abs_le (2 * Real.pi * b 1)]) ((le_abs_self _).trans e2)
    have e5 : (2 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [mul_pow] at e3 e4
    nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
  rw [abs_of_pos ht0]
  have h3 : 0 < 1 + t + ‖b‖ := by positivity
  calc C / (1 + t + ‖((2 * Real.pi * b 0, 2 * Real.pi * b 1, t) : Vec3)‖) ^ 4 ≤ |C| / (1 + t + ‖((2 * Real.pi * b 0, 2 * Real.pi * b 1, t) : Vec3)‖) ^ 4 := by
        gcongr; exact le_abs_self C
    _ ≤ |C| / (1 + t + ‖b‖) ^ 4 := by gcongr

end wave

/-- **The wave packet of a particle with velocities in the compact set `K`.** -/
theorem exists_wave_in {μ : ℝ} (hμ : 0 < μ) (Y : ℝ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℝ → Graf.V2 → ℂ, (∀ t, Integrable (G t)) ∧ (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖G t b‖ ≤ C * t ^ n) ∧ (∀ t k, ‖hat (G t) k‖ ≤ 1) ∧
      (∀ (t : ℝ) (k : Vec3), k.1 ^ 2 + k.2.1 ^ 2 ≤ Y ^ 2 → velocity μ k ∈ K → hat (G t) k = ph (-(t * omega μ (k.1, k.2.1)))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b : Graf.V2, (¬ ∃ v ∈ K, dist ((b 0, b 1) : ℝ × ℝ) (t • v) ≤ 2 * δ * t) → ‖G t b‖ ≤ C / (1 + t + ‖b‖) ^ 4 := by
  obtain ⟨χ, hs, hcs, h01, h1, hsupp⟩ := exists_velocity_cut hμ |Y| hK hδ
  refine ⟨wG χ μ, fun t => ?_, fun n => wG_decay hs hcs hμ n, fun t k => ?_, fun t k hk hv => ?_, wG_far hs hcs hμ hK hδ hsupp⟩
  · obtain ⟨g, f, hf, hg, hgf⟩ := wG_schwartz hs hcs hμ t
    exact (funext hg : (g : Graf.V2 → ℂ) = wG χ μ t) ▸ g.integrable
  · rw [hat_wG hs hcs hμ, wv, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg (h01 _).1]
    exact (h01 _).2
  · rw [hat_wG hs hcs hμ, wv, h1 _ (norm_xi_le hk) (by rw [vq_xi]; exact hv), Complex.ofReal_one, one_mul, om_xi]

end IsingCompleteness.VelMain
