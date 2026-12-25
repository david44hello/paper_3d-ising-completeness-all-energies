-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainWave
public import IsingCompleteness.Proofs.SpanDeriv

/-!
# Wave packets with velocities in an open set

If the velocities of a particle of mass `μ` with the momenta in the compact set `Mo` lie in the open set `W`, the function `G_t` in `e^{-itH} = ∫ G_t(b) U(b) db` can be chosen negligible outside of `t W`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace ContDiff FourierTransform Pointwise
open MeasureTheory Filter HR

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-- A pair of numbers divided by `2π`, as a vector of the plane. -/
noncomputable def xiOf (p : ℝ × ℝ) : Graf.V2 := !₂[p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]

/-- The momentum `2π ξ`. -/
noncomputable def momOf (ξ : Graf.V2) : ℝ × ℝ := (2 * Real.pi * ξ 0, 2 * Real.pi * ξ 1)

lemma xiOf_momOf (ξ : Graf.V2) : xiOf (momOf ξ) = ξ := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  ext i
  fin_cases i
  · change 2 * Real.pi * ξ 0 / (2 * Real.pi) = ξ 0
    field_simp
  · change 2 * Real.pi * ξ 1 / (2 * Real.pi) = ξ 1
    field_simp

lemma momOf_xiOf (p : ℝ × ℝ) : momOf (xiOf p) = p := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  ext
  · change 2 * Real.pi * (p.1 / (2 * Real.pi)) = p.1
    field_simp
  · change 2 * Real.pi * (p.2 / (2 * Real.pi)) = p.2
    field_simp

lemma xiOf_contDiff : ContDiff ℝ ∞ xiOf := by
  refine (contDiff_euclidean).2 fun i => ?_
  fin_cases i
  · exact contDiff_fst.div_const _
  · exact contDiff_snd.div_const _

lemma momOf_continuous : Continuous momOf := by unfold momOf; fun_prop

lemma om_eq (μ : ℝ) (ξ : Graf.V2) : om μ ξ = omega μ (momOf ξ) := by
  unfold om omega momOf
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The integral of a product of a function of the momentum and of a function of the energy. -/
lemma integral_split (f : ℝ × ℝ → ℂ) (ρ : ℝ → ℂ) : ∫ k : Vec3, f (k.1, k.2.1) * ρ k.2.2 = (∫ p, f p) * ∫ e, ρ e := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)).integral_comp' (g := fun k : Vec3 => f (k.1, k.2.1) * ρ k.2.2)
  have h2 : ∫ k : Vec3, f (k.1, k.2.1) * ρ k.2.2 = ∫ z : (ℝ × ℝ) × ℝ, f z.1 * ρ z.2 ∂((volume.prod volume).prod volume) := h1.symm
  rw [h2]
  exact integral_prod_mul f ρ

/-- The cutoff of the packet on energies and momenta. -/
noncomputable def cutK (χ : Graf.V2 → ℝ) (ρ : ℝ → ℝ) (k : Vec3) : ℂ := (χ (xiOf (k.1, k.2.1)) : ℂ) * (ρ k.2.2 : ℂ)

section packet
variable {χ : Graf.V2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {μ : ℝ}

include hχ hρ in
lemma cutK_smooth : ContDiff ℝ ∞ (cutK χ ρ) :=
  (Complex.ofRealCLM.contDiff.comp (hχ.comp (xiOf_contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun k : Vec3 => (k.1, k.2.1))))).mul (Complex.ofRealCLM.contDiff.comp (hρ.comp (by fun_prop)))

include hc hρc in
lemma cutK_support : HasCompactSupport (cutK χ ρ) ∧ ∀ k ∈ tsupport (cutK χ ρ), xiOf (k.1, k.2.1) ∈ tsupport χ := by
  let Φ : Graf.V2 × ℝ → Vec3 := fun z => ((momOf z.1).1, (momOf z.1).2, z.2)
  have hΦ : Continuous Φ := by
    have := momOf_continuous
    fun_prop
  have hK : IsCompact (Φ '' (tsupport χ ×ˢ tsupport ρ)) := (hc.isCompact.prod hρc.isCompact).image hΦ
  have hsub : tsupport (cutK χ ρ) ⊆ Φ '' (tsupport χ ×ˢ tsupport ρ) := by
    refine closure_minimal (fun k hk => ?_) hK.isClosed
    have h1 : χ (xiOf (k.1, k.2.1)) ≠ 0 := fun h => hk (by simp [cutK, h])
    have h2 : ρ k.2.2 ≠ 0 := fun h => hk (by simp [cutK, h])
    refine ⟨(xiOf (k.1, k.2.1), k.2.2), ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, ?_⟩
    simp only [Φ, momOf_xiOf]
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) hsub, fun k hk => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hsub hk
  change xiOf (momOf z.1) ∈ tsupport χ
  rw [xiOf_momOf]
  exact hz.1

/-- The packet at the time `t` is a multiple of the function `G_t`. -/
lemma out_wG_eq_pkt (hρ1 : ∫ e, ρ e = 1) (χ : Graf.V2 → ℝ) : ∃ c : ℝ, ∀ (t : ℝ) (b : Graf.V2), wG χ μ t b = (c : ℂ) * pkt (hr μ) (cutK χ ρ) t (b 0, b 1, t) := by
  have hall : ∀ f : ℝ × ℝ → ℂ, ∫ ξ : Graf.V2, f (momOf ξ) = ((|((2 * Real.pi) ^ Module.finrank ℝ Graf.V2)⁻¹| : ℝ) : ℂ) * ∫ p, f p := fun f => by
    let e : Graf.V2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    have h1 : ∀ ξ : Graf.V2, f (momOf ξ) = (fun η : Graf.V2 => f (e η)) ((2 * Real.pi) • ξ) := fun ξ => rfl
    simp only [h1]
    rw [Measure.integral_comp_smul volume (fun η : Graf.V2 => f (e η)) (2 * Real.pi), he.integral_comp' (g := f), Complex.real_smul]
  refine ⟨|((2 * Real.pi) ^ Module.finrank ℝ Graf.V2)⁻¹|, fun t b => ?_⟩
  let f : ℝ × ℝ → ℂ := fun p => (χ (xiOf p) : ℂ) * Complex.exp (Complex.I * ((-(t * omega μ p) + p.1 * b 0 + p.2 * b 1 : ℝ) : ℂ))
  have h1 : pkt (hr μ) (cutK χ ρ) t (b 0, b 1, t) = (∫ p, f p) * ∫ e, ((ρ e : ℝ) : ℂ) := by
    rw [← integral_split]
    unfold pkt
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [cutK, f]
    have e1 : t * hr μ k - mink k (b 0, b 1, t) = -(t * omega μ (k.1, k.2.1)) + k.1 * b 0 + k.2.1 * b 1 := by
      simp only [hr, mink]; ring
    rw [e1]
    ring
  have h2 : ∫ e, ((ρ e : ℝ) : ℂ) = 1 := by rw [integral_complex_ofReal, hρ1, Complex.ofReal_one]
  rw [h1, h2, mul_one, ← hall f]
  unfold wG
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [f, wv, xiOf_momOf, smul_eq_mul, ph, om_eq]
  rw [mul_comm, mul_assoc, ← Complex.exp_add]
  congr 2
  rw [mul_comm Complex.I, mul_comm Complex.I, ← add_mul]
  congr 1
  rw [← Complex.ofReal_add]
  congr 1
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [momOf, RCLike.inner_apply, conj_trivial]
  ring

end packet

lemma norm_le_two_mul (b : Graf.V2) (t : ℝ) : ‖b‖ ≤ 2 * ‖((b 0, b 1, t) : Vec3)‖ := by
  have h1 : |b 0| ≤ ‖((b 0, b 1, t) : Vec3)‖ := norm_fst_le ((b 0, b 1, t) : Vec3)
  have h2 : |b 1| ≤ ‖((b 0, b 1, t) : Vec3)‖ := (norm_fst_le ((b 1, t) : ℝ × ℝ)).trans (norm_snd_le ((b 0, b 1, t) : Vec3))
  set s := ‖((b 0, b 1, t) : Vec3)‖
  have hs : 0 ≤ s := norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2]

/-- **The wave packet of a particle with velocities in `W`.** -/
theorem exists_wave_loc {μ : ℝ} (hμ : 0 < μ) {Mo W : Set (ℝ × ℝ)} (hMo : IsCompact Mo) (hW : IsOpen W) (hv : ∀ p ∈ Mo, velocity μ (p.1, p.2, 0) ∈ W) :
    ∃ G : ℝ → Graf.V2 → ℂ, (∀ t, Integrable (G t)) ∧ (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖G t b‖ ≤ C * t ^ n) ∧
      (∀ t k, ‖hat (G t) k‖ ≤ 1) ∧ (∀ (t : ℝ) (k : Vec3), (k.1, k.2.1) ∈ Mo → hat (G t) k = ph (-(t * omega μ (k.1, k.2.1)))) ∧
        ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b : Graf.V2, ((b 0, b 1) : ℝ × ℝ) ∉ t • W → (1 + ‖b‖) ^ 3 * ‖G t b‖ ≤ C * (t ^ N)⁻¹ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hvc : Continuous fun ξ : Graf.V2 => velocity μ ((momOf ξ).1, (momOf ξ).2, 0) := by
    have h1 : ∀ p : ℝ × ℝ, omega μ p ≠ 0 := fun p => (omega_pos hμ p).ne'
    have h2 : Continuous (omega μ) := by unfold omega; fun_prop
    unfold velocity
    have h3 := momOf_continuous
    exact (((continuous_fst.comp h3)).div (h2.comp (by fun_prop)) fun ξ => h1 _).prodMk (((continuous_snd.comp h3)).div (h2.comp (by fun_prop)) fun ξ => h1 _)
  have hK : IsCompact (xiOf '' Mo) := hMo.image xiOf_contDiff.continuous
  obtain ⟨χ, hs, hcs, hsW, h01, h1⟩ := Span.exists_bump hK (hW.preimage hvc) (by
    rintro _ ⟨p, hp, rfl⟩
    change velocity μ ((momOf (xiOf p)).1, (momOf (xiOf p)).2, 0) ∈ W
    rw [momOf_xiOf]; exact hv p hp)
  have hhat : ∀ t k, hat (wG χ μ t) k = wv χ μ t (xiOf (k.1, k.2.1)) := fun t k => by
    obtain ⟨g, f, hf, hg, hgf⟩ := wG_schwartz hs hcs hμ t
    rw [← hf, ← hgf, Real.fourier_eq']
    unfold hat
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only
    rw [← hg, smul_eq_mul, mul_comm]
    congr 1
    unfold ph
    congr 1
    have h1 : ⟪b, xiOf (k.1, k.2.1)⟫_ℝ = (b 0 * k.1 + b 1 * k.2.1) / (2 * Real.pi) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [xiOf, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    have h2 : -2 * Real.pi * ⟪b, xiOf (k.1, k.2.1)⟫_ℝ = mink k (sp b) := by
      rw [h1]
      simp only [mink, sp]
      field_simp
      ring
    rw [h2]; ring
  refine ⟨wG χ μ, fun t => ?_, fun n => wG_decay hs hcs hμ n, fun t k => ?_, fun t k hk => ?_, fun N => ?_⟩
  · obtain ⟨g, f, hf, hg, hgf⟩ := wG_schwartz hs hcs hμ t
    exact (funext hg : (g : Graf.V2 → ℂ) = wG χ μ t) ▸ g.integrable
  · rw [hhat, wv, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg (h01 _).1]
    exact (h01 _).2
  · rw [hhat, wv, h1 _ ⟨_, hk, rfl⟩, Complex.ofReal_one, one_mul, om_eq, momOf_xiOf]
  · -- the packet is negligible outside of `t W`
    obtain ⟨ρ₀⟩ : Nonempty (ContDiffBump (0 : ℝ)) := inferInstance
    let ρ : ℝ → ℝ := ρ₀.normed volume
    have hρ : ContDiff ℝ ∞ ρ := ρ₀.contDiff_normed
    have hρc : HasCompactSupport ρ := ρ₀.hasCompactSupport_normed
    have hρ1 : ∫ e, ρ e = 1 := ρ₀.integral_normed
    obtain ⟨c, hcW⟩ := out_wG_eq_pkt (μ := μ) hρ1 χ
    obtain ⟨hcK, hcs'⟩ := cutK_support hcs hρc
    have hgood := good_pkt (contDiff_hr hμ) (cutK_smooth hs hρ) hcK
    have hU : IsOpen {w : Vec3 | (w.1, w.2.1) ∈ W} := hW.preimage (by fun_prop)
    have hsub : vel (hr μ) '' tsupport (cutK χ ρ) ⊆ {w : Vec3 | (w.1, w.2.1) ∈ W} := by
      rintro _ ⟨k, hk, rfl⟩
      have h3 : velocity μ ((momOf (xiOf (k.1, k.2.1))).1, (momOf (xiOf (k.1, k.2.1))).2, 0) ∈ W := hsW (hcs' k hk)
      rw [momOf_xiOf] at h3
      change ((vel (hr μ) k).1, (vel (hr μ) k).2.1) ∈ W
      rw [vel_hr hμ]
      exact h3
    obtain ⟨δ, hδ, hδW⟩ := hgood.cpt.exists_cthickening_subset_open hU hsub
    obtain ⟨C, hC0, hC⟩ := hgood.far hδ N 3
    refine ⟨|c| * (C * 8), by positivity, fun t ht b hb => ?_⟩
    have ht0 : 0 < t := one_pos.trans_le ht
    have hfar : Far (vel (hr μ) '' tsupport (cutK χ ρ)) δ t (b 0, b 1, t) := by
      rintro ⟨w, hw, hwe⟩
      refine hb ⟨(w.1, w.2.1), hδW hw, ?_⟩
      have e1 : b 0 = t * w.1 := congrArg Prod.fst hwe
      have e2 : b 1 = t * w.2.1 := congrArg (fun z : Vec3 => z.2.1) hwe
      rw [e1, e2]; rfl
    have h3 := hC t _ hfar
    rw [hcW, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set X := ‖((b 0, b 1, t) : Vec3)‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
    have h4 : (1 + ‖b‖) ^ 3 ≤ 8 * (1 + X) ^ 3 := by
      have h5 : 1 + ‖b‖ ≤ 2 * (1 + X) := by linarith [norm_le_two_mul b t]
      calc (1 + ‖b‖) ^ 3 ≤ (2 * (1 + X)) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
        _ = _ := by ring
    have h6 : C / (1 + |t|) ^ N ≤ C * (t ^ N)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ ht0.le ?_ N)
      rw [abs_of_pos ht0]; linarith
    have hX3 : 0 < (1 + X) ^ 3 := by positivity
    calc (1 + ‖b‖) ^ 3 * (|c| * ‖pkt (hr μ) (cutK χ ρ) t (b 0, b 1, t)‖) ≤ (8 * (1 + X) ^ 3) * (|c| * (C * (t ^ N)⁻¹ * ((1 + X) ^ 3)⁻¹)) := by
          refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h6 (by positivity))) (abs_nonneg _)) (by positivity) (by positivity)
      _ = |c| * (C * 8) * (t ^ N)⁻¹ := by field_simp

end IsingCompleteness.VelMain
