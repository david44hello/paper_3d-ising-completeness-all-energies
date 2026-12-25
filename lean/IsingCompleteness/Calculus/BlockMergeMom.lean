-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeVan

/-!
# The moments of the densities of functions of groups of clusters

The density of `F` is integrated with weights in the parameters `S a` of the clusters, `S` dual to the map `Λ` from the variables of the clusters to those of the groups. The bound needs the derivatives of `F ∘ Λ` only. This file has the part that is linear algebra and integration by parts.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant

/-- Integrals of multilinear maps, evaluated at the image of a unit vector. -/
theorem mult_int {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {μ : Measure V} {K : ℕ}
    {g : V → ContinuousMultilinearMap ℝ (fun _ : Fin K => V) ℂ} (hg : Integrable g μ) {χ : V → Circle} (hχ : Continuous χ) (Λ : V' →L[ℝ] V) {e : V'} (he : ‖e‖ ≤ 1) :
    ‖(∫ v, χ v • g v ∂μ) fun _ => Λ e‖ ≤ ∫ v, ‖(g v).compContinuousLinearMap fun _ => Λ‖ ∂μ := by
  have hci : Integrable (fun x => (g x).compContinuousLinearMap fun _ => Λ) μ :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin K => Λ) : ContinuousMultilinearMap ℝ (fun _ : Fin K => V) ℂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin K => V') ℂ).integrable_comp hg
  have h4 : Integrable (fun v => χ v • g v) μ := by
    refine hg.norm.mono' (hχ.aestronglyMeasurable.smul hg.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  have h5 : (∫ v, χ v • g v ∂μ) (fun _ => Λ e) = ∫ v, (χ v • g v) (fun _ => Λ e) ∂μ := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin K => V) ℂ fun _ => Λ e).integral_comp_comm h4).symm
  rw [h5]
  refine norm_integral_le_of_norm_le hci.norm (Eventually.of_forall fun x => ?_)
  change ‖χ x • (((g x).compContinuousLinearMap fun _ => Λ) fun _ => e)‖ ≤ _
  rw [Circle.norm_smul]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)

section abstract
variable {n n' : ℕ} (Λ : (Fin n' → Pt) →L[ℝ] (Fin n → Pt)) (S : (Fin n → BPar) →L[ℝ] (Fin n' → BPar)) (ι : (Fin n → Pt) →L[ℝ] (Fin n' → Pt)) (ρ : (Fin n' → BPar) →L[ℝ] (Fin n → BPar))

/-- `S` is dual to `Λ`, and `ρ` to a map `ι` of the variables of the groups into those of the clusters. -/
structure DualMaps : Prop where
  dual : ∀ l a, phase (Λ l) a = phase l (S a)
  dual' : ∀ x b, phase (ι x) b = phase x (ρ b)
  norm_ρ : ∀ b, ‖ρ b‖ ≤ ‖b‖
  norm_ι : ∀ x, ‖ι x‖ ≤ ‖x‖
  inj : Function.Injective fun x => Λ (ι x)

variable {Λ S ι ρ} {F : (Fin n → Pt) → ℂ}

theorem iter_comp (hF : ContDiff ℝ (⊤ : ℕ∞) F) (K : ℕ) (l : Fin n' → Pt) : iteratedFDeriv ℝ K (fun l => F (Λ l)) l = (iteratedFDeriv ℝ K F (Λ l)).compContinuousLinearMap fun _ => Λ :=
  Λ.iteratedFDeriv_comp_right hF l (by exact_mod_cast le_top)

/-- One integration by parts for every power of the parameters of the clusters. -/
theorem pow_hatF (h : DualMaps Λ S ι ρ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (K : ℕ) (a : Fin n → BPar) :
    ‖S a‖ ^ K * ‖hatF F a‖ ≤ Blk.cF (Fin n) * ∫ x, ‖(iteratedFDeriv ℝ K F x).compContinuousLinearMap fun _ => Λ‖ := by
  have hint : ∀ k : ℕ, Integrable (iteratedFDeriv ℝ k F) volume := fun k =>
    (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport (hs.iteratedFDeriv k)
  have hcF := (Blk.cF_pos (ν := Fin n)).le
  have h0 : ∀ e : Fin n' → Pt, ‖e‖ ≤ 1 → |phase e (S a)| ^ K * ‖hatF F a‖ ≤ Blk.cF (Fin n) * ∫ x, ‖(iteratedFDeriv ℝ K F x).compContinuousLinearMap fun _ => Λ‖ := fun e he => by
    have h1 := congrFun (VectorFourier.fourierIntegral_iteratedFDeriv (Blk.phaseL (Fin n)) (μ := volume) (N := ⊤) hF (fun k _ => hint k) (n := K) (by exact_mod_cast le_top)) a
    have h2 := congrArg (fun A => A fun _ => Λ e) h1
    simp only [VectorFourier.fourierPowSMulRight_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h3 : ‖(VectorFourier.fourierIntegral Real.fourierChar volume (Blk.phaseL (Fin n)).toLinearMap₁₂ (iteratedFDeriv ℝ K F) a) fun _ => Λ e‖ ≤ ∫ x, ‖(iteratedFDeriv ℝ K F x).compContinuousLinearMap fun _ => Λ‖ := by
      refine mult_int (hint K) (χ := fun v => Real.fourierChar (-((Blk.phaseL (Fin n)).toLinearMap₁₂ v a))) ?_ Λ he
      exact Real.continuous_fourierChar.comp ((((Blk.phaseL (Fin n)).flip a).continuous).neg)
    rw [h2] at h3
    rw [Blk.hatF_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcF, ← h.dual]
    rw [norm_smul, norm_smul, norm_pow, norm_pow] at h3
    have h4 : ‖-(2 * (Real.pi : ℂ) * Complex.I)‖ ^ K * ‖(-(Blk.phaseL (Fin n)).flip) a (Λ e)‖ ^ K = |phase (Λ e) a| ^ K := by
      rw [← mul_pow]
      congr 1
      have : (-(Blk.phaseL (Fin n)).flip) a (Λ e) = -((2 * Real.pi)⁻¹ * phase (Λ e) a) := rfl
      rw [this, norm_neg, norm_neg, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, Real.norm_eq_abs, abs_mul,
        abs_of_pos (a := (2 * Real.pi)⁻¹) (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [← mul_assoc, h4] at h3
    calc _ = Blk.cF (Fin n) * (|phase (Λ e) a| ^ K * ‖VectorFourier.fourierIntegral Real.fourierChar volume (Blk.phaseL (Fin n)).toLinearMap₁₂ F a‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hcF
  rcases Blk.exists_dir (S a) with ha | ⟨e, he, h⟩
  · have h1 := h0 0 (by simp)
    rcases Nat.eq_zero_or_pos K with hN | hN
    · subst hN; simpa using h1
    · rw [ha, norm_zero, zero_pow hN.ne', zero_mul]
      exact mul_nonneg hcF (integral_nonneg fun _ => norm_nonneg _)
  · rw [← h]; exact h0 e he

/-- The derivatives of the function of the clusters on the variables of the groups. -/
noncomputable def psi (Λ : (Fin n' → Pt) →L[ℝ] (Fin n → Pt)) (ι : (Fin n → Pt) →L[ℝ] (Fin n' → Pt)) (F : (Fin n → Pt) → ℂ) (K : ℕ) (x : Fin n → Pt) : ℝ := ‖iteratedFDeriv ℝ K (fun l => F (Λ l)) (ι x)‖

theorem psi_continuous (hF : ContDiff ℝ (⊤ : ℕ∞) F) (K : ℕ) : Continuous (psi Λ ι F K) :=
  (((hF.comp Λ.contDiff).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp ι.continuous).norm

/-- The composed map as a linear equivalence. -/
noncomputable def kapE (h : DualMaps Λ S ι ρ) : (Fin n → Pt) ≃ₗ[ℝ] (Fin n → Pt) := LinearEquiv.ofInjectiveEndo (Λ.comp ι).toLinearMap h.inj

theorem psi_support (h : DualMaps Λ S ι ρ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (K : ℕ) {x : Fin n → Pt} (hx : psi Λ ι F K x ≠ 0) : Λ (ι x) ∈ tsupport F := by
  by_contra hc
  refine hx ?_
  unfold psi
  rw [iter_comp hF]
  have h1 : iteratedFDeriv ℝ K F (Λ (ι x)) = 0 := image_eq_zero_of_notMem_tsupport fun h2 => hc (tsupport_iteratedFDeriv_subset K h2)
  rw [h1]
  have : (0 : ContinuousMultilinearMap ℝ (fun _ : Fin K => Fin n → Pt) ℂ).compContinuousLinearMap (fun _ => Λ) = 0 := by ext; simp
  rw [this, norm_zero]

theorem psi_compact (h : DualMaps Λ S ι ρ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (K : ℕ) : HasCompactSupport (psi Λ ι F K) := by
  have hK : IsCompact ((kapE h).toContinuousLinearEquiv.toHomeomorph ⁻¹' tsupport F) := (kapE h).toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.2 hs
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra hc
  exact hx (psi_support h hF K hc)

theorem psi_integrable (h : DualMaps Λ S ι ρ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (K : ℕ) : Integrable (psi Λ ι F K) :=
  (psi_continuous hF K).integrable_of_hasCompactSupport (psi_compact h hF hs K)

/-- The bound of the density, after the change of the variables. -/
theorem pow_hatF' (h : DualMaps Λ S ι ρ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (K : ℕ) (a : Fin n → BPar) :
    ‖S a‖ ^ K * ‖hatF F a‖ ≤ Blk.cF (Fin n) * (|LinearMap.det (Λ.comp ι).toLinearMap| * ∫ x, psi Λ ι F K x) := by
  refine (pow_hatF h hF hs K a).trans (le_of_eq ?_)
  congr 1
  have hdet : LinearMap.det (Λ.comp ι).toLinearMap ≠ 0 := (kapE h).isUnit_det'.ne_zero
  rw [Blk.integral_comp_linear volume (Λ.comp ι).toLinearMap hdet, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold psi
  rw [iter_comp hF]; rfl

/-- The constant in the bound of the moments. -/
noncomputable def momC (n n' M : ℕ) : ℝ := (1 + ‖cL n'‖) ^ M * (2 ^ (M + (5 * n + 1)) * Blk.cF (Fin n)) * ∫ a : Fin n → BPar, (1 + ‖a‖) ^ (-((5 * n + 1 : ℕ) : ℝ))

theorem momC_nonneg (n n' M : ℕ) : 0 ≤ momC n n' M := by
  have := (Blk.cF_pos (ν := Fin n)).le
  have : 0 ≤ ∫ a : Fin n → BPar, (1 + ‖a‖) ^ (-((5 * n + 1 : ℕ) : ℝ)) := integral_nonneg fun a => Real.rpow_nonneg (by positivity) _
  unfold momC
  positivity

/-- **The moments are bounded by the derivatives of the function of the clusters.** -/
theorem momF_le (h : DualMaps Λ S ι ρ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (M : ℕ) :
    momF F S M ≤ momC n n' M * ((∫ x, psi Λ ι F 0 x) + ∫ x, psi Λ ι F (M + (5 * n + 1)) x) := by
  set d := 5 * n + 1 with hd
  set K := M + d with hK
  set I := (∫ x, psi Λ ι F 0 x) + ∫ x, psi Λ ι F K x with hI
  have hI0 : 0 ≤ I := by
    rw [hI]
    refine add_nonneg ?_ ?_ <;> exact integral_nonneg fun _ => norm_nonneg _
  have hcF := (Blk.cF_pos (ν := Fin n)).le
  set κ := (Λ.comp ι).toLinearMap with hκ
  set S' := (ρ.comp S).toLinearMap with hS'
  have hdet : LinearMap.det κ ≠ 0 := (kapE h).isUnit_det'.ne_zero
  have hdd : LinearMap.det κ = LinearMap.det S' := Blk.det_eq κ S' fun x a => by
    change phase (Λ (ι x)) a = phase x (ρ (S a))
    rw [h.dual, h.dual']
  have hi : Integrable fun a : Fin n → BPar => (1 + ‖a‖) ^ (-(d : ℝ)) := integrable_one_add_norm (by rw [Blk.finrank_par, Fintype.card_fin, hd]; push_cast; linarith)
  -- the pointwise bound
  have key : ∀ a, (1 + ‖cL n' (S a)‖) ^ M * ‖hatF F a‖ ≤ (1 + ‖cL n'‖) ^ M * (2 ^ K * Blk.cF (Fin n)) * (|LinearMap.det κ| * I) * (1 + ‖S' a‖) ^ (-(d : ℝ)) := fun a => by
    have h0 := pow_hatF' h hF hs 0 a
    have h1 := pow_hatF' h hF hs K a
    rw [pow_zero, one_mul] at h0
    have h2 : (1 + ‖S a‖) ^ K * ‖hatF F a‖ ≤ 2 ^ K * Blk.cF (Fin n) * (|LinearMap.det κ| * I) := by
      calc (1 + ‖S a‖) ^ K * ‖hatF F a‖ ≤ (2 ^ K * (1 + ‖S a‖ ^ K)) * ‖hatF F a‖ := by gcongr; exact one_add_pow_le (norm_nonneg _) K
        _ = 2 ^ K * (‖hatF F a‖ + ‖S a‖ ^ K * ‖hatF F a‖) := by ring
        _ ≤ 2 ^ K * (Blk.cF (Fin n) * (|LinearMap.det κ| * ∫ x, psi Λ ι F 0 x) + Blk.cF (Fin n) * (|LinearMap.det κ| * ∫ x, psi Λ ι F K x)) :=
            mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
        _ = _ := by rw [hI]; ring
    have h3 : 1 + ‖cL n' (S a)‖ ≤ (1 + ‖cL n'‖) * (1 + ‖S a‖) := by
      have := (cL n').le_opNorm (S a)
      nlinarith [norm_nonneg (cL n'), norm_nonneg (S a)]
    have h4 : (1 + ‖S a‖) ^ (-(d : ℝ)) ≤ (1 + ‖S' a‖) ^ (-(d : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simp)
      exact add_le_add le_rfl (h.norm_ρ (S a))
    have h5 : (1 + ‖S a‖) ^ M = (1 + ‖S a‖) ^ K * (1 + ‖S a‖) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, hK, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    calc (1 + ‖cL n' (S a)‖) ^ M * ‖hatF F a‖ ≤ ((1 + ‖cL n'‖) * (1 + ‖S a‖)) ^ M * ‖hatF F a‖ := by gcongr
      _ = (1 + ‖cL n'‖) ^ M * ((1 + ‖S a‖) ^ K * ‖hatF F a‖) * (1 + ‖S a‖) ^ (-(d : ℝ)) := by rw [mul_pow, h5]; ring
      _ ≤ (1 + ‖cL n'‖) ^ M * (2 ^ K * Blk.cF (Fin n) * (|LinearMap.det κ| * I)) * (1 + ‖S' a‖) ^ (-(d : ℝ)) := by gcongr
      _ = _ := by ring
  -- the integral
  have hdet' : LinearMap.det S' ≠ 0 := by rw [← hdd]; exact hdet
  have h6 := Blk.integral_comp_linear volume S' hdet' fun a : Fin n → BPar => (1 + ‖a‖) ^ (-(d : ℝ))
  have hinj : Function.Injective S' := by
    have := (LinearMap.equivOfDetNeZero S' hdet').injective
    exact this
  have hiS : Integrable fun a : Fin n → BPar => (1 + ‖S' a‖) ^ (-(d : ℝ)) := by
    have e : (Fin n → BPar) ≃ₗ[ℝ] (Fin n → BPar) := LinearEquiv.ofInjectiveEndo S' hinj
    obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖S' a‖ := by
      obtain ⟨k, hk, hb⟩ := (LinearMap.toContinuousLinearMap S').exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
      refine ⟨(k : ℝ)⁻¹, by positivity, fun a => ?_⟩
      have h7 := hb.le_mul_dist a 0
      rw [dist_zero_right, map_zero, dist_zero_right] at h7
      rw [inv_mul_le_iff₀ (by exact_mod_cast hk)]
      exact h7
    refine (hi.const_mul ((min c 1) ^ (-(d : ℝ)))).mono' ?_ (Eventually.of_forall fun a => ?_)
    · have h8 : Continuous S' := S'.continuous_of_finiteDimensional
      exact ((continuous_const.add h8.norm).rpow_const fun a => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖S' a‖))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simp)
      have a1 := hcb a
      have a2 : min c 1 * ‖a‖ ≤ c * ‖a‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have a3 : min c 1 ≤ 1 := min_le_right _ _
      linarith
  unfold momF
  refine (integral_mono_of_nonneg (Eventually.of_forall fun a => by positivity) (hiS.const_mul _) (Eventually.of_forall key)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  unfold momC
  rw [← hd, ← hK, h6, smul_eq_mul, hdd]
  ring

end abstract

end IsingCompleteness.Merge
