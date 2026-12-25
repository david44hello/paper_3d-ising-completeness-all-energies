-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockApply

/-!
# Linear changes of the variables in the quantization

The change of the base points and of the scale, and the evolution in time, are linear changes of the variables of the function. They are exact.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk
variable {ν : Type} [Fintype ν]

theorem hatF_integrable {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : Integrable (hatF F) := by
  have hi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hs
  set M := 5 * Fintype.card ν + 1 with hM
  have h0 := fun a => pow_mul_hatF_le hF hs 0 a
  have h1 := fun a => pow_mul_hatF_le hF hs M a
  refine Integrable.mono' ((prof_integrable (ν := ν) (M := M) (by omega) one_pos).const_mul (2 ^ M * (cF ν * (∫ l, ‖iteratedFDeriv ℝ 0 F l‖) + cF ν * ∫ l, ‖iteratedFDeriv ℝ M F l‖)))
    (hatF_continuous hi).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  have h3 : ‖hatF F a‖ ≤ cF ν * ∫ l, ‖iteratedFDeriv ℝ 0 F l‖ := by
    have h3 := h0 a
    rwa [pow_zero, one_mul] at h3
  have h4 : ‖a‖ ^ M * ‖hatF F a‖ ≤ (cF ν * ∫ l, ‖iteratedFDeriv ℝ M F l‖) * 1 ^ M := by
    rw [one_pow, mul_one]; exact h1 a
  have h2 := prof_bound (M := M) (lam := 1) one_pos (norm_nonneg a) (norm_nonneg _) h3 h4
  refine h2.trans (le_of_eq ?_)
  unfold prof
  rw [inv_one, one_smul, one_mul]

/-! ### The determinants of two dual maps -/

/-- The configurations as linear forms on the parameters. -/
noncomputable def phaseDual (ν : Type) [Fintype ν] : (ν → Pt) →ₗ[ℝ] Module.Dual ℝ (ν → Par) :=
  LinearMap.mk₂ ℝ (fun l a => phase l a) phase_add_left (fun c l a => by rw [phase_smul_left, smul_eq_mul]) phase_add_right fun c l a => by rw [phase_smul_right, smul_eq_mul]

theorem phaseDual_apply (l : ν → Pt) (a : ν → Par) : phaseDual ν l a = phase l a := rfl

theorem phase_single [DecidableEq ν] (l : ν → Pt) (i : ν) (b : Par) :
    phase l (Pi.single i b) = (l i).1 * b.1.2.2 - (l i).2.1 0 * b.1.1 - (l i).2.1 1 * b.1.2.1 + (l i).2.2 0 * b.2.1 + (l i).2.2 1 * b.2.2 := by
  unfold phase
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

theorem phaseDual_injective : Function.Injective (phaseDual ν) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro l hl
  have h : ∀ i (b : Par), (l i).1 * b.1.2.2 - (l i).2.1 0 * b.1.1 - (l i).2.1 1 * b.1.2.1 + (l i).2.2 0 * b.2.1 + (l i).2.2 1 * b.2.2 = 0 := fun i b => by
    rw [← phase_single, ← phaseDual_apply, hl]; rfl
  funext i
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa using h i ((0, 0, 1), 0)
  · ext j
    fin_cases j
    · simpa using h i ((1, 0, 0), 0)
    · simpa using h i ((0, 1, 0), 0)
  · ext j
    fin_cases j
    · simpa using h i (0, (1, 0))
    · simpa using h i (0, (0, 1))

theorem finrank_pt : Module.finrank ℝ (ν → Pt) = 5 * Fintype.card ν := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem det_eq (Φ : (ν → Pt) →ₗ[ℝ] ν → Pt) (Ψ : (ν → Par) →ₗ[ℝ] ν → Par) (hp : ∀ l b, phase (Φ l) b = phase l (Ψ b)) : LinearMap.det Φ = LinearMap.det Ψ := by
  have hf : Module.finrank ℝ (ν → Pt) = Module.finrank ℝ (Module.Dual ℝ (ν → Par)) := by rw [Subspace.dual_finrank_eq, finrank_pt, finrank_par]
  let e : (ν → Pt) ≃ₗ[ℝ] Module.Dual ℝ (ν → Par) := LinearEquiv.ofBijective (phaseDual ν)
    ⟨phaseDual_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).1 phaseDual_injective⟩
  have h1 : (e : (ν → Pt) →ₗ[ℝ] _) ∘ₗ Φ ∘ₗ (e.symm : _ →ₗ[ℝ] (ν → Pt)) = Ψ.dualMap := by
    refine LinearMap.ext fun f => ?_
    obtain ⟨l, rfl⟩ := e.surjective f
    refine LinearMap.ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hp l b
  rw [← LinearMap.det_conj Φ e, h1, LinearMap.det_dualMap]

/-- The integral of a function of a linear image. -/
theorem integral_comp_linear {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : E →ₗ[ℝ] E) (h : LinearMap.det Φ ≠ 0) (g : E → X) : ∫ x, g x ∂μ = |LinearMap.det Φ| • ∫ x, g (Φ x) ∂μ := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofIsUnitDet (f := Φ) (v := Module.finBasis ℝ E) (v' := Module.finBasis ℝ E) (by
    rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 h)
  have he : ∀ x, e x = Φ x := fun x => rfl
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar μ h
  have h2 : ∫ x, g x ∂(Measure.map Φ μ) = ∫ x, g (Φ x) ∂μ :=
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map g
  rw [← h2, h1, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_smul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 h), one_smul]

section
variable {S : ScalingSequence} (T : ScalingLimit S)

theorem quant_linear {F : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (z z' : ν → Plane) (L L' : ℝ) (Φ : (ν → Pt) →ₗ[ℝ] ν → Pt)
    (Ψ : (ν → Par) →ₗ[ℝ] ν → Par) (hp : ∀ l b, phase (Φ l) b = phase l (Ψ b)) (hΦ : Function.Injective Φ) (C D : T.HH ν →L[ℂ] T.HH ν)
    (hm : ∀ b x, C (T.expoN z' L' b (D x)) = T.expoN z L (Ψ b) x) (x : T.HH ν) : C (T.quant z' L' F (D x)) = T.quant z L (fun l => F (Φ l)) x := by
  have hdet : LinearMap.det Φ ≠ 0 := (LinearEquiv.ofInjectiveEndo Φ hΦ).isUnit_det'.ne_zero
  have hdet' : LinearMap.det Ψ ≠ 0 := by rw [← det_eq Φ Ψ hp]; exact hdet
  have hc : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hF' : ContDiff ℝ (⊤ : ℕ∞) fun l => F (Φ l) := hF.comp (LinearMap.toContinuousLinearMap Φ).contDiff
  have hs' : HasCompactSupport fun l => F (Φ l) :=
    hs.comp_isClosedEmbedding (LinearEquiv.ofInjectiveEndo Φ hΦ).toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding
  have h1 := hatF_integrable hF hs
  have h2 : ∀ b, hatF (fun l => F (Φ l)) (Ψ b) = ((|LinearMap.det Φ|⁻¹ : ℝ) : ℂ) * hatF F b := fun b => by
    unfold hatF
    rw [integral_comp_linear volume Φ hdet (fun l => F l * Complex.exp (-(Complex.I * (phase l b : ℂ)))), Complex.real_smul]
    simp only [hp]
    have h3 : ((|LinearMap.det Φ| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 hdet
    push_cast
    field_simp
  rw [quant_spec T h1, quant_spec T (hatF_integrable hF' hs'), ← ContinuousLinearMap.integral_comp_comm _ (integrable_expoN T h1 z' L' (D x)),
    integral_comp_linear volume Ψ hdet' (fun a => hatF (fun l => F (Φ l)) a • T.expoN z L a x), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only
  have h3 : ((|LinearMap.det Φ| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 hdet
  rw [map_smul, hm, h2, ← det_eq Φ Ψ hp, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- The change of the base points and of the scale on the configurations. -/
noncomputable def chgPt (d : ν → Plane) (r s : ℝ) : (ν → Pt) →ₗ[ℝ] ν → Pt where
  toFun l i := ((l i).1, (l i).2.1, r • (l i).2.2 + ((l i).1 / s) • !₂[(d i).1, (d i).2])
  map_add' l l' := by
    funext i
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, add_div, add_smul]
    abel
  map_smul' c l := by
    funext i
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, mul_comm r c, mul_div_assoc]

/-- The change of the base points and of the scale on the parameters. -/
noncomputable def chgPar (d : ν → Plane) (r s : ℝ) : (ν → Par) →ₗ[ℝ] ν → Par where
  toFun a i := (((a i).1.1, (a i).1.2.1, (a i).1.2.2 + ((d i).1 * (a i).2.1 + (d i).2 * (a i).2.2) / s), r • (a i).2)
  map_add' a b := by
    funext i
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (smul_add _ _ _)
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c a := by
    funext i
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (smul_comm _ _ _)
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

theorem chg_phase (d : ν → Plane) (r s : ℝ) (l : ν → Pt) (b : ν → Par) : phase (chgPt d r s l) b = phase l (chgPar d r s b) := by
  unfold phase
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [chgPt, chgPar, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd]
  ring

theorem quant_change_proof (z z' : ν → Plane) (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L') (F : (ν → Pt) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) :
    T.quant z' L' F = T.quant z L fun l => F fun i => ((l i).1, (l i).2.1, (L / L') • (l i).2.2 + ((l i).1 / L') • !₂[(z i).1 - (z' i).1, (z i).2 - (z' i).2]) := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine quant_linear T hF hs z z' L L' (chgPt (fun i => z i - z' i) (L / L') L') (chgPar (fun i => z i - z' i) (L / L') L') (chg_phase _ _ _) ?_
    (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (fun b x => ?_) x
  · rw [injective_iff_map_eq_zero]
    intro l hl
    funext i
    have h := congrFun hl i
    have h1 : (l i).1 = 0 := congrArg Prod.fst h
    have h2 : (l i).2.1 = 0 := congrArg (fun p : Pt => p.2.1) h
    have h3 : (L / L') • (l i).2.2 + ((l i).1 / L') • !₂[(z i - z' i).1, (z i - z' i).2] = 0 := congrArg (fun p : Pt => p.2.2) h
    rw [h1, zero_div, zero_smul, add_zero, smul_eq_zero] at h3
    exact Prod.ext h1 (Prod.ext h2 (h3.resolve_left (div_pos hL hL').ne'))
  · have h : T.expoN z' L' b = T.expoN z L (chgPar (fun i => z i - z' i) (L / L') L' b) := by
      unfold ScalingLimit.expoN
      refine congrArg HT.map (funext fun i => ?_)
      have e : z' i = z i + (z' i - z i) := by abel
      rw [e, T.expo_base, T.expo_scale (z i) L L' hL hL']
      congr 1
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
      simp only [chgPar, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, h]

/-- The evolution in time on the configurations. -/
noncomputable def flowPt (ν : Type) (r : ℝ) : (ν → Pt) →ₗ[ℝ] ν → Pt where
  toFun l i := ((l i).1, (l i).2.1, (l i).2.2 + r • (l i).2.1)
  map_add' l l' := by
    funext i
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add]
    abel
  map_smul' c l := by
    funext i
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_comm r c]

/-- The evolution in time on the parameters. -/
noncomputable def flowPar (ν : Type) (r : ℝ) : (ν → Par) →ₗ[ℝ] ν → Par where
  toFun a i := (((a i).1.1 - r * (a i).2.1, (a i).1.2.1 - r * (a i).2.2, (a i).1.2.2), (a i).2)
  map_add' a b := by
    funext i
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c a := by
    funext i
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl <;> simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

theorem flow_phase (r : ℝ) (l : ν → Pt) (b : ν → Par) : phase (flowPt ν r l) b = phase l (flowPar ν r b) := by
  unfold phase
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [flowPt, flowPar, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem quant_flow_proof (z : ν → Plane) (L τ : ℝ) (F : (ν → Pt) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) :
    (T.quant z L F).comp (T.evol τ) = (T.evol τ).comp (T.quant z L fun l => F fun i => ((l i).1, (l i).2.1, (l i).2.2 + (τ / L) • (l i).2.1)) := by
  have hU : ∀ s : ℝ, (T.evol s).comp (T.evol (-s)) = ContinuousLinearMap.id ℂ (T.HH ν) := fun s => by
    unfold ScalingLimit.evol
    rw [HT.map_comp, ← HT.map_id]
    refine congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun ψ => ?_)
    rw [ContinuousLinearMap.comp_apply, ← T.U_add]
    have : ((0, 0, -s) : Vec3) + (0, 0, - -s) = 0 := by ext <;> simp
    rw [this, T.U_zero]
  refine ContinuousLinearMap.ext fun x => ?_
  have h := quant_linear T hF hs z z L L (flowPt ν (τ / L)) (flowPar ν (τ / L)) (flow_phase _) ?_ (T.evol (-τ)) (T.evol τ) (fun b x => ?_) x
  · have h1 := congrArg (T.evol τ) h
    rw [← ContinuousLinearMap.comp_apply (T.evol τ), hU] at h1
    exact h1
  · rw [injective_iff_map_eq_zero]
    intro l hl
    funext i
    have h := congrFun hl i
    have h1 : (l i).1 = 0 := congrArg Prod.fst h
    have h2 : (l i).2.1 = 0 := congrArg (fun p : Pt => p.2.1) h
    have h3 : (l i).2.2 + (τ / L) • (l i).2.1 = 0 := congrArg (fun p : Pt => p.2.2) h
    rw [h2, smul_zero, add_zero] at h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rw [← ContinuousLinearMap.comp_apply (T.expoN z L b), ← ContinuousLinearMap.comp_apply]
    congr 1
    unfold ScalingLimit.evol ScalingLimit.expoN
    rw [HT.map_comp, HT.map_comp]
    refine congrArg HT.map (funext fun i => ?_)
    rw [neg_neg, T.expo_time]
    congr 1
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl <;> simp only [flowPar, LinearMap.coe_mk, AddHom.coe_mk] <;> ring

end

end Blk

end IsingCompleteness
