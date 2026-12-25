-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import IsingCompleteness.HaagRuelle.Spectral
public import IsingCompleteness.HaagRuelle.Packet

/-!
# Smeared translations

1. A packet with smooth `fh` of compact support is a Schwartz function of `x`, and its Fourier transform is `fh(k) exp (i t h(k))`.
2. `‖∫ G(x) U(x) w dx‖² = ∫ |Ĝ(k)|² d(spec w)(k)`.
3. A block with a packet kills the vacuum, in any string, if `fh` vanishes almost everywhere for the spectral measure of the block.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter Topology

/-! ### Fourier inversion for the Minkowski product -/

/-- Linear changes of variables rescale integrals by a nonzero constant. -/
lemma integral_comp_equiv {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]
    (e : V ≃L[ℝ] W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : W → ℂ, ∫ v, f (e v) = c * ∫ w, f w := by
  have h1 : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have h2 := Measure.isAddLeftInvariant_eq_smul (Measure.map e volume) (volume : Measure W)
  set c := (Measure.map e volume).addHaarScalarFactor (volume : Measure W)
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast hc.ne', fun f => ?_⟩
  have h3 : ∫ w, f w ∂(Measure.map e volume) = ∫ v, f (e v) :=
    integral_map_equiv e.toHomeomorph.toMeasurableEquiv f
  rw [← h3, h2, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

/-- Coordinates. -/
noncomputable def coordEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Vec3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, v 1, v 2)
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun v w => rfl
      map_smul' := fun r v => rfl
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }

/-- The coordinates in which the Minkowski product is `2π` times the Euclidean one. -/
noncomputable def dualEquiv : Vec3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[-(2 * Real.pi)⁻¹ * x.1, -(2 * Real.pi)⁻¹ * x.2.1,
        (2 * Real.pi)⁻¹ * x.2.2]
      invFun := fun v => (-(2 * Real.pi) * v 0, -(2 * Real.pi) * v 1, (2 * Real.pi) * v 2)
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        have h : (2 * Real.pi) ≠ 0 := by positivity
        ext <;> simp <;> field_simp
      right_inv := fun v => by
        have h : (2 * Real.pi) ≠ 0 := by positivity
        ext i; fin_cases i <;> simp <;> field_simp }

lemma inner_dualEquiv (v : EuclideanSpace ℝ (Fin 3)) (x : Vec3) :
    2 * Real.pi * @inner ℝ _ _ v (dualEquiv x) = mink (coordEquiv v) x := by
  have h : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : @inner ℝ _ _ v (dualEquiv x) = v 0 * (-(2 * Real.pi)⁻¹ * x.1) +
      v 1 * (-(2 * Real.pi)⁻¹ * x.2.1) + v 2 * ((2 * Real.pi)⁻¹ * x.2.2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [dualEquiv, mul_comm]
  have h2 : mink (coordEquiv v) x = v 2 * x.2.2 - v 0 * x.1 - v 1 * x.2.1 := rfl
  rw [h1, h2]
  field_simp
  ring

/-- Packets of smooth functions with compact support are Schwartz functions, and the transform is inverted up to a constant. -/
lemma exists_packet (F : Vec3 → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) :
    ∃ (G : 𝓢(Vec3, ℂ)) (c : ℂ), c ≠ 0 ∧ (∀ x, G x = ∫ k, F k * ph (-(mink k x))) ∧
      ∀ k, ∫ x, G x * ph (mink k x) = c * F k := by
  obtain ⟨c₁, hc₁, h₁⟩ := integral_comp_equiv coordEquiv
  obtain ⟨c₂, hc₂, h₂⟩ := integral_comp_equiv dualEquiv
  have hcF : HasCompactSupport (F ∘ coordEquiv) := hc.comp_homeomorph coordEquiv.toHomeomorph
  have hsF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ coordEquiv) := hF.comp coordEquiv.contDiff
  let F' : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := hcF.toSchwartzMap hsF
  have hF' : ∀ v, F' v = F (coordEquiv v) := fun v => rfl
  let Fh : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := FourierTransform.fourier F'
  have hFh : ∀ w, Fh w = ∫ v, F (coordEquiv v) * ph (-(2 * Real.pi * @inner ℝ _ _ v w)) := by
    intro w
    have h0 : Fh w = FourierTransform.fourier (F' : EuclideanSpace ℝ (Fin 3) → ℂ) w := by
      rw [← SchwartzMap.fourier_coe]
    rw [h0, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, hF', ph]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hinv : ∀ v, ∫ w, Fh w * ph (2 * Real.pi * @inner ℝ _ _ v w) = F (coordEquiv v) := by
    intro v
    have h0 : FourierTransformInv.fourierInv Fh = F' := FourierTransform.fourierInv_fourier_eq F'
    have h1 : FourierTransformInv.fourierInv (Fh : EuclideanSpace ℝ (Fin 3) → ℂ) v =
        F (coordEquiv v) := by
      rw [← SchwartzMap.fourierInv_coe, h0, hF']
    rw [← h1, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul, ph]
    rw [mul_comm, real_inner_comm]
    congr 2
    push_cast; ring
  refine ⟨c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv Fh, c₁⁻¹ * c₂,
    mul_ne_zero (inv_ne_zero hc₁) hc₂, fun x => ?_, fun k => ?_⟩
  · have h3 : (c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv Fh : 𝓢(Vec3, ℂ)) x
        = c₁⁻¹ * Fh (dualEquiv x) := rfl
    rw [h3, hFh]
    simp only [inner_dualEquiv]
    rw [h₁ fun k => F k * ph (-(mink k x)), inv_mul_cancel_left₀ hc₁]
  · have h3 : ∀ x, (c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv Fh :
        𝓢(Vec3, ℂ)) x * ph (mink k x) =
        c₁⁻¹ * (Fh (dualEquiv x) *
          ph (2 * Real.pi * @inner ℝ _ _ (coordEquiv.symm k) (dualEquiv x))) := by
      intro x
      rw [inner_dualEquiv, ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc]
      rfl
    simp only [h3]
    rw [integral_const_mul, h₂ fun w => Fh w * ph (2 * Real.pi * @inner ℝ _ _ (coordEquiv.symm k) w), hinv,
      ContinuousLinearEquiv.apply_symm_apply, mul_assoc]

/-! ### Rapid decrease -/

/-- Continuous and rapidly decreasing. -/
def RD (G : Vec3 → ℂ) : Prop :=
  Continuous G ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ x : Vec3, ‖G x‖ ≤ C / (1 + ‖x‖) ^ N

lemma RD.weighted {G : Vec3 → ℂ} (hG : RD G) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖G x‖ * (1 + ‖x‖) ^ N ≤ C := by
  obtain ⟨C, hC⟩ := hG.2 N
  have h : ∀ x, ‖G x‖ * (1 + ‖x‖) ^ N ≤ C := fun x => (le_div_iff₀ (by positivity)).1 (hC x)
  exact ⟨C, le_trans (by positivity) (h 0), h⟩

lemma RD.star {G : Vec3 → ℂ} (hG : RD G) : RD fun x => star (G x) :=
  ⟨hG.1.star, fun N => by simpa only [norm_star] using hG.2 N⟩

lemma RD.of_schwartz (G : 𝓢(Vec3, ℂ)) : RD G := by
  refine ⟨G.continuous, fun N => ⟨weightConst N 0 G, fun x => (le_div_iff₀ (by positivity)).2 ?_⟩⟩
  have h := weighted_deriv_le N 0 G x
  rwa [norm_iteratedFDeriv_zero, mul_comm] at h

lemma RD.integrable_smul {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {G : Vec3 → ℂ} (hG : RD G) {v : Vec3 → H} (hv : Continuous v) (K : ℝ) (M : ℕ)
    (hK : ∀ x, ‖v x‖ ≤ K * (1 + ‖x‖) ^ M) : Integrable fun x => G x • v x := by
  obtain ⟨C, hC0, hC⟩ := hG.weighted (M + 4)
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0)
    simpa using this
  refine (integrable_wt.const_mul (C * K)).mono'
    (hG.1.smul hv).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hp : (0 : ℝ) < (1 + ‖x‖) ^ 4 := by positivity
  rw [norm_smul, wt, ← div_eq_mul_inv, le_div_iff₀ hp]
  calc ‖G x‖ * ‖v x‖ * (1 + ‖x‖) ^ 4
      ≤ ‖G x‖ * (K * (1 + ‖x‖) ^ M) * (1 + ‖x‖) ^ 4 := by gcongr; exact hK x
    _ = (‖G x‖ * (1 + ‖x‖) ^ (M + 4)) * K := by ring
    _ ≤ C * K := by gcongr; exact hC x

lemma RD.integrable {G : Vec3 → ℂ} (hG : RD G) : Integrable G := by
  have h := hG.integrable_smul (v := fun _ => (1 : ℂ)) continuous_const 1 0 (by simp)
  simpa using h

/-- The inner product of two Bochner integrals as a double integral. -/
lemma inner_integral_integral {H X Y : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure X} {ν : Measure Y} [SFinite ρ] [SFinite ν]
    {f : X → H} {g : Y → H} (hf : Integrable f ρ) (hg : Integrable g ν) :
    ⟪∫ x, f x ∂ρ, ∫ y, g y ∂ν⟫_ℂ = ∫ z : X × Y, ⟪f z.1, g z.2⟫_ℂ ∂(ρ.prod ν) := by
  have hint : Integrable (fun z : X × Y => ⟪f z.1, g z.2⟫_ℂ) (ρ.prod ν) := by
    refine (hf.norm.mul_prod hg.norm).mono' ?_
      (Filter.Eventually.of_forall fun z => norm_inner_le_norm _ _)
    exact hf.aestronglyMeasurable.comp_fst.inner hg.aestronglyMeasurable.comp_snd
  rw [integral_prod_symm _ hint, ← integral_inner hg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => integral_inner_left' hf (g y))

section Theory

variable {S : ScalingSequence} (T : ScalingLimit S)

/-! ### Smeared translations -/

lemma integrable_orbit {G : Vec3 → ℂ} (hG : RD G) (w : T.H) : Integrable fun x => G x • T.U x w :=
  hG.integrable_smul (T.U_cont w) ‖w‖ 0 (fun x => by simp [T.U_norm])

lemma inner_orbit (w : T.H) (x y : Vec3) : ⟪T.U x w, T.U y w⟫_ℂ = ∫ k, ph (mink k (y - x)) ∂(T.spec w) := by
  have h1 : T.U y w = T.U x (T.U (y - x) w) := by rw [← T.U_add, add_sub_cancel]
  rw [h1, ← spec_ph, U_inner]

lemma mink_sub_right (k x y : Vec3) : mink k (y - x) = -(mink k x) + mink k y := by
  unfold mink; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- The norm of a smeared translation. -/
lemma norm_sq_smear {G : Vec3 → ℂ} (hG : RD G) (w : T.H) :
    ‖∫ x, G x • T.U x w‖ ^ 2 = ∫ k, ‖∫ x, G x * ph (mink k x)‖ ^ 2 ∂(T.spec w) := by
  have hint := integrable_orbit T hG w
  have hGi : Integrable G := hG.integrable
  have hstar : Integrable fun x => star (G x) := hG.star.integrable
  have hK : Integrable (Function.uncurry fun (k : Vec3) (z : Vec3 × Vec3) =>
      (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1)))
      ((T.spec w).prod ((volume : Measure Vec3).prod volume)) := by
    have h1 : Integrable (fun p : Vec3 × (Vec3 × Vec3) => (1 : ℂ) * (star (G p.2.1) * G p.2.2))
        ((T.spec w).prod ((volume : Measure Vec3).prod volume)) :=
      (integrable_const (1 : ℂ)).mul_prod (hstar.mul_prod hGi)
    refine h1.mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun p => ?_)
    · have hc := hG.1
      have hcs := hG.1.star
      have h2 : Continuous fun p : Vec3 × (Vec3 × Vec3) => ph (mink p.1 (p.2.2 - p.2.1)) :=
        continuous_ph.comp (continuous_mink.comp (by fun_prop :
          Continuous fun p : Vec3 × (Vec3 × Vec3) => ((p.1, p.2.2 - p.2.1) : Vec3 × Vec3)))
      exact ((hcs.comp (continuous_fst.comp continuous_snd)).mul
        (hc.comp (continuous_snd.comp continuous_snd))).mul h2
    · simp only [Function.uncurry, norm_mul, norm_ph, mul_one, one_mul, le_refl]
  have hL : ⟪∫ x, G x • T.U x w, ∫ x, G x • T.U x w⟫_ℂ =
      ∫ z : Vec3 × Vec3, ∫ k, (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1)) ∂(T.spec w)
        ∂((volume : Measure Vec3).prod volume) := by
    rw [inner_integral_integral hint hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change ⟪G z.1 • T.U z.1 w, G z.2 • T.U z.2 w⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, inner_orbit, ← mul_assoc]
    exact (integral_const_mul _ _).symm
  have hR : ∀ k, (((‖∫ x, G x * ph (mink k x)‖ ^ 2 : ℝ)) : ℂ) =
      ∫ z : Vec3 × Vec3, (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1))
        ∂((volume : Measure Vec3).prod volume) := by
    intro k
    have h1 : ∀ z : Vec3 × Vec3, (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1)) =
        (starRingEnd ℂ) (G z.1 * ph (mink k z.1)) * (G z.2 * ph (mink k z.2)) := by
      intro z
      rw [mink_sub_right, ph_add, map_mul, ← star_ph]
      simp only [Complex.star_def]
      ring
    simp only [h1]
    rw [integral_prod_mul (fun x => (starRingEnd ℂ) (G x * ph (mink k x)))
      (fun x => G x * ph (mink k x)), integral_conj, Complex.conj_mul']
    push_cast; rfl
  have hfinal : ((‖∫ x, G x • T.U x w‖ ^ 2 : ℝ) : ℂ) =
      ((∫ k, ‖∫ x, G x * ph (mink k x)‖ ^ 2 ∂(T.spec w) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [hR]
    rw [integral_integral_swap hK, ← hL, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact Complex.ofReal_injective hfinal

lemma smear_eq_zero {G : Vec3 → ℂ} (hG : RD G) (w : T.H)
    (h0 : ∀ᵐ k ∂(T.spec w), ∫ x, G x * ph (mink k x) = 0) : ∫ x, G x • T.U x w = 0 := by
  have h1 := norm_sq_smear T hG w
  have h2 : ∫ k, ‖∫ x, G x * ph (mink k x)‖ ^ 2 ∂(T.spec w) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      (h0.mono fun k hk => by simp only [hk, norm_zero]; norm_num), integral_zero]
  rw [h2] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h1)

end Theory

end IsingCompleteness.HR
