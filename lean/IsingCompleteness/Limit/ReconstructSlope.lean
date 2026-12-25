-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingCompleteness.HaagRuelle.Schwartz

/-!
# Derivatives of translates and tensor products in the space of Schwartz functions
-/

@[expose] public section

namespace IsingCompleteness.Rec
open scoped BigOperators SchwartzMap ContDiff LineDeriv
open Filter Topology LineDeriv

section translates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the direction `e`. -/
noncomputable def dS (e : E) (G : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := ∂_{e} G

lemma dS_apply (e : E) (G : 𝓢(E, ℂ)) (x : E) : dS e G x = fderiv ℝ G x e := rfl

lemma dS_comm (e v : E) (G : 𝓢(E, ℂ)) : dS e (dS v G) = dS v (dS e G) := by
  have hd : ∀ x, DifferentiableAt ℝ (fderiv ℝ G) x := fun x => (SchwartzMap.fderivCLM ℝ E ℂ G).differentiableAt
  have h1 : ∀ (u w x : E), dS u (dS w G) x = fderiv ℝ (fderiv ℝ G) x u w := by
    intro u w x
    change fderiv ℝ (fun y => fderiv ℝ G y w) x u = _
    rw [fderiv_clm_apply (hd x) (differentiableAt_const w)]
    simp
  ext x
  rw [h1, h1]
  exact ((G.smooth ⊤).contDiffAt.isSymmSndFDerivAt (by simp)) e v

lemma dS_iter_comm (e : E) {m : ℕ} (v : Fin m → E) (G : 𝓢(E, ℂ)) : dS e (∂^{v} G) = ∂^{v} (dS e G) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ← ih]
    exact dS_comm e (v 0) _

lemma fderiv_iterated (e : E) (m : ℕ) (G : 𝓢(E, ℂ)) (x : E) :
    fderiv ℝ (iteratedFDeriv ℝ m G) x e = iteratedFDeriv ℝ m (dS e G) x := by
  ext v
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m G) x :=
    (G.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top m) x
  have h1 := SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (m := v) (f := dS e G) (x := x)
  refine Eq.trans ?_ h1
  rw [← dS_iter_comm, dS_apply]
  have h2 : (((∂^{v} G : 𝓢(E, ℂ))) : E → ℂ) = fun y => iteratedFDeriv ℝ m G y v :=
    funext fun y => SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
  rw [h2]
  exact (fderiv_continuousMultilinear_apply_const_apply hd v e).symm

/-- The bound for the difference quotient in one seminorm. -/
lemma seminorm_slope_le (k m : ℕ) (G : 𝓢(E, ℂ)) (e : E) {t : ℝ} (ht : t ≠ 0) :
    SchwartzMap.seminorm ℂ k m (((t⁻¹ : ℝ) : ℂ) • (G.compSubConstCLM ℂ (-(t • e)) - G) - dS e G) ≤
      HR.weightConst k (m + 1) (dS e G) * (1 + |t| * ‖e‖) ^ k * (|t| * ‖e‖) := by
  set K := HR.weightConst k (m + 1) (dS e G)
  have hK : 0 ≤ K := HR.weightConst_nonneg _ _ _
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h0 : ((((t⁻¹ : ℝ) : ℂ) • (G.compSubConstCLM ℂ (-(t • e)) - G) - dS e G : 𝓢(E, ℂ)) : E → ℂ) =
      (t⁻¹ : ℝ) • ((fun y => G (y - -(t • e))) - (G : E → ℂ)) - (dS e G) := by
    funext y
    simp [SchwartzMap.compSubConstCLM_apply]
  have hG : ContDiff ℝ m (G : E → ℂ) := G.smooth m
  have hG1 : ContDiff ℝ m fun y => G (y - -(t • e)) := hG.comp (contDiff_id.sub contDiff_const)
  have h1 : iteratedFDeriv ℝ m (((t⁻¹ : ℝ) : ℂ) • (G.compSubConstCLM ℂ (-(t • e)) - G) - dS e G : 𝓢(E, ℂ)) x =
      t⁻¹ • (iteratedFDeriv ℝ m G (x + t • e) - iteratedFDeriv ℝ m G x) - iteratedFDeriv ℝ m (dS e G) x := by
    have hq : ContDiff ℝ m ((t⁻¹ : ℝ) • ((fun y => G (y - -(t • e))) - (G : E → ℂ))) := (hG1.sub hG).const_smul t⁻¹
    have hq1 : ContDiff ℝ m ((fun y => G (y - -(t • e))) - (G : E → ℂ)) := hG1.sub hG
    rw [h0, iteratedFDeriv_sub_apply hq.contDiffAt ((dS e G).smooth m).contDiffAt,
      iteratedFDeriv_const_smul_apply hq1.contDiffAt, iteratedFDeriv_sub_apply hG1.contDiffAt hG.contDiffAt,
      iteratedFDeriv_comp_sub, sub_neg_eq_add]
  let φ : ℝ → E [×m]→L[ℝ] ℂ := fun s => ‖x‖ ^ k • (iteratedFDeriv ℝ m G (x + s • e) - s • iteratedFDeriv ℝ m (dS e G) x)
  let φ' : ℝ → E [×m]→L[ℝ] ℂ := fun s => ‖x‖ ^ k • (iteratedFDeriv ℝ m (dS e G) (x + s • e) - iteratedFDeriv ℝ m (dS e G) x)
  have hφ : ∀ s, HasDerivAt φ (φ' s) s := by
    intro s
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m G) (x + s • e) :=
      (G.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top m) _
    have h2 : HasDerivAt (fun s : ℝ => x + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    have h3 := hd.hasFDerivAt.comp_hasDerivAt s h2
    rw [fderiv_iterated] at h3
    have h4 := (hasDerivAt_id s).smul_const (iteratedFDeriv ℝ m (dS e G) x)
    rw [one_smul] at h4
    exact (h3.sub h4).const_smul (‖x‖ ^ k)
  have hb : ∀ s ∈ Set.uIcc 0 t, ‖φ' s‖ ≤ K * (1 + |t| * ‖e‖) ^ k * (|t| * ‖e‖) := by
    intro s hs
    have hst : |s| ≤ |t| := by
      have := Set.abs_sub_left_of_mem_uIcc hs
      simpa using this
    have h2 := HR.seminorm_translate_sub_le k m (dS e G) (dS e G) ((dS e G).compSubConstCLM ℂ (-(s • e))) 0 (-(s • e))
      (fun y => by rw [sub_zero]) (fun y => rfl)
    have h3 := (SchwartzMap.le_seminorm ℂ k m _ x).trans h2
    have h4 : iteratedFDeriv ℝ m ((dS e G).compSubConstCLM ℂ (-(s • e)) - dS e G : 𝓢(E, ℂ)) x =
        iteratedFDeriv ℝ m (dS e G) (x + s • e) - iteratedFDeriv ℝ m (dS e G) x := by
      have h5 : (((dS e G).compSubConstCLM ℂ (-(s • e)) - dS e G : 𝓢(E, ℂ)) : E → ℂ) =
          (fun y => (dS e G) (y - -(s • e))) - ((dS e G) : E → ℂ) := rfl
      have hG2 : ContDiff ℝ m ((dS e G) : E → ℂ) := (dS e G).smooth m
      have hG3 : ContDiff ℝ m fun y => (dS e G) (y - -(s • e)) := hG2.comp (contDiff_id.sub contDiff_const)
      rw [h5, iteratedFDeriv_sub_apply hG3.contDiffAt hG2.contDiffAt, iteratedFDeriv_comp_sub, sub_neg_eq_add]
    rw [h4] at h3
    have h6 : ‖φ' s‖ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (dS e G) (x + s • e) - iteratedFDeriv ℝ m (dS e G) x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h6]
    refine h3.trans ?_
    rw [norm_zero, add_zero, sub_zero, norm_neg, norm_smul, Real.norm_eq_abs]
    gcongr
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (hφ s).hasDerivWithinAt) hb (convex_uIcc 0 t)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have h3 : φ t - φ 0 = (‖x‖ ^ k * t) • iteratedFDeriv ℝ m (((t⁻¹ : ℝ) : ℂ) • (G.compSubConstCLM ℂ (-(t • e)) - G) - dS e G : 𝓢(E, ℂ)) x := by
    rw [h1]
    simp only [φ, zero_smul, add_zero, sub_zero]
    rw [mul_smul, smul_sub t, smul_smul t, mul_inv_cancel₀ ht, one_smul]
    module
  rw [h3, norm_smul, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ k)] at h2
  have ht' : 0 < |t| := abs_pos.mpr ht
  refine le_of_mul_le_mul_right ?_ ht'
  linarith

/-- **The difference quotients of the translates converge in the space of Schwartz functions.** -/
theorem tendsto_slope_translate (G : 𝓢(E, ℂ)) (e : E) :
    Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (G.compSubConstCLM ℂ (-(t • e)) - G)) (𝓝[≠] 0) (𝓝 (dS e G)) := by
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 ?_
  rintro ⟨k, m⟩ ε hε
  have hc : Continuous fun t : ℝ => HR.weightConst k (m + 1) (dS e G) * (1 + |t| * ‖e‖) ^ k * (|t| * ‖e‖) := by fun_prop
  have hl := hc.tendsto 0
  rw [abs_zero, zero_mul, mul_zero] at hl
  filter_upwards [self_mem_nhdsWithin, (hl.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds] with t ht h
  exact (seminorm_slope_le k m G e ht).trans_lt h

/-- A continuous linear map on the translates is differentiable. -/
theorem hasDerivAt_translate {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (L : 𝓢(E, ℂ) →L[ℂ] X) (G : 𝓢(E, ℂ)) (e : E) :
    HasDerivAt (fun t : ℝ => L (G.compSubConstCLM ℂ (-(t • e)))) (L (dS e G)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((L.continuous.tendsto _).comp (tendsto_slope_translate G e)).congr fun t => ?_
  have h0 : G.compSubConstCLM ℂ (-((0 : ℝ) • e)) = G := by
    ext x
    simp [SchwartzMap.compSubConstCLM_apply]
  rw [Function.comp_apply, map_smul, map_sub, zero_add, h0]
  exact (algebraMap_smul ℂ t⁻¹ _)

end translates

/-! ### Tensor products -/

section tensor
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The function `(x, y) ↦ f x * g y`. -/
noncomputable def tens (f : 𝓢(V, ℂ)) (g : 𝓢(W, ℂ)) : 𝓢(V × W, ℂ) where
  toFun x := (f ∘ ContinuousLinearMap.fst ℝ V W) x * (g ∘ ContinuousLinearMap.snd ℝ V W) x
  smooth' := ((f.smooth ⊤).comp (ContinuousLinearMap.fst ℝ V W).contDiff).mul ((g.smooth ⊤).comp (ContinuousLinearMap.snd ℝ V W).contDiff)
  decay' K N := by
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * HR.weightConst K i f * HR.weightConst K (N - i) g, fun x => ?_⟩
    have hf : ContDiff ℝ N (f ∘ ContinuousLinearMap.fst ℝ V W) := (f.smooth N).comp (ContinuousLinearMap.fst ℝ V W).contDiff
    have hg : ContDiff ℝ N (g ∘ ContinuousLinearMap.snd ℝ V W) := (g.smooth N).comp (ContinuousLinearMap.snd ℝ V W).contDiff
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hf hg x le_rfl) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := HR.norm_iteratedFDeriv_comp_le (ContinuousLinearMap.fst ℝ V W) (ContinuousLinearMap.norm_fst_le ℝ V W) f i x
    have h2 := HR.norm_iteratedFDeriv_comp_le (ContinuousLinearMap.snd ℝ V W) (ContinuousLinearMap.norm_snd_le ℝ V W) g (N - i) x
    have h3 := HR.weighted_deriv_le K i f x.1
    have h4 := HR.weighted_deriv_le K (N - i) g x.2
    have h5 : ‖x‖ ^ K ≤ (1 + ‖x.1‖) ^ K * (1 + ‖x.2‖) ^ K := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg x) ?_ K
      rw [Prod.norm_def]
      refine max_le ?_ ?_ <;> nlinarith [norm_nonneg x.1, norm_nonneg x.2]
    calc ‖x‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.fst ℝ V W) x‖ *
          ‖iteratedFDeriv ℝ (N - i) (g ∘ ContinuousLinearMap.snd ℝ V W) x‖)
        ≤ ((1 + ‖x.1‖) ^ K * (1 + ‖x.2‖) ^ K) * ((N.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f x.1‖ * ‖iteratedFDeriv ℝ (N - i) g x.2‖) := by
          gcongr
          · exact h1
          · exact h2
      _ = (N.choose i : ℝ) * ((1 + ‖x.1‖) ^ K * ‖iteratedFDeriv ℝ i f x.1‖) *
          ((1 + ‖x.2‖) ^ K * ‖iteratedFDeriv ℝ (N - i) g x.2‖) := by ring
      _ ≤ (N.choose i : ℝ) * HR.weightConst K i f * HR.weightConst K (N - i) g := by
          have := HR.weightConst_nonneg K i f
          gcongr

end tensor

end IsingCompleteness.Rec
