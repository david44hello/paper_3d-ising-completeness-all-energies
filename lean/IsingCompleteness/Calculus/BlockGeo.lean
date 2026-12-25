-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Analytic.Constructions
public import IsingCompleteness.Calculus.Group

/-!
# The product of two motions near the identity

The motions are exponentials of affine maps, `affE (a, β) (x, s) = (lorB β x + s lorJ β a, s)`. So `comb p q = affE (-(p + q)) affE p affE q` is analytic in `p` and `q`, and it is one if `p` or `q` vanishes. It is a translation times two boosts times a rotation, whose parameters are analytic.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

namespace Blk

/-- Space-time with one more coordinate, for affine maps. -/
abbrev Aff := Vec3 × ℝ

/-- The generator of a motion. -/
noncomputable def genA (p : Vec3 × (ℝ × ℝ)) : Aff →L[ℝ] Aff :=
  ((lorGen p.2).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ) + (ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight p.1).prod 0

theorem genA_apply (p : Vec3 × (ℝ × ℝ)) (y : Aff) : genA p y = (lorGen p.2 y.1 + y.2 • p.1, 0) := rfl

theorem lorGen_add (β γ : ℝ × ℝ) : lorGen (β + γ) = lorGen β + lorGen γ := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [add_apply, lorGen_apply, lorGen_apply, lorGen_apply]
  ext <;> simp <;> ring

/-- The generator depends linearly on the parameter. -/
noncomputable def genL : (Vec3 × (ℝ × ℝ)) →L[ℝ] (Aff →L[ℝ] Aff) := LinearMap.toContinuousLinearMap
  { toFun := genA
    map_add' := fun p q => by
      refine ContinuousLinearMap.ext fun y => ?_
      rw [add_apply, genA_apply, genA_apply, genA_apply, Prod.snd_add, lorGen_add, add_apply, Prod.fst_add, smul_add]
      ext <;> simp <;> ring
    map_smul' := fun c p => by
      refine ContinuousLinearMap.ext fun y => ?_
      rw [RingHom.id_apply, smul_apply, genA_apply, genA_apply, Prod.smul_snd, lorGen_smul, smul_apply, Prod.smul_fst]
      ext <;> simp <;> ring }

theorem genL_apply (p : Vec3 × (ℝ × ℝ)) : genL p = genA p := rfl

/-- The affine map of a motion about the origin. -/
noncomputable def affE (p : Vec3 × (ℝ × ℝ)) : Aff →L[ℝ] Aff := NormedSpace.exp (genL p)

theorem affE_analytic (p : Vec3 × (ℝ × ℝ)) : AnalyticAt ℝ affE p := by
  let _ : NormedAlgebra ℚ (Aff →L[ℝ] Aff) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) (genL p)).comp (genL.analyticAt p)

theorem affE_zero : affE 0 = 1 := by rw [affE, map_zero, NormedSpace.exp_zero]

theorem affE_neg (p : Vec3 × (ℝ × ℝ)) : affE (-p) * affE p = 1 := by
  let _ : NormedAlgebra ℚ (Aff →L[ℝ] Aff) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h2 : genL (-p) + genL p = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  have h3 : Commute (genL (-p)) (genL p) := by
    rw [map_neg]; unfold Commute SemiconjBy; refine ContinuousLinearMap.ext fun y => ?_
    simp only [mul_apply_eq_comp, neg_apply, map_neg]
  rw [affE, affE, ← NormedSpace.exp_add_of_commute h3, h2, NormedSpace.exp_zero]

/-- Uniqueness of the one-parameter group, for equations with the generator on the right. -/
theorem exp_ode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G : E →L[ℝ] E) (F : ℝ → E →L[ℝ] E) (h0 : F 0 = 1) (h : ∀ s, HasDerivAt F (F s * G) s) (s : ℝ) : NormedSpace.exp (s • G) = F s := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hd : ∀ t, HasDerivAt (fun t : ℝ => F t * NormedSpace.exp (t • (-G))) 0 t := by
    intro t
    have h2 := (h t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-G) t)
    convert h2 using 1
    rw [mul_assoc, ← mul_add, ← add_mul, add_neg_cancel, zero_mul, mul_zero]
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  simp only [zero_smul, NormedSpace.exp_zero, h0, one_mul] at hc
  have h1 : NormedSpace.exp (s • (-G)) * NormedSpace.exp (s • G) = 1 := by
    have h2 : s • (-G) + s • G = 0 := by rw [← smul_add, neg_add_cancel, smul_zero]
    have h3 : Commute (s • (-G)) (s • G) := by
      unfold Commute SemiconjBy; refine ContinuousLinearMap.ext fun y => ?_
      simp only [mul_apply_eq_comp, smul_apply, neg_apply, map_neg, map_smul, smul_neg]
    rw [← NormedSpace.exp_add_of_commute h3, h2, NormedSpace.exp_zero]
  calc NormedSpace.exp (s • G) = (F s * NormedSpace.exp (s • (-G))) * NormedSpace.exp (s • G) := by rw [hc, one_mul]
    _ = F s := by rw [mul_assoc, h1, mul_one]

theorem lorB_deriv (β : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => lorB (t • β)) (lorB (t • β) * lorGen β) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lorGen β) t
  simpa [lorB, lorGen_smul] using h

theorem lorJ_deriv (β : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => t • lorJ (t • β)) (lorB (t • β)) t := by
  have h : (fun t : ℝ => t • lorJ (t • β)) = fun t => ∫ u in (0 : ℝ)..t, lorB (u • β) := funext fun t => lorJ_smul t β
  rw [h]
  have hc : Continuous fun s : ℝ => lorB (s • β) := lorB_continuous.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt

/-- The affine map in terms of the boost and its integral. -/
theorem affE_apply (p : Vec3 × (ℝ × ℝ)) (y : Aff) : affE p y = (lorB p.2 y.1 + y.2 • lorJ p.2 p.1, y.2) := by
  let F : ℝ → Aff →L[ℝ] Aff := fun t => ((lorB (t • p.2)).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ) + (ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight ((t • lorJ (t • p.2)) p.1)).prod (ContinuousLinearMap.snd ℝ Vec3 ℝ)
  have hF : ∀ t y, F t y = (lorB (t • p.2) y.1 + y.2 • (t • lorJ (t • p.2)) p.1, y.2) := fun t y => rfl
  have h0 : F 0 = 1 := by
    refine ContinuousLinearMap.ext fun y => ?_
    rw [hF, zero_smul, zero_smul, lorB_zero, zero_apply, smul_zero, add_zero]; rfl
  have hd : ∀ t, HasDerivAt F (F t * genA p) t := fun t => by
    -- the map from the two parts to the affine map is linear and bounded
    let Q : (Vec3 →L[ℝ] Vec3) × (Vec3 →L[ℝ] Vec3) →L[ℝ] (Aff →L[ℝ] Aff) := LinearMap.toContinuousLinearMap
      { toFun := fun AB => (AB.1.comp (ContinuousLinearMap.fst ℝ Vec3 ℝ) + (ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight (AB.2 p.1)).prod 0
        map_add' := fun A B => by
          refine ContinuousLinearMap.ext fun y => Prod.ext ?_ (by simp)
          simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', Prod.fst_add,
            Prod.snd_add, smul_add, Prod.mk_add_mk]
          abel
        map_smul' := fun c A => by
          refine ContinuousLinearMap.ext fun y => Prod.ext ?_ (by simp)
          simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', Prod.smul_fst,
            Prod.smul_snd, RingHom.id_apply, Prod.smul_mk, smul_add]
          rw [smul_comm c] }
    have hQ : ∀ AB y, Q AB y = (AB.1 y.1 + y.2 • AB.2 p.1, 0) := fun AB y => rfl
    let F₂ : Aff →L[ℝ] Aff := (0 : Aff →L[ℝ] Vec3).prod (ContinuousLinearMap.snd ℝ Vec3 ℝ)
    have e : F = fun t => Q (lorB (t • p.2), t • lorJ (t • p.2)) + F₂ := by
      funext t
      refine ContinuousLinearMap.ext fun y => ?_
      rw [hF, add_apply, hQ]
      change _ = (_ + 0, 0 + y.2)
      rw [add_zero, zero_add]
    have h1 : HasDerivAt (fun t : ℝ => (lorB (t • p.2), t • lorJ (t • p.2))) (lorB (t • p.2) * lorGen p.2, lorB (t • p.2)) t := (lorB_deriv p.2 t).prodMk (lorJ_deriv p.2 t)
    have h2 := (Q.hasFDerivAt.comp_hasDerivAt t h1).add_const F₂
    rw [e]
    refine h2.congr_deriv ?_
    refine ContinuousLinearMap.ext fun y => ?_
    rw [hQ, ← e]
    change _ = F t (genA p y)
    rw [hF, genA_apply]
    simp only [zero_smul, add_zero, map_add, map_smul]
    rfl
  have h := exp_ode (genA p) F h0 hd 1
  rw [one_smul] at h
  rw [affE, genL_apply, h, hF, one_smul, one_smul]

theorem mink_lorB (β : ℝ × ℝ) (x y : Vec3) : mink (lorB β x) (lorB β y) = mink x y := by
  obtain ⟨Λ, h1, h2⟩ := (poin_lorB β).lin
  have h3 : ∀ x, lorB β x = Λ x := fun x => by rw [h1, map_zero, add_zero]
  rw [h3, h3, h2]

/-- The product of two motions, compared with the motion of the sum. -/
noncomputable def comb (x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))) : Aff →L[ℝ] Aff := affE (-(x.1 + x.2)) * (affE x.1 * affE x.2)

theorem comb_left (p : Vec3 × (ℝ × ℝ)) : comb (p, 0) = 1 := by
  rw [comb, affE_zero, add_zero, mul_one, affE_neg]

theorem comb_right (q : Vec3 × (ℝ × ℝ)) : comb (0, q) = 1 := by
  rw [comb, affE_zero, zero_add, one_mul, affE_neg]

theorem comb_analytic : AnalyticAt ℝ comb 0 := by
  have h1 : AnalyticAt ℝ (fun x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ)) => affE (-(x.1 + x.2))) 0 := (affE_analytic _).comp ((analyticAt_fst.add analyticAt_snd).neg)
  have h2 : AnalyticAt ℝ (fun x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ)) => affE x.1) 0 := (affE_analytic _).comp analyticAt_fst
  have h3 : AnalyticAt ℝ (fun x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ)) => affE x.2) 0 := (affE_analytic _).comp analyticAt_snd
  exact h1.mul (h2.mul h3)

/-- The linear part of `comb`. -/
noncomputable def lamC (x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))) : Vec3 →L[ℝ] Vec3 := lorB (-(x.1.2 + x.2.2)) * (lorB x.1.2 * lorB x.2.2)

/-- The translation part of `comb`. -/
noncomputable def traC (x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))) : Vec3 := (comb x (0, 1)).1

theorem comb_apply (x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))) (y : Vec3) : comb x (y, 1) = (lamC x y + traC x, 1) := by
  have h1 : ∀ y s, comb x (y, s) = (lamC x y + s • traC x, s) := fun y s => by
    have h2 : comb x (y, s) = comb x (y, 0) + s • comb x (0, 1) := by
      rw [← map_smul, ← map_add]; congr 1; ext <;> simp
    have h3 : comb x (y, 0) = (lamC x y, 0) := by
      change affE _ (affE _ (affE _ (y, 0))) = _
      rw [affE_apply, affE_apply, affE_apply]
      simp only [zero_smul, add_zero]
      rfl
    have h4 : (comb x (0, 1)).2 = 1 := by
      change (affE _ (affE _ (affE _ ((0 : Vec3), (1 : ℝ))))).2 = _
      rw [affE_apply, affE_apply, affE_apply]
    rw [h2, h3]
    refine Prod.ext rfl ?_
    simp [h4]
  rw [h1, one_smul]

theorem lamC_eq (x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))) (y : Vec3) : lamC x y = (comb x (y, 0)).1 := by
  change _ = (affE _ (affE _ (affE _ (y, 0)))).1
  rw [affE_apply, affE_apply, affE_apply]
  simp only [zero_smul, add_zero]
  rfl

theorem lamC_mink (x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))) (y y' : Vec3) : mink (lamC x y) (lamC x y') = mink y y' := by
  change mink (lorB _ (lorB _ (lorB _ y))) (lorB _ (lorB _ (lorB _ y'))) = _
  rw [mink_lorB, mink_lorB, mink_lorB]

/-! ### The parameters -/

/-- The boost of a Lorentz map in the second direction. -/
noncomputable def parV (Λ : Vec3 → Vec3) : ℝ := Real.arsinh (Λ (0, 0, 1)).2.1
/-- The boost of a Lorentz map in the first direction. -/
noncomputable def parU (Λ : Vec3 → Vec3) : ℝ := Real.arsinh ((Λ (0, 0, 1)).1 / √(1 + (Λ (0, 0, 1)).2.1 ^ 2))
/-- The Lorentz map without its boosts. -/
noncomputable def restR (Λ : Vec3 → Vec3) (x : Vec3) : Vec3 := boostMap 1 (-parV Λ) (boostMap 0 (-parU Λ) (Λ x))

/-- A Lorentz map near the identity is a product of two boosts and a rotation. -/
theorem lorentz_factor (Λ : Vec3 →L[ℝ] Vec3) (hm : ∀ x y, mink (Λ x) (Λ y) = mink x y) (he : 0 < (Λ (0, 0, 1)).2.2) (h1 : 0 < (restR Λ (1, 0, 0)).1) (h2 : 0 < (restR Λ (0, 1, 0)).2.1) (x : Vec3) :
    Λ x = boostMap 0 (parU Λ) (boostMap 1 (parV Λ) (rotMap (Real.arcsin (restR Λ (1, 0, 0)).2.1) x)) := by
  set u := parU Λ with hu
  set v := parV Λ with hv
  let ρ : Vec3 →ₗ[ℝ] Vec3 := (grpBoost 1 (-v)).toLinearEquiv.toLinearMap ∘ₗ (grpBoost 0 (-u)).toLinearEquiv.toLinearMap ∘ₗ Λ.toLinearMap
  have hρ : ∀ x, ρ x = restR Λ x := fun x => rfl
  have hρm : ∀ x y, mink (ρ x) (ρ y) = mink x y := fun x y => by
    rw [hρ, hρ, restR, restR, grp_mink_boost, grp_mink_boost, hm]
  have ht : ρ (0, 0, 1) = (0, 0, 1) := by
    have h3 : Λ (0, 0, 1) = boostMap 0 u (boostMap 1 v (0, 0, 1)) := by
      have h4 := hm (0, 0, 1) (0, 0, 1)
      set w := Λ (0, 0, 1) with hw
      have hc : 0 < √(1 + w.2.1 ^ 2) := by positivity
      have hc2 : √(1 + w.2.1 ^ 2) ^ 2 = 1 + w.2.1 ^ 2 := Real.sq_sqrt (by positivity)
      have e1 : √(1 + (w.1 / √(1 + w.2.1 ^ 2)) ^ 2) = w.2.2 / √(1 + w.2.1 ^ 2) := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
        simp only [mink] at h4
        norm_num at h4
        field_simp
        rw [hc2]
        linarith
      simp only [boostMap, hu, hv, parU, parV, ← hw, Real.sinh_arsinh, Real.cosh_arsinh, e1, ite_true, one_ne_zero, ite_false]
      ext <;> simp <;> field_simp
    rw [hρ, restR, h3, grp_boost_left, grp_boost_left]
  have h3 := grp_lorentz_rot ρ hρm ht h1 h2 x
  rw [hρ] at h3
  rw [← hρ (1, 0, 0), ← h3, restR, grp_boost_right, grp_boost_right]

/-- The six parameters: a translation, two boosts and a rotation. -/
noncomputable def rr (x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))) : Fin 6 → ℝ :=
  ![(traC x).1, (traC x).2.1, (traC x).2.2, parU (lamC x), parV (lamC x), Real.arcsin (restR (lamC x) (1, 0, 0)).2.1]

theorem lamC_one {x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))} (h : comb x = 1) (y : Vec3) : lamC x y = y := by rw [lamC_eq, h]; rfl

theorem restR_one {Λ : Vec3 → Vec3} (h : ∀ y, Λ y = y) (y : Vec3) : parU Λ = 0 ∧ parV Λ = 0 ∧ restR Λ y = y := by
  have h1 : parU Λ = 0 := by simp [parU, h]
  have h2 : parV Λ = 0 := by simp [parV, h]
  refine ⟨h1, h2, ?_⟩
  rw [restR, h1, h2, h, neg_zero, grp_boost_zero, grp_boost_zero]

theorem rr_one {x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))} (h : comb x = 1) : rr x = 0 := by
  have h1 : traC x = 0 := by rw [traC, h]; rfl
  obtain ⟨h2, h3, h4⟩ := restR_one (lamC_one h) (1, 0, 0)
  unfold rr
  rw [h1, h2, h3, h4]
  ext i
  fin_cases i <;> simp

theorem rr_left (p : Vec3 × (ℝ × ℝ)) : rr (p, 0) = 0 := rr_one (comb_left p)
theorem rr_right (q : Vec3 × (ℝ × ℝ)) : rr (0, q) = 0 := rr_one (comb_right q)

section analytic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem boost_analytic {f : E → ℝ} {g : E → Vec3} {x : E} (i : Fin 2) (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun x => boostMap i (f x) (g x)) x := by
  have hc : AnalyticAt ℝ (fun x => Real.cosh (f x)) x := (Real.contDiff_cosh (n := ⊤)).contDiffAt.analyticAt.comp hf
  have hs : AnalyticAt ℝ (fun x => Real.sinh (f x)) x := (Real.contDiff_sinh (n := ⊤)).contDiffAt.analyticAt.comp hf
  have g1 : AnalyticAt ℝ (fun x => (g x).1) x := analyticAt_fst.comp hg
  have g2 : AnalyticAt ℝ (fun x => (g x).2.1) x := analyticAt_fst.comp (analyticAt_snd.comp hg)
  have g3 : AnalyticAt ℝ (fun x => (g x).2.2) x := analyticAt_snd.comp (analyticAt_snd.comp hg)
  unfold boostMap
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact ((hc.mul g1).add (hs.mul g3)).prod (g2.prod ((hs.mul g1).add (hc.mul g3)))
  · simp only [hi, ite_false]
    exact g1.prod (((hc.mul g2).add (hs.mul g3)).prod ((hs.mul g2).add (hc.mul g3)))

end analytic

theorem lamC_analytic (y : Vec3) : AnalyticAt ℝ (fun x => lamC x y) 0 := by
  have h : (fun x => lamC x y) = fun x => ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp (ContinuousLinearMap.apply ℝ Aff ((y, 0) : Aff))) (comb x) := funext fun x => lamC_eq x y
  rw [h]
  exact ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp (ContinuousLinearMap.apply ℝ Aff ((y, 0) : Aff))).analyticAt _ |>.comp comb_analytic

theorem traC_analytic : AnalyticAt ℝ traC 0 := by
  have h : traC = fun x => ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp (ContinuousLinearMap.apply ℝ Aff ((0, 1) : Aff))) (comb x) := rfl
  rw [h]
  exact ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp (ContinuousLinearMap.apply ℝ Aff ((0, 1) : Aff))).analyticAt _ |>.comp comb_analytic

theorem arsinh_analytic (x : ℝ) : AnalyticAt ℝ Real.arsinh x := (Real.contDiff_arsinh (n := ⊤)).contDiffAt.analyticAt

theorem parV_analytic : AnalyticAt ℝ (fun x => parV (lamC x)) 0 := by
  unfold parV
  exact (arsinh_analytic _).comp (analyticAt_fst.comp (analyticAt_snd.comp (lamC_analytic (0, 0, 1))))

theorem parU_analytic : AnalyticAt ℝ (fun x => parU (lamC x)) 0 := by
  unfold parU
  have h1 : AnalyticAt ℝ (fun x => (lamC x (0, 0, 1)).1) 0 := analyticAt_fst.comp (lamC_analytic (0, 0, 1))
  have h2 : AnalyticAt ℝ (fun x => (lamC x (0, 0, 1)).2.1) 0 := analyticAt_fst.comp (analyticAt_snd.comp (lamC_analytic (0, 0, 1)))
  have h3 : AnalyticAt ℝ (fun x => √(1 + (lamC x (0, 0, 1)).2.1 ^ 2)) 0 :=
    AnalyticAt.comp (g := fun y : ℝ => √y) (f := fun x => 1 + (lamC x (0, 0, 1)).2.1 ^ 2) (Real.contDiffAt_sqrt (n := ⊤) (x := 1 + (lamC 0 (0, 0, 1)).2.1 ^ 2) (by positivity)).analyticAt
      (analyticAt_const.add (h2.pow 2))
  exact (arsinh_analytic _).comp (h1.div h3 (by positivity))

theorem restR_analytic (y : Vec3) : AnalyticAt ℝ (fun x => restR (lamC x) y) 0 := by
  unfold restR
  exact boost_analytic 1 parV_analytic.neg (boost_analytic 0 parU_analytic.neg (lamC_analytic y))

theorem comb_zero : comb 0 = 1 := comb_left 0

theorem rr_analytic (κ : Fin 6) : AnalyticAt ℝ (fun x => rr x κ) 0 := by
  have h0 := restR_one (lamC_one comb_zero) (1, 0, 0)
  have h1 : AnalyticAt ℝ (fun x => (restR (lamC x) (1, 0, 0)).2.1) 0 := analyticAt_fst.comp (analyticAt_snd.comp (restR_analytic (1, 0, 0)))
  have h2 : (restR (lamC 0) (1, 0, 0)).2.1 = 0 := by rw [h0.2.2]
  fin_cases κ
  · exact analyticAt_fst.comp traC_analytic
  · exact analyticAt_fst.comp (analyticAt_snd.comp traC_analytic)
  · exact analyticAt_snd.comp (analyticAt_snd.comp traC_analytic)
  · exact parU_analytic
  · exact parV_analytic
  · exact AnalyticAt.comp (g := Real.arcsin) (f := fun x => (restR (lamC x) (1, 0, 0)).2.1)
      (Real.contDiffAt_arcsin (n := ⊤) (x := (restR (lamC 0) (1, 0, 0)).2.1) (by rw [h2]; norm_num) (by rw [h2]; norm_num)).analyticAt h1

/-- **The product of two small motions** is the motion of the sum, times a translation, two boosts and a rotation with the parameters `rr`. -/
theorem comb_factor : ∃ ρ > 0, ∀ x : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ)), ‖x‖ ≤ ρ → ∀ y : Vec3,
    comb x (y, 1) = (boostMap 0 (rr x 3) (boostMap 1 (rr x 4) (rotMap (rr x 5) y)) + (rr x 0, rr x 1, rr x 2), 1) := by
  have h0 := fun y => (restR_one (lamC_one comb_zero) y).2.2
  have c1 : ∀ᶠ x in nhds (0 : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))), 0 < (lamC x (0, 0, 1)).2.2 :=
    (continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp (lamC_analytic (0, 0, 1)).continuousAt)).eventually_const_lt (by
      simp only [Function.comp_apply]; rw [lamC_one comb_zero]; norm_num)
  have c2 : ∀ᶠ x in nhds (0 : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))), 0 < (restR (lamC x) (1, 0, 0)).1 :=
    (continuous_fst.continuousAt.comp (restR_analytic (1, 0, 0)).continuousAt).eventually_const_lt (by simp only [Function.comp_apply]; rw [h0]; norm_num)
  have c3 : ∀ᶠ x in nhds (0 : (Vec3 × (ℝ × ℝ)) × (Vec3 × (ℝ × ℝ))), 0 < (restR (lamC x) (0, 1, 0)).2.1 :=
    (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp (restR_analytic (0, 1, 0)).continuousAt)).eventually_const_lt (by simp only [Function.comp_apply]; rw [h0]; norm_num)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (c1.and (c2.and c3))
  refine ⟨ρ / 2, half_pos hρ, fun x hx y => ?_⟩
  obtain ⟨d1, d2, d3⟩ := h (y := x) (by rw [dist_zero_right]; linarith)
  rw [comb_apply, lorentz_factor (lamC x) (lamC_mink x) d1 d2 d3 y]
  rfl

end Blk

end IsingCompleteness
