-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Quant
public import IsingCompleteness.Calculus.Group

/-!
# The motions of the abstract calculus are the motions `T.expo`, and square summable families

`rep₁_expo`: the motions of `rep₁` are the exponentials `T.expo z L a` of `Calculus/Group.lean`. `LocRep.fam`: the representation on square summable families of any size, with a representation of its own, for example with base points
of its own, for every member. The theorems on a `Chain` hold for all of these representations.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology BigOperators ENNReal SchwartzMap

/-! ### The motions -/

/-- The parameter `((𝐚, a⁰), b)` of `T.expo` that belongs to the dual variables of `(E, p₁, p₂, k₁, k₂)`. -/
def toA (v : V₁) : Vec3 × (ℝ × ℝ) := ((-(v 1), -(v 2), v 0), (v 3, v 4))

/-- The exponential of a generator as an affine map. -/
theorem exA_eq (v : V₁) (z : Q4) : exA v z = (lorB (toA v).2 z.1 + z.2 • lorJ (toA v).2 (toA v).1, z.2) := by
  let _ : NormedAlgebra ℚ (Vec3 →L[ℝ] Vec3) := NormedAlgebra.restrictScalars ℚ ℝ _
  set β := (toA v).2 with hβ
  set a := (toA v).1 with ha
  let A0 : Q4 →L[ℝ] Vec3 := (ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight a
  let Φ : (Vec3 →L[ℝ] Vec3) →L[ℝ] Af := (ContinuousLinearMap.compL ℝ Q4 Vec3 Q4 (ContinuousLinearMap.inl ℝ Vec3 ℝ)).comp ((ContinuousLinearMap.compL ℝ Q4 Vec3 Vec3).flip (ContinuousLinearMap.fst ℝ Vec3 ℝ))
  let Ψ : (Vec3 →L[ℝ] Vec3) →L[ℝ] Af := (ContinuousLinearMap.compL ℝ Q4 Vec3 Q4 (ContinuousLinearMap.inl ℝ Vec3 ℝ)).comp ((ContinuousLinearMap.compL ℝ Q4 Vec3 Vec3).flip A0)
  let D : Af := (ContinuousLinearMap.inr ℝ Vec3 ℝ).comp (ContinuousLinearMap.snd ℝ Vec3 ℝ)
  let M : ℝ → Af := fun t => Φ (lorB (t • β)) + Ψ (∫ u in (0 : ℝ)..t, lorB (u • β)) + D
  have hMa : ∀ t z, M t z = (lorB (t • β) z.1 + z.2 • (∫ u in (0 : ℝ)..t, lorB (u • β)) a, z.2) := fun t z => by
    change ((lorB (t • β) z.1, (0 : ℝ)) + ((∫ u in (0 : ℝ)..t, lorB (u • β)) (z.2 • a), (0 : ℝ))) + ((0 : Vec3), z.2) = _
    rw [map_smul]
    simp
  have hc : Continuous fun u : ℝ => lorB (u • β) := lorB_continuous.comp (by fun_prop)
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => lorB (t • β)) (lorB (t • β) * lorGen β) t := fun t => by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lorGen β) t
    simp only [lorB, lorGen_smul]
    exact h
  have d2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, lorB (u • β)) (lorB (t • β)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd : ∀ t : ℝ, HasDerivAt M (M t * genA v) t := fun t => by
    have h := ((Φ.hasFDerivAt.comp_hasDerivAt t (d1 t)).add (Ψ.hasFDerivAt.comp_hasDerivAt t (d2 t))).add_const D
    refine h.congr_deriv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    change (lorB (t • β) (lorGen β z.1), (0 : ℝ)) + (lorB (t • β) (z.2 • a), (0 : ℝ)) = M t (genA v z)
    rw [hMa]
    have e1 : (genA v z).2 = 0 := rfl
    have e2 : (genA v z).1 = lorGen β z.1 + z.2 • a := by
      rw [lorGen_apply, genA_apply]
      ext <;> simp [hβ, ha, toA] <;> ring
    rw [e1, e2, map_add]
    simp
  have h0 : M 0 = 1 := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [hMa]
    simp [lorB_zero]
  have h1 := exp_of_deriv hd h0 1
  rw [one_smul] at h1
  change NormedSpace.exp (genA v) z = _
  rw [← h1, hMa, one_smul, lorJ]

/-- The operator of an affine map is the operator of `Calculus/Group.lean`. -/
theorem ope_eq_mot {S : ScalingSequence} {T : ScalingLimit S} {g : Af} (h : HasOpe T g) {φ : Vec3 → Vec3} (hφ : Poin φ) (he : ∀ x, (g (x, 1)).1 = φ x) : ope T g = T.mot φ := by
  refine T.acts_unique hφ ?_ (T.acts_mot hφ)
  obtain ⟨hL, k, h1, h2, h3, h4, h5⟩ := rel_ope h
  have hkg : ∀ x, (k (φ x, 1)).1 = x := fun x => by
    have e1 : g (x, 1) = (φ x, 1) := Prod.ext (he x) (hL.aff _)
    rw [← e1]
    exact congrArg Prod.fst (DFunLike.congr_fun h1 (x, 1))
  have hgk : ∀ x, φ (k (x, 1)).1 = x := fun x => by
    have e1 : k (x, 1) = ((k (x, 1)).1, 1) := Prod.ext rfl (h3.aff _)
    rw [← he, ← e1]
    exact congrArg Prod.fst (DFunLike.congr_fun h2 (x, 1))
  refine ⟨h5, fun n f f₂ hf₂ => ?_⟩
  obtain ⟨f₁, hf₁, e⟩ := h4 n f
  rw [e]
  congr 1
  refine SchwartzMap.ext fun x => ?_
  rw [hf₁, ← hf₂]
  congr 1
  funext l
  exact hgk (x l)

/-- **The motions of `rep₁` are the motions `T.expo`.** -/
theorem rep₁_expo {S : ScalingSequence} {T : ScalingLimit S} (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (v : V₁) : (rep₁ T z L hL).G v = T.expo z L (toA v) := by
  refine ope_eq_mot (hasOpe_cj_exA T z hL _) (poin_expo z L _) fun x => ?_
  change (trA (pl z) (diA L (exA (L⁻¹ • v) (diA L⁻¹ (trA (-pl z) (x, 1)))))).1 = _
  have e1 : (toA (L⁻¹ • v)).2 = L⁻¹ • (toA v).2 := by simp [toA]
  have e2 : (toA (L⁻¹ • v)).1 = L⁻¹ • (toA v).1 := by simp [toA]
  have e3 : trA (-pl z) (x, 1) = (x - pl z, 1) := by rw [trA_apply]; ext <;> simp [sub_eq_add_neg]
  have e4 : ∀ y : Vec3, (trA (pl z) (y, 1)).1 = pl z + y := fun y => by rw [trA_apply]; ext <;> simp [add_comm]
  rw [e3, diA_apply, exA_eq, e1, e2, diA_apply]
  simp only [one_smul]
  rw [e4, map_smul, map_smul, smul_add, smul_inv_smul₀ hL, smul_inv_smul₀ hL, expoMap, add_assoc]
  rfl

/-- The motions of `n` factors. -/
theorem tRep_expo {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) (v : Par n) :
    (tRep T e z L hL).G v = HT.map fun i => T.expo (z i) L (toA (prj n v (e.symm i))) := by
  change (HT.map fun i => (rep₁ T (z i) L hL).G (prj n v (e.symm i))) = _
  simp only [rep₁_expo]

/-! ### Square summable families -/

section
variable {W : Type} {X : W → Type} [∀ w, NormedAddCommGroup (X w)] [∀ w, NormedSpace ℂ (X w)]

/-- Isometries of the members give an isometry of the square summable families. -/
noncomputable def famL (A : ∀ w, Bd (X w)) (hA : ∀ w x, ‖A w x‖ = ‖x‖) : Bd (lp X 2) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun w => A w (x w), (lp.memℓp x).mono' (fun w => (hA w (x w)).le)⟩
      map_add' := fun x y => lp.ext (funext fun w => map_add (A w) (x w) (y w))
      map_smul' := fun c x => lp.ext (funext fun w => map_smul (A w) c (x w)) } 1 fun x => by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) fun w => (hA w (x w)).le

theorem norm_famL (A : ∀ w, Bd (X w)) (hA : ∀ w x, ‖A w x‖ = ‖x‖) (x : lp X 2) : ‖famL A hA x‖ = ‖x‖ :=
  le_antisymm (lp.norm_mono (by norm_num) fun w => (hA w (x w)).le) (lp.norm_mono (by norm_num) fun w => (hA w (x w)).ge)

end

end IsingCompleteness.Quant
