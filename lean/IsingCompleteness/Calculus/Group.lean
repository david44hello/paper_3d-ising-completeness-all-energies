-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import IsingCompleteness.Limit.Defs

/-!
# The motions of a cluster

A theory `T` has translations and the boosts in two directions. They act geometrically on the field vectors, and the field vectors are dense. So every map of space-time that is a product of translations and boosts has exactly one unitary
operator, `T.mot φ`. The motions that quantize a function are the exponentials `T.expo z L a = e^{i (a⁰ H - 𝐚·P + b·(K - z H)/L)}`, `a = ((𝐚, a⁰), b)`. They are true exponentials, not ordered products: a change of the base point, of the
scale or of the time acts linearly on the parameter, without an error.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

/-! ### The geometry -/

/-- The generators of the two boosts: `boostMap i η = exp (η K_i)`. -/
noncomputable def lorGen (β : ℝ × ℝ) : Vec3 →L[ℝ] Vec3 :=
  β.1 • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight ((0, 0, 1) : Vec3) + ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight ((1, 0, 0) : Vec3)) +
  β.2 • (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight ((0, 0, 1) : Vec3) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight ((0, 1, 0) : Vec3))

/-- The pure boost with the rapidity `β`. -/
noncomputable def lorB (β : ℝ × ℝ) : Vec3 →L[ℝ] Vec3 := NormedSpace.exp (lorGen β)

/-- `∫₀¹ exp (s β·K) ds`. -/
noncomputable def lorJ (β : ℝ × ℝ) : Vec3 →L[ℝ] Vec3 := ∫ s in (0 : ℝ)..1, lorB (s • β)

/-- The rotation of the plane by the angle `θ`. -/
noncomputable def rotMap (θ : ℝ) (x : Vec3) : Vec3 := (Real.cos θ * x.1 - Real.sin θ * x.2.1, Real.sin θ * x.1 + Real.cos θ * x.2.1, x.2.2)

/-- A point of the plane at time zero. -/
def atZero (z : Plane) : Vec3 := (z.1, z.2, 0)

/-- The map of space-time that belongs to `e^{i (a⁰ H - 𝐚·P + b·(K - z H)/L)}`. -/
noncomputable def expoMap (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) (x : Vec3) : Vec3 := atZero z + lorB (L⁻¹ • a.2) (x - atZero z) + lorJ (L⁻¹ • a.2) a.1

/-- The products of translations and boosts. -/
inductive Poin : (Vec3 → Vec3) → Prop
  | trans (a : Vec3) : Poin fun x => x + a
  | boost (i : Fin 2) (η : ℝ) : Poin (boostMap i η)
  | comp {φ ψ : Vec3 → Vec3} : Poin φ → Poin ψ → Poin (φ ∘ ψ)

/-! #### Helpers of the geometry -/

theorem grp_boost_zero (i : Fin 2) (x : Vec3) : boostMap i 0 x = x := by
  unfold boostMap; split_ifs <;> simp

theorem grp_boost_add (i : Fin 2) (η η' : ℝ) (x : Vec3) : boostMap i (η + η') x = boostMap i η (boostMap i η' x) := by
  unfold boostMap
  split_ifs <;> simp only [Real.cosh_add, Real.sinh_add] <;> ext <;> simp only <;> ring

theorem grp_boost_right (i : Fin 2) (η : ℝ) (x : Vec3) : boostMap i η (boostMap i (-η) x) = x := by
  rw [← grp_boost_add, add_neg_cancel, grp_boost_zero]

theorem grp_boost_left (i : Fin 2) (η : ℝ) (x : Vec3) : boostMap i (-η) (boostMap i η x) = x := by
  rw [← grp_boost_add, neg_add_cancel, grp_boost_zero]

/-- The boost as an invertible linear map. -/
noncomputable def grpBoost (i : Fin 2) (η : ℝ) : Vec3 ≃L[ℝ] Vec3 where
  toFun := boostMap i η
  invFun := boostMap i (-η)
  map_add' x y := by unfold boostMap; split_ifs <;> ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by unfold boostMap; split_ifs <;> ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv := grp_boost_left i η
  right_inv := grp_boost_right i η
  continuous_toFun := by change Continuous fun x => boostMap i η x; unfold boostMap; split_ifs <;> fun_prop
  continuous_invFun := by change Continuous fun x => boostMap i (-η) x; unfold boostMap; split_ifs <;> fun_prop

theorem grpBoost_apply (i : Fin 2) (η : ℝ) (x : Vec3) : grpBoost i η x = boostMap i η x := rfl

theorem lorGen_apply (β : ℝ × ℝ) (x : Vec3) : lorGen β x = (β.1 * x.2.2, β.2 * x.2.2, β.1 * x.1 + β.2 * x.2.1) := by
  simp [lorGen]

theorem lorGen_smul (s : ℝ) (β : ℝ × ℝ) : lorGen (s • β) = s • lorGen β := by
  simp only [lorGen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, mul_smul]

theorem lorGen_continuous : Continuous lorGen := by
  unfold lorGen; fun_prop

/-- Uniqueness of the one-parameter group with the generator `G`. -/
theorem grp_exp_eq (G : Vec3 →L[ℝ] Vec3) (F : ℝ → Vec3 →L[ℝ] Vec3) (h0 : F 0 = 1) (h : ∀ s, HasDerivAt F (G * F s) s) (s : ℝ) :
    NormedSpace.exp (s • G) = F s := by
  let _ : NormedAlgebra ℚ (Vec3 →L[ℝ] Vec3) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hd : ∀ t, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-G)) * F t) 0 t := by
    intro t
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-G) t).mul (h t)
    convert h2 using 1
    have h3 : -G * F t + G * F t = 0 := by ext <;> simp
    rw [mul_assoc, ← mul_add, h3, mul_zero]
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  simp only [zero_smul, NormedSpace.exp_zero, h0, one_mul] at hc
  have h1 : NormedSpace.exp (s • G) * NormedSpace.exp (s • (-G)) = 1 := by
    have h2 : s • G + s • (-G) = 0 := by ext <;> simp
    have h3 : Commute (s • G) (s • (-G)) := by unfold Commute SemiconjBy; ext <;> simp
    rw [← NormedSpace.exp_add_of_commute h3, h2, NormedSpace.exp_zero]
  calc NormedSpace.exp (s • G) = NormedSpace.exp (s • G) * (NormedSpace.exp (s • (-G)) * F s) := by rw [hc, mul_one]
    _ = F s := by rw [← mul_assoc, h1, one_mul]

theorem lorB_zero : lorB 0 = 1 := by
  have : lorGen 0 = 0 := by simp [lorGen]
  rw [lorB, this, NormedSpace.exp_zero]

theorem lorB_continuous : Continuous lorB := by
  let _ : NormedAlgebra ℚ (Vec3 →L[ℝ] Vec3) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp lorGen_continuous

theorem lorB_add (s t : ℝ) (β : ℝ × ℝ) : lorB ((s + t) • β) = lorB (s • β) * lorB (t • β) := by
  let _ : NormedAlgebra ℚ (Vec3 →L[ℝ] Vec3) := NormedAlgebra.restrictScalars ℚ ℝ _
  simp only [lorB, lorGen_smul]
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (lorGen β)).smul_left s).smul_right t)

/-- The closed form of the exponential, from `G³ = r² G`. -/
theorem lorB_closed (β : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (h : r ^ 2 = β.1 ^ 2 + β.2 ^ 2) :
    lorB β = 1 + (Real.sinh r / r) • lorGen β + ((Real.cosh r - 1) / r ^ 2) • (lorGen β * lorGen β) := by
  have h3 : lorGen β * (lorGen β * lorGen β) = (r ^ 2) • lorGen β := by
    ext <;> simp [lorGen_apply, h] <;> ring
  have key := grp_exp_eq (lorGen β) (fun s => 1 + (Real.sinh (r * s) / r) • lorGen β + ((Real.cosh (r * s) - 1) / r ^ 2) • (lorGen β * lorGen β))
    (by simp) (fun s => by
      have e : HasDerivAt (fun s : ℝ => r * s) r s := by simpa using (hasDerivAt_id s).const_mul r
      have e1 := ((e.sinh.div_const r).smul_const (lorGen β)).const_add (1 : Vec3 →L[ℝ] Vec3)
      have e2 := ((e.cosh.sub_const 1).div_const (r ^ 2)).smul_const (lorGen β * lorGen β)
      convert e1.add e2 using 1
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, h3, smul_smul, mul_one]
      have a1 : (Real.cosh (r * s) - 1) / r ^ 2 * r ^ 2 = Real.cosh (r * s) - 1 := by field_simp
      have a2 : Real.cosh (r * s) * r / r = Real.cosh (r * s) := by field_simp
      have a3 : Real.sinh (r * s) * r / r ^ 2 = Real.sinh (r * s) / r := by field_simp
      rw [a1, a2, a3, sub_smul (Real.cosh (r * s)) 1 (lorGen β), one_smul]
      abel) 1
  simpa [lorB] using key

theorem grp_lorB_boost (i : Fin 2) (η : ℝ) (hη : 0 < η) (x : Vec3) : lorB (if i = 0 then (η, 0) else (0, η)) x = boostMap i η x := by
  have hne := hη.ne'
  rw [lorB_closed _ η hη (by split_ifs <;> simp)]
  unfold boostMap
  split_ifs <;> ext <;> simp [lorGen_apply] <;> field_simp <;> ring

theorem lorB_mul_neg (β : ℝ × ℝ) : lorB β * lorB (-β) = 1 := by
  have h := lorB_add 1 (-1) β
  simpa [lorB_zero] using h.symm

theorem lorB_single (i : Fin 2) (η : ℝ) (x : Vec3) : lorB (if i = 0 then (η, 0) else (0, η)) x = boostMap i η x := by
  rcases lt_trichotomy η 0 with h | h | h
  · have h1 := grp_lorB_boost i (-η) (neg_pos.2 h) (boostMap i η x)
    rw [grp_boost_left] at h1
    have h2 : (if i = 0 then (-η, 0) else (0, -η) : ℝ × ℝ) = -(if i = 0 then (η, 0) else (0, η)) := by split_ifs <;> simp
    have h3 := congrArg (fun A : Vec3 →L[ℝ] Vec3 => A (boostMap i η x)) (lorB_mul_neg (if i = 0 then (η, 0) else (0, η)))
    simp only [mul_apply_eq_comp, ← h2, h1, one_apply_eq_self] at h3
    exact h3
  · subst h
    have h2 : (if i = 0 then ((0 : ℝ), (0 : ℝ)) else (0, 0)) = 0 := by split_ifs <;> rfl
    rw [h2, lorB_zero, grp_boost_zero]; rfl
  · exact grp_lorB_boost i η h x

/-- `1 - B(β) = -J(β) (β·K)`: this makes the change of the base point and the evolution in time linear. -/
theorem lorJ_gen (β : ℝ × ℝ) (x : Vec3) : lorB β x - x = lorJ β (lorGen β x) := by
  have hc : Continuous fun s : ℝ => lorB (s • β) := lorB_continuous.comp (by fun_prop)
  have hi : IntervalIntegrable (fun s : ℝ => lorB (s • β)) volume 0 1 := hc.intervalIntegrable _ _
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => lorB (s • β) x) (lorB (s • β) (lorGen β x)) s := by
    intro s
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lorGen β) s
    have h2 := h.clm_apply (hasDerivAt_const s x)
    simpa [lorB, lorGen_smul] using h2
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s) ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
  rw [lorJ, ContinuousLinearMap.intervalIntegral_apply hi, h2]
  simp [lorB_zero]

theorem lorJ_zero : lorJ 0 = 1 := by simp [lorJ, lorB_zero]

theorem lorJ_continuous : Continuous lorJ := by
  unfold lorJ
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (β : ℝ × ℝ) (s : ℝ) => lorB (s • β)) ?_ 0 1
  exact lorB_continuous.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => p.2 • p.1)

theorem lorJ_smul (s : ℝ) (β : ℝ × ℝ) : s • lorJ (s • β) = ∫ u in (0 : ℝ)..s, lorB (u • β) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun u : ℝ => lorB (u • β)) s
  simp only [mul_zero, mul_one] at h
  rw [← h, lorJ]
  simp only [smul_smul, mul_comm]

/-- The cocycle of the integral. -/
theorem lorJ_add (s t : ℝ) (β : ℝ × ℝ) (x : Vec3) :
    lorJ ((s + t) • β) ((s + t) • x) = lorB (s • β) (lorJ (t • β) (t • x)) + lorJ (s • β) (s • x) := by
  have hc : Continuous fun s : ℝ => lorB (s • β) := lorB_continuous.comp (by fun_prop)
  have hi : ∀ a b, IntervalIntegrable (fun s : ℝ => lorB (s • β)) volume a b := fun a b => hc.intervalIntegrable _ _
  have e : ∀ r : ℝ, lorJ (r • β) (r • x) = ∫ u in (0 : ℝ)..r, lorB (u • β) x := by
    intro r
    rw [← ContinuousLinearMap.intervalIntegral_apply (hi _ _), ← lorJ_smul]; simp
  have hx : ∀ a b, IntervalIntegrable (fun s : ℝ => lorB (s • β) x) volume a b := fun a b => (hc.clm_apply continuous_const).intervalIntegrable _ _
  rw [e, e, e, ← intervalIntegral.integral_add_adjacent_intervals (hx 0 s) (hx s (s + t)), add_comm]
  congr 1
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun u : ℝ => lorB (u • β) x) s
  rw [zero_add, add_comm t s] at h
  rw [← h, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hx 0 t)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  change lorB ((u + s) • β) x = lorB (s • β) (lorB (u • β) x)
  rw [add_comm u s, lorB_add]; rfl

/-! #### Rotations and boosts -/

theorem rotMap_zero (x : Vec3) : rotMap 0 x = x := by simp [rotMap]

theorem rotMap_add (s t : ℝ) (x : Vec3) : rotMap (s + t) x = rotMap s (rotMap t x) := by
  simp only [rotMap, Real.cos_add, Real.sin_add]
  ext <;> simp only <;> ring

theorem abs_arsinh_le (x : ℝ) : |Real.arsinh x| ≤ |x| := by
  have h := Real.self_le_sinh_iff.2 (abs_nonneg (Real.arsinh x))
  rwa [← Real.abs_sinh, Real.sinh_arsinh] at h

theorem abs_arcsin_le {x : ℝ} (hx : |x| ≤ 1) : |Real.arcsin x| ≤ 2 * |x| := by
  have h := Real.mul_abs_le_abs_sin (abs_le.2 ⟨by linarith [Real.neg_pi_div_two_le_arcsin x], Real.arcsin_le_pi_div_two x⟩)
  rw [Real.sin_arcsin (abs_le.1 hx).1 (abs_le.1 hx).2] at h
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : |Real.arcsin x| ≤ Real.pi / 2 * |x| := by
    calc |Real.arcsin x| = Real.pi / 2 * (2 / Real.pi * |Real.arcsin x|) := by field_simp
      _ ≤ _ := by gcongr
  nlinarith [Real.pi_le_four, abs_nonneg x]

/-- A rotation closes a quadrangle with three right angles. -/
theorem grp_rot_four (b c θ : ℝ) (h : Real.sinh b * Real.sinh c = Real.sin θ) (hc : 0 < Real.cos θ) (x : Vec3) :
    rotMap θ x = boostMap 0 (Real.arsinh (-(Real.cosh b * Real.sinh c) / Real.cos θ)) (boostMap 1 b (boostMap 0 c
      (boostMap 1 (Real.arsinh (-(Real.sinh b * Real.cosh c) / Real.cos θ)) x))) := by
  have hb2 := Real.cosh_sq b
  have hc2 := Real.cosh_sq c
  have ht := Real.sin_sq_add_cos_sq θ
  have hbp := Real.cosh_pos b
  have hcp := Real.cosh_pos c
  have e1 : √(1 + (-(Real.cosh b * Real.sinh c) / Real.cos θ) ^ 2) = Real.cosh c / Real.cos θ := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    grind
  have e2 : √(1 + (-(Real.sinh b * Real.cosh c) / Real.cos θ) ^ 2) = Real.cosh b / Real.cos θ := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    grind
  simp only [boostMap, rotMap, Real.sinh_arsinh, Real.cosh_arsinh, e1, e2, ite_true, one_ne_zero, ite_false]
  generalize Real.cosh b = Cb at *
  generalize Real.cosh c = Cc at *
  generalize Real.sinh b = Sb at *
  generalize Real.sinh c = Sc at *
  generalize Real.cos θ = co at *
  generalize Real.sin θ = si at *
  obtain ⟨x, y, t⟩ := x
  subst h
  ext <;> simp only <;> field_simp <;> grind

/-- A positive boost matrix is a product of two boosts and a rotation. -/
theorem grp_factor (p q e : ℝ) (he : 0 < e) (h : e ^ 2 = 1 + p ^ 2 + q ^ 2) (x : Vec3) :
    ((x.1 + p * (p * x.1 + q * x.2.1) / (1 + e) + p * x.2.2, x.2.1 + q * (p * x.1 + q * x.2.1) / (1 + e) + q * x.2.2, p * x.1 + q * x.2.1 + e * x.2.2) : Vec3) =
      boostMap 0 (Real.arsinh (p / √(1 + q ^ 2))) (boostMap 1 (Real.arsinh q) (rotMap (Real.arcsin (p * q / (√(1 + q ^ 2) * (1 + e)))) x)) := by
  have hw : 0 < √(1 + q ^ 2) := by positivity
  have hw2 : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  have e1 : √(1 + (p / √(1 + q ^ 2)) ^ 2) = e / √(1 + q ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    grind
  have hs : (p * q / (√(1 + q ^ 2) * (1 + e))) ^ 2 + ((e + √(1 + q ^ 2) ^ 2) / (√(1 + q ^ 2) * (1 + e))) ^ 2 = 1 := by
    field_simp
    grind
  have e2 : √(1 - (p * q / (√(1 + q ^ 2) * (1 + e))) ^ 2) = (e + √(1 + q ^ 2) ^ 2) / (√(1 + q ^ 2) * (1 + e)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    linarith
  have hl : |p * q / (√(1 + q ^ 2) * (1 + e))| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((e + √(1 + q ^ 2) ^ 2) / (√(1 + q ^ 2) * (1 + e)))]
  simp only [boostMap, rotMap, Real.sinh_arsinh, Real.cosh_arsinh, e1, ite_true, one_ne_zero, ite_false, Real.cos_arcsin, e2,
    Real.sin_arcsin (abs_le.1 hl).1 (abs_le.1 hl).2]
  clear hs e1 e2 hl
  generalize √(1 + q ^ 2) = w at *
  obtain ⟨x, y, t⟩ := x
  ext <;> simp only <;> field_simp <;> grind

/-- The exponential is a product of two boosts and a rotation, with parameters of the natural size. -/
theorem lorB_factor (β : ℝ × ℝ) : ∃ u v θ : ℝ, (∀ x, lorB β x = boostMap 0 u (boostMap 1 v (rotMap θ x))) ∧
    (‖β‖ ≤ 1 / 3 → |u| ≤ 2 * ‖β‖ ∧ |v| ≤ 2 * ‖β‖ ∧ |θ| ≤ 4 * ‖β‖ ^ 2) := by
  by_cases hβ : β = 0
  · refine ⟨0, 0, 0, fun x => ?_, fun _ => by simp⟩
    rw [hβ, lorB_zero, rotMap_zero, grp_boost_zero, grp_boost_zero]; rfl
  have hpos : 0 < β.1 ^ 2 + β.2 ^ 2 := by
    by_contra hn
    have h1 : β.1 = 0 := by nlinarith [sq_nonneg β.1, sq_nonneg β.2]
    have h2 : β.2 = 0 := by nlinarith [sq_nonneg β.1, sq_nonneg β.2]
    exact hβ (Prod.ext h1 h2)
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = β.1 ^ 2 + β.2 ^ 2 := ⟨√(β.1 ^ 2 + β.2 ^ 2), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hcs := Real.cosh_sq r
  have hc := Real.cosh_pos r
  have hsp : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr
  set k : ℝ := Real.sinh r / r with hk
  have hk0 : 0 < k := by positivity
  have hkr : k * r = Real.sinh r := by rw [hk]; field_simp
  have he : Real.cosh r ^ 2 = 1 + (k * β.1) ^ 2 + (k * β.2) ^ 2 := by
    rw [hcs, ← hkr]; linear_combination k ^ 2 * hr2
  refine ⟨Real.arsinh (k * β.1 / √(1 + (k * β.2) ^ 2)), Real.arsinh (k * β.2),
    Real.arcsin (k * β.1 * (k * β.2) / (√(1 + (k * β.2) ^ 2) * (1 + Real.cosh r))), fun x => ?_, fun hs => ?_⟩
  · rw [← grp_factor (k * β.1) (k * β.2) (Real.cosh r) hc he x, lorB_closed β r hr hr2, ← hk]
    have hd : (Real.cosh r - 1) / r ^ 2 = k ^ 2 / (1 + Real.cosh r) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination hcs - (k * r + Real.sinh r) * hkr
    rw [hd]
    ext <;> simp [lorGen_apply] <;> field_simp <;> grind
  · have b1 : |β.1| ≤ ‖β‖ := norm_fst_le β
    have b2 : |β.2| ≤ ‖β‖ := norm_snd_le β
    have hr1 : r ≤ 1 := by
      have := sq_le_sq' (by linarith [abs_nonneg β.1]) b1
      have := sq_le_sq' (by linarith [abs_nonneg β.2]) b2
      rw [sq_abs] at *
      nlinarith [norm_nonneg β]
    have hk2 : k ≤ 2 := by
      rw [hk, div_le_iff₀ hr, Real.sinh_eq]
      have e1 := abs_le.1 (Real.abs_exp_sub_one_le (x := r) (by rwa [abs_of_pos hr]))
      have e2 := abs_le.1 (Real.abs_exp_sub_one_le (x := -r) (by rwa [abs_neg, abs_of_pos hr]))
      rw [abs_neg] at e2
      rw [abs_of_pos hr] at e1 e2
      linarith [e1.2, e2.1]
    have p1 : |k * β.1| ≤ 2 * ‖β‖ := by rw [abs_mul, abs_of_pos hk0]; gcongr
    have p2 : |k * β.2| ≤ 2 * ‖β‖ := by rw [abs_mul, abs_of_pos hk0]; gcongr
    have hw : 1 ≤ √(1 + (k * β.2) ^ 2) := by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (k * β.2)]
    have hc1 := Real.one_le_cosh r
    have hq : |k * β.1 * (k * β.2) / (√(1 + (k * β.2) ^ 2) * (1 + Real.cosh r))| ≤ 2 * ‖β‖ ^ 2 := by
      have hD : 0 < √(1 + (k * β.2) ^ 2) * (1 + Real.cosh r) := by positivity
      rw [abs_div, abs_mul, abs_of_pos hD, div_le_iff₀ hD]
      have h1 : |k * β.1| * |k * β.2| ≤ (2 * ‖β‖) * (2 * ‖β‖) := by gcongr
      have h2 : 2 ≤ √(1 + (k * β.2) ^ 2) * (1 + Real.cosh r) := by nlinarith
      nlinarith [sq_nonneg ‖β‖]
    refine ⟨(abs_arsinh_le _).trans (le_trans ?_ p1), (abs_arsinh_le _).trans p2, (abs_arcsin_le (hq.trans ?_)).trans (by linarith)⟩
    · rw [abs_div, abs_of_pos (a := √_) (by positivity)]
      exact div_le_self (abs_nonneg _) hw
    · nlinarith [norm_nonneg β]

/-- Small rotations are products of four boosts of the size of the square root of the angle. -/
theorem grp_rot_small (θ : ℝ) (hθ : |θ| ≤ 1 / 2) : ∃ a b c d : ℝ, (∀ x, rotMap θ x = boostMap 0 a (boostMap 1 b (boostMap 0 c (boostMap 1 d x)))) ∧
    |a| ≤ 2 * √|θ| ∧ |b| ≤ 2 * √|θ| ∧ |c| ≤ 2 * √|θ| ∧ |d| ≤ 2 * √|θ| := by
  have hco : 7 / 8 ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 := sq_le_sq' (by linarith [abs_nonneg θ]) hθ
    rw [sq_abs] at h2
    linarith
  have hsi : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hs1 : √|Real.sin θ| ≤ √|θ| := Real.sqrt_le_sqrt hsi
  have hs0 : 0 ≤ √|Real.sin θ| := Real.sqrt_nonneg _
  have hss : √|Real.sin θ| ^ 2 = |Real.sin θ| := Real.sq_sqrt (abs_nonneg _)
  obtain ⟨y, hy, hya⟩ : ∃ y : ℝ, √|Real.sin θ| * y = Real.sin θ ∧ |y| = √|Real.sin θ| := by
    rcases le_total 0 (Real.sin θ) with h | h
    · exact ⟨√|Real.sin θ|, by rw [← sq, hss, abs_of_nonneg h], abs_of_nonneg hs0⟩
    · exact ⟨-√|Real.sin θ|, by rw [mul_neg, ← sq, hss, abs_of_nonpos h, neg_neg], by rw [abs_neg, abs_of_nonneg hs0]⟩
  have hy2 : y ^ 2 = |Real.sin θ| := by rw [← sq_abs, hya, hss]
  have hw : √(1 + |Real.sin θ|) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hw0 : 0 ≤ √(1 + |Real.sin θ|) := Real.sqrt_nonneg _
  have hcp : 0 < Real.cos θ := by linarith
  have key : ∀ z : ℝ, |z| ≤ 3 / 2 * √|Real.sin θ| → |Real.arsinh (-z / Real.cos θ)| ≤ 2 * √|θ| := by
    intro z hz
    refine (abs_arsinh_le _).trans ?_
    rw [abs_div, abs_neg, abs_of_pos hcp, div_le_iff₀ hcp]
    nlinarith [Real.sqrt_nonneg |θ|]
  refine ⟨_, Real.arsinh √|Real.sin θ|, Real.arsinh y, _, fun x => grp_rot_four _ _ θ (by rw [Real.sinh_arsinh, Real.sinh_arsinh, hy]) hcp x, key _ ?_,
    (abs_arsinh_le _).trans ?_, (abs_arsinh_le _).trans ?_, key _ ?_⟩
  · rw [Real.cosh_arsinh, Real.sinh_arsinh, hss, abs_mul, hya, abs_of_nonneg hw0]; gcongr
  · rw [abs_of_nonneg hs0]; linarith
  · rw [hya]; linarith
  · rw [Real.cosh_arsinh, Real.sinh_arsinh, hy2, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hw0, mul_comm]; gcongr

theorem poin_id : Poin fun x => x := by simpa using Poin.trans 0

theorem Poin.congr {φ ψ : Vec3 → Vec3} (h : Poin φ) (e : ∀ x, ψ x = φ x) : Poin ψ := by rwa [show ψ = φ from funext e]

/-- Rotations are products of boosts. -/
theorem poin_rot (θ : ℝ) : Poin (rotMap θ) := by
  have h1 : ∀ θ : ℝ, |θ| ≤ 1 / 2 → Poin (rotMap θ) := by
    intro θ hθ
    obtain ⟨a, b, c, d, h, -⟩ := grp_rot_small θ hθ
    exact ((Poin.boost 0 a).comp ((Poin.boost 1 b).comp ((Poin.boost 0 c).comp (Poin.boost 1 d)))).congr h
  have h2 : ∀ (n : ℕ) (θ : ℝ), |θ| ≤ 1 / 2 → Poin (rotMap (n * θ)) := by
    intro n θ hθ
    induction n with
    | zero => exact poin_id.congr fun x => by simp [rotMap_zero]
    | succ n ih => exact (ih.comp (h1 θ hθ)).congr fun x => by rw [Nat.cast_succ, add_mul, one_mul, rotMap_add]; rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |θ|)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have h3 := h2 n (θ / n) (by rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]; linarith)
  rwa [mul_div_cancel₀ _ hn0.ne'] at h3

theorem poin_lorB (β : ℝ × ℝ) : Poin (lorB β) := by
  obtain ⟨u, v, θ, h, -⟩ := lorB_factor β
  exact ((Poin.boost 0 u).comp ((Poin.boost 1 v).comp (poin_rot θ))).congr h

theorem expoMap_eq (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : expoMap z L a =
    (fun x => x + atZero z) ∘ (fun x => x + lorJ (L⁻¹ • a.2) a.1) ∘ lorB (L⁻¹ • a.2) ∘ fun x => x + -atZero z := by
  funext x
  simp only [expoMap, Function.comp_apply, sub_eq_add_neg]
  abel

theorem poin_expo (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : Poin (expoMap z L a) := by
  rw [expoMap_eq]
  exact (Poin.trans _).comp ((Poin.trans _).comp ((poin_lorB _).comp (Poin.trans _)))

/-- A product of translations and boosts is invertible, and the inverse is one too. -/
theorem Poin.inv {φ : Vec3 → Vec3} (h : Poin φ) : ∃ ψ, Poin ψ ∧ (∀ x, φ (ψ x) = x) ∧ ∀ x, ψ (φ x) = x := by
  induction h with
  | trans a => exact ⟨_, .trans (-a), fun x => by simp, fun x => by simp⟩
  | boost i η => exact ⟨_, .boost i (-η), grp_boost_right i η, grp_boost_left i η⟩
  | comp _ _ ih ih' =>
    obtain ⟨ψ, h, h1, h2⟩ := ih
    obtain ⟨ψ', h', h1', h2'⟩ := ih'
    exact ⟨ψ' ∘ ψ, h'.comp h, fun x => by simp [h1, h1'], fun x => by simp [h2, h2']⟩

/-! ### The operators -/

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- `A` is an isometry that moves the arguments of the fields by `φ`. -/
structure ScalingLimit.Acts (A : T.H →L[ℂ] T.H) (φ : Vec3 → Vec3) : Prop where
  norm : ∀ ψ, ‖A ψ‖ = ‖ψ‖
  field : ∀ (n : ℕ) (f g : 𝓢(Fin n → Vec3, ℂ)), (∀ x, g (fun l => φ (x l)) = f x) → A (T.field n f) = T.field n g

/-- The operator of the map `φ`; zero if there is none. -/
noncomputable def ScalingLimit.mot (φ : Vec3 → Vec3) : T.H →L[ℂ] T.H := by
  classical exact if h : ∃ A, T.Acts A φ then h.choose else 0

/-- Schwartz functions stay Schwartz functions under the motions of space-time. -/
theorem Poin.exists_comp {φ : Vec3 → Vec3} (hφ : Poin φ) (n : ℕ) (f : 𝓢(Fin n → Vec3, ℂ)) : ∃ g : 𝓢(Fin n → Vec3, ℂ), ∀ x, g (fun l => φ (x l)) = f x := by
  induction hφ generalizing f with
  | trans a =>
    refine ⟨f.compSubConstCLM ℂ fun _ => a, fun x => ?_⟩
    rw [SchwartzMap.compSubConstCLM_apply]
    congr 1
    funext l
    simp
  | boost i η =>
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => (grpBoost i η).symm) f, fun x => ?_⟩
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    congr 1
    funext l
    exact grp_boost_left i η (x l)
  | @comp φ ψ _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih' f
    obtain ⟨g, hg⟩ := ih k
    exact ⟨g, fun x => (hg fun l => ψ (x l)).trans (hk x)⟩

/-- Operators are equal if they agree on the field vectors. -/
theorem grp_ext {A A' : T.H →L[ℂ] T.H} (h : ∀ n f, A (T.field n f) = A' (T.field n f)) : A = A' := by
  have h1 : (⨆ n, LinearMap.range (T.field n).toLinearMap) ≤ LinearMap.ker (A - A').toLinearMap := by
    refine iSup_le fun n => ?_
    rintro _ ⟨f, rfl⟩
    simp [h]
  have h2 := Submodule.topologicalClosure_minimal _ h1 (A - A').isClosed_ker
  rw [T.field_dense] at h2
  ext v
  have h3 : v ∈ LinearMap.ker (A - A').toLinearMap := h2 trivial
  simpa [sub_eq_zero] using h3

theorem ScalingLimit.acts_unique {φ : Vec3 → Vec3} (hφ : Poin φ) {A A' : T.H →L[ℂ] T.H} (h : T.Acts A φ) (h' : T.Acts A' φ) : A = A' := by
  refine grp_ext T fun n f => ?_
  obtain ⟨g, hg⟩ := hφ.exists_comp n f
  rw [h.field n f g hg, h'.field n f g hg]

theorem grp_acts_trans (a : Vec3) : T.Acts (T.U a) fun x => x + a :=
  ⟨T.U_norm a, fun n f g h => T.field_U a n f g fun x => by rw [← h]; simp⟩

theorem grp_acts_boost (i : Fin 2) (η : ℝ) : T.Acts (T.boost i η) (boostMap i η) :=
  ⟨T.boost_norm i η, fun n f g h => T.field_boost i η n f g fun x => by rw [← h]; simp only [grp_boost_right]⟩

theorem grp_acts_comp {φ ψ : Vec3 → Vec3} (hψ : Poin ψ) {A B : T.H →L[ℂ] T.H} (hA : T.Acts A φ) (hB : T.Acts B ψ) : T.Acts (A.comp B) (φ ∘ ψ) := by
  refine ⟨fun v => by rw [ContinuousLinearMap.comp_apply, hA.norm, hB.norm], fun n f g h => ?_⟩
  obtain ⟨k, hk⟩ := hψ.exists_comp n f
  rw [ContinuousLinearMap.comp_apply, hB.field n f k hk]
  refine hA.field n k g fun x => ?_
  obtain ⟨ψ', -, h1, -⟩ := hψ.inv
  have h2 := h fun l => ψ' (x l)
  have h3 := hk fun l => ψ' (x l)
  simp only [Function.comp_apply, h1] at h2 h3
  rw [h2, h3]

theorem grp_exists_acts {φ : Vec3 → Vec3} (hφ : Poin φ) : ∃ A, T.Acts A φ := by
  induction hφ with
  | trans a => exact ⟨_, grp_acts_trans T a⟩
  | boost i η => exact ⟨_, grp_acts_boost T i η⟩
  | comp _ h' ih ih' =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := ih'
    exact ⟨_, grp_acts_comp T h' hA hB⟩

theorem ScalingLimit.acts_mot {φ : Vec3 → Vec3} (hφ : Poin φ) : T.Acts (T.mot φ) φ := by
  have h := grp_exists_acts T hφ
  rw [ScalingLimit.mot, dite_eq_left h]
  exact h.choose_spec

theorem ScalingLimit.mot_trans (a : Vec3) : (T.mot fun x => x + a) = T.U a :=
  T.acts_unique (.trans a) (T.acts_mot (.trans a)) (grp_acts_trans T a)

theorem ScalingLimit.mot_boost (i : Fin 2) (η : ℝ) : T.mot (boostMap i η) = T.boost i η :=
  T.acts_unique (.boost i η) (T.acts_mot (.boost i η)) (grp_acts_boost T i η)

theorem ScalingLimit.mot_comp {φ ψ : Vec3 → Vec3} (hφ : Poin φ) (hψ : Poin ψ) : T.mot (φ ∘ ψ) = (T.mot φ).comp (T.mot ψ) :=
  T.acts_unique (hφ.comp hψ) (T.acts_mot (hφ.comp hψ)) (grp_acts_comp T hψ (T.acts_mot hφ) (T.acts_mot hψ))

theorem ScalingLimit.mot_vac {φ : Vec3 → Vec3} (hφ : Poin φ) : T.mot φ T.vac = T.vac := by
  have hs : HasCompactSupport fun _ : Fin 0 → Vec3 => (1 : ℂ) := HasCompactSupport.of_compactSpace _
  have h1 := T.field_zero (hs.toSchwartzMap contDiff_const)
  have h2 : (hs.toSchwartzMap contDiff_const) (0 : Fin 0 → Vec3) = (1 : ℂ) := rfl
  rw [h2, one_smul] at h1
  rw [← h1]
  exact (T.acts_mot hφ).field 0 _ _ fun x => rfl

theorem grp_mot_id : (T.mot fun x => x) = ContinuousLinearMap.id ℂ T.H :=
  T.acts_unique poin_id (T.acts_mot poin_id) ⟨fun _ => rfl, fun n f g h => by
    have : f = g := by ext x; exact (h x).symm
    rw [this]; rfl⟩

theorem grp_mink_boost (i : Fin 2) (η : ℝ) (x y : Vec3) : mink (boostMap i η x) (boostMap i η y) = mink x y := by
  have h := Real.cosh_sq η
  unfold boostMap mink
  split_ifs <;> simp only <;> grind

/-- A motion is a linear map that keeps the Minkowski product, and a translation. -/
theorem Poin.lin {φ : Vec3 → Vec3} (h : Poin φ) : ∃ Λ : Vec3 →ₗ[ℝ] Vec3, (∀ x, φ x = Λ x + φ 0) ∧ ∀ x y, mink (Λ x) (Λ y) = mink x y := by
  induction h with
  | trans a => exact ⟨LinearMap.id, fun x => by simp, fun x y => rfl⟩
  | boost i η =>
    refine ⟨(grpBoost i η).toLinearEquiv.toLinearMap, fun x => ?_, grp_mink_boost i η⟩
    rw [← grpBoost_apply i η 0, map_zero, add_zero]; rfl
  | @comp φ ψ _ _ ih ih' =>
    obtain ⟨Λ, h1, h2⟩ := ih
    obtain ⟨Λ', h1', h2'⟩ := ih'
    refine ⟨Λ ∘ₗ Λ', fun x => ?_, fun x y => by simp [h2, h2']⟩
    simp only [Function.comp_apply, LinearMap.comp_apply]
    rw [h1 (ψ x), h1' x, map_add, h1 (ψ 0), add_assoc]

/-- A Lorentz map that fixes the time axis and is near the identity is a rotation. -/
theorem grp_lorentz_rot (ρ : Vec3 →ₗ[ℝ] Vec3) (hm : ∀ x y, mink (ρ x) (ρ y) = mink x y) (ht : ρ (0, 0, 1) = (0, 0, 1))
    (h1 : 0 < (ρ (1, 0, 0)).1) (h2 : 0 < (ρ (0, 1, 0)).2.1) (x : Vec3) : ρ x = rotMap (Real.arcsin (ρ (1, 0, 0)).2.1) x := by
  have m1 := hm (1, 0, 0) (0, 0, 1)
  have m2 := hm (0, 1, 0) (0, 0, 1)
  have m3 := hm (1, 0, 0) (1, 0, 0)
  have m4 := hm (0, 1, 0) (0, 1, 0)
  have m5 := hm (1, 0, 0) (0, 1, 0)
  have hx : ρ x = x.1 • ρ (1, 0, 0) + x.2.1 • ρ (0, 1, 0) + x.2.2 • ρ (0, 0, 1) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  rw [ht] at m1 m2 hx
  rw [hx]
  generalize ρ (1, 0, 0) = v at *
  generalize ρ (0, 1, 0) = w at *
  obtain ⟨a, c, e⟩ := v
  obtain ⟨b, d, f⟩ := w
  simp only [mink] at m1 m2 m3 m4 m5 h1 h2
  simp at m1 m2
  subst m1 m2
  have k1 : a ^ 2 + c ^ 2 = 1 := by linarith
  have k2 : b ^ 2 + d ^ 2 = 1 := by linarith
  have k3 : a * b = -(c * d) := by linarith
  have k4 : a = d := by
    have : a ^ 2 = d ^ 2 := by
      have : (a * b) ^ 2 = (c * d) ^ 2 := by rw [k3]; ring
      linear_combination this + d ^ 2 * k1 - a ^ 2 * k2
    exact (sq_eq_sq₀ h1.le h2.le).1 this
  subst k4
  have k5 : b = -c := by
    have : a * (b + c) = 0 := by linear_combination k3
    rcases mul_eq_zero.1 this with h | h <;> linarith
  subst k5
  have hc : |c| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith
  have hs : √(1 - c ^ 2) = a := by rw [← k1, add_sub_cancel_right, Real.sqrt_sq h1.le]
  simp only [rotMap, Real.cos_arcsin, Real.sin_arcsin (abs_le.1 hc).1 (abs_le.1 hc).2, hs]
  ext <;> simp <;> ring

section
variable {X : Type} {l : Filter X}

theorem grp_tendsto_comp {A : X → T.H →L[ℂ] T.H} {B : X → T.H → T.H} (hA : ∀ s v, ‖A s v‖ = ‖v‖) (h1 : ∀ v, Tendsto (fun s => A s v) l (nhds v))
    (h2 : ∀ v, Tendsto (fun s => B s v) l (nhds v)) (v : T.H) : Tendsto (fun s => A s (B s v)) l (nhds v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 (h2 v)).add (tendsto_iff_norm_sub_tendsto_zero.1 (h1 v))
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h3
  calc ‖A s (B s v) - v‖ = ‖A s (B s v - v) + (A s v - v)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖A s (B s v - v)‖ + ‖A s v - v‖ := norm_add_le _ _
    _ = _ := by rw [hA]

theorem grp_tendsto_boost (i : Fin 2) {η : X → ℝ} (h : Tendsto η l (nhds 0)) (v : T.H) : Tendsto (fun s => T.boost i (η s) v) l (nhds v) := by
  have h1 := ((T.boost_cont i v).tendsto 0).comp h
  rw [T.boost_zero] at h1
  exact h1

theorem grp_tendsto_trans {a : X → Vec3} (h : Tendsto a l (nhds 0)) (v : T.H) : Tendsto (fun s => T.U (a s) v) l (nhds v) := by
  have h1 := ((T.U_cont v).tendsto 0).comp h
  rw [T.U_zero] at h1
  exact h1

theorem grp_mot_four {φ : Vec3 → Vec3} {a b c d : ℝ} (h : ∀ x, φ x = boostMap 0 a (boostMap 1 b (boostMap 0 c (boostMap 1 d x)))) (v : T.H) :
    T.mot φ v = T.boost 0 a (T.boost 1 b (T.boost 0 c (T.boost 1 d v))) := by
  have h1 : φ = boostMap 0 a ∘ boostMap 1 b ∘ boostMap 0 c ∘ boostMap 1 d := funext h
  rw [h1, T.mot_comp (.boost _ _) ((Poin.boost _ _).comp ((Poin.boost _ _).comp (.boost _ _))), T.mot_comp (.boost _ _) ((Poin.boost _ _).comp (.boost _ _)),
    T.mot_comp (.boost _ _) (.boost _ _)]
  simp only [T.mot_boost, ContinuousLinearMap.comp_apply]

theorem grp_tendsto_rot {θ : X → ℝ} (h : Tendsto θ l (nhds 0)) (v : T.H) : Tendsto (fun s => T.mot (rotMap (θ s)) v) l (nhds v) := by
  have h0 : ∀ θ : ℝ, ∃ a b c d : ℝ, |θ| ≤ 1 / 2 → (∀ x, rotMap θ x = boostMap 0 a (boostMap 1 b (boostMap 0 c (boostMap 1 d x)))) ∧
      |a| ≤ 2 * √|θ| ∧ |b| ≤ 2 * √|θ| ∧ |c| ≤ 2 * √|θ| ∧ |d| ≤ 2 * √|θ| := by
    intro θ
    by_cases hθ : |θ| ≤ 1 / 2
    · obtain ⟨a, b, c, d, h⟩ := grp_rot_small θ hθ
      exact ⟨a, b, c, d, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hθ⟩
  choose a b c d hh using h0
  have he : ∀ᶠ s in l, |θ s| ≤ 1 / 2 := by
    have h1 := h.abs
    rw [abs_zero] at h1
    exact h1.eventually (Iic_mem_nhds (by norm_num))
  have hz : Tendsto (fun s => 2 * √|θ s|) l (nhds 0) := by
    have h1 := (h.abs.sqrt).const_mul 2
    simpa using h1
  have ta : Tendsto (fun s => a (θ s)) l (nhds 0) := squeeze_zero_norm' (he.mono fun s hs => (hh _ hs).2.1) hz
  have tb : Tendsto (fun s => b (θ s)) l (nhds 0) := squeeze_zero_norm' (he.mono fun s hs => (hh _ hs).2.2.1) hz
  have tc : Tendsto (fun s => c (θ s)) l (nhds 0) := squeeze_zero_norm' (he.mono fun s hs => (hh _ hs).2.2.2.1) hz
  have td : Tendsto (fun s => d (θ s)) l (nhds 0) := squeeze_zero_norm' (he.mono fun s hs => (hh _ hs).2.2.2.2) hz
  refine Tendsto.congr' (he.mono fun s hs => (grp_mot_four T (hh _ hs).1 v).symm) ?_
  exact grp_tendsto_comp T (fun _ => T.boost_norm _ _) (grp_tendsto_boost T 0 ta) (grp_tendsto_comp T (fun _ => T.boost_norm _ _) (grp_tendsto_boost T 1 tb)
    (grp_tendsto_comp T (fun _ => T.boost_norm _ _) (grp_tendsto_boost T 0 tc) (grp_tendsto_boost T 1 td))) v

/-- Motions that tend to the identity have operators that tend to the identity. -/
theorem grp_tendsto_id {χ : X → Vec3 → Vec3} (hχ : ∀ s, Poin (χ s)) (hc : ∀ x, Tendsto (fun s => χ s x) l (nhds x)) (v : T.H) :
    Tendsto (fun s => T.mot (χ s) v) l (nhds v) := by
  choose Λ hΛ hm using fun s => (hχ s).lin
  have hΛc : ∀ x, Tendsto (fun s => Λ s x) l (nhds x) := by
    intro x
    have h1 := (hc x).sub (hc 0)
    rw [sub_zero] at h1
    refine h1.congr fun s => ?_
    rw [hΛ s x, add_sub_cancel_right]
  have hp := hΛc (0, 0, 1)
  have hp1 : Tendsto (fun s => (Λ s (0, 0, 1)).1) l (nhds 0) := (continuous_fst.tendsto _).comp hp
  have hp2 : Tendsto (fun s => (Λ s (0, 0, 1)).2.1) l (nhds 0) := ((continuous_fst.comp continuous_snd).tendsto _).comp hp
  have hp3 : Tendsto (fun s => (Λ s (0, 0, 1)).2.2) l (nhds 1) := ((continuous_snd.comp continuous_snd).tendsto _).comp hp
  set y : X → ℝ := fun s => Real.arsinh (Λ s (0, 0, 1)).2.1 with hy
  set u : X → ℝ := fun s => Real.arsinh ((Λ s (0, 0, 1)).1 / Real.cosh (y s)) with hu
  have ty : Tendsto y l (nhds 0) := by simpa using hp2.arsinh
  have tu : Tendsto u l (nhds 0) := by
    have h1 := (hp1.div ((Real.continuous_cosh.tendsto _).comp ty) (Real.cosh_pos 0).ne').arsinh
    simpa using h1
  let ρ : X → Vec3 →ₗ[ℝ] Vec3 := fun s => (grpBoost 1 (-y s)).toLinearEquiv.toLinearMap ∘ₗ (grpBoost 0 (-u s)).toLinearEquiv.toLinearMap ∘ₗ Λ s
  have hρ : ∀ s x, ρ s x = boostMap 1 (-y s) (boostMap 0 (-u s) (Λ s x)) := fun s x => rfl
  have hjoint : ∀ i, Continuous fun p : ℝ × Vec3 => boostMap i p.1 p.2 := by
    intro i; unfold boostMap; split_ifs <;> fun_prop
  have hρc : ∀ x, Tendsto (fun s => ρ s x) l (nhds x) := by
    intro x
    have t1 : Tendsto (fun s => (-u s, Λ s x)) l (nhds (0, x)) := by simpa using (tu.neg).prodMk_nhds (hΛc x)
    have t2 := ((hjoint 0).tendsto _).comp t1
    simp only [grp_boost_zero] at t2
    have t3 : Tendsto (fun s => (-y s, boostMap 0 (-u s) (Λ s x))) l (nhds (0, x)) := by simpa using (ty.neg).prodMk_nhds t2
    have t4 := ((hjoint 1).tendsto _).comp t3
    simp only [grp_boost_zero] at t4
    exact t4
  set θ : X → ℝ := fun s => Real.arcsin (ρ s (1, 0, 0)).2.1 with hθ
  have tθ : Tendsto θ l (nhds 0) := by
    have h1 : Tendsto (fun s => (ρ s (1, 0, 0)).2.1) l (nhds 0) := ((continuous_fst.comp continuous_snd).tendsto _).comp (hρc (1, 0, 0))
    have h2 := (Real.continuous_arcsin.tendsto _).comp h1
    rw [Real.arcsin_zero] at h2
    exact h2
  have e1 : ∀ᶠ s in l, 0 < (Λ s (0, 0, 1)).2.2 := hp3.eventually (Ioi_mem_nhds one_pos)
  have e2 : ∀ᶠ s in l, 0 < (ρ s (1, 0, 0)).1 := by
    have h1 : Tendsto (fun s => (ρ s (1, 0, 0)).1) l (nhds 1) := (continuous_fst.tendsto _).comp (hρc (1, 0, 0))
    exact h1.eventually (Ioi_mem_nhds one_pos)
  have e3 : ∀ᶠ s in l, 0 < (ρ s (0, 1, 0)).2.1 := by
    have h1 : Tendsto (fun s => (ρ s (0, 1, 0)).2.1) l (nhds 1) := ((continuous_fst.comp continuous_snd).tendsto _).comp (hρc (0, 1, 0))
    exact h1.eventually (Ioi_mem_nhds one_pos)
  have key : ∀ᶠ s in l, T.U (χ s 0) (T.boost 0 (u s) (T.boost 1 (y s) (T.mot (rotMap (θ s)) v))) = T.mot (χ s) v := by
    filter_upwards [e1, e2, e3] with s h1 h2 h3
    have hfix : ρ s (0, 0, 1) = (0, 0, 1) := by
      rw [hρ]
      have hmm := hm s (0, 0, 1) (0, 0, 1)
      have c1 : Real.cosh (y s) ^ 2 = (Λ s (0, 0, 1)).2.1 ^ 2 + 1 := by rw [Real.cosh_sq, hy]; simp only [Real.sinh_arsinh]
      have s1 : Real.sinh (y s) = (Λ s (0, 0, 1)).2.1 := by rw [hy]; simp only [Real.sinh_arsinh]
      have s2 : Real.sinh (u s) = (Λ s (0, 0, 1)).1 / Real.cosh (y s) := by rw [hu]; simp only [Real.sinh_arsinh]
      have cp := Real.cosh_pos (y s)
      have c2 : Real.cosh (u s) = (Λ s (0, 0, 1)).2.2 / Real.cosh (y s) := by
        rw [← sq_eq_sq₀ (Real.cosh_pos _).le (by positivity), Real.cosh_sq, s2]
        simp only [mink] at hmm
        field_simp
        rw [c1]
        linarith
      simp only [boostMap, Real.cosh_neg, Real.sinh_neg, s1, s2, c2, ite_true, one_ne_zero, ite_false]
      simp only [mink] at hmm
      generalize Λ s (0, 0, 1) = p at *
      generalize Real.cosh (y s) = w at *
      ext <;> simp only <;> field_simp <;> grind
    have hrot := grp_lorentz_rot (ρ s) (fun x y => by rw [hρ, hρ, grp_mink_boost, grp_mink_boost, hm]) hfix h2 h3
    have hall : χ s = (fun x => x + χ s 0) ∘ boostMap 0 (u s) ∘ boostMap 1 (y s) ∘ rotMap (θ s) := by
      funext x
      simp only [Function.comp_apply]
      rw [← hrot x, hρ, grp_boost_right, grp_boost_right, ← hΛ]
    rw [hall, T.mot_comp (.trans _) ((Poin.boost _ _).comp ((Poin.boost _ _).comp (poin_rot _))), T.mot_comp (.boost _ _) ((Poin.boost _ _).comp (poin_rot _)),
      T.mot_comp (.boost _ _) (poin_rot _), T.mot_trans, T.mot_boost, T.mot_boost, ← hall]
    rfl
  refine Tendsto.congr' key ?_
  exact grp_tendsto_comp T (fun _ => T.U_norm _) (grp_tendsto_trans T (hc 0)) (grp_tendsto_comp T (fun _ => T.boost_norm _ _) (grp_tendsto_boost T 0 tu)
    (grp_tendsto_comp T (fun _ => T.boost_norm _ _) (grp_tendsto_boost T 1 ty) (grp_tendsto_rot T tθ))) v

end

theorem Poin.continuous {φ : Vec3 → Vec3} (h : Poin φ) : Continuous φ := by
  obtain ⟨Λ, h1, -⟩ := h.lin
  rw [show φ = fun x => Λ x + φ 0 from funext h1]
  exact Λ.continuous_of_finiteDimensional.add continuous_const

/-- Strong continuity: the maps depend continuously on a parameter. -/
theorem ScalingLimit.mot_continuous {X : Type} [TopologicalSpace X] [FirstCountableTopology X] (φ : X → Vec3 → Vec3) (hφ : ∀ s, Poin (φ s)) (hc : ∀ x, Continuous fun s => φ s x) (ψ : T.H) : Continuous fun s => T.mot (φ s) ψ := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨φ', h', h1, h2⟩ := (hφ s₀).inv
  have h := grp_tendsto_id T (l := nhds s₀) (χ := fun s => φ' ∘ φ s) (fun s => h'.comp (hφ s)) (fun x => by
    have h3 := (h'.continuous.tendsto _).comp ((hc x).tendsto s₀)
    rw [h2] at h3
    exact h3) ψ
  refine (((T.mot (φ s₀)).continuous.tendsto _).comp h).congr fun s => ?_
  have e : φ s₀ ∘ φ' ∘ φ s = φ s := funext fun x => h1 _
  rw [Function.comp_apply, ← ContinuousLinearMap.comp_apply, ← T.mot_comp (hφ s₀) (h'.comp (hφ s)), e]

/-- **The motion** `e^{i (a⁰ H - 𝐚·P + b·(K - z H)/L)}`, `a = ((𝐚, a⁰), b)`. -/
noncomputable def ScalingLimit.expo (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : T.H →L[ℂ] T.H := T.mot (expoMap z L a)

theorem atZero_add (z d : Plane) : atZero (z + d) = atZero z + atZero d := by
  ext <;> simp [atZero]

theorem ScalingLimit.expo_norm (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) (ψ : T.H) : ‖T.expo z L a ψ‖ = ‖ψ‖ :=
  (T.acts_mot (poin_expo z L a)).norm ψ

theorem ScalingLimit.expo_vac (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : T.expo z L a T.vac = T.vac :=
  T.mot_vac (poin_expo z L a)

theorem ScalingLimit.expo_continuous (z : Plane) (L : ℝ) (ψ : T.H) : Continuous fun a => T.expo z L a ψ := by
  refine T.mot_continuous (fun a => expoMap z L a) (poin_expo z L) (fun x => ?_) ψ
  have h1 : Continuous fun a : Vec3 × (ℝ × ℝ) => L⁻¹ • a.2 := by fun_prop
  exact (continuous_const.add ((lorB_continuous.comp h1).clm_apply continuous_const)).add ((lorJ_continuous.comp h1).clm_apply continuous_fst)

/-- The product of a translation, a motion and a translation. -/
theorem grp_conj {φ : Vec3 → Vec3} (hφ : Poin φ) (a b : Vec3) : (T.U a).comp ((T.mot φ).comp (T.U b)) = T.mot fun x => φ (x + b) + a := by
  rw [← T.mot_trans a, ← T.mot_trans b, ← T.mot_comp hφ (.trans b), ← T.mot_comp (.trans a) (hφ.comp (.trans b))]
  rfl

/-- One-parameter groups. -/
theorem ScalingLimit.expo_add (z : Plane) (L : ℝ) (s t : ℝ) (a : Vec3 × (ℝ × ℝ)) : T.expo z L ((s + t) • a) = (T.expo z L (s • a)).comp (T.expo z L (t • a)) := by
  unfold ScalingLimit.expo
  rw [← T.mot_comp (poin_expo _ _ _) (poin_expo _ _ _)]
  congr 1
  funext x
  have e : ∀ r : ℝ, L⁻¹ • (r • a).2 = r • (L⁻¹ • a.2) := fun r => smul_comm _ _ _
  have e1 : ∀ r : ℝ, (r • a).1 = r • a.1 := fun r => rfl
  have e2 : ∀ w j : Vec3, atZero z + w + j - atZero z = w + j := fun w j => by abel
  simp only [expoMap, Function.comp_apply, e, e1, lorJ_add, lorB_add, mul_apply_eq_comp, e2, map_add]
  abel

theorem ScalingLimit.expo_adjoint (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) : ContinuousLinearMap.adjoint (T.expo z L a) = T.expo z L (-a) := by
  have h0 : T.expo z L 0 = ContinuousLinearMap.id ℂ T.H := by
    rw [← grp_mot_id T]
    unfold ScalingLimit.expo
    congr 1
    funext x
    simp [expoMap, lorB_zero, lorJ_zero]
  have h1 := T.expo_add z L 1 (-1) a
  rw [add_neg_cancel, zero_smul, h0, one_smul, neg_one_smul] at h1
  have h2 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (T.expo z L a)).1 (T.expo_norm z L a)
  calc ContinuousLinearMap.adjoint (T.expo z L a) = (ContinuousLinearMap.adjoint (T.expo z L a)).comp ((T.expo z L a).comp (T.expo z L (-a))) := by rw [← h1, ContinuousLinearMap.comp_id]
    _ = T.expo z L (-a) := by rw [← ContinuousLinearMap.comp_assoc, h2]; rfl

theorem ScalingLimit.expo_trans (z : Plane) (L : ℝ) (a : Vec3) : T.expo z L (a, 0) = T.U a := by
  rw [← T.mot_trans]
  unfold ScalingLimit.expo
  congr 1
  funext x
  simp [expoMap, lorB_zero, lorJ_zero]

theorem ScalingLimit.expo_boost (z : Plane) (L : ℝ) (i : Fin 2) (s : ℝ) :
    T.expo z L (0, if i = 0 then (s, 0) else (0, s)) = (T.U (atZero z)).comp ((T.boost i (s / L)).comp (T.U (-atZero z))) := by
  rw [← T.mot_boost, grp_conj T (.boost _ _)]
  unfold ScalingLimit.expo
  congr 1
  funext x
  have e : L⁻¹ • (if i = 0 then (s, 0) else (0, s) : ℝ × ℝ) = if i = 0 then (s / L, 0) else (0, s / L) := by
    split_ifs <;> ext <;> simp <;> ring
  simp only [expoMap, e, lorB_single, map_zero, add_zero, sub_eq_add_neg]
  rw [add_comm]

/-- **Change of the base point**: `K - (z + d) H = (K - z H) - d H`. -/
theorem ScalingLimit.expo_base (z d : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)) :
    T.expo (z + d) L a = T.expo z L ((a.1.1, a.1.2.1, a.1.2.2 - (d.1 * a.2.1 + d.2 * a.2.2) / L), a.2) := by
  unfold ScalingLimit.expo
  congr 1
  funext x
  have e : x - (atZero z + atZero d) = (x - atZero z) - atZero d := by abel
  have e1 : ((a.1.1, a.1.2.1, a.1.2.2 - (d.1 * a.2.1 + d.2 * a.2.2) / L) : Vec3) = a.1 - lorGen (L⁻¹ • a.2) (atZero d) := by
    rw [lorGen_apply]
    ext <;> simp [atZero]
    ring
  simp only [expoMap, atZero_add, e, e1, map_sub, ← lorJ_gen]
  abel

/-- **Change of the scale.** -/
theorem ScalingLimit.expo_scale (z : Plane) (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L') (a : Vec3 × (ℝ × ℝ)) : T.expo z L' a = T.expo z L (a.1, (L / L') • a.2) := by
  have e : L⁻¹ • ((L / L') • a.2) = L'⁻¹ • a.2 := by
    rw [smul_smul]
    congr 1
    field_simp
  unfold ScalingLimit.expo
  congr 1
  funext x
  simp only [expoMap, e]

/-- **The evolution in time**: `e^{iτH} K e^{-iτH} = K + τ P`. -/
theorem ScalingLimit.expo_time (z : Plane) (L τ : ℝ) (a : Vec3 × (ℝ × ℝ)) :
    (T.U (0, 0, τ)).comp ((T.expo z L a).comp (T.U (0, 0, -τ))) = T.expo z L ((a.1.1 - τ * a.2.1 / L, a.1.2.1 - τ * a.2.2 / L, a.1.2.2), a.2) := by
  unfold ScalingLimit.expo
  rw [grp_conj T (poin_expo _ _ _)]
  congr 1
  funext x
  have e0 : ((0, 0, -τ) : Vec3) = -(0, 0, τ) := by ext <;> simp
  have e : x + -((0, 0, τ) : Vec3) - atZero z = (x - atZero z) - (0, 0, τ) := by abel
  have e1 : ((a.1.1 - τ * a.2.1 / L, a.1.2.1 - τ * a.2.2 / L, a.1.2.2) : Vec3) = a.1 - lorGen (L⁻¹ • a.2) (0, 0, τ) := by
    rw [lorGen_apply]
    ext <;> simp <;> ring
  simp only [expoMap, e0, e, e1, map_sub, ← lorJ_gen]
  abel

theorem grp_prod_six (a b c d e f : ℝ) : (List.ofFn fun i : Fin 6 => T.boost ((![0, 1, 0, 1, 0, 1] : Fin 6 → Fin 2) i) ((![a, b, c, d, e, f] : Fin 6 → ℝ) i)).prod =
    (T.boost 0 a).comp ((T.boost 1 b).comp ((T.boost 0 c).comp ((T.boost 1 d).comp ((T.boost 0 e).comp (T.boost 1 f))))) := by
  simp [List.ofFn_succ, ContinuousLinearMap.mul_def]

/-- An exponential is a product of a bounded number of translations and boosts of the natural size, so the localization of translations and boosts gives the localization of the motions. `T.boost` and `T.U` are the given ones. -/
theorem ScalingLimit.expo_factor : ∃ (C c : ℝ) (j : Fin 6 → Fin 2), 0 < C ∧ 0 < c ∧ ∀ (S : ScalingSequence) (T : ScalingLimit S) (z : Plane) (L : ℝ) (a : Vec3 × (ℝ × ℝ)), 0 < L → ‖a.2‖ ≤ c * L →
    ∃ (a' : Vec3) (η : Fin 6 → ℝ), ‖a'‖ ≤ C * ‖a.1‖ ∧ (∀ i, |η i| ≤ C * ‖a.2‖ / L) ∧
      T.expo z L a = (T.U (atZero z)).comp ((T.U a').comp ((List.ofFn fun i => T.boost (j i) (η i)).prod.comp (T.U (-atZero z)))) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (1 / 3)).exists_bound_of_continuousOn lorJ_continuous.continuousOn
  refine ⟨4 + |M|, 1 / 3, ![0, 1, 0, 1, 0, 1], by positivity, by norm_num, fun S T z L a hL ha => ?_⟩
  set β : ℝ × ℝ := L⁻¹ • a.2 with hβ
  have hn : ‖β‖ = ‖a.2‖ / L := by rw [hβ, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_eq_div]
  have hs : ‖β‖ ≤ 1 / 3 := by rw [hn, div_le_iff₀ hL]; exact ha
  obtain ⟨u, v, θ, hB, hb⟩ := lorB_factor β
  obtain ⟨hu, hv, hθ⟩ := hb hs
  obtain ⟨p, q, r, s, hR, hp, hq, hr, hs'⟩ := grp_rot_small θ (hθ.trans (by nlinarith [norm_nonneg β]))
  have hsq : √|θ| ≤ 2 * ‖β‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  have hfin : ∀ t : ℝ, |t| ≤ 4 * ‖β‖ → |t| ≤ (4 + |M|) * ‖a.2‖ / L := by
    intro t ht
    rw [mul_div_assoc, ← hn]
    nlinarith [abs_nonneg M, norm_nonneg β]
  refine ⟨lorJ β a.1, ![u, v, p, q, r, s], ?_, ?_, ?_⟩
  · refine ((lorJ β).le_opNorm _).trans ?_
    have h1 := hM β (by simpa using hs)
    gcongr
    linarith [le_abs_self M]
  · intro i
    fin_cases i
    · exact hfin u (by linarith [norm_nonneg β])
    · exact hfin v (by linarith [norm_nonneg β])
    · exact hfin p (by linarith)
    · exact hfin q (by linarith)
    · exact hfin r (by linarith)
    · exact hfin s (by linarith)
  · rw [grp_prod_six]
    have h1 : T.mot (lorB β) = (T.boost 0 u).comp ((T.boost 1 v).comp ((T.boost 0 p).comp ((T.boost 1 q).comp ((T.boost 0 r).comp (T.boost 1 s))))) := by
      ext w
      have h2 : ⇑(lorB β) = boostMap 0 u ∘ boostMap 1 v ∘ rotMap θ := funext hB
      rw [h2, T.mot_comp (.boost _ _) ((Poin.boost _ _).comp (poin_rot _)), T.mot_comp (.boost _ _) (poin_rot _), T.mot_boost, T.mot_boost]
      simp only [ContinuousLinearMap.comp_apply]
      rw [grp_mot_four T hR]
    rw [← h1, ScalingLimit.expo, expoMap_eq, T.mot_comp (.trans _) ((Poin.trans _).comp ((poin_lorB _).comp (.trans _))),
      T.mot_comp (.trans _) ((poin_lorB _).comp (.trans _)), T.mot_comp (poin_lorB _) (.trans _), T.mot_trans, T.mot_trans, T.mot_trans]

end

end IsingCompleteness
