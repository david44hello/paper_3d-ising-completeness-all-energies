-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# Quantization is linear

The density `hatF F` of a smooth function with compact support is a Schwartz function, so `quant` is given by the integral and is linear on such functions. The functions `blk` that the operators quantize are of this kind.
-/

@[expose] public section

namespace IsingCompleteness.Nrm
open scoped BigOperators InnerProductSpace SchwartzMap FourierTransform
open MeasureTheory Filter

/-! ### The density -/

instance haarV2 : (volume : Measure (Graf.V2 × Graf.V2)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure Graf.V2) (volume : Measure Graf.V2)

instance haarPt : (volume : Measure Pt).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (Graf.V2 × Graf.V2))

instance haarVec3 : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))

instance haarPar : (volume : Measure (Vec3 × (ℝ × ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure Vec3) (volume : Measure (ℝ × ℝ))

instance borelPar : BorelSpace (Vec3 × (ℝ × ℝ)) := Prod.borelSpace

instance addPar : MeasurableAdd (Vec3 × (ℝ × ℝ)) := ⟨fun c => (continuous_const.add continuous_id).measurable, fun c => (continuous_id.add continuous_const).measurable⟩

section hat
variable {ν : Type} [Fintype ν]

instance haarPts : (volume : Measure (ν → Pt)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure Pt)

instance haarPars : (volume : Measure (ν → Vec3 × (ℝ × ℝ))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : ν => (volume : Measure (Vec3 × (ℝ × ℝ)))

theorem hat_zero (a : ν → Vec3 × (ℝ × ℝ)) : hatF (fun _ : ν → Pt => (0 : ℂ)) a = 0 := by unfold hatF; simp

end hat

/-! ### The operators -/

section quant
variable {S : ScalingSequence} {T : ScalingLimit S} {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ)

theorem expoN_norm (a : ν → Vec3 × (ℝ × ℝ)) (x : T.HH ν) : ‖T.expoN z L a x‖ = ‖x‖ :=
  HT.norm_map_of_isometry _ (fun i y => T.expo_norm (z i) L (a i) y) x

theorem expoN_continuous (x : T.HH ν) : Continuous fun a => T.expoN z L a x :=
  HT.continuous_map_apply (fun i (a : ν → Vec3 × (ℝ × ℝ)) => T.expo (z i) L (a i)) 1
    (fun i a => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [T.expo_norm, one_mul]) (fun i y => (T.expo_continuous (z i) L y).comp (continuous_apply i)) x

theorem expoN_integrable {h : (ν → Vec3 × (ℝ × ℝ)) → ℂ} (hh : Integrable h) (x : T.HH ν) : Integrable fun a => h a • T.expoN z L a x :=
  hh.smul_bdd ‖x‖ (expoN_continuous z L x).aestronglyMeasurable (Eventually.of_forall fun a => (expoN_norm z L a x).le)

theorem quant_ap {F : (ν → Pt) → ℂ} (hF : Integrable (hatF F)) (x : T.HH ν) : T.quant z L F x = ∫ a, hatF F a • T.expoN z L a x := by
  classical
  have h : ∃ A : T.HH ν →L[ℂ] T.HH ν, ∀ x, A x = ∫ a, hatF F a • T.expoN z L a x := by
    let A₀ : T.HH ν →ₗ[ℂ] T.HH ν :=
      { toFun := fun x => ∫ a, hatF F a • T.expoN z L a x
        map_add' := fun x y => by
          rw [← integral_add (expoN_integrable z L hF x) (expoN_integrable z L hF y)]
          exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_add, smul_add])
        map_smul' := fun c x => by
          rw [RingHom.id_apply, ← integral_smul]
          exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul]; rw [smul_comm]) }
    refine ⟨A₀.mkContinuous (∫ a, ‖hatF F a‖) fun x => ?_, fun x => rfl⟩
    change ‖∫ a, hatF F a • T.expoN z L a x‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, expoN_norm])
  unfold ScalingLimit.quant
  rw [dite_eq_left h]
  exact h.choose_spec x

theorem quant_zero : T.quant z L (fun _ : ν → Pt => (0 : ℂ)) = 0 := by
  have e : hatF (fun _ : ν → Pt => (0 : ℂ)) = fun _ => 0 := funext hat_zero
  refine ContinuousLinearMap.ext fun x => ?_
  rw [quant_ap z L (by rw [e]; exact integrable_zero _ _ _), e]
  simp

end quant

/-! ### The functions that are quantized -/

section blk
variable {P : CalcParam}

theorem Room.mono' {m Y r r' : ℝ} (hm : 0 ≤ m) (hY : 0 ≤ Y) (hr : r ≤ r') (hr' : r' ≤ 1) {n : ℕ} {l : Fin n → Pt} (h : Room m Y r l) : Room m Y r' l := by
  refine ⟨fun c => ⟨lt_of_le_of_lt (by nlinarith) (h.1 c).1, lt_of_lt_of_le (h.1 c).2 ?_⟩, lt_of_lt_of_le h.2 (by nlinarith)⟩
  have : 0 ≤ (l c).1 := le_trans (by nlinarith) (h.1 c).1.le
  nlinarith

theorem P_Y_pos (P : CalcParam) : 0 < P.Y := P.m_pos.trans_le P.Y_large

/-- What it means that the function `blk` does not vanish at a point. -/
theorem blk_ne {𝒟 : OpData P} {L : ℝ} {n : ℕ} {z : Fin n → Plane} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : 𝒟.blk L z F l ≠ 0) :
    Room P.m P.Y (1 / 7) l ∧ (∀ i, 𝒟.ρ (l i) ≠ 0) ∧ F (fun i => ptAt (z i) L (l i)) ≠ 0 := by
  unfold OpData.blk at h
  have h1 := left_ne_zero_of_mul h
  have h2 : 𝒟.χ n l * ∏ i, 𝒟.ρ (l i) ≠ 0 := by exact_mod_cast h1
  refine ⟨by_contra fun hc => left_ne_zero_of_mul h2 (𝒟.χ_zero n l hc), fun i => ?_, right_ne_zero_of_mul h⟩
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h2) i (Finset.mem_univ i)

theorem ptAt_room {m Y r : ℝ} {n : ℕ} {l : Fin n → Pt} (h : Room m Y r l) (z : Fin n → Plane) (L : ℝ) : Room m Y r fun i => ptAt (z i) L (l i) := h

end blk

end IsingCompleteness.Nrm
