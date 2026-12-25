-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# Quantization is linear

The density `hatF F` of a smooth function with compact support is a Schwartz function, so `quant` is given by the integral and is linear on such functions. The functions `blk` that the operators quantize are of this kind.
-/

@[expose] public section

namespace IsingCompleteness.ScA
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

end hat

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

end IsingCompleteness.ScA
