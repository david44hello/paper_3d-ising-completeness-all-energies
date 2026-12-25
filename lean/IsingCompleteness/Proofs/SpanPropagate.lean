-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.SpanWaves

/-!
# Vanishing at one momentum propagates along the boosts

Rotations of the tests by a small Euclidean angle continue the boosts to complex rapidities. So the wave function of a local vector
is a real analytic function of the rapidity, and a linear relation at one momentum that holds for all local vectors is carried
along by the boosts.
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

/-! ### Rotations -/

/-- The rotation of the plane of `x_i` and `τ` by the angle `α`. -/
noncomputable def Rt (i : Fin 2) (α : ℝ) (x : Vec3) : Vec3 :=
  if i = 0 then (x.1 * Real.cos α - x.2.2 * Real.sin α, x.2.1, x.1 * Real.sin α + x.2.2 * Real.cos α)
  else (x.1, x.2.1 * Real.cos α - x.2.2 * Real.sin α, x.2.1 * Real.sin α + x.2.2 * Real.cos α)

lemma contDiff_Rt (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => Rt i q.1 q.2 := by
  unfold Rt
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => Real.cos q.1 := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => Real.sin q.1 := Real.contDiff_sin.comp contDiff_fst
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => q.2.2.1 := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => q.2.2.2 := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  split_ifs
  · exact ((h1.mul hc).sub (h3.mul hs)).prodMk (h2.prodMk ((h1.mul hs).add (h3.mul hc)))
  · exact h1.prodMk (((h2.mul hc).sub (h3.mul hs)).prodMk ((h2.mul hs).add (h3.mul hc)))

lemma Rt_zero (i : Fin 2) (x : Vec3) : Rt i 0 x = x := by unfold Rt; split_ifs <;> simp

/-- The rotation as a linear map. -/
noncomputable def RtL (i : Fin 2) (α : ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := Rt i α
      map_add' := by intro x y; unfold Rt; split_ifs <;> ext <;> simp <;> ring
      map_smul' := by intro c x; unfold Rt; split_ifs <;> ext <;> simp <;> ring }

/-- The infinitesimal rotation. -/
lemma Rt_hasDerivAt {f : Vec3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) (α : ℝ) (x : Vec3) :
    HasDerivAt (fun α => f (Rt i α x)) (rotationGen i (fun y => f (Rt i α y)) x) α := by
  have h1 : HasDerivAt (fun α => Rt i α x) (RtL i α ((if i = 0 then x.1 else x.2.1) • ((0, 0, 1) : Vec3) -
      x.2.2 • (if i = 0 then ((1, 0, 0) : Vec3) else (0, 1, 0)))) α := by
    have hc := Real.hasDerivAt_cos α
    have hs := Real.hasDerivAt_sin α
    change HasDerivAt _ (Rt i α _) α
    unfold Rt
    split_ifs with hi
    · have e1 := (hc.const_mul x.1).sub (hs.const_mul x.2.2)
      have e2 := (hs.const_mul x.1).add (hc.const_mul x.2.2)
      refine (e1.prodMk ((hasDerivAt_const α x.2.1).prodMk e2)).congr_deriv ?_
      ext <;> simp <;> ring
    · have e1 := (hc.const_mul x.2.1).sub (hs.const_mul x.2.2)
      have e2 := (hs.const_mul x.2.1).add (hc.const_mul x.2.2)
      refine ((hasDerivAt_const α x.1).prodMk (e1.prodMk e2)).congr_deriv ?_
      ext <;> simp <;> ring
  have h2 := (hf.differentiable (by simp) (Rt i α x)).hasFDerivAt.comp_hasDerivAt α h1
  refine h2.congr_deriv ?_
  have h3 : ∀ v, fderiv ℝ (fun y => f (Rt i α y)) x v = fderiv ℝ f (Rt i α x) (RtL i α v) := by
    intro v
    have h4 := HasFDerivAt.comp (f := fun y => Rt i α y) x (hf.differentiable (by simp) (Rt i α x)).hasFDerivAt
      (RtL i α).hasFDerivAt
    have h5 : fderiv ℝ (fun y => f (Rt i α y)) x = _ := h4.fderiv
    rw [h5]
    rfl
  rw [rotationGen, h3, h3, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end IsingCompleteness.Span
