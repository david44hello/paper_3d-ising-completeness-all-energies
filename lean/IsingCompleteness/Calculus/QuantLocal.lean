-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import IsingCompleteness.Calculus.QuantSmooth

/-!
# Local groups, their representations, and averages

`LocGroup E V` is a smooth local group in coordinates `E` with a smooth map `ex` from the space `V` of the parameters. `LocRep 𝔾 h X` is a strongly continuous isometric representation on `X`; `G a`, `a ∈ V`, is the
operator of `ex (h a)`. `h` is the inverse of the scale. All constants of this file depend on the local group only, not on the representation, so they do not depend on the scale and on the base points.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory
open scoped Nat ContDiff

section
variable (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth local group in coordinates, with a smooth map from a space of parameters. -/
structure LocGroup where
  /-- the product -/
  mul : E × E → E
  /-- the inverse -/
  inv : E → E
  /-- the coordinates of the motion with the parameter `a` -/
  ex : V → E
  /-- the radius of the ball in which the group law holds -/
  r : ℝ
  r_pos : 0 < r
  mul_smooth : ContDiffOn ℝ ∞ mul (ball 0 r)
  inv_smooth : ContDiffOn ℝ ∞ inv (ball 0 r)
  ex_smooth : ContDiffOn ℝ ∞ ex (ball 0 r)
  mul_zero : ∀ x ∈ ball (0 : E) r, mul (x, 0) = x
  zero_mul : ∀ x ∈ ball (0 : E) r, mul (0, x) = x
  inv_zero : inv 0 = 0
  ex_zero : ex 0 = 0
  inv_mul : ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r, mul (inv x, mul (x, y)) = y
  mul_inv : ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r, mul (x, mul (inv x, y)) = y

variable {E V}

/-- A representation of a local group by isometries, with the inverse scale `h`. -/
structure LocRep (𝔾 : LocGroup E V) (h : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- the operator of the group element with the given coordinates -/
  R : E → X →L[ℂ] X
  /-- the operator of the motion with the given parameter -/
  G : V → X →L[ℂ] X
  norm_R : ∀ ξ x, ‖R ξ x‖ = ‖x‖
  norm_G : ∀ a x, ‖G a x‖ = ‖x‖
  cont_R : ∀ x, Continuous fun ξ => R ξ x
  cont_G : ∀ x, Continuous fun a => G a x
  R_zero : R 0 = 1
  R_mul : ∀ ξ ∈ ball (0 : E) 𝔾.r, ∀ ζ ∈ ball (0 : E) 𝔾.r, R (𝔾.mul (ξ, ζ)) = R ξ * R ζ
  G_eq : ∀ a, h • a ∈ ball (0 : V) 𝔾.r → G a = R (𝔾.ex (h • a))
  G_neg : ∀ a, G (-a) * G a = 1

end

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace LocGroup
variable (𝔾 : LocGroup E V)

omit [NormedSpace ℝ E] in
theorem pair_mem {r : ℝ} {x y : E} (hx : x ∈ ball (0 : E) r) (hy : y ∈ ball (0 : E) r) : (x, y) ∈ ball (0 : E × E) r := by
  rw [mem_ball_zero_iff] at *
  exact max_lt hx hy

theorem zero_mem : (0 : E) ∈ ball (0 : E) 𝔾.r := mem_ball_self 𝔾.r_pos

/-- The derivative of the product at the origin is the sum. -/
theorem hasStrictFDerivAt_mul : HasStrictFDerivAt 𝔾.mul (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) 0 := by
  have hd : HasStrictFDerivAt 𝔾.mul (fderiv ℝ 𝔾.mul 0) 0 :=
    (𝔾.mul_smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self 𝔾.r_pos))).hasStrictFDerivAt (by simp)
  have h1 : (fderiv ℝ 𝔾.mul 0).comp (ContinuousLinearMap.inl ℝ E E) = ContinuousLinearMap.id ℝ E := by
    have hc : HasFDerivAt (fun x : E => 𝔾.mul (x, 0)) ((fderiv ℝ 𝔾.mul 0).comp (ContinuousLinearMap.inl ℝ E E)) 0 :=
      HasFDerivAt.comp (g := 𝔾.mul) (f := fun x : E => (x, (0 : E))) (0 : E) (by exact hd.hasFDerivAt) (ContinuousLinearMap.inl ℝ E E).hasFDerivAt
    refine hc.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds 𝔾.zero_mem] with x hx using 𝔾.mul_zero x hx
  have h2 : (fderiv ℝ 𝔾.mul 0).comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
    have hc : HasFDerivAt (fun x : E => 𝔾.mul (0, x)) ((fderiv ℝ 𝔾.mul 0).comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
      HasFDerivAt.comp (g := 𝔾.mul) (f := fun x : E => ((0 : E), x)) (0 : E) (by exact hd.hasFDerivAt) (ContinuousLinearMap.inr ℝ E E).hasFDerivAt
    refine hc.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds 𝔾.zero_mem] with x hx using 𝔾.zero_mul x hx
  convert hd using 1
  ext x
  · simpa using (DFunLike.congr_fun h1 x).symm
  · simpa using (DFunLike.congr_fun h2 x).symm

/-- `x⁻¹ y`. -/
def ldiv (p : E × E) : E := 𝔾.mul (𝔾.inv p.1, p.2)

/-- A ball in which `x⁻¹ y` is smooth. -/
theorem exists_ldiv : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 𝔾.r ∧ ContDiffOn ℝ ∞ 𝔾.ldiv (ball 0 ρ) ∧ (∀ x ∈ ball (0 : E) ρ, 𝔾.inv x ∈ ball (0 : E) 𝔾.r) ∧
    (∀ x ∈ ball (0 : E) ρ, ∀ y ∈ ball (0 : E) ρ, ‖𝔾.mul (x, y) - x - y‖ ≤ 1 / 4 * ‖y‖) := by
  have hc : ContinuousAt 𝔾.inv 0 := (𝔾.inv_smooth.contDiffAt (isOpen_ball.mem_nhds 𝔾.zero_mem)).continuousAt
  have h1 : ∀ᶠ x in nhds (0 : E), 𝔾.inv x ∈ ball (0 : E) 𝔾.r := by
    refine hc.eventually_mem ?_
    rw [𝔾.inv_zero]
    exact isOpen_ball.mem_nhds 𝔾.zero_mem
  have h2 : ∀ᶠ p in nhds ((0 : E × E), (0 : E × E)), ‖𝔾.mul p.1 - 𝔾.mul p.2 - (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (p.1 - p.2)‖ ≤
      1 / 4 * ‖p.1 - p.2‖ := by
    have := 𝔾.hasStrictFDerivAt_mul.isLittleO.def (c := 1 / 4) (by norm_num)
    exact this
  obtain ⟨ρ₁, hρ₁, h1'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨ρ₂, hρ₂, h2'⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min 𝔾.r (min ρ₁ ρ₂), by simp [𝔾.r_pos, hρ₁, hρ₂], min_le_left _ _, ?_, fun x hx => h1' x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx), fun x hx y hy => ?_⟩
  · have hm : MapsTo (fun p : E × E => (𝔾.inv p.1, p.2)) (ball 0 (min 𝔾.r (min ρ₁ ρ₂))) (ball 0 𝔾.r) := fun p hp => by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
      refine pair_mem (h1' _ ?_) ?_
      · rw [mem_ball_zero_iff]; exact hp.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      · rw [mem_ball_zero_iff]; exact hp.2.trans_le (min_le_left _ _)
    refine 𝔾.mul_smooth.comp ((𝔾.inv_smooth.comp contDiff_fst.contDiffOn fun p hp => ?_).prodMk contDiff_snd.contDiffOn) hm
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
    rw [mem_ball_zero_iff]
    exact hp.1.trans_le (min_le_left _ _)
  · have hx' : x ∈ ball (0 : E) ρ₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
    have hy' : y ∈ ball (0 : E) ρ₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
    have hp : (((x, y) : E × E), ((x, 0) : E × E)) ∈ ball ((0 : E × E), (0 : E × E)) ρ₂ := by
      have h0 : ‖x‖ < ρ₂ := mem_ball_zero_iff.1 hx'
      have h0' : ‖y‖ < ρ₂ := mem_ball_zero_iff.1 hy'
      rw [show ((0 : E × E), (0 : E × E)) = 0 from rfl, mem_ball_zero_iff]
      simp [Prod.norm_def, h0, h0']
    have := h2' _ hp
    simp only [Prod.mk_sub_mk, sub_self, sub_zero, _root_.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_add] at this
    rw [𝔾.mul_zero x (ball_subset_ball (min_le_left _ _) hx)] at this
    refine this.trans (le_of_eq ?_)
    simp [Prod.norm_def]

theorem ldiv_zero_left {x : E} (hx : x ∈ ball (0 : E) 𝔾.r) : 𝔾.ldiv (0, x) = x := by
  rw [ldiv, 𝔾.inv_zero]
  exact 𝔾.zero_mul x hx

end LocGroup

/-- The determinant is a smooth function. -/
theorem contDiff_det [FiniteDimensional ℝ E] : ContDiff ℝ ∞ fun A : E →L[ℝ] E => A.det := by
  let b := Module.finBasis ℝ E
  have h1 : (fun A : E →L[ℝ] E => A.det) = fun A => (Matrix.of fun i j => b.repr (A (b j)) i).det := by
    funext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [h1]
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  let l : (E →L[ℝ] E) →L[ℝ] ℝ := ((ContinuousLinearMap.proj (R := ℝ) (σ i)).comp (b.equivFunL : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))).comp (ContinuousLinearMap.apply ℝ E (b i))
  exact l.contDiff

end

end IsingCompleteness.Quant
