-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import IsingCompleteness.Defs.Theory

/-!
# Coordinates on the Poincaré group in 2 + 1 dimensions

Affine maps of space-time are linear maps of `Vec3 × ℝ` that keep the last coordinate. A group element near the identity is a translation times a boost in the first direction times a boost in the second direction times a
rotation, and the four parameters are smooth functions of the matrix. The rotation is given by the tangent `w` of its angle, and it is a product of four boosts.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter
open scoped ContDiff Topology

/-- Space-time with one more coordinate. -/
abbrev Q4 : Type := Vec3 × ℝ

/-- The algebra that contains the affine maps. -/
abbrev Af : Type := Q4 →L[ℝ] Q4

/-- The translation by `a`. -/
noncomputable def trA (a : Vec3) : Af := LinearMap.toContinuousLinearMap
  { toFun := fun z => ((z.1.1 + z.2 * a.1, z.1.2.1 + z.2 * a.2.1, z.1.2.2 + z.2 * a.2.2), z.2)
    map_add' := fun z z' => by ext <;> simp <;> ring
    map_smul' := fun c z => by ext <;> simp <;> ring }

/-- The boost in the direction `i`. -/
noncomputable def boA (i : Fin 2) (η : ℝ) : Af := LinearMap.toContinuousLinearMap
  { toFun := fun z => (boostMap i η z.1, z.2)
    map_add' := fun z z' => by unfold boostMap; split <;> ext <;> simp <;> ring
    map_smul' := fun c z => by unfold boostMap; split <;> ext <;> simp <;> ring }

/-- The rotation of the plane by the angle with the tangent `w`, `|angle| < π / 2`. -/
noncomputable def roA (w : ℝ) : Af := LinearMap.toContinuousLinearMap
  { toFun := fun z => (((√(1 + w ^ 2))⁻¹ * (z.1.1 - w * z.1.2.1), (√(1 + w ^ 2))⁻¹ * (w * z.1.1 + z.1.2.1), z.1.2.2), z.2)
    map_add' := fun z z' => by ext <;> simp <;> ring
    map_smul' := fun c z => by ext <;> simp <;> ring }

theorem trA_apply (a : Vec3) (z : Q4) : trA a z = ((z.1.1 + z.2 * a.1, z.1.2.1 + z.2 * a.2.1, z.1.2.2 + z.2 * a.2.2), z.2) := rfl

theorem boA_apply (i : Fin 2) (η : ℝ) (z : Q4) : boA i η z = (boostMap i η z.1, z.2) := rfl

theorem bo0 (η : ℝ) (x : Vec3) : boostMap 0 η x = (Real.cosh η * x.1 + Real.sinh η * x.2.2, x.2.1, Real.sinh η * x.1 + Real.cosh η * x.2.2) := rfl

theorem bo1 (η : ℝ) (x : Vec3) : boostMap 1 η x = (x.1, Real.cosh η * x.2.1 + Real.sinh η * x.2.2, Real.sinh η * x.2.1 + Real.cosh η * x.2.2) := rfl

theorem roA_apply (w : ℝ) (z : Q4) : roA w z = (((√(1 + w ^ 2))⁻¹ * (z.1.1 - w * z.1.2.1), (√(1 + w ^ 2))⁻¹ * (w * z.1.1 + z.1.2.1), z.1.2.2), z.2) := rfl

theorem trA_add (a b : Vec3) : trA a * trA b = trA (a + b) := by
  ext z <;> simp [trA_apply] <;> ring

theorem trA_zero : trA 0 = 1 := by ext z <;> simp [trA_apply]

theorem boA_add (i : Fin 2) (η η' : ℝ) : boA i η * boA i η' = boA i (η + η') := by
  refine ContinuousLinearMap.ext fun z => ?_
  change boA i η (boA i η' z) = _
  fin_cases i
  · ext <;> simp [boA_apply, bo0, Real.cosh_add, Real.sinh_add] <;> ring
  · ext <;> simp [boA_apply, bo1, Real.cosh_add, Real.sinh_add] <;> ring

theorem boA_zero (i : Fin 2) : boA i 0 = 1 := by
  refine ContinuousLinearMap.ext fun z => ?_
  fin_cases i <;> ext <;> simp [boA_apply, bo0, bo1]

theorem boA_neg (i : Fin 2) (η : ℝ) : boA i (-η) * boA i η = 1 := by rw [boA_add, neg_add_cancel, boA_zero]

theorem boA_neg' (i : Fin 2) (η : ℝ) : boA i η * boA i (-η) = 1 := by rw [boA_add, add_neg_cancel, boA_zero]

theorem roA_zero : roA 0 = 1 := by
  refine ContinuousLinearMap.ext fun z => ?_
  ext <;> simp [roA_apply]

/-- **A rotation is a product of four boosts.** The rapidities may be chosen of the size of the square root of the angle. -/
theorem roA_eq {w α β : ℝ} (h : Real.sinh α * Real.tanh β = w) :
    roA w = boA 1 (-Real.arsinh (Real.sinh β * Real.cosh α)) * boA 0 (-Real.arsinh (Real.sinh α / √(1 + (Real.sinh β * Real.cosh α) ^ 2))) * boA 1 β * boA 0 α := by
  set sa := Real.sinh α with hsa
  set ca := Real.cosh α with hca
  set sb := Real.sinh β with hsb
  set cb := Real.cosh β with hcb
  have hcb0 : 0 < cb := Real.cosh_pos β
  have hca0 : 0 < ca := Real.cosh_pos α
  have h1 : ca ^ 2 = 1 + sa ^ 2 := by rw [hca, Real.cosh_sq]; ring
  have h2 : cb ^ 2 = 1 + sb ^ 2 := by rw [hcb, Real.cosh_sq]; ring
  set C := √(1 + (sb * ca) ^ 2) with hC
  have hC0 : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hC2 : C ^ 2 = 1 + (sb * ca) ^ 2 := Real.sq_sqrt (by positivity)
  have hw : w = sa * sb / cb := by rw [← h, Real.tanh_eq_sinh_div_cosh]; ring
  have hu : (√(1 + w ^ 2))⁻¹ = cb / C := by
    have e1 : 1 + w ^ 2 = (C / cb) ^ 2 := by
      rw [hw, div_pow, div_pow, hC2]
      field_simp
      nlinarith
    rw [e1, Real.sqrt_sq (by positivity), inv_div]
  have hx : Real.cosh (Real.arsinh (sa / C)) = ca * cb / C := by
    rw [Real.cosh_arsinh]
    have e1 : 1 + (sa / C) ^ 2 = (ca * cb / C) ^ 2 := by
      rw [div_pow, div_pow]
      field_simp
      linear_combination hC2 - h1 - ca ^ 2 * h2
    rw [e1, Real.sqrt_sq (by positivity)]
  have hy : Real.cosh (Real.arsinh (sb * ca)) = C := Real.cosh_arsinh _
  have hwcb : w * cb = sa * sb := by rw [hw]; field_simp
  set c := C⁻¹ with hc
  have hc1 : C * c = 1 := mul_inv_cancel₀ hC0.ne'
  have hc2 : C = c * (1 + sb ^ 2 * ca ^ 2) := by
    linear_combination (-C) * hc1 + c * hC2
  refine ContinuousLinearMap.ext fun z => ?_
  change roA w z = boA 1 _ (boA 0 _ (boA 1 β (boA 0 α z)))
  simp only [div_eq_mul_inv] at hx hu
  rw [← hc] at hx hu
  simp only [boA_apply, bo0, bo1, roA_apply, Real.cosh_neg, Real.sinh_neg, Real.sinh_arsinh, div_eq_mul_inv, ← hc, hx, hy, hu, ← hsa, ← hca, ← hsb, ← hcb]
  ext
  · simp only
    linear_combination (-(c * cb * z.1.1)) * h1 - c * z.1.2.1 * hwcb
  · simp only
    linear_combination (-(cb * z.1.2.1 + sb * (sa * z.1.1 + ca * z.1.2.2))) * hc2 + c * (sb * sa * ca ^ 2 * z.1.1 + sb * ca ^ 3 * z.1.2.2) * h2 + c * sb * ca * z.1.2.2 * h1 +
      c * z.1.1 * hwcb
  · simp only
    linear_combination (-(-(sa * (ca * z.1.1 + sa * z.1.2.2)) + ca * cb * (sb * z.1.2.1 + cb * (sa * z.1.1 + ca * z.1.2.2)))) * hc1 -
      (sa * ca * z.1.1 + ca ^ 2 * z.1.2.2) * h2 - z.1.2.2 * h1
  · rfl

/-! ### The coordinates -/

/-- The coordinates: a translation, two rapidities and the tangent of an angle. -/
abbrev E₁ : Type := Vec3 × ℝ × ℝ × ℝ

/-- The group element with the given coordinates. -/
noncomputable def cA (ξ : E₁) : Af := trA ξ.1 * (boA 0 ξ.2.1 * (boA 1 ξ.2.2.1 * roA ξ.2.2.2))

theorem cA_zero : cA 0 = 1 := by simp [cA, trA_zero, boA_zero, roA_zero]

/-- The basis vectors of time and of the first and second direction. -/
def eT : Q4 := ((0, 0, 1), 0)
/-- The first direction. -/
def eX : Q4 := ((1, 0, 0), 0)
/-- The second direction. -/
def eY : Q4 := ((0, 1, 0), 0)
/-- The origin of space-time. -/
def eO : Q4 := ((0, 0, 0), 1)

/-- The second rapidity as a function of the matrix. -/
noncomputable def yA (g : Af) : ℝ := Real.arsinh (g eT).1.2.1

/-- The first rapidity as a function of the matrix. -/
noncomputable def xA (g : Af) : ℝ := Real.arsinh ((g eT).1.1 / √(1 + (g eT).1.2.1 ^ 2))

/-- The matrix without the boosts. -/
noncomputable def mA (g : Af) : Af := boA 1 (-yA g) * (boA 0 (-xA g) * g)

/-- The coordinates as a function of the matrix. -/
noncomputable def chA (g : Af) : E₁ := ((g eO).1, xA g, yA g, (mA g eX).1.2.1 / (mA g eX).1.1)

theorem cA_apply (ξ : E₁) (z : Q4) : cA ξ z = trA ξ.1 (boA 0 ξ.2.1 (boA 1 ξ.2.2.1 (roA ξ.2.2.2 z))) := rfl

theorem chA_cA (ξ : E₁) : chA (cA ξ) = ξ := by
  obtain ⟨⟨a1, a2, a3⟩, x, y, w⟩ := ξ
  have hT : cA ((a1, a2, a3), x, y, w) eT = ((Real.sinh x * Real.cosh y, Real.sinh y, Real.cosh x * Real.cosh y), 0) := by
    simp [cA_apply, trA_apply, boA_apply, bo0, bo1, roA_apply, eT]
  have hO : cA ((a1, a2, a3), x, y, w) eO = ((a1, a2, a3), 1) := by
    simp [cA_apply, trA_apply, boA_apply, bo0, bo1, roA_apply, eO]
  have hy : yA (cA ((a1, a2, a3), x, y, w)) = y := by rw [yA, hT]; exact Real.arsinh_sinh y
  have hx : xA (cA ((a1, a2, a3), x, y, w)) = x := by
    rw [xA, hT]
    have : √(1 + Real.sinh y ^ 2) = Real.cosh y := by
      rw [show 1 + Real.sinh y ^ 2 = Real.cosh y ^ 2 by rw [Real.cosh_sq]; ring, Real.sqrt_sq (Real.cosh_pos y).le]
    simp only
    rw [this, mul_div_cancel_right₀ _ (Real.cosh_pos y).ne', Real.arsinh_sinh]
  have hm : mA (cA ((a1, a2, a3), x, y, w)) eX = roA w eX := by
    rw [mA, hx, hy]
    have h1 : (cA ((a1, a2, a3), x, y, w)) eX = boA 0 x (boA 1 y (roA w eX)) := by
      rw [cA_apply]
      ext <;> simp [trA_apply, boA_apply, roA_apply, eX]
    change boA 1 (-y) (boA 0 (-x) ((cA ((a1, a2, a3), x, y, w)) eX)) = _
    rw [h1]
    have e0 := DFunLike.congr_fun (boA_neg 0 x) (boA 1 y (roA w eX))
    have e1 := DFunLike.congr_fun (boA_neg 1 y) (roA w eX)
    change boA 0 (-x) (boA 0 x _) = _ at e0
    change boA 1 (-y) (boA 1 y _) = _ at e1
    rw [e0]; exact e1
  have hs : (√(1 + w ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  rw [chA, hx, hy, hm, hO]
  simp only [roA_apply, eX]
  congr 3
  field_simp
  ring

/-- The affine maps whose linear part keeps the Minkowski square. -/
structure Lor (g : Af) : Prop where
  aff : ∀ z, (g z).2 = z.2
  mink : ∀ x : Vec3, mink (g (x, 0)).1 (g (x, 0)).1 = mink x x

theorem Lor.mul {g g' : Af} (h : Lor g) (h' : Lor g') : Lor (g * g') where
  aff z := (h.aff _).trans (h'.aff z)
  mink x := by
    have : g' (x, 0) = ((g' (x, 0)).1, 0) := Prod.ext rfl (h'.aff _)
    change IsingCompleteness.mink (g (g' (x, 0))).1 (g (g' (x, 0))).1 = _
    rw [this, h.mink]
    exact h'.mink x

theorem Lor.tr (a : Vec3) : Lor (trA a) := ⟨fun _ => rfl, fun x => by simp [trA_apply]⟩

theorem Lor.bo (i : Fin 2) (η : ℝ) : Lor (boA i η) := ⟨fun _ => rfl, fun x => by
  have := Real.cosh_sq η
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [boA_apply, IsingCompleteness.mink, bo0]
    linear_combination (x.2.2 ^ 2 - x.1 ^ 2) * this
  · simp only [boA_apply, IsingCompleteness.mink, bo1]
    linear_combination (x.2.2 ^ 2 - x.2.1 ^ 2) * this⟩

/-- The bilinear form is kept too. -/
theorem Lor.bil {g : Af} (h : Lor g) (x y : Vec3) : IsingCompleteness.mink (g (x, 0)).1 (g (y, 0)).1 = IsingCompleteness.mink x y := by
  have h1 := h.mink (x + y)
  have h2 := h.mink x
  have h3 := h.mink y
  have e : g (x + y, 0) = g (x, 0) + g (y, 0) := by rw [← map_add]; simp
  rw [e] at h1
  simp only [IsingCompleteness.mink, Prod.fst_add, Prod.snd_add] at *
  linarith

/-- The conditions that single out the component of the identity. -/
def Near (g : Af) : Prop := 0 < (g eT).1.2.2 ∧ 0 < (mA g eX).1.1 ∧ 0 < (mA g eY).1.2.1

theorem Af.ext_basis {g g' : Af} (hX : g eX = g' eX) (hY : g eY = g' eY) (hT : g eT = g' eT) (hO : g eO = g' eO) : g = g' := by
  refine ContinuousLinearMap.ext fun z => ?_
  have : z = z.1.1 • eX + z.1.2.1 • eY + z.1.2.2 • eT + z.2 • eO := by ext <;> simp [eX, eY, eT, eO]
  rw [this]
  simp only [map_add, map_smul, hX, hY, hT, hO]

end IsingCompleteness.Quant
