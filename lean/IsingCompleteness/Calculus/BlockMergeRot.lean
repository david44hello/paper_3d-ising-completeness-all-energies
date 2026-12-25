-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeCut
public import IsingCompleteness.Calculus.BlockMergeFirst

/-!
# The motions of the six generators as products of boosts and translations

A rotation with the tangent `w` is a product of four boosts with rapidities `y, x, β, α`, where `sinh α tanh β = w`. Here `β` is chosen much larger than `α`. Then `α`, `x` and `y + β` are all at most `2 |w| / β`. So on a localized vector the rotation is close to the identity although `β` is not small.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant

/-! ### The rapidities -/

/-- The first rapidity. -/
noncomputable def alR (w β : ℝ) : ℝ := Real.arsinh (w / Real.tanh β)

/-- The last rapidity. -/
noncomputable def yyR (w β : ℝ) : ℝ := -Real.arsinh (Real.sinh β * Real.cosh (alR w β))

/-- The third rapidity. -/
noncomputable def xxR (w β : ℝ) : ℝ := -Real.arsinh (Real.sinh (alR w β) / √(1 + (Real.sinh β * Real.cosh (alR w β)) ^ 2))

theorem tanh_ge {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) : β / 2 ≤ Real.tanh β ∧ Real.sinh β ≤ 2 * Real.tanh β := by
  have hc : Real.cosh β ≤ 2 := by
    have h2 : Real.cosh β ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by rw [abs_of_pos h0, abs_one]; exact h1)
    have h3 : Real.cosh 1 ≤ 2 := by
      rw [Real.cosh_eq]
      have := Real.exp_one_lt_d9
      have h4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith
    exact h2.trans h3
  have hc0 := Real.cosh_pos β
  have hs := Real.self_le_sinh_iff.2 h0.le
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hc0]; nlinarith
  · rw [mul_div_assoc', le_div_iff₀ hc0]
    have : 0 ≤ Real.sinh β := h0.le.trans hs
    nlinarith

theorem rapid_bound {w β s : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (hw : |w| ≤ s) (hs : s ≤ 1 / 2) :
    |alR w β| ≤ 2 * s / β ∧ |xxR w β| ≤ 2 * s / β ∧ |yyR w β + β| ≤ 2 * s / β := by
  obtain ⟨ht, hsh⟩ := tanh_ge h0 h1
  have ht0 : 0 < Real.tanh β := by linarith
  set t := w / Real.tanh β with htd
  have htb : |t| ≤ 2 * s / β := by
    rw [htd, abs_div, abs_of_pos ht0, div_le_div_iff₀ ht0 h0]
    have : 0 ≤ s := (abs_nonneg w).trans hw
    nlinarith [abs_nonneg w]
  have hsa : Real.sinh (alR w β) = t := Real.sinh_arsinh _
  refine ⟨(abs_arsinh_le _).trans htb, ?_, ?_⟩
  · unfold xxR
    rw [abs_neg]
    refine (abs_arsinh_le _).trans ?_
    rw [hsa, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (div_le_self (abs_nonneg _) ?_).trans htb
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (Real.sinh β * Real.cosh (alR w β))])
  · have hca : Real.cosh (alR w β) = √(1 + t ^ 2) := Real.cosh_arsinh _
    have hc1 : 1 ≤ Real.cosh (alR w β) := Real.one_le_cosh _
    have hc2 : Real.cosh (alR w β) ≤ 1 + t ^ 2 := by
      rw [hca]
      refine Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg t]⟩
    have hsp : 0 ≤ Real.sinh β := (Real.sinh_pos_iff.2 h0).le
    set d := Real.sinh β * (Real.cosh (alR w β) - 1) with hd
    have hd0 : 0 ≤ d := mul_nonneg hsp (by linarith)
    have hdt : d ≤ |t| := by
      have e : 2 * Real.tanh β * t ^ 2 = 2 * |w| * |t| := by
        have e2 : t * Real.tanh β = w := div_mul_cancel₀ _ ht0.ne'
        have e3 : |w| = |t| * Real.tanh β := by rw [← e2, abs_mul, abs_of_pos ht0]
        rw [e3, ← sq_abs t]; ring
      calc d ≤ 2 * Real.tanh β * t ^ 2 := mul_le_mul hsh (by linarith) (by linarith) (by positivity)
        _ = 2 * |w| * |t| := e
        _ ≤ 1 * |t| := by gcongr; linarith
        _ = |t| := one_mul _
    have h2 : Real.arsinh (Real.sinh β * Real.cosh (alR w β)) ≤ β + d := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_add]
      have e1 := Real.one_le_cosh d
      have e2 := Real.one_le_cosh β
      have e3 := Real.self_le_sinh_iff.2 hd0
      have e4 : Real.sinh β * Real.cosh (alR w β) = Real.sinh β + d := by rw [hd]; ring
      rw [e4]
      nlinarith [mul_nonneg hsp (by linarith : 0 ≤ Real.cosh d - 1), mul_nonneg (by linarith : 0 ≤ Real.cosh β - 1) (hd0.trans e3)]
    have h3 : β ≤ Real.arsinh (Real.sinh β * Real.cosh (alR w β)) := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
      exact le_mul_of_one_le_right hsp hc1
    unfold yyR
    rw [abs_le]
    constructor <;> linarith

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The boost about the point `z`. -/
noncomputable def Bz (j : Fin 2) (z : Plane) (η : ℝ) : T.H →L[ℂ] T.H := (T.U (z.1, z.2, 0)).comp ((T.boost j η).comp (T.U (-z.1, -z.2, 0)))

variable {T}

theorem U_cancel (z : Plane) (x : T.H) : T.U (-z.1, -z.2, 0) (T.U (z.1, z.2, 0) x) = x := by
  rw [← T.U_add]
  have : ((-z.1, -z.2, 0) : Vec3) + (z.1, z.2, 0) = 0 := by ext <;> simp
  rw [this, T.U_zero]; rfl

theorem Bz_norm (j : Fin 2) (z : Plane) (η : ℝ) (x : T.H) : ‖Bz T j z η x‖ = ‖x‖ := by
  change ‖T.U _ (T.boost j η (T.U _ x))‖ = _
  rw [T.U_norm, T.boost_norm, T.U_norm]

theorem Bz_add (j : Fin 2) (z : Plane) (a b : ℝ) : (Bz T j z a).comp (Bz T j z b) = Bz T j z (a + b) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change T.U _ (T.boost j a (T.U _ (T.U _ (T.boost j b (T.U _ x))))) = T.U _ (T.boost j (a + b) (T.U _ x))
  rw [U_cancel, T.boost_add]

theorem boostH_eq {ι : Type} [Fintype ι] (j : Fin 2) (y : ι → Plane) (η : ι → ℝ) : T.boostH j y η = HT.map fun i => Bz T j (y i) (η i) := rfl

theorem boostH_norm {ι : Type} [Fintype ι] (j : Fin 2) (y : ι → Plane) (η : ι → ℝ) (u : T.HH ι) : ‖T.boostH j y η u‖ = ‖u‖ :=
  HT.norm_map_of_isometry (fun i => Bz T j (y i) (η i)) (fun i x => Bz_norm j _ _ x) u

theorem boostH_add {ι : Type} [Fintype ι] (j : Fin 2) (y : ι → Plane) (a b : ι → ℝ) (u : T.HH ι) : T.boostH j y a (T.boostH j y b u) = T.boostH j y (fun i => a i + b i) u := by
  have h := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A u) (HT.map_comp (fun i => Bz T j (y i) (a i)) fun i => Bz T j (y i) (b i))
  refine Eq.trans h ?_
  simp only [Bz_add]
  rfl

theorem boostH_expo {ι : Type} [Fintype ι] {L : ℝ} (hL : L ≠ 0) (j : Fin 2) (y : ι → Plane) (η : ι → ℝ) :
    T.boostH j y η = HT.map fun i => T.expo (y i) L ((0, if j = 0 then (L * η i, 0) else (0, L * η i)) : Vec3 × (ℝ × ℝ)) := by
  rw [boostH_eq]
  congr 1
  funext i
  rw [T.expo_boost, mul_div_cancel_left₀ _ hL]
  unfold Bz atZero
  congr 3
  ext <;> simp

/-- The operator of the motion with the coordinates `ξ / L`. -/
theorem rep₁_R_eq (z : Plane) {L : ℝ} (hL : L ≠ 0) (ξ : E₁) {β : ℝ} (hβ : Real.tanh β ≠ 0) :
    (rep₁ T z L hL).R (L⁻¹ • ξ) = (T.U ξ.1).comp ((Bz T 0 z (ξ.2.1 / L)).comp ((Bz T 1 z (ξ.2.2.1 / L)).comp ((Bz T 1 z (yyR (ξ.2.2.2 / L) β)).comp
      ((Bz T 0 z (xxR (ξ.2.2.2 / L) β)).comp ((Bz T 1 z β).comp (Bz T 0 z (alR (ξ.2.2.2 / L) β))))))) := by
  have h1 : Real.sinh (alR (ξ.2.2.2 / L) β) * Real.tanh β = ξ.2.2.2 / L := by
    unfold alR
    rw [Real.sinh_arsinh, div_mul_cancel₀ _ hβ]
  rw [rep₁_R z hL ξ, oRo_eq h1, ro₄]
  refine ContinuousLinearMap.ext fun x => ?_
  have e1 : pl z = (z.1, z.2, 0) := rfl
  have e2 : -pl z = (-z.1, -z.2, 0) := by unfold pl; ext <;> simp
  have e3 : ∀ v, T.U (z.1, z.2, 0) (T.U ξ.1 v) = T.U ξ.1 (T.U (z.1, z.2, 0) v) := fun v => by rw [← T.U_add, ← T.U_add, add_comm]
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, Bz, U_cancel, e2]
  rw [e1, e3]
  rfl

/-- The same in all factors. -/
theorem Gam_R_eq {n : ℕ} (y : Fin n → Plane) {L : ℝ} (hL : L ≠ 0) (ξ : Fin n → E₁) {β : ℝ} (hβ : Real.tanh β ≠ 0) (u : T.HH (Fin n)) :
    (Gam T y L hL).R (L⁻¹ • ξ) u = HT.map (fun i => T.U (ξ i).1) (T.boostH 0 y (fun i => (ξ i).2.1 / L) (T.boostH 1 y (fun i => (ξ i).2.2.1 / L)
      (T.boostH 1 y (fun i => yyR ((ξ i).2.2.2 / L) β) (T.boostH 0 y (fun i => xxR ((ξ i).2.2.2 / L) β) (T.boostH 1 y (fun _ => β) (T.boostH 0 y (fun i => alR ((ξ i).2.2.2 / L) β) u)))))) := by
  have h1 : (Gam T y L hL).R (L⁻¹ • ξ) = HT.map fun i => (rep₁ T (y i) L hL).R (L⁻¹ • ξ i) := rfl
  rw [h1]
  simp only [rep₁_R_eq (T := T) _ hL _ hβ]
  simp only [← HT.map_comp]
  rfl

end

end IsingCompleteness.Merge
