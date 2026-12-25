-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import IsingCompleteness.Calculus.QuantTensor
public import IsingCompleteness.Limit.Defs

/-!
# The motions of several clusters

`qRep T e z L hL W` is the representation of the local Poincaré group of `n` factors on families of vectors of `T.HH ι`, with a base point `z i` in every factor, at the scale `L`; `e` numbers the factors. The explicit formulas
for the motions follow, and the exact covariance under translations in space-time.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology BigOperators

/-- The space of the variables `(E_i, p_i, k_i)`, `i < n`, in the order `E, p₁, p₂, k₁, k₂`, and of the dual parameters. -/
abbrev Par (n : ℕ) : Type := EuclideanSpace ℝ (Fin n × Fin 5)

/-- The parameters of the factors. -/
noncomputable def prj (n : ℕ) : Par n →L[ℝ] (Fin n → V₁) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k => EuclideanSpace.proj (i, k)

theorem prj_apply {n : ℕ} (v : Par n) (i : Fin n) (k : Fin 5) : prj n v i k = v (i, k) := rfl

theorem norm_prj_le {n : ℕ} (v : Par n) (i : Fin n) : ‖prj n v i‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => PiLp.norm_apply_le v (i, k)

/-- The local Poincaré group of `n` factors. -/
noncomputable def qGroup (n : ℕ) : LocGroup (Fin n → E₁) (Par n) := poincare.pi (prj n) norm_prj_le

/-- The coordinates of the factors in another numbering. -/
theorem norm_reindex {n : ℕ} {ι F : Type} [Fintype ι] [NormedAddCommGroup F] (e : Fin n ≃ ι) (ξ : Fin n → F) : ‖ξ ∘ e.symm‖ ≤ ‖ξ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm ξ (e.symm i)

variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The representation on the tensor product, with the factors numbered by `e`. -/
noncomputable def tRep {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) : LocRep (qGroup n) L⁻¹ (T.HH ι) :=
  let Γ := LocRep.tensor (fun i => rep₁ T (z i) L hL) (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (e.symm i)).comp (prj n) : Par n →L[ℝ] (ι → V₁)) fun v i => norm_prj_le v (e.symm i)
  { R := fun ξ => Γ.R (ξ ∘ e.symm)
    G := Γ.G
    norm_R := fun ξ x => Γ.norm_R _ x
    norm_G := Γ.norm_G
    cont_R := fun x => (Γ.cont_R x).comp (continuous_pi fun i => continuous_apply _)
    cont_G := Γ.cont_G
    R_zero := Γ.R_zero
    R_mul := fun ξ hξ ζ hζ => Γ.R_mul (ξ ∘ e.symm) (mem_ball_zero_iff.2 ((norm_reindex e ξ).trans_lt (mem_ball_zero_iff.1 hξ))) (ζ ∘ e.symm)
      (mem_ball_zero_iff.2 ((norm_reindex e ζ).trans_lt (mem_ball_zero_iff.1 hζ)))
    G_eq := fun a ha => Γ.G_eq a ha
    G_neg := Γ.G_neg }

/-- **The representation on families of vectors.** -/
noncomputable def qRep {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) (W : Type) [Fintype W] : LocRep (qGroup n) L⁻¹ (Fml W (T.HH ι)) :=
  (tRep T e z L hL).diag W

variable {T}

theorem qRep_G_apply {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) (W : Type) [Fintype W] (v : Par n) (x : Fml W (T.HH ι)) (w : W) :
    (qRep T e z L hL W).G v x w = HT.map (fun i => (rep₁ T (z i) L hL).G (prj n v (e.symm i))) (x w) := rfl

/-! ### Explicit formulas for one factor -/

/-- **The motions of the six generators.** With `ξ = (a, x, y, w)` the motion with the coordinates `ξ / L` is the translation by `a`, the boosts with the rapidities `x / L` and `y / L`, and the rotation by the angle with the
tangent `w / L`, all about the base point `z`. -/
theorem rep₁_R (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (ξ : E₁) :
    (rep₁ T z L hL).R (L⁻¹ • ξ) = T.U (pl z) * (T.U ξ.1 * (T.boost 0 (ξ.2.1 / L) * (T.boost 1 (ξ.2.2.1 / L) * oRo T (ξ.2.2.2 / L)))) * T.U (-pl z) := by
  change ope T (cj z L (cA (L⁻¹ • ξ))) = _
  rw [cj_cA z hL]
  have h1 := (((Rel.tr (T := T) (pl z)).mul (Rel.cA T (L • (L⁻¹ • ξ).1, (L⁻¹ • ξ).2))).mul (Rel.tr (-pl z))).eq
  rw [h1, oC]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_inv_smul₀ hL, smul_eq_mul, div_eq_inv_mul]

/-- The rotation is a product of four boosts, with any rapidities `α`, `β` for which `sinh α tanh β` is the tangent of the angle. -/
theorem oRo_eq {w α β : ℝ} (h : Real.sinh α * Real.tanh β = w) : oRo T w = ro₄ T α β := (Rel.ro T w).unique (Rel.ro₄ h)

theorem abs_arsinh_le (u : ℝ) : |Real.arsinh u| ≤ |u| := by
  have key : ∀ u : ℝ, 0 ≤ u → |Real.arsinh u| ≤ |u| := fun u hu => by
    have h1 : 0 ≤ Real.arsinh u := Real.arsinh_nonneg_iff.2 hu
    rw [abs_of_nonneg h1, abs_of_nonneg hu]
    calc Real.arsinh u ≤ Real.sinh (Real.arsinh u) := Real.self_le_sinh_iff.2 h1
      _ = u := Real.sinh_arsinh u
  rcases le_total 0 u with h | h
  · exact key u h
  · have := key (-u) (by linarith)
    rwa [Real.arsinh_neg, abs_neg, abs_neg] at this

/-- **A rotation by a small angle is a product of four boosts with rapidities of the size of the square root of the angle.** -/
theorem exists_small_boosts {w : ℝ} (hw : |w| ≤ 1 / 4) : ∃ α β x y : ℝ, |α| ≤ 2 * √|w| ∧ |β| ≤ 2 * √|w| ∧ |x| ≤ 2 * √|w| ∧ |y| ≤ 2 * √|w| ∧
    oRo T w = T.boost 1 y * T.boost 0 x * T.boost 1 β * T.boost 0 α := by
  set t : ℝ := √|w| with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = |w| := Real.sq_sqrt (abs_nonneg w)
  have ht1 : t ≤ 1 / 2 := by nlinarith
  obtain ⟨ε, hε, hwε⟩ : ∃ ε : ℝ, |ε| = 1 ∧ w = ε * t ^ 2 := by
    rcases le_total 0 w with h | h
    · exact ⟨1, by simp, by rw [ht2, abs_of_nonneg h]; ring⟩
    · exact ⟨-1, by simp, by rw [ht2, abs_of_nonpos h]; ring⟩
  have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε]; norm_num
  set c : ℝ := √(1 - t ^ 2) with hc
  have hc2 : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hc1 : 4 / 5 ≤ c := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  set α := Real.arsinh t with hα
  set β := Real.arsinh (ε * t / c) with hβ
  have hsa : Real.sinh α = t := Real.sinh_arsinh _
  have hsb : Real.sinh β = ε * t / c := Real.sinh_arsinh _
  have hca : Real.cosh α ≤ 6 / 5 := by
    rw [hα, Real.cosh_arsinh]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have hcb : Real.cosh β = 1 / c := by
    rw [hβ, Real.cosh_arsinh]
    have e1 : 1 + (ε * t / c) ^ 2 = (1 / c) ^ 2 := by
      rw [div_pow, mul_pow, hε2]
      field_simp
      linarith
    rw [e1, Real.sqrt_sq (by positivity)]
  have htan : Real.sinh α * Real.tanh β = w := by
    rw [Real.tanh_eq_sinh_div_cosh, hsa, hsb, hcb, hwε]
    field_simp
  have hbsb : |Real.sinh β| ≤ 5 / 4 * t := by
    rw [hsb, abs_div, abs_mul, hε, one_mul, abs_of_nonneg ht0, abs_of_pos hc0, div_le_iff₀ hc0]
    nlinarith
  refine ⟨α, β, -Real.arsinh (Real.sinh α / √(1 + (Real.sinh β * Real.cosh α) ^ 2)), -Real.arsinh (Real.sinh β * Real.cosh α), ?_, ?_, ?_, ?_, oRo_eq htan⟩
  · refine (abs_arsinh_le t).trans ?_
    rw [abs_of_nonneg ht0]; linarith
  · refine (abs_arsinh_le _).trans ?_
    rw [← hsb]; linarith
  · rw [abs_neg]
    refine (abs_arsinh_le _).trans ?_
    have h1 : 1 ≤ √(1 + (Real.sinh β * Real.cosh α) ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (Real.sinh β * Real.cosh α)])
    rw [hsa, abs_div, abs_of_nonneg ht0, abs_of_pos (by linarith)]
    exact (div_le_self ht0 h1).trans (by linarith)
  · rw [abs_neg]
    refine (abs_arsinh_le _).trans ?_
    rw [abs_mul, abs_of_pos (Real.cosh_pos α)]
    calc |Real.sinh β| * Real.cosh α ≤ (5 / 4 * t) * (6 / 5) := by gcongr
      _ ≤ 2 * t := by linarith

/-- The solution of a linear equation is the exponential. -/
theorem exp_of_deriv {f : ℝ → Af} {Y : Af} (hd : ∀ t, HasDerivAt f (f t * Y) t) (h0 : f 0 = 1) (t : ℝ) : f t = NormedSpace.exp (t • Y) := by
  let _ : NormedAlgebra ℚ Af := NormedAlgebra.restrictScalars ℚ ℝ Af
  have a1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • Y)) (-(Y * NormedSpace.exp ((-t) • Y))) t := fun t => by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h
    exact h
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f t * NormedSpace.exp ((-t) • Y)) 0 t := fun t => by
    have key : ∀ a b c : Af, a * b * c + a * (-(b * c)) = 0 := fun a b c => ContinuousLinearMap.ext fun z => by
      change a (b (c z)) + a (-(b (c z))) = 0
      rw [map_neg, add_neg_cancel]
    exact ((hd t).mul (a1 t)).congr_deriv (key _ _ _)
  have h1 := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) t 0
  rw [h0, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one] at h1
  have h2 : NormedSpace.exp ((-t) • Y) * NormedSpace.exp (t • Y) = 1 := by
    have h := NormedSpace.exp_add_of_commute (x := (-t) • Y) (y := t • Y) (((Commute.refl Y).smul_left _).smul_right _)
    rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero] at h
    exact h.symm
  calc f t = f t * (NormedSpace.exp ((-t) • Y) * NormedSpace.exp (t • Y)) := by rw [h2, mul_one]
    _ = NormedSpace.exp (t • Y) := by rw [← mul_assoc, h1, one_mul]

theorem trA_genA (a : Vec3) (v : V₁) : trA a * genA v = genA v := by
  refine ContinuousLinearMap.ext fun z => ?_
  change trA a (genA v z) = _
  ext <;> simp [trA_apply, genA_apply]

theorem exA_tr {v : V₁} (h3 : v 3 = 0) (h4 : v 4 = 0) : exA v = trA (-(v 1), -(v 2), v 0) := by
  have e1 : (fun t : ℝ => trA (t • ((-(v 1), -(v 2), v 0) : Vec3))) = fun t : ℝ => 1 + t • genA v := by
    funext t
    refine ContinuousLinearMap.ext fun z => ?_
    change _ = z + t • genA v z
    ext <;> simp [trA_apply, genA_apply, h3, h4] <;> ring
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => trA (t • ((-(v 1), -(v 2), v 0) : Vec3))) (trA (t • ((-(v 1), -(v 2), v 0) : Vec3)) * genA v) t := fun t => by
    rw [trA_genA, e1]
    simpa using ((hasDerivAt_id t).smul_const (genA v)).const_add 1
  have := exp_of_deriv hd (by rw [zero_smul, trA_zero]) 1
  rw [one_smul, one_smul] at this
  exact this.symm

/-- The motions without boosts are the translations. -/
theorem rep₁_tr (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) {v : V₁} (h3 : v 3 = 0) (h4 : v 4 = 0) : (rep₁ T z L hL).G v = T.U (-(v 1), -(v 2), v 0) := by
  change ope T (cj z L (exA (L⁻¹ • v))) = _
  have h1 : exA (L⁻¹ • v) = trA (L⁻¹ • (-(v 1), -(v 2), v 0)) := by
    rw [exA_tr (by simp [h3]) (by simp [h4])]
    congr 1
    ext <;> simp
  have h9 : cj z L (exA (L⁻¹ • v)) = trA (-(v 1), -(v 2), v 0) := by
    rw [h1, cj, di_tr, smul_inv_smul₀ hL, mul_assoc (trA _) (diA L), diA_mul' hL, mul_one, trA_add, trA_add]
    congr 1; abel
  rw [h9]
  exact (Rel.tr _).eq

end IsingCompleteness.Quant
