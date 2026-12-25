-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantChart
public import IsingCompleteness.Calculus.QuantNegl

/-!
# The Poincaré group as a local group, with exponentials of the generators as motions

`genA v` is the generator `i (v₀ H + v₁ P₁ + v₂ P₂ + v₃ K₁ + v₄ K₂)` as a matrix, and `exp (genA v)` is the motion with the parameter `v`. The exponential of the sum, and not an ordered product, is used here, because only then
the evolution in time and the change of the base point act on the parameters by linear maps without an error.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter
open scoped ContDiff Topology

/-- The parameters of the motions of one factor: they are dual to energy, momentum and position. -/
abbrev V₁ : Type := Fin 5 → ℝ

/-- The generators as matrices. -/
noncomputable def genA : V₁ →L[ℝ] Af := LinearMap.toContinuousLinearMap
  { toFun := fun v => LinearMap.toContinuousLinearMap
      { toFun := fun z => ((v 3 * z.1.2.2 - z.2 * v 1, v 4 * z.1.2.2 - z.2 * v 2, v 3 * z.1.1 + v 4 * z.1.2.1 + z.2 * v 0), 0)
        map_add' := fun z z' => by ext <;> simp <;> ring
        map_smul' := fun c z => by ext <;> simp <;> ring }
    map_add' := fun v v' => by
      refine ContinuousLinearMap.ext fun z => ?_
      ext <;> simp <;> ring
    map_smul' := fun c v => by
      refine ContinuousLinearMap.ext fun z => ?_
      ext <;> simp <;> ring }

theorem genA_apply (v : V₁) (z : Q4) :
    genA v z = ((v 3 * z.1.2.2 - z.2 * v 1, v 4 * z.1.2.2 - z.2 * v 2, v 3 * z.1.1 + v 4 * z.1.2.1 + z.2 * v 0), 0) := rfl

/-- The motion with the parameter `v`. -/
noncomputable def exA (v : V₁) : Af := NormedSpace.exp (genA v)

theorem contDiff_exp : ContDiff ℝ ∞ (NormedSpace.exp : Af → Af) := contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem contDiff_exA : ContDiff ℝ ∞ exA := contDiff_exp.comp genA.contDiff

theorem exA_zero : exA 0 = 1 := by rw [exA, map_zero, NormedSpace.exp_zero]

theorem exA_nsmul (n : ℕ) (v : V₁) : exA (n • v) = exA v ^ n := by
  let _ : NormedAlgebra ℚ Af := NormedAlgebra.restrictScalars ℚ ℝ Af
  rw [exA, map_nsmul, NormedSpace.exp_nsmul, exA]

theorem exA_neg (v : V₁) : exA (-v) * exA v = 1 := by
  let _ : NormedAlgebra ℚ Af := NormedAlgebra.restrictScalars ℚ ℝ Af
  have h := NormedSpace.exp_add_of_commute (x := -genA v) (y := genA v) (Commute.refl (genA v)).neg_left
  rw [neg_add_cancel, NormedSpace.exp_zero] at h
  rw [exA, exA, map_neg]
  exact h.symm

theorem hasDerivAt_exp_apply (Y : Af) (z : Q4) (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y) z) (Y (NormedSpace.exp (t • Y) z)) t := by
  have h1 := hasDerivAt_exp_smul_const' Y t
  have h2 := ((ContinuousLinearMap.apply ℝ Q4 z).hasFDerivAt (x := NormedSpace.exp (t • Y))).comp_hasDerivAt t h1
  exact h2

/-- A function along the flow of a matrix whose derivative vanishes is constant. -/
theorem flow_const {φ : ℝ → ℝ} (h : ∀ t, HasDerivAt φ 0 t) : φ 1 = φ 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0

theorem lor_exA (v : V₁) : Lor (exA v) := by
  have haff : ∀ (z : Q4) (t : ℝ), HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • genA v) z).2) 0 t := fun z t => by
    exact (ContinuousLinearMap.snd ℝ Vec3 ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_apply (genA v) z t)
  have h0 : ∀ z : Q4, NormedSpace.exp ((0 : ℝ) • genA v) z = z := fun z => by rw [zero_smul, NormedSpace.exp_zero]; rfl
  have h1 : ∀ z : Q4, NormedSpace.exp ((1 : ℝ) • genA v) z = exA v z := fun z => by rw [one_smul]; rfl
  refine ⟨fun z => ?_, fun x => ?_⟩
  · have := flow_const (haff z)
    simp only [h0, h1] at this
    exact this
  · set φ : ℝ → Q4 := fun t => NormedSpace.exp (t • genA v) (x, 0) with hφ
    have hφ2 : ∀ t, (φ t).2 = 0 := fun t => by
      have := is_const_of_deriv_eq_zero (fun t => (haff (x, 0) t).differentiableAt) (fun t => (haff (x, 0) t).deriv) t 0
      simp only [h0] at this
      exact this
    have hd : ∀ t, HasDerivAt φ (genA v (φ t)) t := fun t => hasDerivAt_exp_apply (genA v) (x, 0) t
    have d0 : ∀ t, HasDerivAt (fun t => (φ t).1) (genA v (φ t)).1 t := fun t => (ContinuousLinearMap.fst ℝ Vec3 ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    have d1 : ∀ t, HasDerivAt (fun t => (φ t).1.1) (genA v (φ t)).1.1 t := fun t => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (d0 t)
    have d23 : ∀ t, HasDerivAt (fun t => (φ t).1.2) (genA v (φ t)).1.2 t := fun t => (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (d0 t)
    have d2 : ∀ t, HasDerivAt (fun t => (φ t).1.2.1) (genA v (φ t)).1.2.1 t := fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d23 t)
    have d3 : ∀ t, HasDerivAt (fun t => (φ t).1.2.2) (genA v (φ t)).1.2.2 t := fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d23 t)
    have hm : ∀ t, HasDerivAt (fun t => mink (φ t).1 (φ t).1) 0 t := fun t => by
      have := (((d3 t).mul (d3 t)).sub ((d1 t).mul (d1 t))).sub ((d2 t).mul (d2 t))
      refine this.congr_deriv ?_
      simp only [genA_apply, hφ2 t]
      ring
    have := flow_const hm
    simp only [hφ, h0, h1] at this
    exact this

/-- The product of the four inverse factors. -/
noncomputable def cI (ξ : E₁) : Af := roA (-ξ.2.2.2) * (boA 1 (-ξ.2.2.1) * (boA 0 (-ξ.2.1) * trA (-ξ.1)))

theorem roA_neg (w : ℝ) : roA (-w) * roA w = 1 := by
  refine ContinuousLinearMap.ext fun z => ?_
  change roA (-w) (roA w z) = z
  have h1 : ((√(1 + w ^ 2))⁻¹) ^ 2 * (1 + w ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  simp only [roA_apply, neg_sq]
  ext
  · simp only; linear_combination z.1.1 * h1
  · simp only; linear_combination z.1.2.1 * h1
  · rfl
  · rfl

theorem trA_neg (a : Vec3) : trA (-a) * trA a = 1 := by rw [trA_add, neg_add_cancel, trA_zero]

theorem cI_cA (ξ : E₁) : cI ξ * cA ξ = 1 := by
  rw [cI, cA]
  calc roA (-ξ.2.2.2) * (boA 1 (-ξ.2.2.1) * (boA 0 (-ξ.2.1) * trA (-ξ.1))) * (trA ξ.1 * (boA 0 ξ.2.1 * (boA 1 ξ.2.2.1 * roA ξ.2.2.2)))
      = roA (-ξ.2.2.2) * (boA 1 (-ξ.2.2.1) * (boA 0 (-ξ.2.1) * (trA (-ξ.1) * trA ξ.1) * boA 0 ξ.2.1) * boA 1 ξ.2.2.1) * roA ξ.2.2.2 := by simp only [mul_assoc]
    _ = 1 := by rw [trA_neg, mul_one, boA_neg, mul_one, boA_neg, mul_one, roA_neg]

theorem cA_cI (ξ : E₁) : cA ξ * cI ξ = 1 := by
  have h1 : ∀ w, roA w * roA (-w) = 1 := fun w => by simpa using roA_neg (-w)
  have h2 : trA ξ.1 * trA (-ξ.1) = 1 := by simpa using trA_neg (-ξ.1)
  rw [cI, cA]
  calc trA ξ.1 * (boA 0 ξ.2.1 * (boA 1 ξ.2.2.1 * roA ξ.2.2.2)) * (roA (-ξ.2.2.2) * (boA 1 (-ξ.2.2.1) * (boA 0 (-ξ.2.1) * trA (-ξ.1))))
      = trA ξ.1 * (boA 0 ξ.2.1 * (boA 1 ξ.2.2.1 * (roA ξ.2.2.2 * roA (-ξ.2.2.2)) * boA 1 (-ξ.2.2.1)) * boA 0 (-ξ.2.1)) * trA (-ξ.1) := by simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_one, boA_neg', mul_one, boA_neg', mul_one, h2]

theorem lor_cI (ξ : E₁) : Lor (cI ξ) := (Lor.ro _).mul ((Lor.bo 1 _).mul ((Lor.bo 0 _).mul (Lor.tr _)))

theorem contDiff_cI : ContDiff ℝ ∞ cI := by
  have h1 : ContDiff ℝ ∞ fun ξ : E₁ => trA (-ξ.1) := contDiff_trA.comp contDiff_fst.neg
  have h2 : ContDiff ℝ ∞ fun ξ : E₁ => boA 0 (-ξ.2.1) := (contDiff_boA 0).comp (contDiff_fst.comp contDiff_snd).neg
  have h3 : ContDiff ℝ ∞ fun ξ : E₁ => boA 1 (-ξ.2.2.1) := (contDiff_boA 1).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).neg
  have h4 : ContDiff ℝ ∞ fun ξ : E₁ => roA (-ξ.2.2.2) := contDiff_roA.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).neg
  exact h4.mul (h3.mul (h2.mul h1))

theorem cI_zero : cI 0 = 1 := by simp [cI, trA_zero, boA_zero, roA_zero]

/-- A ball where all products that occur are near the identity. -/
theorem exists_near : ∃ r : ℝ, 0 < r ∧ (∀ p ∈ ball (0 : E₁ × E₁) r, Near (cA p.1 * cA p.2)) ∧ (∀ p ∈ ball (0 : E₁ × E₁) r, Near (cI p.1 * cA p.2)) ∧ (∀ ξ ∈ ball (0 : E₁) r, Near (cI ξ)) ∧
    ∀ v ∈ ball (0 : V₁) r, Near (exA v) := by
  have key : ∀ {F : Type} [NormedAddCommGroup F] (f : F → Af), Continuous f → f 0 = 1 → ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : F) r, Near (f x) := fun f hf h0 => by
    have : ∀ᶠ x in 𝓝 0, Near (f x) := (hf.tendsto 0).eventually_mem (isOpen_near.mem_nhds (by rw [h0]; exact near_one))
    exact Metric.eventually_nhds_iff_ball.1 this
  have hA := contDiff_cA.continuous
  have hI := contDiff_cI.continuous
  obtain ⟨r₁, h1, k1⟩ := key (fun p : E₁ × E₁ => cA p.1 * cA p.2) ((hA.comp continuous_fst).mul (hA.comp continuous_snd)) (by simp [cA_zero])
  obtain ⟨r₂, h2, k2⟩ := key (fun p : E₁ × E₁ => cI p.1 * cA p.2) ((hI.comp continuous_fst).mul (hA.comp continuous_snd)) (by simp [cA_zero, cI_zero])
  obtain ⟨r₃, h3, k3⟩ := key cI hI cI_zero
  obtain ⟨r₄, h4, k4⟩ := key exA contDiff_exA.continuous exA_zero
  refine ⟨min (min r₁ r₂) (min r₃ r₄), by simp [h1, h2, h3, h4], fun p hp => k1 p ?_, fun p hp => k2 p ?_, fun p hp => k3 p ?_, fun p hp => k4 p ?_⟩
  all_goals
    refine ball_subset_ball ?_ hp
    simp

/-- **The Poincaré group as a local group**, for one factor. -/
noncomputable def poincare : LocGroup E₁ V₁ where
  mul p := chA (cA p.1 * cA p.2)
  inv ξ := chA (cI ξ)
  ex v := chA (exA v)
  r := exists_near.choose
  r_pos := exists_near.choose_spec.1
  mul_smooth := contDiffOn_chA.comp ((contDiff_cA.comp contDiff_fst).mul (contDiff_cA.comp contDiff_snd)).contDiffOn exists_near.choose_spec.2.1
  inv_smooth := contDiffOn_chA.comp contDiff_cI.contDiffOn exists_near.choose_spec.2.2.2.1
  ex_smooth := contDiffOn_chA.comp contDiff_exA.contDiffOn exists_near.choose_spec.2.2.2.2
  mul_zero x _ := by simp only [cA_zero, mul_one, chA_cA]
  zero_mul x _ := by simp only [cA_zero, one_mul, chA_cA]
  inv_zero := by rw [cI_zero, chA_one]
  ex_zero := by rw [exA_zero, chA_one]
  inv_mul x hx y hy := by
    have h1 := exists_near.choose_spec.2.1 (x, y) (LocGroup.pair_mem hx hy)
    have h2 := exists_near.choose_spec.2.2.2.1 x hx
    change chA (cA (chA (cI x)) * cA (chA (cA x * cA y))) = y
    rw [cA_chA (lor_cI x) h2, cA_chA ((lor_cA x).mul (lor_cA y)) h1, ← mul_assoc, cI_cA, one_mul, chA_cA]
  mul_inv x hx y hy := by
    have h1 := exists_near.choose_spec.2.2.1 (x, y) (LocGroup.pair_mem hx hy)
    have h2 := exists_near.choose_spec.2.2.2.1 x hx
    change chA (cA x * cA (chA (cA (chA (cI x)) * cA y))) = y
    rw [cA_chA (lor_cI x) h2, cA_chA ((lor_cI x).mul (lor_cA y)) h1, ← mul_assoc, cA_cI, one_mul, chA_cA]

theorem near_mul {ξ ζ : E₁} (hξ : ξ ∈ ball (0 : E₁) poincare.r) (hζ : ζ ∈ ball (0 : E₁) poincare.r) : cA (poincare.mul (ξ, ζ)) = cA ξ * cA ζ :=
  cA_chA ((lor_cA ξ).mul (lor_cA ζ)) (exists_near.choose_spec.2.1 (ξ, ζ) (LocGroup.pair_mem hξ hζ))

theorem near_ex {v : V₁} (hv : v ∈ ball (0 : V₁) poincare.r) : cA (poincare.ex v) = exA v := cA_chA (lor_exA v) (exists_near.choose_spec.2.2.2.2 v hv)

/-- The product of local groups over a finite set of factors. The parameters of all factors are given by a linear map from one space. -/
noncomputable def LocGroup.pi {ι E V V' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (𝔾 : LocGroup E V) (π : V' →L[ℝ] (ι → V)) (hπ : ∀ v i, ‖π v i‖ ≤ ‖v‖) : LocGroup (ι → E) V' where
  mul p := fun i => 𝔾.mul (p.1 i, p.2 i)
  inv ξ := fun i => 𝔾.inv (ξ i)
  ex v := fun i => 𝔾.ex (π v i)
  r := 𝔾.r
  r_pos := 𝔾.r_pos
  mul_smooth := contDiffOn_pi.2 fun i => 𝔾.mul_smooth.comp (by fun_prop) fun p hp => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
    exact pair_mem (mem_ball_zero_iff.2 ((norm_le_pi_norm p.1 i).trans_lt hp.1)) (mem_ball_zero_iff.2 ((norm_le_pi_norm p.2 i).trans_lt hp.2))
  inv_smooth := contDiffOn_pi.2 fun i => 𝔾.inv_smooth.comp (by fun_prop) fun p hp => by
    rw [mem_ball_zero_iff] at hp ⊢; exact (norm_le_pi_norm p i).trans_lt hp
  ex_smooth := contDiffOn_pi.2 fun i => 𝔾.ex_smooth.comp (by fun_prop) fun p hp => by
    rw [mem_ball_zero_iff] at hp ⊢; exact (hπ p i).trans_lt hp
  mul_zero x hx := funext fun i => 𝔾.mul_zero _ (mem_ball_zero_iff.2 ((norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx)))
  zero_mul x hx := funext fun i => 𝔾.zero_mul _ (mem_ball_zero_iff.2 ((norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx)))
  inv_zero := funext fun _ => 𝔾.inv_zero
  ex_zero := funext fun i => by simp [𝔾.ex_zero]
  inv_mul x hx y hy := funext fun i => 𝔾.inv_mul _ (mem_ball_zero_iff.2 ((norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx))) _
    (mem_ball_zero_iff.2 ((norm_le_pi_norm y i).trans_lt (mem_ball_zero_iff.1 hy)))
  mul_inv x hx y hy := funext fun i => 𝔾.mul_inv _ (mem_ball_zero_iff.2 ((norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx))) _
    (mem_ball_zero_iff.2 ((norm_le_pi_norm y i).trans_lt (mem_ball_zero_iff.1 hy)))

end IsingCompleteness.Quant
