-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.SpanTauber

/-!
# Fourier inversion with the Minkowski pairing and its constant
-/

@[expose] public section

namespace IsingCompleteness.Rec
open scoped BigOperators SchwartzMap ContDiff FourierTransform InnerProductSpace
open MeasureTheory Filter Topology Span

variable {n : ℕ}

/-- The Gaussian of the comparison. -/
noncomputable def gau (t : ℝ) : ℂ := ((Real.exp (-1 * t ^ 2) : ℝ) : ℂ)

lemma integral_gau_ne : ∫ t, gau t ≠ 0 := by
  unfold gau
  rw [integral_complex_ofReal, integral_gaussian, Complex.ofReal_ne_zero, div_one]
  exact (Real.sqrt_pos.mpr Real.pi_pos).ne'

lemma integral_gau_mul (a : ℝ) : ∫ t, gau (a * t) = ((|a|⁻¹ : ℝ) : ℂ) * ∫ t, gau t := by
  rw [Measure.integral_comp_mul_left gau a, abs_inv, Complex.real_smul]

/-- **Lebesgue measures in coordinates with weights.** -/
lemma integral_coor (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (F : EE n → ℂ) :
    ∫ k, F k = (((|a| ^ 2 * |b|) ^ n : ℝ) : ℂ) * ∫ w, F (coor n a b ha hb w) := by
  obtain ⟨c, -, h1, -⟩ := exists_haar (coor n a b ha hb)
  suffices h : c = (|a| ^ 2 * |b|) ^ n by rw [h1 F, h]
  set J := ∫ t, gau t
  have hJ : J ≠ 0 := integral_gau_ne
  let T : EE n → ℂ := fun k => ∏ i, (gau (k i).1 * (gau (k i).2.1 * gau (k i).2.2))
  let wt : Fin 3 → ℝ := ![a, a, b]
  have hT1 : ∫ k, T k = (J * (J * J)) ^ n := by
    have h2 := integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (fun (_ : Fin n) (x : Vec3) => gau x.1 * (gau x.2.1 * gau x.2.2))
    have h3 : ∫ x : Vec3, gau x.1 * (gau x.2.1 * gau x.2.2) = J * (J * J) := by
      have h4 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ))) gau fun y : ℝ × ℝ => gau y.1 * gau y.2
      have h5 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) gau gau
      exact h4.trans (congrArg (J * ·) h5)
    refine h2.trans ?_
    rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hT2 : ∫ w, T (coor n a b ha hb w) = (((|a|⁻¹ : ℝ) : ℂ) * J * ((((|a|⁻¹ : ℝ) : ℂ) * J) * (((|b|⁻¹ : ℝ) : ℂ) * J))) ^ n := by
    have h2 : ∀ w : WW n, T (coor n a b ha hb w) = ∏ q : Fin n × Fin 3, gau (wt q.2 * w.ofLp q) := by
      intro w
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [coor_apply, Fin.prod_univ_three]
      simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [mul_assoc]
    simp only [h2]
    have h3 := (PiLp.volume_preserving_ofLp (Fin n × Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n × Fin 3 → ℝ)).symm.measurableEmbedding
      fun u : Fin n × Fin 3 → ℝ => ∏ q : Fin n × Fin 3, gau (wt q.2 * u q)
    refine h3.trans ?_
    rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) fun (q : Fin n × Fin 3) (t : ℝ) => gau (wt q.2 * t), Fintype.prod_prod_type]
    simp only [integral_gau_mul, Fin.prod_univ_three, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [mul_assoc]
  have h2 := h1 T
  rw [hT1, hT2] at h2
  have hJ3 : (J * (J * J)) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero hJ (mul_ne_zero hJ hJ))
  have h3 : ((((|a| ^ 2 * |b|)⁻¹) ^ n : ℝ) : ℂ) * (J * (J * J)) ^ n =
      (((|a|⁻¹ : ℝ) : ℂ) * J * ((((|a|⁻¹ : ℝ) : ℂ) * J) * (((|b|⁻¹ : ℝ) : ℂ) * J))) ^ n := by
    rw [Complex.ofReal_pow, ← mul_pow]
    congr 1
    rw [mul_inv, sq, mul_inv]
    push_cast
    ring
  rw [← h3] at h2
  have h4 : (1 : ℂ) = (c : ℂ) * ((((|a| ^ 2 * |b|)⁻¹) ^ n : ℝ) : ℂ) := by
    refine mul_right_cancel₀ hJ3 ?_
    rw [one_mul, mul_assoc]
    exact h2
  have h5 : (1 : ℝ) = c * ((|a| ^ 2 * |b|)⁻¹) ^ n := by exact_mod_cast h4
  have h6 : 0 < |a| ^ 2 * |b| := mul_pos (pow_pos (abs_pos.mpr ha) 2) (abs_pos.mpr hb)
  rw [inv_pow] at h5
  field_simp at h5
  exact h5.symm

/-- The transform with the opposite sign. -/
noncomputable def Tr (g : EE n → ℂ) (k : EE n) : ℂ := ∫ x, g x * Complex.exp (Complex.I * (pr k x : ℂ))

/-- **Fourier inversion.** Every Schwartz function `M` is, up to `(2 π)^{3n}`, the transform of its inverse transform. -/
theorem exists_inverse (M : 𝓢(EE n, ℂ)) : ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, M k * ch k x) ∧
    ∀ k, Tr g k = (2 * Real.pi : ℂ) ^ (3 * n) * M k := by
  let m : 𝓢(WW n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (moC n) M
  let G₀ : 𝓢(WW n, ℂ) := ((2 * Real.pi : ℂ) ^ (3 * n)) • 𝓕 m
  let g : 𝓢(EE n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ptC n).symm G₀
  have hC : (((|-(2 * Real.pi)| ^ 2 * |2 * Real.pi|) ^ n : ℝ) : ℂ) = (2 * Real.pi : ℂ) ^ (3 * n) := by
    rw [abs_neg, abs_of_pos Real.two_pi_pos, ← pow_succ, ← pow_mul]
    push_cast
    rfl
  have hg : ∀ v, g (ptC n v) = (2 * Real.pi : ℂ) ^ (3 * n) * 𝓕 m v := by
    intro v
    change G₀ ((ptC n).symm (ptC n v)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  refine ⟨g, fun x => ?_, fun k => ?_⟩
  · obtain ⟨v, rfl⟩ := (ptC n).surjective x
    rw [hg, integral_coor (-(2 * Real.pi)) (2 * Real.pi) (by simp [Real.pi_ne_zero]) (by simp [Real.pi_ne_zero]) fun k => M k * ch k (ptC n v), hC,
      SchwartzMap.fourier_coe, Real.fourier_eq']
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change _ = M (moC n w) * ch (moC n w) (ptC n v)
    simp only [ch, pr_coor, smul_eq_mul]
    refine (mul_comm _ _).trans (congrArg₂ (· * ·) rfl (congrArg Complex.exp ?_))
    push_cast
    ring
  · obtain ⟨w, rfl⟩ := (moC n).surjective k
    have h1 := integral_coor (n := n) 1 1 one_ne_zero one_ne_zero fun x => g x * Complex.exp (Complex.I * (pr (moC n w) x : ℂ))
    rw [Tr, h1]
    have h2 : 𝓕⁻ (𝓕 m) w = m w := by simp
    have h3 : M (moC n w) = 𝓕⁻ (𝓕 m) w := h2.symm
    rw [h3, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp only [abs_one, one_pow, mul_one, Complex.ofReal_one, one_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change g (ptC n v) * Complex.exp (Complex.I * (pr (moC n w) (ptC n v) : ℂ)) = _
    simp only [hg, pr_coor, smul_eq_mul]
    rw [mul_assoc, mul_comm (𝓕 m v)]
    congr 3
    rw [real_inner_comm]
    push_cast
    ring

end IsingCompleteness.Rec
