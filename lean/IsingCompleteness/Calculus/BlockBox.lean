-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockBessel
public import IsingCompleteness.Calculus.BlockFam
public import IsingCompleteness.Calculus.BlockLift
public import IsingCompleteness.Calculus.BlockChi

/-!
# Positivity and norms

The average of a density over a box of motions, `V⁻¹ ∫∫ χ(a) χ(a') G(-a') F̂(a - a') G(a) da da'`, is positive for positive matrices of functions, and it has the norm of the matrix. On a vector on which the motions commute up to a small error it is close to the operator.
This replaces the square root of the function in Lemma 5.8 (iii) of the paper.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section main
variable {H W W' : Type} {n : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {R lam A : ℝ} {K : ℕ → ℝ}
  {F : W → W' → (Fin n → Pt) → ℂ} {U : W → Mots (Fin n) H} {U' : W' → Mots (Fin n) H}

/-- The motions of a vector in the box. -/
noncomputable def cutM {ν : Type} [Fintype ν] (r : ℝ) (V : Mots ν H) (x : H) (a : ν → Par) : H := chi r a • V.G a x

theorem cutM_integrable {ν : Type} [Fintype ν] (r : ℝ) (V : Mots ν H) (x : H) : Integrable (cutM r V x) := by
  refine ((chi_integrable r).mul_const ‖x‖).mono' ((chi_measurable r).aestronglyMeasurable.smul (V.cont x).aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
  unfold cutM
  rw [norm_smul, V.norm, Real.norm_of_nonneg (chi_nonneg _ _)]

theorem cutM_sq {ν : Type} [Fintype ν] (r : ℝ) (V : Mots ν H) (x : H) : (Integrable fun a => ‖cutM r V x a‖ ^ 2) ∧ ∫ a, ‖cutM r V x a‖ ^ 2 = vbox ν r * ‖x‖ ^ 2 := by
  have h1 : (fun a => ‖cutM r V x a‖ ^ 2) = fun a => chi r a * ‖x‖ ^ 2 := by
    funext a
    unfold cutM
    rw [norm_smul, V.norm, Real.norm_of_nonneg (chi_nonneg _ _), mul_pow, chi_sq]
  rw [h1]
  exact ⟨(chi_integrable r).mul_const _, by rw [integral_mul_const, chi_integral]⟩

/-- The average over the box. -/
noncomputable def boxForm (r : ℝ) (U : W → Mots (Fin n) H) (U' : W' → Mots (Fin n) H) (F : W → W' → (Fin n → Pt) → ℂ) (y : Sq W' H) (v : Sq W H) : ℂ :=
  ((vbox (Fin n) r)⁻¹ : ℂ) * ∫ p : (Fin n → Par) × (Fin n → Par), ((chi r p.1 * chi r p.2 : ℝ) : ℂ) * ⟪motS U' p.2 y, hatS H F (p.1 - p.2) (motS U p.1 v)⟫_ℂ ∂(volume.prod volume)

/-- For finitely many components the average is an integral over the configurations. -/
theorem IsMat.boxForm_eq (h : IsMat R K lam A z z' F) (r : ℝ) (X : Finset W) (X' : Finset W') (y : Sq W' H) (v : Sq W H) (hv : ∀ w ∉ X, v w = 0) (hy : ∀ w ∉ X', y w = 0) :
    boxForm r U U' F y v = ((vbox (Fin n) r)⁻¹ : ℂ) * ((cF (Fin n) : ℂ) * ∫ l, ∑ w ∈ X, ∑ w' ∈ X', F w w' l * ⟪trF (cutM r (U' w') (y w')) l, trF (cutM r (U w) (v w)) l⟫_ℂ) := by
  have hff := fun w w' => form_fubini (h.integrable w w') (cutM_integrable r (U w) (v w)) (cutM_integrable r (U' w') (y w'))
  have hi : ∀ w w', Integrable fun l => F w w' l * ⟪trF (cutM r (U' w') (y w')) l, trF (cutM r (U w) (v w)) l⟫_ℂ := fun w w' => by
    refine ((h.integrable w w').norm.mul_const ((∫ a, ‖cutM r (U' w') (y w') a‖) * ∫ a, ‖cutM r (U w) (v w) a‖)).mono' ?_ (Eventually.of_forall fun l => ?_)
    · exact (h.integrable w w').aestronglyMeasurable.mul
        (Continuous.inner (𝕜 := ℂ) (trF_continuous (cutM_integrable r (U' w') (y w'))) (trF_continuous (cutM_integrable r (U w) (v w)))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul (trF_norm_le l) (trF_norm_le l) (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))) (norm_nonneg _)
  unfold boxForm
  congr 1
  rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun w' _ => hi w w', Finset.mul_sum]
  simp only [integral_finsetSum _ fun w' _ => hi _ w', Finset.mul_sum, (hff _ _).2]
  simp only [← integral_finsetSum _ fun w' _ => (hff _ w').1]
  rw [← integral_finsetSum _ fun w _ => integrable_finsetSum _ fun w' _ => (hff w w').1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  have e1 : ⟪motS U' p.2 y, hatS H F (p.1 - p.2) (motS U p.1 v)⟫_ℂ = ∑ w' ∈ X', ∑ w ∈ X, hatF (F w w') (p.1 - p.2) * ⟪(U' w').G p.2 (y w'), (U w).G p.1 (v w)⟫_ℂ := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := X') fun w' hw' => by rw [motS_apply, hy w' hw', map_zero, inner_zero_left]]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [(h.hatS_spec _ _ w').2, tsum_eq_sum (s := X) fun w hw => by rw [motS_apply, hv w hw, map_zero, smul_zero], inner_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [inner_smul_right, motS_apply, motS_apply]
  rw [e1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  unfold cutM
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast; ring

/-- The norm of the average. -/
theorem IsMat.boxForm_le (h : IsMat R K lam A z z' F) {r : ℝ} (hr : 0 < r) (X : Finset W) (X' : Finset W') (y : Sq W' H) (v : Sq W H) (hv : ∀ w ∉ X, v w = 0) (hy : ∀ w ∉ X', y w = 0) {s : ℝ}
    (hs : 0 ≤ s) (hF : ∀ l (a : W → ℂ), ∑ w' ∈ X', ‖∑ w ∈ X, F w w' l * a w‖ ^ 2 ≤ s ^ 2 * ∑ w ∈ X, ‖a w‖ ^ 2) : ‖boxForm r U U' F y v‖ ≤ s / 2 * (‖y‖ ^ 2 + ‖v‖ ^ 2) := by
  have hV := vbox_pos (ν := Fin n) hr
  have hc := (cF_pos (ν := Fin n)).le
  have hcy := fun w' => trF_continuous (cutM_integrable r (U' w') (y w'))
  have hcv := fun w => trF_continuous (cutM_integrable r (U w) (v w))
  have hby := fun w' => bessel (cutM_integrable r (U' w') (y w')) (cutM_sq r (U' w') (y w')).1 R
  have hbv := fun w => bessel (cutM_integrable r (U w) (v w)) (cutM_sq r (U w) (v w)).1 R
  simp only [(cutM_sq r _ _).2] at hby hbv
  set B := Metric.closedBall (0 : Fin n → Pt) R with hB
  have hiy : ∀ w', IntegrableOn (fun l => ‖trF (cutM r (U' w') (y w')) l‖ ^ 2) B := fun w' => ((hcy w').norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hiv : ∀ w, IntegrableOn (fun l => ‖trF (cutM r (U w) (v w)) l‖ ^ 2) B := fun w => ((hcv w).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hiy' := integrable_finsetSum X' fun w' _ => hiy w'
  have hiv' := integrable_finsetSum X fun w _ => hiv w
  have h1 : ‖∫ l, ∑ w ∈ X, ∑ w' ∈ X', F w w' l * ⟪trF (cutM r (U' w') (y w')) l, trF (cutM r (U w) (v w)) l⟫_ℂ‖ ≤
      ∫ l in B, s / 2 * (∑ w' ∈ X', ‖trF (cutM r (U' w') (y w')) l‖ ^ 2 + ∑ w ∈ X, ‖trF (cutM r (U w) (v w)) l‖ ^ 2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun l hl => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ => by
      have : F w w' l = 0 := by
        by_contra h0
        exact hl (by simpa [hB] using h.supp w w' l h0)
      rw [this, zero_mul]]
    refine norm_integral_le_of_norm_le ((hiy'.add hiv').const_mul (s / 2)) (Eventually.of_forall fun l => ?_)
    exact lift_form (fun w w' => F w w' l) X X' s hs (hF l) _ _
  have hsum : ∀ {J : Type} (Y : Finset J) (x : Sq J H), ∑ j ∈ Y, ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := fun Y x => by
    rw [lp_norm_sq]; exact (lp_summable_sq x).sum_le_tsum Y fun _ _ => sq_nonneg _
  have h2 : cF (Fin n) * ∫ l in B, s / 2 * (∑ w' ∈ X', ‖trF (cutM r (U' w') (y w')) l‖ ^ 2 + ∑ w ∈ X, ‖trF (cutM r (U w) (v w)) l‖ ^ 2) ≤ vbox (Fin n) r * (s / 2 * (‖y‖ ^ 2 + ‖v‖ ^ 2)) := by
    rw [integral_const_mul, integral_add hiy' hiv', integral_finsetSum _ fun w' _ => hiy w', integral_finsetSum _ fun w _ => hiv w]
    have h3 : cF (Fin n) * ∑ w' ∈ X', ∫ l in B, ‖trF (cutM r (U' w') (y w')) l‖ ^ 2 ≤ vbox (Fin n) r * ‖y‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun w' _ => hby w').trans ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum _ _) hV.le
    have h4 : cF (Fin n) * ∑ w ∈ X, ∫ l in B, ‖trF (cutM r (U w) (v w)) l‖ ^ 2 ≤ vbox (Fin n) r * ‖v‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun w _ => hbv w).trans ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum _ _) hV.le
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by linarith : 0 ≤ s / 2)]
  rw [h.boxForm_eq r X X' y v hv hy, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hV.le, Real.norm_of_nonneg hc, inv_mul_le_iff₀ hV]
  exact (mul_le_mul_of_nonneg_left h1 hc).trans h2

/-- The average of a positive matrix is positive. -/
theorem IsMat.boxForm_nonneg {F : W → W → (Fin n → Pt) → ℂ} (h : IsMat R K lam A z z F) {r : ℝ} (hr : 0 < r) (X : Finset W) (v : Sq W H) (hv : ∀ w ∉ X, v w = 0)
    (hF : ∀ l (a : W → ℂ), 0 ≤ (∑ w ∈ X, ∑ w' ∈ X, star (a w') * F w w' l * a w).re) : 0 ≤ (boxForm r U U F v v).re := by
  have hV := vbox_pos (ν := Fin n) hr
  have hc := (cF_pos (ν := Fin n)).le
  rw [h.boxForm_eq r X X v v hv hv, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine mul_nonneg (inv_nonneg.2 hV.le) (mul_nonneg hc ?_)
  by_cases hi : Integrable fun l => ∑ w ∈ X, ∑ w' ∈ X, F w w' l * ⟪trF (cutM r (U w') (v w')) l, trF (cutM r (U w) (v w)) l⟫_ℂ
  · have h1 := integral_re hi
    change ∫ l, (∑ w ∈ X, ∑ w' ∈ X, F w w' l * ⟪trF (cutM r (U w') (v w')) l, trF (cutM r (U w) (v w)) l⟫_ℂ).re = _ at h1
    change 0 ≤ RCLike.re (K := ℂ) _
    rw [← h1]
    exact integral_nonneg fun l => lift_pos (fun w w' => F w w' l) X (hF l) fun w => trF (cutM r (U w) (v w)) l
  · rw [integral_undef hi, Complex.zero_re]

end main

end Blk

end IsingCompleteness
