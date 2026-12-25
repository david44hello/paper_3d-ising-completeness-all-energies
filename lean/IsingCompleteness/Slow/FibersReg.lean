-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersWave

/-!
# Regularity in the momentum

`𝒮` is a set of operators into the space of the theory on which the boosts can be differentiated any number of times. For `C` in `𝒮` all derivatives in the momentum of the wave functions of the vectors `C f` are combinations of wave functions of `C' f`, `C'` in `𝒮`, with smooth coefficients.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The boosts can be differentiated on the operators in `𝒮`, and the derivatives are in `𝒮`. -/
def BoostSmooth (𝒮 : Set (K →L[ℂ] T.H)) : Prop := ∀ C ∈ 𝒮, ∀ j, ∃ C' ∈ 𝒮, IsBoostDer j C C'

/-- Sums of matrix elements `⟪J (c G) e, C f⟫` with smooth coefficients `c` and operators `C` in `𝒮`. -/
inductive Rep (𝒮 : Set (K →L[ℂ] T.H)) : (((ℝ × ℝ) × ℝ → ℂ) → X.h → K → ℂ) → Prop
  | base {C : K →L[ℂ] T.H} {c : (ℝ × ℝ) × ℝ → ℂ} (hC : C ∈ 𝒮) (hc : IsCoef c) : Rep 𝒮 fun G e f => ⟪J X (fun q => c q * G q) e, C f⟫_ℂ
  | add {Φ Ψ : ((ℝ × ℝ) × ℝ → ℂ) → X.h → K → ℂ} (h : Rep 𝒮 Φ) (h' : Rep 𝒮 Ψ) : Rep 𝒮 fun G e f => Φ G e f + Ψ G e f
  | congr {Φ Ψ : ((ℝ × ℝ) × ℝ → ℂ) → X.h → K → ℂ} (h : Rep 𝒮 Φ) (h' : ∀ G, IsMomTest G → ∀ e f, Ψ G e f = Φ G e f) : Rep 𝒮 Ψ

variable {X} {𝒮 : Set (K →L[ℂ] T.H)}

lemma Rep.mul {Φ : ((ℝ × ℝ) × ℝ → ℂ) → X.h → K → ℂ} (h : Rep X 𝒮 Φ) {c : (ℝ × ℝ) × ℝ → ℂ} (hc : IsCoef c) : Rep X 𝒮 fun G => Φ fun q => c q * G q := by
  induction h with
  | base hC hc' =>
    refine (Rep.base hC (hc'.mul hc)).congr fun G _ e f => ?_
    simp only [mul_assoc]
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ h' h1 => exact h1.congr fun G hG e f => h' _ (hG.mul hc) e f

lemma test_zero {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) {q : (ℝ × ℝ) × ℝ} (hq : ¬ 0 < q.2) : G q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hq (hG.pos h)

/-- The coefficient `a_j / (ω m)`. -/
noncomputable def aC (j : Fin 2) (q : (ℝ × ℝ) × ℝ) : ℂ := spinC j q * (en q)⁻¹ * (q.2 : ℂ)⁻¹

lemma coef_a (j : Fin 2) : IsCoef (aC j) :=
  ((coef_spin j).mul (coef_en.inv fun _ hq => en_ne hq)).mul (coef_mass.inv fun q hq => by have : 0 < q.2 := hq; exact_mod_cast this.ne')

/-- The derivative in the momentum as an identity of test functions. -/
lemma test_identity {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) (j : Fin 2) (n : ℤ) (q : (ℝ × ℝ) × ℝ) :
    momD j G q + boostGen j n (fun q => (en q)⁻¹ * G q) q =
      momC j q / (2 * en q ^ 2) * G q + ((boostGen 0 n (boostGen 1 n fun q => en q * (aC j q * G q)) q - boostGen 1 n (boostGen 0 n fun q => en q * (aC j q * G q)) q) +
        (boostGen 1 n (fun q => (q.1.1 : ℂ) * (aC j q * G q)) q - boostGen 0 n (fun q => (q.1.2 : ℂ) * (aC j q * G q)) q)) := by
  have hH := hG.mul (coef_a j)
  by_cases hq : 0 < q.2
  · have h1 := momD_identity hG.coef j n hq
    have h2 := spin_identity hH.coef n hq
    have hm : (q.2 : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have h3 : (q.2 : ℂ) * (aC j q * G q) = spinC j q * (en q)⁻¹ * G q := by
      unfold aC; field_simp
    rw [h3] at h2
    linear_combination h1 + h2
  · rw [test_zero (hG.der j) hq, test_zero ((hG.mul (coef_en.inv fun _ hq => en_ne hq)).gen j n) hq, test_zero hG hq,
      test_zero (((hH.mul coef_en).gen 1 n).gen 0 n) hq, test_zero (((hH.mul coef_en).gen 0 n).gen 1 n) hq,
      test_zero ((hH.mul coef_fst).gen 1 n) hq, test_zero ((hH.mul coef_snd).gen 0 n) hq]
    simp

/-- **The derivative in the momentum.** -/
lemma rep_momD (h𝒮 : BoostSmooth 𝒮) {C : K →L[ℂ] T.H} (hC : C ∈ 𝒮) (j : Fin 2) : Rep X 𝒮 fun G e f => ⟪J X (momD j G) e, C f⟫_ℂ := by
  obtain ⟨Cj, hCj, dj⟩ := h𝒮 C hC j
  obtain ⟨C0, hC0, d0⟩ := h𝒮 C hC 0
  obtain ⟨C1, hC1, d1⟩ := h𝒮 C hC 1
  obtain ⟨C01, hC01, d01⟩ := h𝒮 C0 hC0 1
  obtain ⟨C10, hC10, d10⟩ := h𝒮 C1 hC1 0
  have k0 : IsCoef fun q => (en q)⁻¹ := coef_en.inv fun _ hq => en_ne hq
  have k1 : IsCoef fun q => momC j q / (2 * en q ^ 2) := by
    have h : IsCoef fun q => (2 * en q ^ 2)⁻¹ := by
      refine IsCoef.inv ((coef_const 2).mul ?_) fun q hq => mul_ne_zero two_ne_zero (pow_ne_zero 2 (en_ne hq))
      simpa only [pow_two] using coef_en.mul coef_en
    exact (coef_mom j).mul h
  have k3 : IsCoef fun q => en q * aC j q := coef_en.mul (coef_a j)
  have k4 : IsCoef fun q => (q.1.1 : ℂ) * aC j q := coef_fst.mul (coef_a j)
  have k5 : IsCoef fun q => (q.1.2 : ℂ) * aC j q := coef_snd.mul (coef_a j)
  refine ((((((Rep.base hCj k0).add (Rep.base hC k1)).add (Rep.base hC01 k3)).add (Rep.base hC10 k3.neg)).add (Rep.base hC1 k4.neg)).add (Rep.base hC0 k5)).congr ?_
  intro G hG e f
  have hH := hG.mul (coef_a j)
  have hneg : ∀ {c : (ℝ × ℝ) × ℝ → ℂ}, IsCoef c → ∀ (e : X.h) (z : T.H), ⟪J X (fun q => -c q * G q) e, z⟫_ℂ = -⟪J X (fun q => c q * G q) e, z⟫_ℂ := by
    intro c hc e z
    have h0 : IsMomTest fun q => (0 : ℂ) * G q := hG.mul (coef_const 0)
    have h1 := J_sub_fun X h0 (hG.mul hc) (by simpa [neg_mul] using hG.mul hc.neg) e
    have h2 := J_sub_fun X h0 h0 (by simpa using h0) e
    simp only [zero_mul, sub_self, zero_sub] at h1 h2
    simp only [neg_mul]
    rw [h1, h2, zero_sub, inner_neg_left]
  -- the identity for the vectors at rest with angular momentum `n`
  have key : ∀ n, ∀ e ∈ X.spin n, ⟪J X (momD j G) e, C f⟫_ℂ = ((((⟪J X (fun q => (en q)⁻¹ * G q) e, Cj f⟫_ℂ + ⟪J X (fun q => momC j q / (2 * en q ^ 2) * G q) e, C f⟫_ℂ) +
      ⟪J X (fun q => en q * aC j q * G q) e, C01 f⟫_ℂ) + ⟪J X (fun q => -(en q * aC j q) * G q) e, C10 f⟫_ℂ) + ⟪J X (fun q => -((q.1.1 : ℂ) * aC j q) * G q) e, C1 f⟫_ℂ) +
        ⟪J X (fun q => (q.1.2 : ℂ) * aC j q * G q) e, C0 f⟫_ℂ := by
    intro n e he
    have t1 := (hG.mul k0).gen j n
    have t2 := hG.mul k1
    have t3 := ((hH.mul coef_en).gen 1 n).gen 0 n
    have t4 := ((hH.mul coef_en).gen 0 n).gen 1 n
    have t5 := (hH.mul coef_fst).gen 1 n
    have t6 := (hH.mul coef_snd).gen 0 n
    have t34 : IsMomTest fun q => boostGen 0 n (boostGen 1 n fun q => en q * (aC j q * G q)) q - boostGen 1 n (boostGen 0 n fun q => en q * (aC j q * G q)) q := by
      simpa [sub_eq_add_neg] using t3.add (t4.mul (coef_const (-1)))
    have t56 : IsMomTest fun q => boostGen 1 n (fun q => (q.1.1 : ℂ) * (aC j q * G q)) q - boostGen 0 n (fun q => (q.1.2 : ℂ) * (aC j q * G q)) q := by
      simpa [sub_eq_add_neg] using t5.add (t6.mul (coef_const (-1)))
    have h1 := congrArg (fun F => ⟪J X F e, C f⟫_ℂ) (funext (test_identity hG j n))
    beta_reduce at h1
    rw [J_add_fun X (hG.der j) t1, J_add_fun X t2 (t34.add t56), J_add_fun X t34 t56, J_sub_fun X t3 t4 t34, J_sub_fun X t5 t6 t56] at h1
    simp only [inner_add_left, inner_sub_left] at h1
    rw [gen_pair X dj (hG.mul k0) he, gen_pair X d0 ((hH.mul coef_en).gen 1 n) he, gen_pair X d01 (hH.mul coef_en) he, gen_pair X d1 ((hH.mul coef_en).gen 0 n) he,
      gen_pair X d10 (hH.mul coef_en) he, gen_pair X d1 (hH.mul coef_fst) he, gen_pair X d0 (hH.mul coef_snd) he] at h1
    rw [hneg k3, hneg k4]
    simp only [← mul_assoc] at h1
    linear_combination h1
  -- both sides are continuous and conjugate linear in `e`
  have m0 := hG.mul k0
  have m1 := hG.mul k1
  have m3 := hG.mul k3
  have m3' := hG.mul k3.neg
  have m4 := hG.mul k4.neg
  have m5 := hG.mul k5
  let Λ : X.h →L[ℂ] ℂ := (innerSL ℂ (C f)).comp (JL X (hG.der j)) - (((((innerSL ℂ (Cj f)).comp (JL X m0) + (innerSL ℂ (C f)).comp (JL X m1)) + (innerSL ℂ (C01 f)).comp (JL X m3)) +
    (innerSL ℂ (C10 f)).comp (JL X m3')) + (innerSL ℂ (C1 f)).comp (JL X m4) + (innerSL ℂ (C0 f)).comp (JL X m5))
  have hΛ : ∀ e, Λ e = 0 := by
    have h1 : (⨆ n, X.spin n).topologicalClosure ≤ LinearMap.ker Λ.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun n e he => ?_) Λ.isClosed_ker
      have h2 := congrArg (starRingEnd ℂ) (key n e he)
      simp only [map_add, inner_conj_symm] at h2
      change ⟪C f, J X (momD j G) e⟫_ℂ - _ = 0
      rw [h2]
      exact sub_self _
    intro e
    have h2 : e ∈ (⨆ n, X.spin n).topologicalClosure := by rw [X.spin_dense]; trivial
    exact h1 h2
  have h3 : ⟪C f, J X (momD j G) e⟫_ℂ = ((((⟪Cj f, J X (fun q => (en q)⁻¹ * G q) e⟫_ℂ + ⟪C f, J X (fun q => momC j q / (2 * en q ^ 2) * G q) e⟫_ℂ) +
      ⟪C01 f, J X (fun q => en q * aC j q * G q) e⟫_ℂ) + ⟪C10 f, J X (fun q => -(en q * aC j q) * G q) e⟫_ℂ) + ⟪C1 f, J X (fun q => -((q.1.1 : ℂ) * aC j q) * G q) e⟫_ℂ) +
        ⟪C0 f, J X (fun q => (q.1.2 : ℂ) * aC j q * G q) e⟫_ℂ := sub_eq_zero.1 (hΛ e)
  have h4 := congrArg (starRingEnd ℂ) h3
  simpa only [map_add, inner_conj_symm] using h4

/-- Derivatives in the momentum of sums of matrix elements are such sums. -/
lemma Rep.der (h𝒮 : BoostSmooth 𝒮) {Φ : ((ℝ × ℝ) × ℝ → ℂ) → X.h → K → ℂ} (h : Rep X 𝒮 Φ) (j : Fin 2) : Rep X 𝒮 fun G => Φ (momD j G) := by
  induction h with
  | @base C c hC hc =>
    refine (((rep_momD h𝒮 hC j).mul hc).add (Rep.base hC (hc.momD j).neg)).congr fun G hG e f => ?_
    have h1 : (fun q => momD j (fun q => c q * G q) q) = fun q => momD j c q * G q + c q * momD j G q := by
      funext q
      by_cases hq : 0 < q.2
      · exact momD_eq ((IsCoef.mul hc hG.coef).differentiableAt hq) (line_mul (line_of j (hc.differentiableAt (q := q) hq)) (line_of j (hG.coef.differentiableAt (q := q) hq)))
      · rw [test_zero ((hG.mul hc).der j) hq, test_zero hG hq, test_zero (hG.der j) hq]; simp
    have h2 : (fun q => c q * momD j G q) = fun q => momD j (fun q => c q * G q) q + -momD j c q * G q := by
      funext q; rw [congrFun h1 q]; ring
    simp only
    rw [h2, J_add_fun X ((hG.mul hc).der j) (hG.mul (hc.momD j).neg), inner_add_left]
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ h' h1 => exact h1.congr fun G hG e f => h' _ (hG.der j) e f

/-- **Bounds.** A sum of matrix elements is bounded by the square integral of the test function. -/
lemma Rep.bound {Φ : ((ℝ × ℝ) × ℝ → ℂ) → X.h → K → ℂ} (h : Rep X 𝒮 Φ) {Q : Set ((ℝ × ℝ) × ℝ)} (hQ : IsCompact Q) (hQ' : Q ⊆ Up) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G, IsMomTest G → tsupport G ⊆ Q → ∀ b : ℝ × ℝ → ℝ, (Integrable fun p => b p ^ 2) → (∀ q, ‖G q‖ ≤ b q.1) →
      ∀ e f, ‖Φ G e f‖ ≤ C * Real.sqrt (∫ p, b p ^ 2) * ‖e‖ * ‖f‖ := by
  induction h with
  | @base C c hC hc =>
    obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hc.continuousOn.mono hQ')
    refine ⟨|B| * ‖C‖, by positivity, fun G hG hs b hb hGb e f => ?_⟩
    have h1 : ∀ q, ‖c q * G q‖ ≤ |B| * b q.1 := by
      intro q
      rw [norm_mul]
      by_cases hq : q ∈ tsupport G
      · exact mul_le_mul ((hB q (hs hq)).trans (le_abs_self B)) (hGb q) (norm_nonneg _) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hq, norm_zero, mul_zero]
        exact mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hGb q))
    have h2 := J_norm_le X (hG.mul hc) (b := fun p => |B| * b p) (by simpa only [mul_pow] using hb.const_mul (|B| ^ 2)) h1 e
    have h3 : Real.sqrt (∫ p, (|B| * b p) ^ 2) = |B| * Real.sqrt (∫ p, b p ^ 2) := by
      simp only [mul_pow]
      rw [integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _)]
    rw [h3] at h2
    calc ‖⟪J X (fun q => c q * G q) e, C f⟫_ℂ‖ ≤ ‖J X (fun q => c q * G q) e‖ * ‖C f‖ := norm_inner_le_norm _ _
      _ ≤ (|B| * Real.sqrt (∫ p, b p ^ 2) * ‖e‖) * (‖C‖ * ‖f‖) := mul_le_mul h2 (C.le_opNorm f) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  | add _ _ h1 h2 =>
    obtain ⟨C, hC, h1⟩ := h1
    obtain ⟨C', hC', h2⟩ := h2
    refine ⟨C + C', by positivity, fun G hG hs b hb hGb e f => (norm_add_le _ _).trans ?_⟩
    have := add_le_add (h1 G hG hs b hb hGb e f) (h2 G hG hs b hb hGb e f)
    linarith [this, show (C + C') * Real.sqrt (∫ p, b p ^ 2) * ‖e‖ * ‖f‖ = C * Real.sqrt (∫ p, b p ^ 2) * ‖e‖ * ‖f‖ + C' * Real.sqrt (∫ p, b p ^ 2) * ‖e‖ * ‖f‖ by ring]
  | congr _ h' h1 =>
    obtain ⟨C, hC, h1⟩ := h1
    exact ⟨C, hC, fun G hG hs b hb hGb e f => by rw [h' G hG e f]; exact h1 G hG hs b hb hGb e f⟩

end

end IsingCompleteness.Fib
