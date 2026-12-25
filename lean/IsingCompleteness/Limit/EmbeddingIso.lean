-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingVec

/-!
# The isometry of the limit theory into the ultraproduct
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Localtrace

/-! ### Hilbert spaces -/

section hilbert
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- A total family and a family with the same Gram matrix are related by an isometry. -/
theorem exists_isometry {α : Type} (u : α → X) (v : α → Y) (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (h : ∀ a b, ⟪v a, v b⟫_ℂ = ⟪u a, u b⟫_ℂ) : ∃ U : X →ₗᵢ[ℂ] Y, ∀ a, U (u a) = v a := by
  have hd : DenseRange (Finsupp.linearCombination ℂ u) := by
    rw [← Finsupp.range_linearCombination, ← Submodule.dense_iff_topologicalClosure_eq_top] at hu
    exact hu
  have hn : ∀ c : α →₀ ℂ, ‖Finsupp.linearCombination ℂ v c‖ = ‖Finsupp.linearCombination ℂ u c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  have hb : ∃ C : ℝ, ∀ c, ‖Finsupp.linearCombination ℂ v c‖ ≤ C * ‖Finsupp.linearCombination ℂ u c‖ := ⟨1, fun c => by rw [one_mul, hn c]⟩
  set U := (Finsupp.linearCombination ℂ v).extendOfNorm (Finsupp.linearCombination ℂ u) with hU
  have he : ∀ c, U (Finsupp.linearCombination ℂ u c) = Finsupp.linearCombination ℂ v c := fun c => LinearMap.extendOfNorm_eq hd hb c
  refine ⟨⟨U.toLinearMap, fun x => ?_⟩, fun a => ?_⟩
  · refine hd.induction_on (p := fun x => ‖U x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
    rw [he, hn]
  · have := he (Finsupp.single a 1)
    simpa using this

/-- Polynomials of intertwined operators are intertwined. -/
theorem aeval_intertwine (E : X →L[ℂ] Y) (A : X →L[ℂ] X) (K : Y →L[ℂ] Y) (h : ∀ x, E (A x) = K (E x)) (p : Polynomial ℝ) (x : X) :
    E (Polynomial.aeval A p x) = Polynomial.aeval K p (E x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C c =>
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    change E (c • x) = c • E x
    rw [← Complex.coe_smul, ← Complex.coe_smul, _root_.map_smul]
  | add p q hp hq => simp only [_root_.map_add, _root_.add_apply, hp, hq]
  | monomial n c hn =>
    simp only [pow_succ, ← mul_assoc]
    simp only [map_mul (Polynomial.aeval _) (_ * _) Polynomial.X, Polynomial.aeval_X]
    change E (Polynomial.aeval A _ (A x)) = Polynomial.aeval K _ (K (E x))
    rw [hn, h]

/-- Continuous functions of intertwined self-adjoint operators are intertwined. -/
theorem cfc_intertwine (E : X →L[ℂ] Y) (A : X →L[ℂ] X) (K : Y →L[ℂ] Y) (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K) (h : ∀ x, E (A x) = K (E x))
    (g : ℝ → ℝ) (hg : Continuous g) (x : X) : E (cfc g A x) = cfc g K (E x) := by
  set C := max ‖A‖ ‖K‖ with hC
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
  set D := 2 * (‖E‖ * ‖x‖) + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-C) C g hg.continuousOn (ε / D) (by positivity)
  have hp' : ∀ t ∈ Set.Icc (-C) C, |p.eval t - g t| ≤ ε / D := fun t ht => (hp t ht).le
  have h1 := UltraCore.norm_cfc_sub_aeval_le A hA C (le_max_left _ _) g hg p (ε / D) (by positivity) hp'
  have h2 := UltraCore.norm_cfc_sub_aeval_le K hK C (le_max_right _ _) g hg p (ε / D) (by positivity) hp'
  have e : E (cfc g A x) - cfc g K (E x) = E ((cfc g A - Polynomial.aeval A p) x) - (cfc g K - Polynomial.aeval K p) (E x) := by
    rw [_root_.sub_apply, _root_.sub_apply, _root_.map_sub, aeval_intertwine E A K h p x]; abel
  rw [e, zero_add]
  have h3 : ‖E ((cfc g A - Polynomial.aeval A p) x)‖ ≤ ε / D * (‖E‖ * ‖x‖) := by
    calc _ ≤ ‖E‖ * ‖(cfc g A - Polynomial.aeval A p) x‖ := E.le_opNorm _
      _ ≤ ‖E‖ * (ε / D * ‖x‖) := by gcongr; exact ((cfc g A - Polynomial.aeval A p).le_opNorm x).trans (by gcongr)
      _ = _ := by ring
  have h4 : ‖(cfc g K - Polynomial.aeval K p) (E x)‖ ≤ ε / D * (‖E‖ * ‖x‖) := by
    refine ((cfc g K - Polynomial.aeval K p).le_opNorm _).trans ?_
    gcongr
    exact E.le_opNorm x
  refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans ?_)
  have : ε / D * (‖E‖ * ‖x‖) + ε / D * (‖E‖ * ‖x‖) = ε * ((D - 1) / D) := by rw [hD]; field_simp; ring
  rw [this]
  refine mul_le_of_le_one_right hε.le ?_
  rw [div_le_one hD0]; linarith

end hilbert

theorem continuous_ofEnergy {F : ℝ → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ Set.Ioi 0) : Continuous (ofEnergy F) := by
  obtain ⟨b, hb⟩ := hc.isCompact.isBounded.exists_norm_le
  have hzero : ∀ t, b < t → F t = 0 := fun t ht => by
    by_contra h
    have := hb t (subset_tsupport F h)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self t]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < x
  · have h1 : ContinuousAt (fun y => F (-Real.log y)) x := hF.continuousAt.comp (Real.continuousAt_log hx.ne').neg
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [ofEnergy, if_neg (not_le.2 hy)]
  · have h1 : ofEnergy F =ᶠ[nhds x] fun _ => 0 := by
      have : x < Real.exp (-b) := (not_lt.1 hx).trans_lt (Real.exp_pos _)
      filter_upwards [gt_mem_nhds this] with y hy
      unfold ofEnergy
      split_ifs with h0
      · rfl
      · refine hzero _ ?_
        have := (Real.log_lt_iff_lt_exp (not_le.1 h0)).2 hy
        linarith
    exact continuousAt_const.congr h1.symm

/-! ### The vectors of the limit theory -/

section limit
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The distance of two vectors of the limit theory is bounded by the distance of the functions on the lattice. -/
theorem locVec_sub_le {d : ℕ} (f : Fin d → Vec3 → ℝ) (hf : ∀ l, IsPosTest (f l)) {F G : (Fin d → ℝ) → ℂ} (hF : PolyGrowth F) (hG : PolyGrowth G) {η : ℝ}
    (h : ∀ᶠ k in atTop, ∫ σ, ‖F (fun l => S.field k (f l) σ) - G (fun l => S.field k (f l) σ)‖ ^ 2 ∂(S.μ k) ≤ η) :
    ‖T.locVec d f F - T.locVec d f G‖ ^ 2 ≤ η := by
  classical
  have h1 := T.locVec_inner d d f f F F hf hf hF hF
  have h2 := T.locVec_inner d d f f F G hf hf hF hG
  have h3 := T.locVec_inner d d f f G F hf hf hG hF
  have h4 := T.locVec_inner d d f f G G hf hf hG hG
  have h5 := ((h1.sub h2).sub (h3.sub h4)).norm
  have e : ⟪T.locVec d f F, T.locVec d f F⟫_ℂ - ⟪T.locVec d f F, T.locVec d f G⟫_ℂ - (⟪T.locVec d f G, T.locVec d f F⟫_ℂ - ⟪T.locVec d f G, T.locVec d f G⟫_ℂ) =
      ⟪T.locVec d f F - T.locVec d f G, T.locVec d f F - T.locVec d f G⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
  rw [e, inner_self_eq_norm_sq_to_K] at h5
  have e2 : ‖((‖T.locVec d f F - T.locVec d f G‖ : ℝ) : ℂ) ^ 2‖ = ‖T.locVec d f F - T.locVec d f G‖ ^ 2 := by
    rw [norm_pow, Complex.norm_real, norm_norm]
  refine le_of_tendsto (e2 ▸ h5 : Tendsto _ atTop (nhds (‖T.locVec d f F - T.locVec d f G‖ ^ 2))) ?_
  filter_upwards [h, T.R_tendsto.eventually_ge_atTop 1] with k hk hR
  -- everything depends on finitely many spins
  choose Λ hΛ0 hΛ using fun l => field_loc (S := S) (k := k) (hf l) hR
  set A := Finset.univ.biUnion Λ
  have hloc : ∀ H : (Fin d → ℝ) → ℂ, LocalOn A fun σ => H fun l => S.field k (f l) σ := fun H σ τ h =>
    congrArg H (funext fun l => hΛ l σ τ fun x hx => h x (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hx⟩))
  have hm : ∀ H : (Fin d → ℝ) → ℂ, Measurable fun σ => H fun l => S.field k (f l) σ := fun H =>
    (localOn_measurable_c (hloc H)).mono (ReadingsAux.spinsOn_le' _) le_rfl
  have hb : ∀ H : (Fin d → ℝ) → ℂ, ∃ M : ℝ, ∀ σ, ‖H fun l => S.field k (f l) σ‖ ≤ M := fun H => by
    obtain ⟨M, -, hM⟩ := bounded_local A _ (hloc H)
    exact ⟨M, hM⟩
  have er : ∀ (H : (Fin d → ℝ) → ℂ) (σ : Spins), H (fun l => S.field k (fun x => f l (reflectTime x)) σ) = H fun l => S.field k (f l) (reflS σ) := fun H σ =>
    congrArg H (funext fun l => (field_refl (f l) σ).symm)
  have hi : ∀ H H' : (Fin d → ℝ) → ℂ, Integrable (fun σ => star (H fun l => S.field k (fun x => f l (reflectTime x)) σ) * H' fun l => S.field k (f l) σ) (S.μ k) := by
    intro H H'
    simp only [er]
    obtain ⟨M, hM⟩ := hb H
    obtain ⟨M', hM'⟩ := hb H'
    refine Integrable.of_bound ((measurable_star' ((hm H).comp measurable_refl')).mul (hm H')).aestronglyMeasurable (M * M') (Eventually.of_forall fun σ => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (hM _) (hM' _) (norm_nonneg _) ((norm_nonneg _).trans (hM (reflS σ)))
  have hj : ∀ H : (Fin d → ℝ) → ℂ, Integrable (fun σ => star (H fun l => S.field k (fun x => f l (reflectTime x)) σ) * F (fun l => S.field k (f l) σ) -
      star (H fun l => S.field k (fun x => f l (reflectTime x)) σ) * G fun l => S.field k (f l) σ) (S.μ k) := fun H => (hi H F).sub (hi H G)
  rw [← integral_sub (hi F F) (hi F G), ← integral_sub (hi G F) (hi G G), ← integral_sub (hj F) (hj G)]
  set H : Spins → ℂ := fun σ => F (fun l => S.field k (f l) σ) - G fun l => S.field k (f l) σ with hH
  have hHm : Measurable H := (hm F).sub (hm G)
  obtain ⟨M, hM⟩ := hb F
  obtain ⟨M', hM'⟩ := hb G
  have hHb : ∀ σ, ‖H σ‖ ≤ M + M' := fun σ => (norm_sub_le _ _).trans (add_le_add (hM σ) (hM' σ))
  have hHi : Integrable (fun σ => ‖H σ‖ ^ 2) (S.μ k) := Integrable.of_bound (hHm.norm.pow_const 2).aestronglyMeasurable ((M + M') ^ 2) (Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hHb σ) 2)
  have hrefl := bulk_refl (S.β_mem k).1.le (S.bulk k)
  have hHi' : Integrable (fun σ => ‖H (reflS σ)‖ ^ 2) (S.μ k) := hrefl.integrable_comp_of_integrable hHi
  have hrI : ∫ σ, ‖H (reflS σ)‖ ^ 2 ∂(S.μ k) = ∫ σ, ‖H σ‖ ^ 2 ∂(S.μ k) := by
    rw [← integral_map (μ := S.μ k) hrefl.measurable.aemeasurable (f := fun σ => ‖H σ‖ ^ 2) (hHm.norm.pow_const 2).aestronglyMeasurable, hrefl.map_eq]
  refine (norm_integral_le_of_norm_le ((hHi'.add hHi).div_const 2) (Eventually.of_forall fun σ => ?_)).trans ?_
  · have e3 : star (F fun l => S.field k (fun x => f l (reflectTime x)) σ) * F (fun l => S.field k (f l) σ) -
        star (F fun l => S.field k (fun x => f l (reflectTime x)) σ) * G (fun l => S.field k (f l) σ) -
        (star (G fun l => S.field k (fun x => f l (reflectTime x)) σ) * F (fun l => S.field k (f l) σ) -
          star (G fun l => S.field k (fun x => f l (reflectTime x)) σ) * G (fun l => S.field k (f l) σ)) = star (H (reflS σ)) * H σ := by
      rw [er F, er G, hH]
      simp only [star_sub]
      ring
    rw [e3, norm_mul, norm_star]
    change _ ≤ (‖H (reflS σ)‖ ^ 2 + ‖H σ‖ ^ 2) / 2
    nlinarith [sq_nonneg (‖H (reflS σ)‖ - ‖H σ‖)]
  · rw [integral_div, integral_add' hHi' hHi, hrI, add_self_div_two]
    exact hk

/-- The vectors of bounded continuous functionals span a dense subspace. -/
theorem vecOf_dense : (Submodule.span ℂ (Set.range T.vecOf)).topologicalClosure = ⊤ := by
  classical
  rw [eq_top_iff, ← T.locVec_dense]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨d, f, F, hf, hF, rfl⟩
  obtain ⟨hFc, C, N, hC⟩ := hF
  have hF : PolyGrowth F := ⟨hFc, C, N, hC⟩
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  -- the cut off function
  let Fn : ℕ → (Fin d → ℝ) → ℂ := fun n y => F fun l => clip n (y l)
  have hFn : ∀ n, Continuous (Fn n) := fun n => hFc.comp (continuous_pi fun l => (continuous_clip n).comp (continuous_apply l))
  have hclip : ∀ (n : ℕ) (y : Fin d → ℝ), ‖fun l => clip n (y l)‖ ≤ ‖y‖ := fun n y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
    refine le_trans ?_ (norm_le_pi_norm y l)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, clip]
    have h1 := abs_nonneg (y l)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact abs_le.2 ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)), max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩
  have hFnb : ∀ n : ℕ, ∃ D : ℝ, ∀ y, ‖Fn n y‖ ≤ D := fun n => by
    refine ⟨C * (1 + n) ^ N, fun y => (hC _).trans ?_⟩
    gcongr
    exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun l => by rw [Real.norm_eq_abs]; exact clip_abs (Nat.cast_nonneg n) _
  let B : ℕ → LocalFunctional := fun n => ⟨d, f, Fn n, hf, hFn n, hFnb n⟩
  -- the moments
  let W : (Fin d → ℝ) → ℂ := fun y => (((1 + ‖y‖) ^ (2 * N + 2) : ℝ) : ℂ)
  have hW : PolyGrowth W := ⟨by fun_prop, 1, 2 * N + 2, fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]⟩
  have hWt := mean_tendsto T d f hf W hW
  set MW := ‖⟪T.locVec 0 (fun i => i.elim0) (fun _ => 1), T.locVec d f W⟫_ℂ‖ + 1 with hMW
  have hWb : ∀ᶠ k in atTop, ∫ σ, (1 + ‖fun l => S.field k (f l) σ‖) ^ (2 * N + 2) ∂(S.μ k) ≤ MW := by
    filter_upwards [hWt.norm.eventually_le_const (lt_add_one _)] with k hk
    refine le_trans ?_ hk
    rw [integral_complex_ofReal, Complex.norm_real]
    exact le_abs_self _
  have hdiff : ∀ (n : ℕ), 1 ≤ n → ∀ y, ‖F y - Fn n y‖ ^ 2 ≤ 4 * C ^ 2 / n ^ 2 * (1 + ‖y‖) ^ (2 * N + 2) := by
    intro n hn y
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hy : ‖y‖ ≤ n
    · have : (fun l => clip n (y l)) = y := funext fun l => clip_eq (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm y l).trans hy)
      simp only [Fn, this, sub_self, norm_zero]
      rw [zero_pow two_ne_zero]
      positivity
    · have h1 : ‖F y - Fn n y‖ ≤ 2 * C * (1 + ‖y‖) ^ N := by
        refine (norm_sub_le _ _).trans ?_
        have a1 := hC y
        have a2 : ‖Fn n y‖ ≤ C * (1 + ‖y‖) ^ N := (hC _).trans (by gcongr; exact hclip n y)
        linarith
      have h2 : (n : ℝ) ^ 2 ≤ (1 + ‖y‖) ^ 2 := by gcongr; linarith [not_le.1 hy]
      calc ‖F y - Fn n y‖ ^ 2 ≤ (2 * C * (1 + ‖y‖) ^ N) ^ 2 := by gcongr
        _ = 4 * C ^ 2 / n ^ 2 * ((1 + ‖y‖) ^ (2 * N) * n ^ 2) := by field_simp; ring
        _ ≤ 4 * C ^ 2 / n ^ 2 * ((1 + ‖y‖) ^ (2 * N) * (1 + ‖y‖) ^ 2) := by gcongr
        _ = _ := by rw [← pow_add]
  have hdist : ∀ n : ℕ, 1 ≤ n → ‖T.locVec d f F - T.vecOf (B n)‖ ^ 2 ≤ 4 * C ^ 2 / n ^ 2 * MW := by
    intro n hn
    refine locVec_sub_le T f hf hF (polyGrowth_of_bdd (hFn n) (hFnb n)) ?_
    filter_upwards [hWb, T.R_tendsto.eventually_ge_atTop 1] with k hk hR
    choose Mf hMf using fun l => field_bdd (S := S) (k := k) (hf l) hR
    have hmeas : Measurable fun σ => fun l => S.field k (f l) σ := measurable_pi_iff.2 fun l => field_measurable (hf l) hR
    have hint : Integrable (fun σ => (1 + ‖fun l => S.field k (f l) σ‖) ^ (2 * N + 2)) (S.μ k) := by
      refine Integrable.of_bound ((measurable_const.add hmeas.norm).pow_const _).aestronglyMeasurable ((1 + ∑ l, |Mf l|) ^ (2 * N + 2)) (Eventually.of_forall fun σ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun l => ?_
      rw [Real.norm_eq_abs]
      exact (hMf l σ).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun l => |Mf l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun σ => sq_nonneg _) (hint.const_mul (4 * C ^ 2 / n ^ 2)) (Eventually.of_forall fun σ => hdiff n hn _)).trans ?_
    rw [integral_const_mul]
    gcongr
  have ht : Tendsto (fun n : ℕ => T.vecOf (B n)) atTop (nhds (T.locVec d f F)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (4 * C ^ 2 / n ^ 2 * MW)) atTop (nhds 0) := by
      have h2 : Tendsto (fun n : ℕ => 4 * C ^ 2 / (n : ℝ) ^ 2 * MW) atTop (nhds 0) := by
        have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
        simpa using (h3.const_div_atTop (4 * C ^ 2)).mul_const MW
      simpa using h2.sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [norm_sub_rev]
    exact Real.le_sqrt_of_sq_le (hdist n hn)
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Submodule.subset_span ⟨B n, rfl⟩)

end limit

end IsingCompleteness.Emb
