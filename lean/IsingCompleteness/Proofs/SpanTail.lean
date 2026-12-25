-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.SpanEuclid

/-!
# Fields whose last factors have negative energy vanish
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators Topology SchwartzMap ContDiff FourierTransform InnerProductSpace ComplexConjugate
open MeasureTheory Filter

/-! ### Products of Schwartz functions in separate variables -/

section tensor
variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

lemma norm_iter_comp_le {f : 𝓢(E₁, ℂ)} (P : E →L[ℝ] E₁) (hP : ‖P‖ ≤ 1) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x => f (P x)) x‖ ≤ ‖iteratedFDeriv ℝ i f (P x)‖ := by
  have h := P.iteratedFDeriv_comp_right (f := f) (f.smooth ⊤) x (i := i) (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ i (fun x => f (P x)) x = _ := h
  rw [h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hP

/-- The product of two Schwartz functions of complementary variables. -/
lemma exists_tensor (P₁ : E →L[ℝ] E₁) (P₂ : E →L[ℝ] E₂) (h₁ : ‖P₁‖ ≤ 1) (h₂ : ‖P₂‖ ≤ 1) (hP : ∀ x, ‖x‖ ≤ ‖P₁ x‖ + ‖P₂ x‖)
    (f : 𝓢(E₁, ℂ)) (g : 𝓢(E₂, ℂ)) : ∃ h : 𝓢(E, ℂ), ∀ x, h x = f (P₁ x) * g (P₂ x) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) fun x => f (P₁ x) := (f.smooth ⊤).comp P₁.contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞) fun x => g (P₂ x) := (g.smooth ⊤).comp P₂.contDiff
  refine ⟨⟨fun x => f (P₁ x) * g (P₂ x), hf.mul hg, fun k m => ?_⟩, fun x => rfl⟩
  choose A hA hAb using fun i => exists_weight_bound f k i
  choose B hB hBb using fun i => exists_weight_bound g k i
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i), fun x => ?_⟩
  have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hf hg x (n := m) (by exact_mod_cast le_top)
  have hx : ‖x‖ ≤ (1 + ‖P₁ x‖) * (1 + ‖P₂ x‖) := by nlinarith [hP x, norm_nonneg (P₁ x), norm_nonneg (P₂ x), mul_nonneg (norm_nonneg (P₁ x)) (norm_nonneg (P₂ x))]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun x => f (P₁ x) * g (P₂ x)) x‖
      ≤ ((1 + ‖P₁ x‖) * (1 + ‖P₂ x‖)) ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x => f (P₁ x)) x‖ * ‖iteratedFDeriv ℝ (m - i) (fun x => g (P₂ x)) x‖ := by gcongr
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((1 + ‖P₁ x‖) ^ k * ‖iteratedFDeriv ℝ i (fun x => f (P₁ x)) x‖) *
          ((1 + ‖P₂ x‖) ^ k * ‖iteratedFDeriv ℝ (m - i) (fun x => g (P₂ x)) x‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a1 : (1 + ‖P₁ x‖) ^ k * ‖iteratedFDeriv ℝ i (fun x => f (P₁ x)) x‖ ≤ A i :=
          (mul_le_mul_of_nonneg_left (norm_iter_comp_le P₁ h₁ i x) (by positivity)).trans (hAb i _)
        have a2 : (1 + ‖P₂ x‖) ^ k * ‖iteratedFDeriv ℝ (m - i) (fun x => g (P₂ x)) x‖ ≤ B (m - i) :=
          (mul_le_mul_of_nonneg_left (norm_iter_comp_le P₂ h₂ (m - i) x) (by positivity)).trans (hBb (m - i) _)
        have hAi := hA i
        gcongr

end tensor

/-- The points with chosen indices. -/
noncomputable def sel {p q : ℕ} (φ : Fin p → Fin q) : EE q →L[ℝ] EE p :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => Vec3) (φ i)

lemma sel_apply {p q : ℕ} (φ : Fin p → Fin q) (z : EE q) (i : Fin p) : sel φ z i = z (φ i) := rfl

lemma norm_sel_le {p q : ℕ} (φ : Fin p → Fin q) : ‖sel φ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => norm_le_pi_norm z (φ i)

lemma norm_le_sel {p p' q : ℕ} (φ : Fin p → Fin q) (φ' : Fin p' → Fin q) (h : ∀ j, (∃ i, φ i = j) ∨ ∃ i, φ' i = j) (z : EE q) :
    ‖z‖ ≤ ‖sel φ z‖ + ‖sel φ' z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rcases h j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (norm_le_pi_norm (sel φ z) i).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (norm_le_pi_norm (sel φ' z) i).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- The conjugate Schwartz function. -/
lemma exists_conj {p : ℕ} (f : 𝓢(EE p, ℂ)) : ∃ g : 𝓢(EE p, ℂ), ∀ x, g x = star (f x) :=
  ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f, fun _ => rfl⟩

section fields
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma field_cast {p q : ℕ} (h : p = q) (F : 𝓢(EE p, ℂ)) (F' : 𝓢(EE q, ℂ)) (hF : ∀ z : EE q, F' z = F fun i => z (Fin.cast h i)) :
    T.field p F = T.field q F' := by
  subst h
  congr 1
  ext z
  exact (hF z).symm

/-- A product with a last group of fields that creates nothing creates nothing. -/
lemma field_block {a b : ℕ} (G : 𝓢(EE (a + b), ℂ)) (G₁ : 𝓢(EE a, ℂ)) (G₂ : 𝓢(EE b, ℂ))
    (hG : ∀ x y, G (Fin.append x y) = G₁ x * G₂ y) (h0 : T.field b G₂ = 0) : T.field (a + b) G = 0 := by
  obtain ⟨Gs, hGs⟩ := exists_conj G
  obtain ⟨G₁s, hG₁s⟩ := exists_conj G₁
  obtain ⟨H, hH⟩ := exists_tensor (sel fun i : Fin (a + b) => Fin.castAdd (a + b) (Fin.rev i)) (sel (Fin.natAdd (a + b)))
    (norm_sel_le _) (norm_sel_le _) (norm_le_sel _ _ fun j => by
      refine Fin.addCases (fun i => Or.inl ⟨Fin.rev i, by simp⟩) (fun i => Or.inr ⟨i, rfl⟩) j) Gs G
  have h1 := T.field_inner (a + b) (a + b) G G H (by
    intro x y
    rw [hH, hGs]
    congr 2
    · congr 1
      funext i
      rw [sel_apply, Fin.append_left]
    · funext i
      rw [sel_apply, Fin.append_right])
  have hcast : (a + b) + (a + b) = ((a + b) + a) + b := by omega
  obtain ⟨K, hK⟩ := exists_tensor (sel fun i : Fin (a + b) => Fin.rev (Fin.castAdd a (Fin.rev i)))
    (sel fun i : Fin a => Fin.rev (Fin.natAdd (a + b) i)) (norm_sel_le _) (norm_sel_le _) (norm_le_sel _ _ fun j => by
      have h2 : ∀ j' : Fin ((a + b) + a), (∃ i, Fin.rev (Fin.castAdd a (Fin.rev i)) = Fin.rev j') ∨
          ∃ i, Fin.rev (Fin.natAdd (a + b) i) = Fin.rev j' :=
        Fin.addCases (fun i => Or.inl ⟨Fin.rev i, by simp⟩) (fun i => Or.inr ⟨i, rfl⟩)
      simpa using h2 (Fin.rev j)) G G₁s
  let H' : 𝓢(EE (((a + b) + a) + b), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => Vec3) (finCongr hcast).symm) H
  have hH' : ∀ z, H' z = H fun i => z (Fin.cast hcast i) := by
    intro z
    change H _ = H _
    congr 1
  have h3 := T.field_inner ((a + b) + a) b K G₂ H' (by
    intro x y
    rw [hH', hH, hGs, hK, hG₁s]
    have e1 : (sel (fun i : Fin (a + b) => Fin.castAdd (a + b) (Fin.rev i)) fun i => Fin.append x y (Fin.cast hcast i)) =
        sel (fun i : Fin (a + b) => Fin.rev (Fin.castAdd a (Fin.rev i))) fun i => x (Fin.rev i) := by
      funext i
      rw [sel_apply, sel_apply, Fin.rev_rev]
      have : Fin.cast hcast (Fin.castAdd (a + b) (Fin.rev i)) = Fin.castAdd b (Fin.castAdd a (Fin.rev i)) := Fin.ext rfl
      rw [this, Fin.append_left]
    have e2 : (sel (Fin.natAdd (a + b)) fun i => Fin.append x y (Fin.cast hcast i)) =
        Fin.append (sel (fun i : Fin a => Fin.rev (Fin.natAdd (a + b) i)) fun i => x (Fin.rev i)) y := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [sel_apply, Fin.append_left, sel_apply, Fin.rev_rev]
        have : Fin.cast hcast (Fin.natAdd (a + b) (Fin.castAdd b i)) = Fin.castAdd b (Fin.natAdd (a + b) i) := Fin.ext rfl
        rw [this, Fin.append_left]
      · rw [sel_apply, Fin.append_right]
        have : Fin.cast hcast (Fin.natAdd (a + b) (Fin.natAdd a i)) = Fin.natAdd ((a + b) + a) i := Fin.ext (by simp; omega)
        rw [this, Fin.append_right]
    rw [e1, e2, hG, star_mul', star_star]
    ring)
  rw [h0, inner_zero_right, ← field_cast T hcast H H' hH', ← h1] at h3
  exact inner_self_eq_zero.mp h3.symm

/-- The unit time vector for all fields. -/
def eall (b : ℕ) : EE b := fun _ => (0, 0, 1)

/-- **The spectral condition.** Fields whose total energy is negative create nothing. -/
lemma field_negative {b : ℕ} (G : 𝓢(EE b, ℂ)) (M : EE b → ℂ) (hM : Integrable M) (hG : ∀ x, G x = ∫ k, M k * ch k x) {L η : ℝ}
    (hη : 0 < η) (hE : ∀ k, M k ≠ 0 → pr k (eall b) ∈ Set.Icc (-L) (-η)) : T.field b G = 0 := by
  set χ := T.field b G with hχ
  let S' : 𝓢(EE b, ℂ) →L[ℂ] ℂ := (innerSL ℂ χ).comp (T.field b)
  obtain ⟨N, -, -, hav⟩ := exists_avN S'
  obtain ⟨κ, hκ, hκc, hκs, -, hκ1⟩ := exists_bump (isCompact_Icc (a := -L) (b := -η)) (isOpen_Iio (a := (0 : ℝ)))
    fun x hx => lt_of_le_of_lt hx.2 (by linarith)
  have hκC : ContDiff ℝ (⊤ : ℕ∞) fun s => (κ s : ℂ) := contDiff_ofReal.comp hκ
  have hκCc : HasCompactSupport fun s => (κ s : ℂ) := hκc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let κS : 𝓢(ℝ, ℂ) := hκCc.toSchwartzMap hκC
  let h : 𝓢(ℝ, ℂ) := 𝓕 κS
  have hinv : ∀ E : ℝ, ∫ u : ℝ, h u * Complex.exp (Complex.I * ((u * (2 * Real.pi) * E : ℝ) : ℂ)) = κ E := by
    intro E
    have h1 : 𝓕⁻ h = κS := by simp [h]
    have h2 : (𝓕⁻ h : 𝓢(ℝ, ℂ)) E = κ E := by rw [h1]; rfl
    rw [← h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hκ0 : ∀ E : ℝ, 0 ≤ E → κ E = 0 := fun E hE => image_eq_zero_of_notMem_tsupport fun h => absurd (hκs h) (not_lt.mpr hE)
  set e : EE b := (2 * Real.pi) • eall b
  have hnorm : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r
  have hGavg : ∀ x, G x = ∫ u : ℝ, h u * G (x - u • e) := by
    intro x
    have h1 : ∀ (k : EE b) (u : ℝ), h u * (M k * ch k (x - u • e)) =
        M k * ch k x * (h u * Complex.exp (Complex.I * ((u * (2 * Real.pi) * pr k (eall b) : ℝ) : ℂ))) := by
      intro k u
      rw [smul_smul, ch_sub_smul]
      ring
    have hF : Integrable (Function.uncurry fun (k : EE b) (u : ℝ) => h u * (M k * ch k (x - u • e)))
        ((volume : Measure (EE b)).prod (volume : Measure ℝ)) := by
      have h2 := hM.mul_prod (h.integrable (μ := (volume : Measure ℝ)))
      have hc : Continuous fun q : EE b × ℝ => ch q.1 (x - q.2 • e) := by
        have h3 : Continuous fun q : EE b × ℝ => pr q.1 (x - q.2 • e) := by unfold pr mink; fun_prop
        unfold ch
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h3)).neg
      refine h2.norm.mono' ((h2.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (Eventually.of_forall fun q => ?_))
        (Eventually.of_forall fun q => ?_)
      · simp only [Function.uncurry, Pi.mul_apply]; ring
      · simp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_ch, mul_one, norm_mul, mul_comm]
    calc G x = ∫ k, ∫ u : ℝ, h u * (M k * ch k (x - u • e)) := by
          rw [hG]
          refine integral_congr_ae (Eventually.of_forall fun k => ?_)
          simp only [h1]
          rw [integral_const_mul, hinv]
          by_cases hk : M k = 0
          · simp [hk]
          · rw [hκ1 _ (hE k hk)]; simp
      _ = ∫ u : ℝ, ∫ k, h u * (M k * ch k (x - u • e)) := integral_integral_swap hF
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only
          rw [integral_const_mul, hG]
  have hwt : Integrable fun u : ℝ => ‖h u‖ * (1 + ‖u • e‖) ^ N := by
    refine ((integrable_schwartz_weight h N).const_mul ((1 + ‖e‖) ^ N)).mono'
      (h.continuous.norm.mul ((continuous_const.add (continuous_id.smul continuous_const).norm).pow N)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : 1 + ‖u • e‖ ≤ (1 + ‖e‖) * (1 + ‖u‖) := by
      rw [norm_smul]
      nlinarith [norm_nonneg u, norm_nonneg e, mul_nonneg (norm_nonneg u) (norm_nonneg e)]
    calc ‖h u‖ * (1 + ‖u • e‖) ^ N ≤ ‖h u‖ * ((1 + ‖e‖) * (1 + ‖u‖)) ^ N := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have h2 := hav e h G G h.continuous hwt hGavg
  have h3 : ∀ u : ℝ, S' (tr (u • e) G) = ∫ k, Complex.exp (Complex.I * ((u * (2 * Real.pi) * k.2.2 : ℝ) : ℂ)) ∂(T.spec χ) := by
    intro u
    have h4 := T.field_U (0, 0, u * (2 * Real.pi)) b G (tr (u • e) G) fun x => by
      change G (x - u • e) = _
      congr 1
      funext i
      simp [e, eall]
    change ⟪χ, T.field b (tr (u • e) G)⟫_ℂ = _
    rw [← h4, T.spec_U]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [mink]
    congr 3
    simp
    ring
  have := T.spec_finite χ
  have h5 : ⟪χ, χ⟫_ℂ = 0 := by
    change S' G = 0
    rw [h2]
    simp only [h3]
    have hF : Integrable (Function.uncurry fun (u : ℝ) (k : Vec3) => h u * Complex.exp (Complex.I * ((u * (2 * Real.pi) * k.2.2 : ℝ) : ℂ)))
        ((volume : Measure ℝ).prod (T.spec χ)) := by
      have h4 : Integrable (fun q : ℝ × Vec3 => h q.1 * (1 : ℂ)) ((volume : Measure ℝ).prod (T.spec χ)) :=
        h.integrable.mul_prod (integrable_const 1)
      have hc : Continuous fun q : ℝ × Vec3 => Complex.exp (Complex.I * ((q.1 * (2 * Real.pi) * q.2.2.2 : ℝ) : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
      refine h4.norm.mono' ((h.continuous.comp continuous_fst).mul hc).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      simp only [Function.uncurry]
      rw [norm_mul, hnorm, mul_one, mul_one]
    calc ∫ u, h u * ∫ k, Complex.exp (Complex.I * ((u * (2 * Real.pi) * k.2.2 : ℝ) : ℂ)) ∂(T.spec χ)
        = ∫ u, ∫ k, h u * Complex.exp (Complex.I * ((u * (2 * Real.pi) * k.2.2 : ℝ) : ℂ)) ∂(T.spec χ) := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          exact (integral_const_mul _ _).symm
      _ = ∫ k : Vec3, (∫ u : ℝ, h u * Complex.exp (Complex.I * ((u * (2 * Real.pi) * k.2.2 : ℝ) : ℂ))) ∂(T.spec χ) :=
          integral_integral_swap hF
      _ = 0 := by
          refine integral_eq_zero_of_ae ?_
          have h6 : ∀ᵐ k ∂(T.spec χ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := ae_iff.mpr (T.spec_cone χ)
          filter_upwards [h6] with k hk
          rw [hinv, hκ0 _ hk.1]
          simp
  exact inner_self_eq_zero.mp h5

end fields

/-! ### A good function near every momentum with a tail of negative energy -/

section block
variable {a b : ℕ}

/-- Joining two groups of points. -/
noncomputable def joinL (a b : ℕ) : (EE a × EE b) ≃L[ℝ] EE (a + b) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.append p.1 p.2
      map_add' := by
        intro x y
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]
      map_smul' := by
        intro c x
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]
      invFun := fun z => (fun i => z (Fin.castAdd b i), fun i => z (Fin.natAdd a i))
      left_inv := by
        intro p
        refine Prod.ext ?_ ?_ <;> funext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := by
        intro z
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right] }

instance haarProd : (volume : Measure (EE a × EE b)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (EE a)) (volume : Measure (EE b))

lemma exists_haar_join (a b : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ F : EE (a + b) → ℂ, ∫ k, F k = c * ∫ p : EE a × EE b, F (Fin.append p.1 p.2) := by
  let e := joinL a b
  have h1 : (Measure.map e (volume : Measure (EE a × EE b))).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  let c : ENNReal := (Measure.addHaarScalarFactor (volume : Measure (EE (a + b))) (Measure.map e (volume : Measure (EE a × EE b))) : ENNReal)
  have hc0 : c ≠ 0 := ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hct : c ≠ ⊤ := ENNReal.coe_ne_top
  have hc : (volume : Measure (EE (a + b))) = c • Measure.map e (volume : Measure (EE a × EE b)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨c.toReal, ENNReal.toReal_pos hc0 hct, fun F => ?_⟩
  rw [hc, integral_smul_measure, hemb.integral_map, Complex.real_smul]
  rfl

lemma pr_append (k₁ x₁ : EE a) (k₂ x₂ : EE b) : pr (Fin.append k₁ k₂) (Fin.append x₁ x₂) = pr k₁ x₁ + pr k₂ x₂ := by
  unfold pr
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma ch_append (k₁ x₁ : EE a) (k₂ x₂ : EE b) : ch (Fin.append k₁ k₂) (Fin.append x₁ x₂) = ch k₁ x₁ * ch k₂ x₂ := by
  unfold ch
  rw [pr_append, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ch_sub {n : ℕ} (k x c : EE n) : ch k (x - c) = ch k x * ch k (-c) := by
  unfold ch
  rw [← Complex.exp_add]
  congr 1
  have : pr k (x - c) = pr k x + pr k (-c) := by
    unfold pr mink
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  rw [this]
  push_cast
  ring

lemma contDiff_ch_left {n : ℕ} (x : EE n) : ContDiff ℝ (⊤ : ℕ∞) fun k : EE n => ch k x := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun k : EE n => pr k x := by unfold pr mink; fun_prop
  unfold ch
  exact ((contDiff_const.mul (contDiff_ofReal.comp h)).neg).cexp

variable {S : ScalingSequence} (T : ScalingLimit S)

lemma field_two {M₁ : EE a → ℂ} {M₂ : EE b → ℂ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) M₁) (h₁c : HasCompactSupport M₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) M₂) (h₂c : HasCompactSupport M₂) {L η : ℝ} (hη : 0 < η)
    (hE : ∀ k, M₂ k ≠ 0 → pr k (eall b) ∈ Set.Icc (-L) (-η)) (G : 𝓢(EE (a + b), ℂ))
    (hG : ∀ x, G x = ∫ k : EE (a + b), M₁ (fun i => k (Fin.castAdd b i)) * M₂ (fun i => k (Fin.natAdd a i)) * ch k x) :
    T.field (a + b) G = 0 := by
  obtain ⟨c, -, hc⟩ := exists_haar_join a b
  obtain ⟨G₁, hG₁⟩ := exists_transform h₁ h₁c
  obtain ⟨G₂, hG₂⟩ := exists_transform h₂ h₂c
  refine field_block T G ((c : ℂ) • G₁) G₂ (fun x y => ?_)
    (field_negative T G₂ M₂ (h₂.continuous.integrable_of_hasCompactSupport h₂c) hG₂ hη hE)
  rw [hG, hc, SchwartzMap.smul_apply, hG₁, hG₂, smul_eq_mul, mul_assoc]
  congr 1
  rw [← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Fin.append_left, Fin.append_right, ch_append]
  ring

/-- **A good function near every momentum with a tail of negative energy.** -/
theorem tail_good {k₀ : EE (a + b)} (hk₀ : pr (fun i => k₀ (Fin.natAdd a i)) (eall b) < 0) :
    ∃ (g : 𝓢(EE (a + b), ℂ)) (M : EE (a + b) → ℂ), Integrable M ∧ Continuous M ∧ M k₀ ≠ 0 ∧ (∀ x, g x = ∫ k, M k * ch k x) ∧
      ∀ c, T.field (a + b) (tr c g) = 0 := by
  let p₁ : EE a := fun i => k₀ (Fin.castAdd b i)
  let p₂ : EE b := fun i => k₀ (Fin.natAdd a i)
  set E₀ := pr p₂ (eall b) with hE₀
  have hE₀' : E₀ < 0 := hk₀
  have hprc : Continuous fun k : EE b => pr k (eall b) := continuous_prr _
  obtain ⟨m₁, hm₁, hm₁c, -, -, hm₁1⟩ := exists_bump (isCompact_singleton (x := p₁)) isOpen_univ (Set.subset_univ _)
  obtain ⟨m₂, hm₂, hm₂c, hm₂s, -, hm₂1⟩ := exists_bump (isCompact_singleton (x := p₂))
    (isOpen_lt hprc (continuous_const (y := E₀ / 2))) (by
      rintro _ rfl
      change E₀ < E₀ / 2
      linarith)
  obtain ⟨L, hL⟩ := hm₂c.isCompact.exists_bound_of_continuousOn hprc.continuousOn
  have hC₁ : ContDiff ℝ (⊤ : ℕ∞) fun k => (m₁ k : ℂ) := contDiff_ofReal.comp hm₁
  have hC₂ : ContDiff ℝ (⊤ : ℕ∞) fun k => (m₂ k : ℂ) := contDiff_ofReal.comp hm₂
  have hC₁c : HasCompactSupport fun k => (m₁ k : ℂ) := hm₁c.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hC₂c : HasCompactSupport fun k => (m₂ k : ℂ) := hm₂c.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hEn : ∀ k, (m₂ k : ℂ) ≠ 0 → pr k (eall b) ∈ Set.Icc (-L) (-(-E₀ / 2)) := by
    intro k hk
    have h1 : k ∈ tsupport m₂ := subset_tsupport _ (by simpa using hk)
    have h2 : pr k (eall b) < E₀ / 2 := hm₂s h1
    have h3 := hL k h1
    rw [Real.norm_eq_abs] at h3
    exact ⟨(abs_le.mp h3).1, by linarith⟩
  let M : EE (a + b) → ℂ := fun k => (m₁ (fun i => k (Fin.castAdd b i)) : ℂ) * (m₂ (fun i => k (Fin.natAdd a i)) : ℂ)
  have hMs : ContDiff ℝ (⊤ : ℕ∞) M := (hC₁.comp (sel (Fin.castAdd b)).contDiff).mul (hC₂.comp (sel (Fin.natAdd a)).contDiff)
  have hMc : HasCompactSupport M := by
    have h1 : IsCompact ((joinL a b) '' (tsupport m₁ ×ˢ tsupport m₂)) := (hm₁c.isCompact.prod hm₂c.isCompact).image (joinL a b).continuous
    refine HasCompactSupport.intro h1 fun k hk => ?_
    by_contra h
    apply hk
    have h2 := left_ne_zero_of_mul h
    have h3 := right_ne_zero_of_mul h
    exact ⟨(fun i => k (Fin.castAdd b i), fun i => k (Fin.natAdd a i)), ⟨subset_tsupport _ (by simpa using h2),
      subset_tsupport _ (by simpa using h3)⟩, (joinL a b).apply_symm_apply k⟩
  obtain ⟨g, hg⟩ := exists_transform hMs hMc
  refine ⟨g, M, hMs.continuous.integrable_of_hasCompactSupport hMc, hMs.continuous, ?_, hg, fun c => ?_⟩
  · change (m₁ p₁ : ℂ) * (m₂ p₂ : ℂ) ≠ 0
    rw [hm₁1 p₁ rfl, hm₂1 p₂ rfl]
    simp
  · let c₁ : EE a := fun i => (-c) (Fin.castAdd b i)
    let c₂ : EE b := fun i => (-c) (Fin.natAdd a i)
    refine field_two T (M₁ := fun k => (m₁ k : ℂ) * ch k c₁) (M₂ := fun k => (m₂ k : ℂ) * ch k c₂) (hC₁.mul (contDiff_ch_left _))
      hC₁c.mul_right (hC₂.mul (contDiff_ch_left _)) hC₂c.mul_right (L := L) (η := -E₀ / 2) (by linarith)
      (fun k hk => hEn k (left_ne_zero_of_mul hk)) (tr c g) fun x => ?_
    change g (x - c) = _
    rw [hg]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have h1 : ch k (-c) = ch (fun i => k (Fin.castAdd b i)) c₁ * ch (fun i => k (Fin.natAdd a i)) c₂ := by
      rw [← ch_append]
      congr 1
      · exact ((joinL a b).apply_symm_apply k).symm
      · exact ((joinL a b).apply_symm_apply (-c)).symm
    simp only [M]
    rw [ch_sub, h1]
    ring

end block

end IsingCompleteness.Span
