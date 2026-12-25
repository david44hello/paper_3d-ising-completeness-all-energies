-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersReg
public import IsingCompleteness.Slow.FibersStep

/-!
# The fibers of a compact operator into the smooth vectors of the boosts

The averages of the fibers over small squares converge in the operator norm, uniformly near every momentum. Their limits are compact and depend continuously on the momentum.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The mixed derivative -/

/-- `Z(p, m) g(p)` -/
noncomputable def lift (g : ℝ × ℝ → ℝ) (q : (ℝ × ℝ) × ℝ) : ℂ := (g q.1 : ℂ)

lemma coef_lift {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : IsCoef (lift g) := coef_ofReal (hg.comp contDiff_fst).contDiffOn

lemma lift_mixed (ε : ℝ) (P : ℝ × ℝ) {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) : momD 0 (momD 1 (lift (stp ε P))) q = (ker ε P q.1 : ℂ) := by
  have h1 : ∀ q : (ℝ × ℝ) × ℝ, 0 < q.2 → momD 1 (lift (stp ε P)) q = ((st1 ε P.1 q.1.1 * dst1 ε P.2 q.1.2 : ℝ) : ℂ) := by
    intro q hq
    refine momD_eq ((coef_lift (stp_contDiff ε P)).differentiableAt hq) ?_
    have h : HasDerivAt (fun t : ℝ => st1 ε P.1 q.1.1 * st1 ε P.2 (q.1.2 + t)) (st1 ε P.1 q.1.1 * dst1 ε P.2 q.1.2) 0 := by
      have h2 : HasDerivAt (st1 ε P.2) (dst1 ε P.2 q.1.2) (q.1.2 + 0) := by rw [add_zero]; exact st1_hasDeriv ε P.2 _
      exact (h2.comp_const_add q.1.2 0).const_mul _
    have := h.ofReal_comp
    simpa [HasLineDerivAt, lift, stp, momDir] using this
  have hc : IsCoef (momD 1 (lift (stp ε P))) := (coef_lift (stp_contDiff ε P)).momD 1
  refine momD_eq (hc.differentiableAt hq) (HasLineDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem (isOpen_up.mem_nhds hq) h1))
  have h : HasDerivAt (fun t : ℝ => st1 ε P.1 (q.1.1 + t) * dst1 ε P.2 q.1.2) (dst1 ε P.1 q.1.1 * dst1 ε P.2 q.1.2) 0 := by
    have h2 : HasDerivAt (st1 ε P.1) (dst1 ε P.1 q.1.1) (q.1.1 + 0) := by rw [add_zero]; exact st1_hasDeriv ε P.1 _
    exact (h2.comp_const_add q.1.1 0).mul_const _
  have := h.ofReal_comp
  simpa [HasLineDerivAt, ker, momDir] using this

/-- The product rule for the mixed derivative, solved for the term where both derivatives fall on `g`. -/
lemma mixed_rule {Z : (ℝ × ℝ) × ℝ → ℂ} (hZ : IsMomTest Z) {g : (ℝ × ℝ) × ℝ → ℂ} (hg : IsCoef g) (q : (ℝ × ℝ) × ℝ) :
    momD 0 (momD 1 g) q * Z q = momD 0 (momD 1 fun q => g q * Z q) q + (-1) * momD 0 (fun q => g q * momD 1 Z q) q + (-1) * momD 1 (fun q => g q * momD 0 Z q) q + g q * momD 0 (momD 1 Z) q := by
  by_cases hq : 0 < q.2
  · have pr : ∀ (j : Fin 2) {c d : (ℝ × ℝ) × ℝ → ℂ}, IsCoef c → IsCoef d → ∀ q : (ℝ × ℝ) × ℝ, 0 < q.2 → momD j (fun q => c q * d q) q = momD j c q * d q + c q * momD j d q := by
      intro j c d hc hd q hq
      exact momD_eq ((IsCoef.mul hc hd).differentiableAt hq) (line_mul (line_of j (hc.differentiableAt (q := q) hq)) (line_of j (hd.differentiableAt (q := q) hq)))
    have hU := isOpen_up.mem_nhds (show q ∈ Up from hq)
    have h1 : momD 0 (momD 1 fun q => g q * Z q) q = momD 0 (fun q => momD 1 g q * Z q + g q * momD 1 Z q) q := by
      have h : fderiv ℝ (momD 1 fun q => g q * Z q) q = fderiv ℝ (fun q => momD 1 g q * Z q + g q * momD 1 Z q) q :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hU fun q' hq' => pr 1 hg hZ.coef q' hq')
      exact congrArg (fun L => L (momDir 0)) h
    have h2 : momD 0 (fun q => momD 1 g q * Z q + g q * momD 1 Z q) q = momD 0 (fun q => momD 1 g q * Z q) q + momD 0 (fun q => g q * momD 1 Z q) q :=
      momD_eq ((IsCoef.add ((hg.momD 1).mul hZ.coef) (hg.mul (hZ.coef.momD 1))).differentiableAt hq)
        (line_add (line_of 0 (((hg.momD 1).mul hZ.coef).differentiableAt (q := q) hq)) (line_of 0 ((hg.mul (hZ.coef.momD 1)).differentiableAt (q := q) hq)))
    rw [h1, h2, pr 0 (hg.momD 1) hZ.coef q hq, pr 1 hg (hZ.coef.momD 0) q hq, momD_comm hZ.coef hq]
    ring
  · rw [test_zero hZ hq, test_zero (((hZ.mul hg).der 1).der 0) hq, test_zero (((hZ.der 1).mul hg).der 0) hq, test_zero (((hZ.der 0).mul hg).der 1) hq, test_zero ((hZ.der 1).der 0) hq]
    simp

section
variable {S : ScalingSequence} {T : ScalingLimit S} {X : Wigner T} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {𝒮 : Set (K →L[ℂ] T.H)}

/-- The test function `Z ∂₁∂₂ g`. -/
noncomputable def tst (Z : (ℝ × ℝ) × ℝ → ℂ) (g : ℝ × ℝ → ℝ) (q : (ℝ × ℝ) × ℝ) : ℂ := momD 0 (momD 1 (lift g)) q * Z q

lemma tst_test {Z : (ℝ × ℝ) × ℝ → ℂ} (hZ : IsMomTest Z) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : IsMomTest (tst Z g) :=
  hZ.mul (((coef_lift hg).momD 1).momD 0)

/-- **The Sobolev bound.** The matrix elements with `Z ∂₁∂₂ g` are bounded by the square integral of `g`. -/
lemma sobolev (h𝒮 : BoostSmooth 𝒮) {A : K →L[ℂ] T.H} (hA : A ∈ 𝒮) {Z : (ℝ × ℝ) × ℝ → ℂ} (hZ : IsMomTest Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ∀ e f, ‖⟪J X (tst Z g) e, A f⟫_ℂ‖ ≤ C * Real.sqrt (∫ p in Prod.fst '' tsupport Z, g p ^ 2) * ‖e‖ * ‖f‖ := by
  have r0 : Rep X 𝒮 fun G e f => ⟪J X G e, A f⟫_ℂ := (Rep.base hA (coef_const 1)).congr fun G _ e f => by simp
  set D := Prod.fst '' tsupport Z with hD
  have hDc : IsCompact D := hZ.compact.isCompact.image continuous_fst
  -- the bound for the product of `g` with a test function that is supported in the support of `Z`
  have hb : ∀ {Φ : ((ℝ × ℝ) × ℝ → ℂ) → X.h → K → ℂ}, Rep X 𝒮 Φ → ∀ {Y : (ℝ × ℝ) × ℝ → ℂ}, IsMomTest Y → tsupport Y ⊆ tsupport Z →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ∀ e f, ‖Φ (fun q => lift g q * Y q) e f‖ ≤ C * Real.sqrt (∫ p in D, g p ^ 2) * ‖e‖ * ‖f‖ := by
    intro Φ hΦ Y hY hs
    obtain ⟨C, hC, h⟩ := hΦ.bound hZ.compact.isCompact hZ.pos
    obtain ⟨B, hB⟩ := hY.compact.exists_bound_of_continuous hY.smooth.continuous
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    refine ⟨C * B, by positivity, fun g hg e f => ?_⟩
    have hi : IntegrableOn (fun p => g p ^ 2) D := (hg.continuous.pow 2).continuousOn.integrableOn_compact hDc
    have e1 : (fun p => D.indicator (fun p => B * |g p|) p ^ 2) = D.indicator fun p => B ^ 2 * g p ^ 2 := by
      funext p; by_cases hp : p ∈ D
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_pow, sq_abs]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; simp
    have h1 := h (fun q => lift g q * Y q) (hY.mul (coef_lift hg)) ((tsupport_mul_subset_right (f := lift g) (g := Y)).trans hs) (D.indicator fun p => B * |g p|)
      (by rw [e1]; exact (integrable_indicator_iff hDc.measurableSet).2 (hi.const_mul _)) (fun q => by
        by_cases hq : q ∈ tsupport Z
        · have hq' : q.1 ∈ D := ⟨q, hq, rfl⟩
          rw [Set.indicator_of_mem hq', norm_mul, mul_comm]
          exact mul_le_mul (hB q) (by simp [lift]) (norm_nonneg _) hB0
        · rw [image_eq_zero_of_notMem_tsupport (f := Y) fun hh => hq (hs hh), mul_zero, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _) e f
    rw [e1, integral_indicator hDc.measurableSet, integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hB0] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring
  have s1 := tsupport_momD 1 Z
  have s0 := tsupport_momD 0 Z
  obtain ⟨C1, hC1, b1⟩ := hb ((r0.der h𝒮 0).der h𝒮 1) hZ subset_rfl
  obtain ⟨C2, hC2, b2⟩ := hb (r0.der h𝒮 0) (hZ.der 1) s1
  obtain ⟨C3, hC3, b3⟩ := hb (r0.der h𝒮 1) (hZ.der 0) s0
  obtain ⟨C4, hC4, b4⟩ := hb r0 ((hZ.der 1).der 0) ((tsupport_momD 0 _).trans s1)
  refine ⟨C1 + C2 + C3 + C4, by positivity, fun g hg e f => ?_⟩
  have hgc := coef_lift hg
  have t1 := ((hZ.mul hgc).der 1).der 0
  have t2 := ((hZ.der 1).mul hgc).der 0
  have t3 := ((hZ.der 0).mul hgc).der 1
  have t4 := ((hZ.der 1).der 0).mul hgc
  have hneg : ∀ {F : (ℝ × ℝ) × ℝ → ℂ}, IsMomTest F → J X (fun q => (-1) * F q) e = -J X F e := by
    intro F hF
    refine (J_unique X (hF.mul (coef_const (-1))) e (by rw [inner_neg_right, J_vac, neg_zero]) ?_).symm
    rw [map_neg]
    filter_upwards [toFun_J X hF e, Lp.coeFn_neg (X.toFun (J X F e))] with p h1 h2
    rw [h2, Pi.neg_apply, h1, fn_smul X _ (slice hF p)]; simp
  have h1 : J X (tst Z g) e = J X (momD 0 (momD 1 fun q => lift g q * Z q)) e + -J X (momD 0 fun q => lift g q * momD 1 Z q) e +
      -J X (momD 1 fun q => lift g q * momD 0 Z q) e + J X (fun q => lift g q * momD 0 (momD 1 Z) q) e := by
    have : tst Z g = fun q => momD 0 (momD 1 fun q => lift g q * Z q) q + (-1) * momD 0 (fun q => lift g q * momD 1 Z q) q + (-1) * momD 1 (fun q => lift g q * momD 0 Z q) q + lift g q * momD 0 (momD 1 Z) q :=
      funext fun q => mixed_rule hZ hgc q
    rw [this, J_add_fun X ((t1.add (t2.mul (coef_const (-1)))).add (t3.mul (coef_const (-1)))) t4, J_add_fun X (t1.add (t2.mul (coef_const (-1)))) (t3.mul (coef_const (-1))),
      J_add_fun X t1 (t2.mul (coef_const (-1))), hneg t2, hneg t3]
  rw [h1]
  simp only [inner_add_left, inner_neg_left]
  have a1 := b1 g hg e f
  have a2 := b2 g hg e f
  have a3 := b3 g hg e f
  have a4 := b4 g hg e f
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 ((norm_neg _).le.trans a2))) ((norm_neg _).le.trans a3))) a4)).trans (le_of_eq ?_)
  ring

/-- The average of the fibers of `A` over a square of the size `ε` at `P`. -/
noncomputable def avg {Z : (ℝ × ℝ) × ℝ → ℂ} (hZ : IsMomTest Z) (A : K →L[ℂ] T.H) (x : ℝ × (ℝ × ℝ)) : K →L[ℂ] X.h :=
  (ContinuousLinearMap.adjoint (JL X (tst_test hZ (stp_contDiff x.1 x.2)))).comp A

lemma inner_avg {Z : (ℝ × ℝ) × ℝ → ℂ} (hZ : IsMomTest Z) (A : K →L[ℂ] T.H) (x : ℝ × (ℝ × ℝ)) (e : X.h) (f : K) :
    ⟪e, avg hZ A x f⟫_ℂ = ⟪J X (tst Z (stp x.1 x.2)) e, A f⟫_ℂ := by
  unfold avg
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, JL_apply]

lemma avg_sub (h𝒮 : BoostSmooth 𝒮) {A : K →L[ℂ] T.H} (hA : A ∈ 𝒮) {Z : (ℝ × ℝ) × ℝ → ℂ} (hZ : IsMomTest Z) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ × (ℝ × ℝ),
    ‖(avg hZ A x - avg hZ A y : K →L[ℂ] X.h)‖ ≤ C * Real.sqrt (∫ p in Prod.fst '' tsupport Z, (stp x.1 x.2 p - stp y.1 y.2 p) ^ 2) := by
  obtain ⟨C, hC, h⟩ := sobolev (X := X) h𝒮 hA hZ
  refine ⟨C, hC, fun x y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_⟩
  set e : X.h := (avg hZ A x - avg hZ A y : K →L[ℂ] X.h) f with he
  have hx := stp_contDiff x.1 x.2
  have hy := stp_contDiff y.1 y.2
  have h1 := h (fun p => stp x.1 x.2 p - stp y.1 y.2 p) (hx.sub hy) e f
  have h2 : tst Z (fun p => stp x.1 x.2 p - stp y.1 y.2 p) = fun q => tst Z (stp x.1 x.2) q - tst Z (stp y.1 y.2) q := by
    have hs : ∀ (j : Fin 2) {c d : (ℝ × ℝ) × ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) c → ContDiff ℝ (⊤ : ℕ∞) d → momD j (fun q => c q - d q) = fun q => momD j c q - momD j d q := by
      intro j c d hc hd; funext q; unfold momD
      rw [fderiv_fun_sub (hc.differentiable (by simp) q) (hd.differentiable (by simp) q)]; rfl
    have hl : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) (lift g) := fun hg => Complex.ofRealCLM.contDiff.comp (hg.comp contDiff_fst)
    have hd : ∀ (j : Fin 2) {c : (ℝ × ℝ) × ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) c → ContDiff ℝ (⊤ : ℕ∞) (momD j c) := fun j c hc => (hc.fderiv_right (by simp)).clm_apply contDiff_const
    have e1 : lift (fun p => stp x.1 x.2 p - stp y.1 y.2 p) = fun q => lift (stp x.1 x.2) q - lift (stp y.1 y.2) q := by funext q; simp [lift]
    funext q
    unfold tst
    rw [e1, hs 1 (hl hx) (hl hy), hs 0 (hd 1 (hl hx)) (hd 1 (hl hy))]; ring
  rw [h2, J_sub_fun X (tst_test hZ hx) (tst_test hZ hy) (by rw [← h2]; exact tst_test hZ (hx.sub hy)), inner_sub_left, ← inner_avg hZ, ← inner_avg hZ, ← inner_sub_right] at h1
  have h3 : ‖⟪e, (avg hZ A x : K →L[ℂ] X.h) f - (avg hZ A y : K →L[ℂ] X.h) f⟫_ℂ‖ = ‖e‖ * ‖e‖ := by
    change ‖⟪e, e⟫_ℂ‖ = _
    rw [inner_self_c, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_two]
  rw [h3] at h1
  by_cases h0 : ‖e‖ = 0
  · rw [h0]; positivity
  · exact le_of_mul_le_mul_left (by linarith [h1]) ((norm_nonneg e).lt_of_ne' h0)

lemma avg_limit (h𝒮 : BoostSmooth 𝒮) {A : K →L[ℂ] T.H} (hA : A ∈ 𝒮) {Z : (ℝ × ℝ) × ℝ → ℂ} (hZ : IsMomTest Z) (P : ℝ × ℝ) :
    ∃ B : K →L[ℂ] X.h, Tendsto (avg hZ A) (sm P) (nhds B) := by
  obtain ⟨C, hC, h⟩ := avg_sub (X := X) h𝒮 hA hZ
  have hDc : IsCompact (Prod.fst '' tsupport Z) := hZ.compact.isCompact.image continuous_fst
  have ht := stp_tendsto_L2 P hDc
  have : (sm P).NeBot := by unfold sm; infer_instance
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun δ hδ => ?_⟩)
  have h1 : ∀ᶠ x in sm P, ∫ p in Prod.fst '' tsupport Z, (stp x.1 x.2 p - quad P p) ^ 2 < (δ / (C + 1)) ^ 2 / 4 := ht.eventually (Iio_mem_nhds (by positivity))
  refine ⟨avg hZ A '' {x | ∫ p in Prod.fst '' tsupport Z, (stp x.1 x.2 p - quad P p) ^ 2 < (δ / (C + 1)) ^ 2 / 4}, image_mem_map h1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [dist_eq_norm]
  refine (h x y).trans_lt ?_
  have hq : ∀ p, 0 ≤ quad P p ∧ quad P p ≤ 1 := fun p => by unfold quad; split_ifs <;> simp
  have hqm : Measurable (quad P) := Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)) measurable_const measurable_const
  have hi : ∀ x : ℝ × (ℝ × ℝ), IntegrableOn (fun p => (stp x.1 x.2 p - quad P p) ^ 2) (Prod.fst '' tsupport Z) := fun x => by
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const hDc.measure_lt_top.ne) (((stp_contDiff x.1 x.2).continuous.measurable.sub hqm).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h1 := stp_mem x.1 x.2 p
    have h2 := hq p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h2 : ∫ p in Prod.fst '' tsupport Z, (stp x.1 x.2 p - stp y.1 y.2 p) ^ 2 < (δ / (C + 1)) ^ 2 := by
    have h3 := integral_mono_of_nonneg (μ := volume.restrict (Prod.fst '' tsupport Z)) (Eventually.of_forall fun p => sq_nonneg (stp x.1 x.2 p - stp y.1 y.2 p)) (((hi x).const_mul 2).add ((hi y).const_mul 2))
      (Eventually.of_forall fun p => by simp only [Pi.add_apply]; nlinarith [sq_nonneg ((stp x.1 x.2 p - quad P p) + (stp y.1 y.2 p - quad P p))])
    simp only [Pi.add_apply] at h3
    rw [integral_add ((hi x).const_mul 2) ((hi y).const_mul 2), integral_const_mul, integral_const_mul] at h3
    have hx' : ∫ p in Prod.fst '' tsupport Z, (stp x.1 x.2 p - quad P p) ^ 2 < (δ / (C + 1)) ^ 2 / 4 := hx
    have hy' : ∫ p in Prod.fst '' tsupport Z, (stp y.1 y.2 p - quad P p) ^ 2 < (δ / (C + 1)) ^ 2 / 4 := hy
    linarith
  have h4 : Real.sqrt (∫ p in Prod.fst '' tsupport Z, (stp x.1 x.2 p - stp y.1 y.2 p) ^ 2) < δ / (C + 1) := (Real.sqrt_lt' (by positivity)).2 h2
  calc C * Real.sqrt (∫ p in Prod.fst '' tsupport Z, (stp x.1 x.2 p - stp y.1 y.2 p) ^ 2) ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_left h4.le hC
    _ < δ := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- **The fibers.** Let `A` be a compact operator into the smooth vectors of the boosts, with bounded masses and momenta. Its fibers are compact operators that depend continuously on the momentum. -/
theorem exists_fiber (h𝒮 : BoostSmooth 𝒮) {A : K →L[ℂ] T.H} (hA : A ∈ 𝒮) (hAc : IsCompactOperator A) {a B : ℝ} (ha : 0 < a) (haB : a < B)
    (hm : ∀ f, ∀ᵐ p, X.pr (Set.Icc a B) (X.toFun (A f) p) = X.toFun (A f) p) (hp : ∀ f, ∀ᵐ p, B < ‖p‖ → X.toFun (A f) p = 0) :
    ∃ Φ : ℝ × ℝ → K →L[ℂ] X.h, Continuous Φ ∧ HasCompactSupport Φ ∧ (∀ p, IsCompactOperator (Φ p)) ∧ ∀ f, ∀ᵐ p, X.toFun (A f) p = Φ p f := by
  have hB : 0 < B := ha.trans haB
  -- cutoffs in the momentum and in the mass
  let ζ : ContDiffBump (0 : ℝ × ℝ) := ⟨B + 2, B + 3, by linarith, by linarith⟩
  let ψ : ContDiffBump (0 : ℝ × ℝ) := ⟨B, B + 1, hB, by linarith⟩
  let χ : ContDiffBump ((a + B) / 2) := ⟨(B - a) / 2, B / 2, by linarith, by linarith⟩
  let Z : (ℝ × ℝ) × ℝ → ℂ := fun q => ((ζ q.1 * χ q.2 : ℝ) : ℂ)
  have hZs : tsupport Z ⊆ Metric.closedBall 0 (B + 3) ×ˢ Metric.closedBall ((a + B) / 2) (B / 2) := by
    refine closure_minimal (fun q hq => ?_) (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    have hq : ((ζ q.1 * χ q.2 : ℝ) : ℂ) ≠ 0 := hq
    have h0 : ζ q.1 * χ q.2 ≠ 0 := by exact_mod_cast hq
    have h1 : q.1 ∈ Function.support ζ := fun h => h0 (by rw [h, zero_mul])
    have h2 : q.2 ∈ Function.support χ := fun h => h0 (by rw [h, mul_zero])
    rw [ζ.support_eq] at h1
    rw [χ.support_eq] at h2
    exact ⟨Metric.ball_subset_closedBall h1, Metric.ball_subset_closedBall h2⟩
  have hZ : IsMomTest Z :=
    { smooth := Complex.ofRealCLM.contDiff.comp ((ζ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd))
      compact := IsCompact.of_isClosed_subset ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (isClosed_tsupport _) hZs
      pos := fun q hq => by
        have h1 := (hZs hq).2
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h1
        change 0 < q.2
        linarith [h1.1] }
  -- the limits of the averages
  let F : ℝ × (ℝ × ℝ) → K →L[ℂ] X.h := avg hZ A
  have hsm : ∀ P, nhdsWithin ((0 : ℝ), P) {x | 0 < x.1} = sm P := fun P => by
    have : {x : ℝ × (ℝ × ℝ) | 0 < x.1} = Set.Ioi 0 ×ˢ Set.univ := by ext x; simp
    rw [this, nhdsWithin_prod_eq, nhdsWithin_univ]; rfl
  have hlim : ∀ P, ∃ L, Tendsto F (nhdsWithin ((0 : ℝ), P) {x | 0 < x.1}) (nhds L) := fun P => by rw [hsm]; exact avg_limit h𝒮 hA hZ P
  let Ψ : ℝ × ℝ → K →L[ℂ] X.h := fun P => extendFrom {x | 0 < x.1} F (0, P)
  have hΨ : ∀ P, Tendsto F (sm P) (nhds (Ψ P)) := fun P => by rw [← hsm]; exact tendsto_extendFrom (hlim P)
  have hΨc : Continuous Ψ := by
    have hcl : {x : ℝ × (ℝ × ℝ) | x.1 = 0} ⊆ closure {x | 0 < x.1} := by
      rintro ⟨e, P⟩ he
      have he : e = 0 := he
      subst he
      have : (nhdsWithin ((0 : ℝ), P) {x | 0 < x.1}).NeBot := by rw [hsm]; unfold sm; infer_instance
      exact mem_closure_iff_nhdsWithin_neBot.2 this
    have h1 := continuousOn_extendFrom (f := F) hcl (by
      rintro ⟨e, P⟩ he
      have he : e = 0 := he
      subst he; exact hlim P)
    exact h1.comp_continuous (f := fun P : ℝ × ℝ => ((0 : ℝ), P)) (by fun_prop) fun P => rfl
  have hΨk : ∀ P, IsCompactOperator (Ψ P) := fun P => by
    have : (sm P).NeBot := by unfold sm; infer_instance
    exact isCompactOperator_of_tendsto (hΨ P) (Eventually.of_forall fun x => hAc.clm_comp _)
  refine ⟨fun P => ψ P • Ψ P, ψ.continuous.smul hΨc, ψ.hasCompactSupport.smul_right, fun P => (hΨk P).smul (ψ P), fun f => ?_⟩
  -- the averages of the wave function
  set u := X.toFun (A f) with hu
  have hli : LocallyIntegrable (u : ℝ × ℝ → X.h) := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hχm : BddMeas fun m => (χ m : ℂ) := ⟨(Complex.continuous_ofReal.comp χ.continuous).measurable, 1, fun m => by
    rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]; exact χ.le_one⟩
  have hχ1 : ∀ m ∈ Set.Icc a B, (χ m : ℂ) = 1 := fun m hm => by
    rw [χ.one_of_mem_closedBall, Complex.ofReal_one]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((B - a) / 2) ≤ m - (a + B) / 2 ∧ m - (a + B) / 2 ≤ (B - a) / 2
    constructor <;> [linarith [hm.1]; linarith [hm.2]]
  have havg : ∀ P : ℝ × ℝ, ‖P‖ ≤ B + 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → F (ε, P) f = ∫ p, ker ε P p • (u : ℝ × ℝ → X.h) p := by
    intro P hPB ε hε hε1
    refine ext_inner_left ℂ fun e => ?_
    have hki : Integrable fun p => ker ε P p • (u : ℝ × ℝ → X.h) p :=
      hli.integrable_smul_left_of_hasCompactSupport (ker_continuous ε P) (HasCompactSupport.intro (isCompact_closedBall P ε) fun _ hx => ker_zero hε hx)
    rw [← integral_inner hki, inner_avg hZ A (ε, P) e f, J_inner X (tst_test hZ (stp_contDiff ε P))]
    refine integral_congr_ae ?_
    filter_upwards [hm f] with p hpm
    have e1 : (fun m : ℝ => tst Z (stp ε P) (p, m)) = fun m => (ker ε P p : ℂ) * (χ m : ℂ) := by
      funext m
      have e2 : (ker ε P p : ℂ) * (χ m : ℂ) = ker ε P p * Z (p, m) := by
        by_cases hk : p ∈ Metric.closedBall P ε
        · have h1 : ζ p = 1 := ζ.one_of_mem_closedBall (by
            rw [mem_closedBall_zero_iff]
            rw [Metric.mem_closedBall, dist_eq_norm] at hk
            change ‖p‖ ≤ B + 2
            have := norm_add_le (p - P) P
            rw [sub_add_cancel] at this
            linarith)
          change _ = _ * ((ζ p * χ m : ℝ) : ℂ)
          rw [h1, one_mul]
        · rw [ker_zero hε hk]; simp
      rw [e2]
      by_cases hm0 : 0 < m
      · unfold tst
        rw [lift_mixed ε P (q := (p, m)) hm0]
      · have h0 : Z (p, m) = 0 := test_zero hZ (q := (p, m)) hm0
        unfold tst; rw [h0, mul_zero, mul_zero]
    change ⟪X.fn (fun m : ℝ => tst Z (stp ε P) (p, m)) e, u p⟫_ℂ = ⟪e, ker ε P p • u p⟫_ℂ
    have e3 : ker ε P p • u p = ((ker ε P p : ℝ) : ℂ) • u p := (Complex.coe_smul _ _).symm
    rw [e1, fn_smul X _ hχm, _root_.smul_apply, inner_smul_left, fn_symm X hχm (fun m => Complex.conj_ofReal _), fn_eq_self X hχm measurableSet_Icc hχ1 hpm, Complex.conj_ofReal, e3, inner_smul_right]
  filter_upwards [ker_ae_tendsto hli, hp f] with P hP hP0
  have hval : ‖P‖ ≤ B + 1 → Ψ P f = u P := by
    intro hPB
    have h1 : Tendsto (fun ε : ℝ => (ε, P)) (nhdsWithin 0 (Set.Ioi 0)) (sm P) := tendsto_id.prodMk tendsto_const_nhds
    have h2 : Tendsto (fun ε : ℝ => F (ε, P) f) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ψ P f)) :=
      ((ContinuousLinearMap.apply ℂ X.h f).continuous.tendsto _).comp ((hΨ P).comp h1)
    refine tendsto_nhds_unique h2 (hP.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with ε h3 h4
    exact (havg P hPB ε h3 (le_of_lt h4)).symm
  change u P = (ψ P • Ψ P) f
  rw [_root_.smul_apply]
  by_cases hPB : B < ‖P‖
  · rw [show u P = 0 from hP0 hPB]
    by_cases h4 : ‖P‖ ≤ B + 1
    · rw [hval h4, show u P = 0 from hP0 hPB, smul_zero]
    · rw [ψ.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 h4).le), zero_smul]
  · have h5 : ‖P‖ ≤ B := not_lt.1 hPB
    rw [ψ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact h5), one_smul, hval (by linarith)]

end

end IsingCompleteness.Fib
