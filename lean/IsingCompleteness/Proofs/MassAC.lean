-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import IsingCompleteness.Defs.Theory

/-!
# The mass of several free particles has an absolutely continuous distribution
-/

@[expose] public section

namespace IsingCompleteness
open MeasureTheory

private lemma mac_cone_add {a₁ a₂ b₁ b₂ e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g)
    (ha : a₁ ^ 2 + a₂ ^ 2 ≤ e ^ 2) (hb : b₁ ^ 2 + b₂ ^ 2 ≤ g ^ 2) :
    0 ≤ e + g ∧ (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 ≤ (e + g) ^ 2 := by
  have h1 : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (e * g) ^ 2 := by
    calc (a₁ * b₁ + a₂ * b₂) ^ 2
        ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
          nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
      _ ≤ e ^ 2 * g ^ 2 := mul_le_mul ha hb (by positivity) (by positivity)
      _ = (e * g) ^ 2 := by ring
  have h2 : a₁ * b₁ + a₂ * b₂ ≤ e * g :=
    le_trans (le_abs_self _) (abs_le_of_sq_le_sq h1 (mul_nonneg he hg))
  exact ⟨add_nonneg he hg, by nlinarith [h2, ha, hb]⟩

private lemma mac_cone_sum {ι : Type} (s : Finset ι) (x y e : ι → ℝ)
    (h : ∀ i, 0 ≤ e i ∧ x i ^ 2 + y i ^ 2 ≤ e i ^ 2) :
    0 ≤ ∑ i ∈ s, e i ∧ (∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2 ≤ (∑ i ∈ s, e i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact mac_cone_add (h a).1 ih.1 (h a).2 ih.2

/-- The tangent of the hyperbola `x² = c + u²` lies strictly below it. -/
private lemma mac_tangent {c u v x y w : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hx2 : x ^ 2 = c + u ^ 2) (hy2 : y ^ 2 = c + v ^ 2) (hw : w * x = u) (huv : u ≠ v) :
    x + w * (v - u) < y := by
  have h1 : (c + u * v) ^ 2 < (x * y) ^ 2 := by
    have h2 : (x * y) ^ 2 - (c + u * v) ^ 2 = c * (u - v) ^ 2 := by
      rw [mul_pow, hx2, hy2]; ring
    have h3 : 0 < c * (u - v) ^ 2 :=
      mul_pos hc (by have := sub_ne_zero.2 huv; positivity)
    exact sub_pos.1 (by rw [h2]; exact h3)
  have h4 : c + u * v < x * y :=
    lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h1 (mul_pos hx hy).le)
  have h5 : x * (x + w * (v - u)) = c + u * v := by
    linear_combination hx2 + (v - u) * hw
  have h6 : x * (x + w * (v - u)) < x * y := by rw [h5]; exact h4
  exact lt_of_mul_lt_mul_left h6 hx.le

private lemma mac_convex {c b B Q K s t x y w : ℝ} (hc : 0 < c) (hB : 0 < B) (hx : 0 < x)
    (hy : 0 < y) (hx2 : x ^ 2 = c + (s + b) ^ 2) (hy2 : y ^ 2 = c + (t + b) ^ 2)
    (hw : w * x = s + b) (hst : s ≠ t) :
    ((x + B) ^ 2 - (s + Q) ^ 2 - K) + (2 * (x + B) * w - 2 * (s + Q)) * (t - s) <
      (y + B) ^ 2 - (t + Q) ^ 2 - K := by
  have h1 : x + w * ((t + b) - (s + b)) < y :=
    mac_tangent hc hx hy hx2 hy2 hw (fun h => hst (add_right_cancel h))
  have h2 : 0 < 2 * B * (y - (x + w * ((t + b) - (s + b)))) :=
    mul_pos (mul_pos two_pos hB) (sub_pos.2 h1)
  have h3 : ((y + B) ^ 2 - (t + Q) ^ 2 - K) -
      (((x + B) ^ 2 - (s + Q) ^ 2 - K) + (2 * (x + B) * w - 2 * (s + Q)) * (t - s)) =
      2 * B * (y - (x + w * ((t + b) - (s + b)))) := by
    linear_combination hy2 - hx2 - 2 * (t - s) * hw
  exact sub_pos.1 (by rw [h3]; exact h2)

private lemma mac_injOn_pos {f f' : ℝ → ℝ}
    (hlt : ∀ s t, s ≠ t → f s + f' s * (t - s) < f t) : Set.InjOn f {t | 0 < f' t} := by
  intro s hs t ht hst
  have hs' : 0 < f' s := hs
  have ht' : 0 < f' t := ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hlt s t hne
    have h2 := mul_pos hs' (sub_pos.2 h)
    linarith
  · have h1 := hlt t s (Ne.symm hne)
    have h2 := mul_pos ht' (sub_pos.2 h)
    linarith

private lemma mac_injOn_neg {f f' : ℝ → ℝ}
    (hlt : ∀ s t, s ≠ t → f s + f' s * (t - s) < f t) : Set.InjOn f {t | f' t < 0} := by
  intro s hs t ht hst
  have hs' : f' s < 0 := hs
  have ht' : f' t < 0 := ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hlt t s (Ne.symm hne)
    have h2 := mul_pos_of_neg_of_neg ht' (sub_neg.2 h)
    linarith
  · have h1 := hlt s t hne
    have h2 := mul_pos_of_neg_of_neg hs' (sub_neg.2 h)
    linarith

private lemma mac_subsingleton_zero {f f' : ℝ → ℝ}
    (hlt : ∀ s t, s ≠ t → f s + f' s * (t - s) < f t) : Set.Subsingleton {t | f' t = 0} := by
  intro s hs t ht
  have hs' : f' s = 0 := hs
  have ht' : f' t = 0 := ht
  by_contra hne
  have h1 := hlt s t hne
  have h2 := hlt t s (Ne.symm hne)
  rw [hs', zero_mul, add_zero] at h1
  rw [ht', zero_mul, add_zero] at h2
  exact lt_asymm h1 h2

/-- A function above its tangents pulls null sets back to null sets, also after a square root. -/
private lemma mac_null {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hlt : ∀ s t, s ≠ t → f s + f' s * (t - s) < f t) (h0 : ∀ t, 0 ≤ f t)
    {N : Set ℝ} (hN : MeasurableSet N) (hN0 : (volume : Measure ℝ) N = 0) :
    (volume : Measure ℝ) {t | Real.sqrt (f t) ∈ N} = 0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hf' : Measurable f' := by
    have h : f' = deriv f := funext fun t => (hd t).deriv.symm
    rw [h]
    exact measurable_deriv f
  have hmeas : Measurable fun t => ENNReal.ofReal |f' t| := by
    first
      | exact (continuous_abs.measurable.comp hf').ennreal_ofReal
      | exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf')
      | fun_prop
  have hAm : MeasurableSet {t | Real.sqrt (f t) ∈ N} :=
    (Real.continuous_sqrt.comp hcont).measurable hN
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ 2) N := by
    first
      | fun_prop
      | exact fun x _ => (hasDerivAt_pow 2 x).differentiableAt.differentiableWithinAt
  have hsq : (volume : Measure ℝ) ((fun x : ℝ => x ^ 2) '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hN0
  have piece : ∀ S : Set ℝ, MeasurableSet S → Set.InjOn f S → (∀ t ∈ S, f' t ≠ 0) →
      (volume : Measure ℝ) ({t | Real.sqrt (f t) ∈ N} ∩ S) = 0 := by
    intro S hS hinj hne
    have hm : MeasurableSet ({t | Real.sqrt (f t) ∈ N} ∩ S) := hAm.inter hS
    have hsub : f '' ({t | Real.sqrt (f t) ∈ N} ∩ S) ⊆ (fun x : ℝ => x ^ 2) '' N := by
      rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
      exact ⟨Real.sqrt (f t), ht, Real.sq_sqrt (h0 t)⟩
    have him : (volume : Measure ℝ) (f '' ({t | Real.sqrt (f t) ∈ N} ∩ S)) = 0 :=
      measure_mono_null hsub hsq
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hm
      (fun t _ => (hd t).hasDerivWithinAt) (hinj.mono Set.inter_subset_right) (fun _ => 1)
    rw [setLIntegral_measure_zero _ _ him] at h1
    simp only [mul_one] at h1
    have h2 := (lintegral_eq_zero_iff hmeas).1 h1.symm
    have h2' : ∀ᵐ t ∂((volume : Measure ℝ).restrict ({t | Real.sqrt (f t) ∈ N} ∩ S)),
        ENNReal.ofReal |f' t| = 0 := by
      filter_upwards [h2] with t ht
      exact ht
    have h3 := (ae_restrict_iff' hm).1 h2'
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h3] with t ht hmem
    have h4 : ENNReal.ofReal |f' t| = 0 := ht hmem
    have h5 : |f' t| ≤ 0 := ENNReal.ofReal_eq_zero.1 h4
    exact hne t hmem.2 (abs_nonpos_iff.1 h5)
  have hP := piece {t | 0 < f' t} (measurableSet_lt measurable_const hf')
    (mac_injOn_pos hlt) (fun t ht => (show 0 < f' t from ht).ne')
  have hM := piece {t | f' t < 0} (measurableSet_lt hf' measurable_const)
    (mac_injOn_neg hlt) (fun t ht => (show f' t < 0 from ht).ne)
  have hZ : (volume : Measure ℝ) {t | f' t = 0} = 0 :=
    (mac_subsingleton_zero hlt).measure_zero volume
  refine measure_mono_null ?_ (measure_union_null hP (measure_union_null hM hZ))
  intro t ht
  rcases lt_trichotomy (f' t) 0 with h | h | h
  · exact Or.inr (Or.inl ⟨ht, h⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inl ⟨ht, h⟩

private lemma mac_hasDerivAt {c : ℝ} (hc : 0 < c) (b B Q K t : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (c + (t + b) ^ 2) + B) ^ 2 - (t + Q) ^ 2 - K)
      (2 * (Real.sqrt (c + (t + b) ^ 2) + B) * ((t + b) / Real.sqrt (c + (t + b) ^ 2)) -
        2 * (t + Q)) t := by
  have hlin : ∀ a : ℝ, HasDerivAt (fun t : ℝ => (t + a) ^ 2) (2 * (t + a)) t := by
    intro a
    have h : HasDerivAt (fun t : ℝ => (t + a) ^ 2) _ t :=
      ((hasDerivAt_id' t).add_const a).fun_pow 2
    exact h.congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => c + (t + b) ^ 2) (2 * (t + b)) t := (hlin b).const_add c
  have hne : c + (t + b) ^ 2 ≠ 0 := by positivity
  have hr : HasDerivAt (fun t : ℝ => Real.sqrt (c + (t + b) ^ 2) + B)
      ((t + b) / Real.sqrt (c + (t + b) ^ 2)) t :=
    ((h1.sqrt hne).add_const B).congr_deriv (mul_div_mul_left _ _ two_ne_zero)
  have hr2 : HasDerivAt (fun t : ℝ => (Real.sqrt (c + (t + b) ^ 2) + B) ^ 2)
      (2 * (Real.sqrt (c + (t + b) ^ 2) + B) *
        ((t + b) / Real.sqrt (c + (t + b) ^ 2))) t := by
    have h : HasDerivAt (fun t : ℝ => (Real.sqrt (c + (t + b) ^ 2) + B) ^ 2) _ t := hr.fun_pow 2
    refine h.congr_deriv ?_
    first
      | (simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; done)
      | (norm_num; done)
      | (push_cast; ring)
  exact (hr2.fun_sub (hlin Q)).sub_const K

private lemma mac_line {c B : ℝ} (hc : 0 < c) (hB : 0 < B) (b Q K : ℝ)
    (h0 : ∀ t : ℝ, 0 ≤ (Real.sqrt (c + (t + b) ^ 2) + B) ^ 2 - (t + Q) ^ 2 - K)
    {N : Set ℝ} (hN : MeasurableSet N) (hN0 : (volume : Measure ℝ) N = 0) :
    (volume : Measure ℝ)
      {t | Real.sqrt ((Real.sqrt (c + (t + b) ^ 2) + B) ^ 2 - (t + Q) ^ 2 - K) ∈ N} = 0 := by
  have hpos : ∀ t : ℝ, 0 < c + (t + b) ^ 2 := fun t => by positivity
  refine mac_null (f := fun t : ℝ => (Real.sqrt (c + (t + b) ^ 2) + B) ^ 2 - (t + Q) ^ 2 - K)
    (f' := fun t : ℝ => 2 * (Real.sqrt (c + (t + b) ^ 2) + B) *
      ((t + b) / Real.sqrt (c + (t + b) ^ 2)) - 2 * (t + Q))
    (fun t => mac_hasDerivAt hc b B Q K t) ?_ h0 hN hN0
  intro s t hst
  exact mac_convex hc hB (Real.sqrt_pos.2 (hpos s)) (Real.sqrt_pos.2 (hpos t))
    (Real.sq_sqrt (hpos s).le) (Real.sq_sqrt (hpos t).le)
    (div_mul_cancel₀ _ (Real.sqrt_pos.2 (hpos s)).ne') hst

private lemma mac_omega_pos {m : ℝ} (hm : 0 < m) (p : ℝ × ℝ) : 0 < omega m p := by
  have h : 0 < m ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  exact Real.sqrt_pos.2 h

private lemma mac_omega_sq (m : ℝ) (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ omega m p ^ 2 := by
  have h : 0 ≤ m ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  have h1 : omega m p ^ 2 = m ^ 2 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt h
  rw [h1]
  nlinarith [sq_nonneg m]

private lemma mac_measurable (n : ℕ) (μ : Fin n → ℝ) :
    Measurable (fun p : Fin n → ℝ × ℝ =>
      mass (∑ i, (p i).1, ∑ i, (p i).2, ∑ i, omega (μ i) (p i))) := by
  have h : Continuous (fun p : Fin n → ℝ × ℝ =>
      Real.sqrt ((∑ i, Real.sqrt (μ i ^ 2 + (p i).1 ^ 2 + (p i).2 ^ 2)) ^ 2 -
        ((∑ i, (p i).1) ^ 2 + (∑ i, (p i).2) ^ 2))) := by
    fun_prop
  exact h.measurable

/-- The sums over the particles along the line in the direction of the first component of the
momentum number `i₀`. -/
private lemma mac_split {n : ℕ} (i₀ : Fin n) (p : Fin n → ℝ × ℝ) (t : ℝ)
    (g : Fin n → ℝ × ℝ → ℝ) :
    ∑ i, g i ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i) =
      g i₀ ((p i₀).1 + t, (p i₀).2) + ∑ i ∈ Finset.univ.erase i₀, g i (p i) := by
  have h0 : (p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i₀ =
      ((p i₀).1 + t, (p i₀).2) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
    exact Prod.ext (by simp) (by simp)
  have h1 : ∀ i, i ≠ i₀ →
      (p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i = p i := by
    intro i hi
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, add_zero]
  refine (Finset.add_sum_erase Finset.univ
    (fun i => g i ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i))
    (Finset.mem_univ i₀)).symm.trans ?_
  refine congrArg₂ (fun x y : ℝ => x + y) (congrArg (g i₀) h0) ?_
  exact Finset.sum_congr rfl fun i hi => congrArg (g i) (h1 i (Finset.ne_of_mem_erase hi))

/-- The mass of `n ≥ 2` particles with positive masses `μ i` and the momenta `p i` maps the null sets of the line to null sets of momenta. -/
theorem mass_absolutelyContinuous (n : ℕ) (hn : 2 ≤ n) (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) :
    (volume : Measure (Fin n → ℝ × ℝ)).map (fun p => mass (∑ i, (p i).1, ∑ i, (p i).2, ∑ i, omega (μ i) (p i))) ≪ (volume : Measure ℝ) := by
  have hmeas := mac_measurable n μ
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hmeas hN]
  have i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, i₁ ≠ i₀ := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne i₀
  haveI hH2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  haveI hHn : (volume : Measure (Fin n → ℝ × ℝ)).IsAddHaarMeasure := by
    rw [volume_pi]
    infer_instance
  rw [measure_eq_zero_iff_ae_notMem]
  refine ae_mem_of_ae_add_linearMap_mem
    (LinearMap.toSpanSingleton ℝ (Fin n → ℝ × ℝ) (Pi.single i₀ ((1 : ℝ), (0 : ℝ))))
    (volume : Measure ℝ) (volume : Measure (Fin n → ℝ × ℝ))
    (s := ((fun p : Fin n → ℝ × ℝ =>
      mass (∑ i, (p i).1, ∑ i, (p i).2, ∑ i, omega (μ i) (p i))) ⁻¹' N)ᶜ)
    (hmeas hN).compl ?_
  intro p
  have hc : 0 < μ i₀ ^ 2 + (p i₀).2 ^ 2 := by
    have := hμ i₀
    positivity
  have hB : 0 < ∑ i ∈ Finset.univ.erase i₀, omega (μ i) (p i) :=
    Finset.sum_pos (fun i _ => mac_omega_pos (hμ i) (p i))
      ⟨i₁, Finset.mem_erase.2 ⟨hi₁, Finset.mem_univ i₁⟩⟩
  -- the square of the mass along the line
  have hsq : ∀ t : ℝ,
      (∑ i, omega (μ i) ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i)) ^ 2 -
        ((∑ i, ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).1) ^ 2 +
         (∑ i, ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).2) ^ 2) =
      (Real.sqrt ((μ i₀ ^ 2 + (p i₀).2 ^ 2) + (t + (p i₀).1) ^ 2) +
          ∑ i ∈ Finset.univ.erase i₀, omega (μ i) (p i)) ^ 2 -
        (t + ((p i₀).1 + ∑ i ∈ Finset.univ.erase i₀, (p i).1)) ^ 2 -
        ((p i₀).2 + ∑ i ∈ Finset.univ.erase i₀, (p i).2) ^ 2 := by
    intro t
    have e1 : ∑ i, ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).1 =
        ((p i₀).1 + t) + ∑ i ∈ Finset.univ.erase i₀, (p i).1 :=
      mac_split i₀ p t (fun _ q => q.1)
    have e2 : ∑ i, ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).2 =
        (p i₀).2 + ∑ i ∈ Finset.univ.erase i₀, (p i).2 :=
      mac_split i₀ p t (fun _ q => q.2)
    have e3 : ∑ i, omega (μ i)
          ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i) =
        omega (μ i₀) ((p i₀).1 + t, (p i₀).2) +
          ∑ i ∈ Finset.univ.erase i₀, omega (μ i) (p i) :=
      mac_split i₀ p t (fun i q => omega (μ i) q)
    have e4 : omega (μ i₀) ((p i₀).1 + t, (p i₀).2) =
        Real.sqrt ((μ i₀ ^ 2 + (p i₀).2 ^ 2) + (t + (p i₀).1) ^ 2) := by
      have h : μ i₀ ^ 2 + ((p i₀).1 + t) ^ 2 + (p i₀).2 ^ 2 =
          (μ i₀ ^ 2 + (p i₀).2 ^ 2) + (t + (p i₀).1) ^ 2 := by ring
      exact congrArg Real.sqrt h
    rw [e1, e2, e3, e4]
    ring
  have h0 : ∀ t : ℝ,
      0 ≤ (Real.sqrt ((μ i₀ ^ 2 + (p i₀).2 ^ 2) + (t + (p i₀).1) ^ 2) +
          ∑ i ∈ Finset.univ.erase i₀, omega (μ i) (p i)) ^ 2 -
        (t + ((p i₀).1 + ∑ i ∈ Finset.univ.erase i₀, (p i).1)) ^ 2 -
        ((p i₀).2 + ∑ i ∈ Finset.univ.erase i₀, (p i).2) ^ 2 := by
    intro t
    rw [← hsq t]
    have hcone := mac_cone_sum Finset.univ
      (fun i => ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).1)
      (fun i => ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).2)
      (fun i => omega (μ i) ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i))
      (fun i => ⟨(mac_omega_pos (hμ i) _).le, mac_omega_sq (μ i) _⟩)
    exact sub_nonneg.2 hcone.2
  have hline := mac_line hc hB (p i₀).1 ((p i₀).1 + ∑ i ∈ Finset.univ.erase i₀, (p i).1)
    (((p i₀).2 + ∑ i ∈ Finset.univ.erase i₀, (p i).2) ^ 2) h0 hN hN0
  rw [measure_eq_zero_iff_ae_notMem] at hline
  filter_upwards [hline] with t ht
  rw [Set.mem_compl_iff]
  intro hmem
  apply ht
  try rw [LinearMap.toSpanSingleton_apply] at hmem
  have hmem' : Real.sqrt
      ((∑ i, omega (μ i) ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i)) ^ 2 -
        ((∑ i, ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).1) ^ 2 +
         (∑ i, ((p + t • (Pi.single i₀ ((1 : ℝ), (0 : ℝ)) : Fin n → ℝ × ℝ)) i).2) ^ 2)) ∈ N :=
    hmem
  rw [hsq t] at hmem'
  exact hmem'

end IsingCompleteness
