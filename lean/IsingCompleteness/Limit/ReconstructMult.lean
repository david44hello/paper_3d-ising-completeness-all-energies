-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.SpanEuclid
public import IsingCompleteness.Limit.ReconstructSchwartz

/-!
# The multipliers of ordered Euclidean products are Schwartz functions

The combinations of the products `∏ θ_l (s_l) · ∏ L f_l (k_l)`, where `L` is the Laplace-Fourier transform, are closed under derivatives
and under the multiplication by the coordinates, and they are bounded. So they are Schwartz functions.
-/

@[expose] public section

namespace IsingCompleteness.Rec
open scoped BigOperators SchwartzMap ContDiff
open MeasureTheory Filter Topology IsingCompleteness.Span

/-! ### Cutoffs -/

/-- Smooth functions of polynomial growth that vanish below `-1`. -/
structure Adm (θ : ℝ → ℝ) : Prop where
  temp : Function.HasTemperateGrowth θ
  zero : ∀ s ≤ -1, θ s = 0

lemma adm_of {θ : ℝ → ℝ} {r : ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) θ) (h1 : ∀ s, r ≤ s → θ s = 1) (h0 : ∀ s ≤ -1, θ s = 0) : Adm θ := by
  refine ⟨?_, h0⟩
  have hc : HasCompactSupport (fderiv ℝ θ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := r)) fun s hs => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · have : θ =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with u hu
        exact h0 u (le_of_lt hu)
      rw [this.fderiv_eq]
      simp
    · have : θ =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        exact h1 u (le_of_lt hu)
      rw [this.fderiv_eq]
      simp
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := r)).exists_bound_of_continuousOn h.continuous.continuousOn
  refine Function.HasTemperateGrowth.of_fderiv (hc.hasTemperateGrowth (h.fderiv_right (by simp))) (h.differentiable (by simp))
    (k := 0) (C := max C 1) fun s => ?_
  rw [pow_zero, mul_one]
  by_cases hs : s ∈ Set.Icc (-1) r
  · exact (hC s hs).trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [h0 s hs.le, norm_zero]; positivity
    · rw [h1 s hs.le, norm_one]; exact le_max_right _ _

lemma Adm.smooth {θ : ℝ → ℝ} (h : Adm θ) : ContDiff ℝ ∞ θ := h.temp.1

lemma Adm.deriv {θ : ℝ → ℝ} (h : Adm θ) : Adm (deriv θ) := by
  have hs : ContDiff ℝ ∞ (_root_.deriv θ) := (contDiff_infty_iff_deriv.mp h.smooth).2
  refine ⟨⟨hs, fun m => ?_⟩, fun s hs' => ?_⟩
  · obtain ⟨k, C, hC⟩ := h.temp.2 (m + 1)
    refine ⟨k, C, fun x => ?_⟩
    have := hC x
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at this
  · have h1 : Set.Iio (-1 : ℝ) ⊆ {s | _root_.deriv θ s = 0} := by
      intro u hu
      have : θ =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hu] with v hv
        exact h.zero v (le_of_lt hv)
      change _root_.deriv θ u = 0
      rw [this.deriv_eq]
      simp
    have h2 := closure_minimal h1 (isClosed_eq hs.continuous continuous_const)
    rw [closure_Iio] at h2
    exact h2 hs'

lemma Adm.mul_id {θ : ℝ → ℝ} (h : Adm θ) : Adm fun s => s * θ s :=
  ⟨Function.HasTemperateGrowth.id'.mul h.temp, fun s hs => by rw [h.zero s hs, mul_zero]⟩

lemma Adm.bound {θ : ℝ → ℝ} (h : Adm θ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, -1 < s → |θ s| * Real.exp (-(ε * (s + 1))) ≤ C := by
  obtain ⟨k, C, hC⟩ := h.temp.2 0
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨C * (k.factorial / ε ^ k * Real.exp (2 * ε)), by positivity, fun s hs => ?_⟩
  have h1 : |θ s| ≤ C * (s + 3) ^ k := by
    have h2 := hC s
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC0)
    have : |s| ≤ s + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have h2 : (s + 3) ^ k ≤ k.factorial / ε ^ k * Real.exp (ε * (s + 3)) := by
    have h3 := Real.pow_div_factorial_le_exp (ε * (s + 3)) (by nlinarith) k
    rw [mul_pow, div_le_iff₀ (by positivity)] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc |θ s| * Real.exp (-(ε * (s + 1))) ≤ C * (k.factorial / ε ^ k * Real.exp (ε * (s + 3))) * Real.exp (-(ε * (s + 1))) := by
        refine mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hC0)) (Real.exp_pos _).le
    _ = C * (k.factorial / ε ^ k * (Real.exp (ε * (s + 3)) * Real.exp (-(ε * (s + 1))))) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 4
        ring

/-! ### The transform of one test -/

lemma LkL_symm (k x : Vec3) : LkL k x = LkL x k := by
  change ((-(x.2.2 * k.2.2) : ℝ) : ℂ) + -(Complex.I * ((k.1 * x.1 + k.2.1 * x.2.1 : ℝ) : ℂ)) =
    ((-(k.2.2 * x.2.2) : ℝ) : ℂ) + -(Complex.I * ((x.1 * k.1 + x.2.1 * k.2.1 : ℝ) : ℂ))
  push_cast
  ring

lemma continuous_LkL : Continuous fun x : Vec3 => LkL x := by
  refine continuous_clm_apply.mpr fun y => ?_
  simp only [fun x => LkL_symm x y]
  exact (LkL y).continuous

/-- The product with a linear function. -/
def mulL (c : Vec3 →L[ℝ] ℝ) (f : Vec3 → ℝ) (x : Vec3) : ℝ := c x * f x

lemma mulL_supp (c : Vec3 →L[ℝ] ℝ) (f : Vec3 → ℝ) : tsupport (mulL c f) ⊆ tsupport f := tsupport_mul_subset_right

lemma mulL_test (c : Vec3 →L[ℝ] ℝ) {f : Vec3 → ℝ} (hf : IsTest f) : IsTest (mulL c f) :=
  ⟨c.contDiff.mul hf.1, hf.2.mul_left⟩

/-- The coordinates. -/
noncomputable def xc : Fin 3 → Vec3 →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ), (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))]

lemma xc_zero (x : Vec3) : xc 0 x = x.1 := rfl
lemma xc_one (x : Vec3) : xc 1 x = x.2.1 := rfl
lemma xc_two (x : Vec3) : xc 2 x = x.2.2 := rfl

/-- The factors of the derivative of the kernel. -/
noncomputable def fac : Fin 3 → ℂ := ![-Complex.I, -Complex.I, -1]

lemma LkL_eq (x w : Vec3) : LkL x w = ∑ j, fac j * (xc j w : ℂ) * (xc j x : ℂ) := by
  rw [Fin.sum_univ_three]
  change ((-(w.2.2 * x.2.2) : ℝ) : ℂ) + -(Complex.I * ((x.1 * w.1 + x.2.1 * w.2.1 : ℝ) : ℂ)) =
    -Complex.I * (w.1 : ℂ) * (x.1 : ℂ) + -Complex.I * (w.2.1 : ℂ) * (x.2.1 : ℂ) + -1 * (w.2.2 : ℂ) * (x.2.2 : ℂ)
  push_cast
  ring

/-- **The derivative of the transform.** -/
lemma hasFDerivAt_Lf {f : Vec3 → ℝ} (hf : IsTest f) (k : Vec3) :
    HasFDerivAt (Lf f) (∫ x, ((f x : ℂ) * Lk k x) • LkL x) k := by
  have hfc : Continuous fun x => (f x : ℂ) := Complex.continuous_ofReal.comp hf.1.continuous
  have hF' : Continuous fun q : Vec3 × Vec3 => ((f q.2 : ℂ) * Lk q.1 q.2) • LkL q.2 :=
    ((hfc.comp continuous_snd).mul continuous_Lk2).smul (continuous_LkL.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall k 1).prod hf.2.isCompact).exists_bound_of_continuousOn hF'.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := fun k x => (f x : ℂ) * Lk k x)
    (F' := fun k x => ((f x : ℂ) * Lk k x) • LkL x) (bound := (tsupport f).indicator fun _ => C)
    (Metric.closedBall_mem_nhds k one_pos) (Eventually.of_forall fun k' => (integrable_test_Lk hf k').aestronglyMeasurable)
    (integrable_test_Lk hf k) ?_ (Eventually.of_forall fun x k' hk' => ?_) ?_ (Eventually.of_forall fun x k' _ => ?_)
  · exact (hF'.comp (Continuous.prodMk_right k)).aestronglyMeasurable
  · by_cases hx : x ∈ tsupport f
    · rw [Set.indicator_of_mem hx]
      exact hC (k', x) ⟨hk', hx⟩
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      simp
  · exact (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
      (integrableOn_const (hf.2.isCompact.measure_lt_top.ne))
  · have h1 : HasFDerivAt (fun k => Lk k x) (Complex.exp (LkL x k') • LkL x) k' := by
      rw [show (fun k => Lk k x) = fun k => Complex.exp (LkL x k) from funext fun k => by rw [Lk_eq, LkL_symm]]
      exact (LkL x).hasFDerivAt.cexp
    have h2 := h1.const_mul (f x : ℂ)
    rw [smul_smul, ← LkL_symm, ← Lk_eq] at h2
    exact h2

lemma fderiv_Lf {f : Vec3 → ℝ} (hf : IsTest f) (k w : Vec3) :
    fderiv ℝ (Lf f) k w = ∑ j, fac j * (xc j w : ℂ) * Lf (mulL (xc j) f) k := by
  rw [(hasFDerivAt_Lf hf k).fderiv]
  have hi : Integrable fun x => ((f x : ℂ) * Lk k x) • LkL x := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hf.1.continuous).mul (contDiff_Lk k).continuous).smul continuous_LkL
    · refine HasCompactSupport.intro hf.2.isCompact fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]
      exact zero_smul ℂ (LkL x)
  rw [ContinuousLinearMap.integral_apply hi]
  simp only [Lf, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (integrable_test_Lk (mulL_test (xc j) hf) k).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ((f x : ℂ) * Lk k x) * LkL x w = _
  rw [LkL_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mulL]
  push_cast
  ring

/-! ### The bound of a product -/

variable {n : ℕ}

lemma norm_Lk (k x : Vec3) : ‖Lk k x‖ = Real.exp (-(x.2.2 * k.2.2)) := by
  rw [Lk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show -(Complex.I * ((k.1 * x.1 + k.2.1 * x.2.1 : ℝ) : ℂ)) = ((-(k.1 * x.1 + k.2.1 * x.2.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma prod_Lf (f : Fin n → Vec3 → ℝ) (k : EE n) :
    ∏ l, Lf (f l) (k l) = ∫ x : EE n, ∏ l, ((f l (x l) : ℂ) * Lk (k l) (x l)) :=
  (integral_fintype_prod_volume_eq_prod (fun l (x : Vec3) => (f l x : ℂ) * Lk (k l) x)).symm

/-- Exponential decay in the partial sums of the energies. -/
lemma prod_Lf_bound {f : Fin n → Vec3 → ℝ} (hf : Ord f) : ∃ (C ε : ℝ), 0 ≤ C ∧ 0 < ε ∧ ∀ k : EE n, (∀ l, -1 < sm l k) →
    ‖∏ l, Lf (f l) (k l)‖ ≤ C * ∏ l, Real.exp (-(ε * (sm l k + 1))) := by
  let K : Set (EE n) := Set.pi Set.univ fun l => tsupport (f l)
  have hK : IsCompact K := isCompact_univ_pi fun l => (hf.pos l).1.2.isCompact
  let Δ : Fin n → EE n → ℝ := fun l x => (x l).2.2 - bef (fun l => (x l).2.2) l
  have hΔc : ∀ l, Continuous (Δ l) := by
    intro l
    refine Continuous.sub (by fun_prop) ?_
    unfold bef
    split_ifs <;> fun_prop
  have hΔ0 : ∀ l, ∀ x ∈ K, 0 < Δ l x := by
    intro l x hx
    have h1 : ∀ i, x i ∈ tsupport (f i) := fun i => hx i trivial
    change 0 < (x l).2.2 - bef (fun l => (x l).2.2) l
    unfold bef
    split_ifs with h
    · have := hf.ord ⟨l.1 - 1, by omega⟩ l (by rw [Fin.lt_def]; simp; omega) _ (h1 _) _ (h1 l)
      linarith
    · have : 0 < (x l).2.2 := (hf.pos l).2 (h1 l)
      linarith
  choose ε₀ hε₀ hε₀K using fun l => hK.exists_forall_le' (hΔc l).continuousOn (hΔ0 l)
  choose T₀ hT₀ using fun l => hK.exists_bound_of_continuousOn (hΔc l).continuousOn
  obtain ⟨ε, hεl, hε⟩ : ∃ ε, (∀ l, ε < ε₀ l) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l, ε < ε₀ l :=
      eventually_all.mpr fun l => (eventually_lt_nhds (hε₀ l)).filter_mono nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  let I₀ : ℝ := ∫ x : EE n, ∏ l, |f l (x l)|
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun x => Finset.prod_nonneg fun l _ => abs_nonneg _
  have hint : Integrable fun x : EE n => ∏ l, |f l (x l)| :=
    Integrable.fintype_prod (f := fun l (x : Vec3) => |f l x|) fun l =>
      ((hf.pos l).1.1.continuous.integrable_of_hasCompactSupport (hf.pos l).1.2).abs
  refine ⟨I₀ * ∏ l, Real.exp (T₀ l), ε, mul_nonneg hI₀ (Finset.prod_nonneg fun l _ => (Real.exp_pos _).le), hε, fun k hk => ?_⟩
  rw [prod_Lf, mul_assoc, ← Finset.prod_mul_distrib, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hint.mul_const _) (Eventually.of_forall fun x => ?_)
  by_cases hx : ∃ l, f l (x l) = 0
  · obtain ⟨l, hl⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl]; simp), norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun l _ => abs_nonneg _)
      (Finset.prod_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · push Not at hx
    have hxK : x ∈ K := fun l _ => subset_tsupport _ (hx l)
    rw [Finset.prod_mul_distrib, norm_mul, norm_prod, norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_Lk]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun l _ => abs_nonneg _)
    simp only [← Real.exp_add]
    rw [← Real.exp_sum, ← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib]
    have h1 : ∑ l, (x l).2.2 * (k l).2.2 = ∑ l, Δ l x * sm l k := (abel_sum (fun l => (x l).2.2) fun l => (k l).2.2).symm
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have a1 : ε ≤ Δ l x := (hεl l).le.trans (hε₀K l x hxK)
    have a2 : Δ l x ≤ T₀ l := (le_abs_self _).trans (hT₀ l x hxK)
    have a3 := hk l
    nlinarith

/-! ### The family -/

lemma Ord.update {f : Fin n → Vec3 → ℝ} (hf : Ord f) (i : Fin n) {g : Vec3 → ℝ} (hg : IsTest g) (hs : tsupport g ⊆ tsupport (f i)) :
    Ord (Function.update f i g) := by
  have h1 : ∀ l, tsupport (Function.update f i g l) ⊆ tsupport (f l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hl]
  refine ⟨fun l => ⟨?_, (h1 l).trans (hf.pos l).2⟩, fun l l' hll x hx y hy => hf.ord l l' hll x (h1 l hx) y (h1 l' hy)⟩
  rcases eq_or_ne l i with rfl | hl
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hl]
    exact (hf.pos l).1

/-- The products of the family. -/
noncomputable def Bf (θ : Fin n → ℝ → ℝ) (f : Fin n → Vec3 → ℝ) (k : EE n) : ℂ :=
  (∏ l, (θ l (sm l k) : ℂ)) * ∏ l, Lf (f l) (k l)

lemma prod_update {β γ : Type} (F : (β → γ) → β → ℂ) [DecidableEq (Fin n)] (φ : Fin n → β → γ) (i : Fin n) (ψ : β → γ) (z : Fin n → β) :
    ∏ l, F (Function.update φ i ψ l) (z l) = F ψ (z i) * ∏ l ∈ Finset.univ.erase i, F (φ l) (z l) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

lemma Bf_updθ (θ : Fin n → ℝ → ℝ) (f : Fin n → Vec3 → ℝ) (i : Fin n) (φ : ℝ → ℝ) (k : EE n) :
    Bf (Function.update θ i φ) f k = (φ (sm i k) : ℂ) * (∏ l ∈ Finset.univ.erase i, (θ l (sm l k) : ℂ)) * ∏ l, Lf (f l) (k l) := by
  rw [Bf, prod_update (fun (g : ℝ → ℝ) s => ((g s : ℝ) : ℂ)) θ i φ fun l => sm l k]

lemma Bf_updf (θ : Fin n → ℝ → ℝ) (f : Fin n → Vec3 → ℝ) (i : Fin n) (g : Vec3 → ℝ) (k : EE n) :
    Bf θ (Function.update f i g) k = (∏ l, (θ l (sm l k) : ℂ)) * (Lf g (k i) * ∏ l ∈ Finset.univ.erase i, Lf (f l) (k l)) := by
  rw [Bf, prod_update (fun (g : Vec3 → ℝ) x => Lf g x) f i g k]

/-- The partial sums as linear functions. -/
noncomputable def smL (l : Fin n) : EE n →L[ℝ] ℝ := ∑ i ∈ Finset.Ici l, (xc 2).comp (ContinuousLinearMap.proj i)

lemma smL_apply (l : Fin n) (k : EE n) : smL l k = sm l k := by
  rw [smL, ContinuousLinearMap.sum_apply]
  rfl

/-- The derivative of a product of the family. -/
lemma hasFDerivAt_Bf {θ : Fin n → ℝ → ℝ} (hθ : ∀ l, Adm (θ l)) {f : Fin n → Vec3 → ℝ} (hf : Ord f) (k : EE n) :
    ∃ D : EE n →L[ℝ] ℂ, HasFDerivAt (Bf θ f) D k ∧ ∀ v : EE n, D v =
      ∑ i, (sm i v : ℂ) * Bf (Function.update θ i (deriv (θ i))) f k +
        ∑ i, ∑ j, fac j * (xc j (v i) : ℂ) * Bf θ (Function.update f i (mulL (xc j) (f i))) k := by
  have h1 : ∀ l ∈ Finset.univ, HasFDerivAt (fun k : EE n => ((θ l (sm l k) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((deriv (θ l) (sm l k)) • smL l)) k := by
    intro l _
    have h2 : HasFDerivAt (fun k : EE n => sm l k) (smL l) k :=
      (smL l).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun k => (smL_apply l k).symm)
    have h3 : HasDerivAt (θ l) (deriv (θ l) (sm l k)) (sm l k) := ((hθ l).smooth.differentiable (by simp) _).hasDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp k (h3.comp_hasFDerivAt k h2)
  have h4 : ∀ l ∈ Finset.univ, HasFDerivAt (fun k : EE n => Lf (f l) (k l))
      ((fderiv ℝ (Lf (f l)) (k l)).comp (ContinuousLinearMap.proj l)) k := by
    intro l _
    exact (hasFDerivAt_Lf (hf.pos l).1 (k l)).differentiableAt.hasFDerivAt.comp k (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec3) l).hasFDerivAt
  have h5 := (HasFDerivAt.finsetProd h1).mul (HasFDerivAt.finsetProd h4)
  refine ⟨_, h5, fun v => ?_⟩
  simp only [Bf_updθ, Bf_updf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smL_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    fun l => fderiv_Lf (hf.pos l).1]
  rw [add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

lemma Bf_bound {θ : Fin n → ℝ → ℝ} (hθ : ∀ l, Adm (θ l)) {f : Fin n → Vec3 → ℝ} (hf : Ord f) : ∃ C : ℝ, ∀ k, ‖Bf θ f k‖ ≤ C := by
  obtain ⟨C, ε, hC, hε, h1⟩ := prod_Lf_bound hf
  choose c hc0 hc using fun l => (hθ l).bound hε
  refine ⟨C * ∏ l, c l, fun k => ?_⟩
  have hR : 0 ≤ C * ∏ l, c l := mul_nonneg hC (Finset.prod_nonneg fun l _ => hc0 l)
  by_cases hk : ∀ l, -1 < sm l k
  · rw [Bf, norm_mul, norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    calc (∏ l, |θ l (sm l k)|) * ‖∏ l, Lf (f l) (k l)‖
        ≤ (∏ l, |θ l (sm l k)|) * (C * ∏ l, Real.exp (-(ε * (sm l k + 1)))) :=
          mul_le_mul_of_nonneg_left (h1 k hk) (Finset.prod_nonneg fun l _ => abs_nonneg _)
      _ = C * ∏ l, (|θ l (sm l k)| * Real.exp (-(ε * (sm l k + 1)))) := by rw [Finset.prod_mul_distrib]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun l _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          fun l _ => hc l _ (hk l)) hC
  · push Not at hk
    obtain ⟨l, hl⟩ := hk
    rw [Bf, Finset.prod_eq_zero (Finset.mem_univ l) (by rw [(hθ l).zero _ hl, Complex.ofReal_zero]), zero_mul, norm_zero]
    exact hR

/-- The generators of the family. -/
def Gen (n : ℕ) : Set (EE n → ℂ) := {F | ∃ θ f, (∀ l, Adm (θ l)) ∧ Ord f ∧ F = Bf θ f}

lemma Gen.mem {θ : Fin n → ℝ → ℝ} (hθ : ∀ l, Adm (θ l)) {f : Fin n → Vec3 → ℝ} (hf : Ord f) : Bf θ f ∈ Submodule.span ℂ (Gen n) :=
  Submodule.subset_span ⟨θ, f, hθ, hf, rfl⟩

lemma adm_update {θ : Fin n → ℝ → ℝ} (hθ : ∀ l, Adm (θ l)) (i : Fin n) {φ : ℝ → ℝ} (hφ : Adm φ) : ∀ l, Adm (Function.update θ i φ l) := by
  intro l
  rcases eq_or_ne l i with rfl | hl
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hl]
    exact hθ l

lemma span_deriv {F : EE n → ℂ} (hF : F ∈ Submodule.span ℂ (Gen n)) :
    Differentiable ℝ F ∧ ∀ v, (fun k => fderiv ℝ F k v) ∈ Submodule.span ℂ (Gen n) := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨θ, f, hθ, hf, rfl⟩ := h
    choose D hD1 hD2 using hasFDerivAt_Bf hθ hf
    refine ⟨fun k => (hD1 k).differentiableAt, fun v => ?_⟩
    have h1 : (fun k => fderiv ℝ (Bf θ f) k v) = ∑ i, (sm i v : ℂ) • Bf (Function.update θ i (deriv (θ i))) f +
        ∑ i, ∑ j, (fac j * (xc j (v i) : ℂ)) • Bf θ (Function.update f i (mulL (xc j) (f i))) := by
      funext k
      rw [(hD1 k).fderiv, hD2]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Gen.mem (adm_update hθ i (hθ i).deriv) hf))
      (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Gen.mem hθ ?_))
    exact Ord.update hf i (mulL_test _ (hf.pos i).1) (mulL_supp _ _)
  | zero =>
    refine ⟨differentiable_const (0 : ℂ), fun v => ?_⟩
    have : (fun k => fderiv ℝ (0 : EE n → ℂ) k v) = 0 := by funext k; simp
    rw [this]
    exact Submodule.zero_mem _
  | add F G _ _ h1 h2 =>
    refine ⟨h1.1.add h2.1, fun v => ?_⟩
    have : (fun k => fderiv ℝ (F + G) k v) = (fun k => fderiv ℝ F k v) + fun k => fderiv ℝ G k v := by
      funext k
      rw [fderiv_add (h1.1 k) (h2.1 k)]
      rfl
    rw [this]
    exact Submodule.add_mem _ (h1.2 v) (h2.2 v)
  | smul a F _ h1 =>
    refine ⟨h1.1.const_smul a, fun v => ?_⟩
    have : (fun k => fderiv ℝ (a • F) k v) = a • fun k => fderiv ℝ F k v := by
      funext k
      rw [fderiv_const_smul (h1.1 k)]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (h1.2 v)

lemma span_bound {F : EE n → ℂ} (hF : F ∈ Submodule.span ℂ (Gen n)) : ∃ C : ℝ, ∀ k, ‖F k‖ ≤ C := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨θ, f, hθ, hf, rfl⟩ := h
    exact Bf_bound hθ hf
  | zero => exact ⟨0, fun k => by simp⟩
  | add F G _ _ h1 h2 =>
    obtain ⟨C, hC⟩ := h1
    obtain ⟨C', hC'⟩ := h2
    exact ⟨C + C', fun k => (norm_add_le _ _).trans (add_le_add (hC k) (hC' k))⟩
  | smul a F _ h1 =>
    obtain ⟨C, hC⟩ := h1
    exact ⟨‖a‖ * C, fun k => by rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)⟩

/-- The product of a function of the family with a coordinate. -/
lemma Bf_coord {θ : Fin n → ℝ → ℝ} (hθ : ∀ l, Adm (θ l)) {f : Fin n → Vec3 → ℝ} (hf : Ord f) (i : Fin n) (j : Fin 3) :
    (fun k : EE n => (xc j (k i) : ℂ) * Bf θ f k) ∈ Submodule.span ℂ (Gen n) := by
  have hsp : ∀ e : Fin 2, (fun k : EE n => (cp e ((k i).1, (k i).2.1) : ℂ) * Bf θ f k) ∈ Submodule.span ℂ (Gen n) := by
    intro e
    have h1 : (fun k : EE n => (cp e ((k i).1, (k i).2.1) : ℂ) * Bf θ f k) =
        (-Complex.I) • Bf θ (Function.update f i ((dirOp e).D (f i))) := by
      funext k
      rw [Pi.smul_apply, Bf_updf, Lf_dir (hf.pos i).1, Bf, ← Finset.mul_prod_erase _ (fun l => Lf (f l) (k l)) (Finset.mem_univ i), smul_eq_mul]
      linear_combination ((cp e ((k i).1, (k i).2.1) : ℂ) * (∏ l, (θ l (sm l k) : ℂ)) *
        (Lf (f i) (k i) * ∏ l ∈ Finset.univ.erase i, Lf (f l) (k l))) * Complex.I_mul_I
    rw [h1]
    exact Submodule.smul_mem _ _ (Gen.mem hθ (Ord.update hf i ((dirOp e).isTest (hf.pos i).1) ((dirOp e).supp _)))
  have hsm : ∀ l : Fin n, (fun k : EE n => (sm l k : ℂ) * Bf θ f k) ∈ Submodule.span ℂ (Gen n) := by
    intro l
    have h1 : (fun k : EE n => (sm l k : ℂ) * Bf θ f k) = Bf (Function.update θ l fun s => s * θ l s) f := by
      funext k
      rw [Bf_updθ, Bf, ← Finset.mul_prod_erase _ (fun l => (θ l (sm l k) : ℂ)) (Finset.mem_univ l)]
      push_cast
      ring
    rw [h1]
    exact Gen.mem (adm_update hθ l (hθ l).mul_id) hf
  fin_cases j
  · exact hsp 0
  · exact hsp 1
  · have h1 : (fun k : EE n => (xc 2 (k i) : ℂ) * Bf θ f k) = (fun k : EE n => (sm i k : ℂ) * Bf θ f k) -
        if h : i.1 + 1 < n then fun k : EE n => (sm ⟨i.1 + 1, h⟩ k : ℂ) * Bf θ f k else 0 := by
      funext k
      rw [xc_two, sm_succ, Pi.sub_apply]
      split_ifs
      · push_cast; ring
      · push_cast; simp
    change (fun k : EE n => (xc 2 (k i) : ℂ) * Bf θ f k) ∈ _
    rw [h1]
    refine Submodule.sub_mem _ (hsm i) ?_
    split_ifs with h
    · exact hsm _
    · exact Submodule.zero_mem _

lemma span_coord {F : EE n → ℂ} (hF : F ∈ Submodule.span ℂ (Gen n)) (i : Fin n) (j : Fin 3) :
    (fun k : EE n => (xc j (k i) : ℂ) * F k) ∈ Submodule.span ℂ (Gen n) := by
  let L : (EE n → ℂ) →ₗ[ℂ] (EE n → ℂ) :=
    { toFun := fun F k => (xc j (k i) : ℂ) * F k
      map_add' := fun F G => by funext k; simp only [Pi.add_apply]; ring
      map_smul' := fun a F => by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have h1 : Submodule.span ℂ (Gen n) ≤ (Submodule.span ℂ (Gen n)).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨θ, f, hθ, hf, rfl⟩
    exact Bf_coord hθ hf i j
  exact h1 hF

/-- The unit vectors. -/
def uv : Fin 3 → Vec3 := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

lemma vec_eq (x : Vec3) : x = ∑ j, xc j x • uv j := by
  rw [Fin.sum_univ_three, xc_zero, xc_one, xc_two]
  simp [uv]

lemma closed_family : Closed (E := EE n) (fun q : Fin n × Fin 3 => Pi.single q.1 (uv q.2))
    (fun q => (xc q.2).comp (ContinuousLinearMap.proj q.1)) fun F => F ∈ Submodule.span ℂ (Gen n) where
  basis x := by
    funext l
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.single_eq_same]
      exact vec_eq (x l)
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ l) h
  diff F hF := (span_deriv hF).1
  bound F hF := span_bound hF
  deriv F hF q := (span_deriv hF).2 _
  coord F hF q := span_coord hF q.1 q.2

/-- **The products with cutoffs are Schwartz functions.** -/
theorem exists_schwartz_prod {θ : ℝ → ℝ} (hθ : Adm θ) {f : Fin n → Vec3 → ℝ} (hf : Ord f) :
    ∃ M : 𝓢(EE n, ℂ), ∀ k, M k = (∏ l, (θ (sm l k) : ℂ)) * ∏ l, Lf (f l) (k l) :=
  closed_family.exists_schwartz (Gen.mem (θ := fun _ => θ) (fun _ => hθ) hf)

/-- The multiplier in terms of the transforms of the tests. -/
lemma euclideanMultiplier_eq (f : Fin n → Vec3 → ℝ) (θ : ℝ → ℝ) (k : EE n) :
    euclideanMultiplier n f θ k = cn n * ((∏ l, (θ (sm l k) : ℂ)) * ∏ l, Lf (f l) (k l)) := by
  rw [prod_Lf, ← integral_const_mul (μ := (volume : Measure (EE n)))]
  refine congrArg₂ (fun a b : ℂ => a * b) rfl (integral_congr_ae (μ := (volume : Measure (EE n))) (Eventually.of_forall fun x => ?_))
  have h2 : ∏ l, Real.exp (-(((x l).2.2 - bef (fun l => (x l).2.2) l) * sm l k)) = ∏ l, Real.exp (-((x l).2.2 * (k l).2.2)) := by
    rw [← Real.exp_sum, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    congr 2
    exact abel_sum (fun l => (x l).2.2) fun l => (k l).2.2
  have h3 := prod_shape (fun l => f l (x l)) (fun l => θ (sm l k))
    (fun l => Real.exp (-(((x l).2.2 - bef (fun l => (x l).2.2) l) * sm l k)))
    (fun l => Complex.exp (-(Complex.I * (((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1 : ℝ) : ℂ))))
  refine Eq.trans h3 ?_
  simp only
  rw [h2]
  simp only [Lk, Finset.prod_mul_distrib]
  push_cast
  ring

end IsingCompleteness.Rec
