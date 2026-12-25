-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsVec
public import IsingCompleteness.Limit.BoostsTrig

/-!
# The vectors `e^{iX(f)} Ω`

Their scalar products are symmetric under rotations, and they depend continuously on the test.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

/-! ### Rotated tests -/

/-- The test rotated by the angle `a` in the plane of `x_i` and the time. -/
noncomputable def rt (i : Fin 2) (a : ℝ) (f : Vec3 → ℝ) : Vec3 → ℝ := fun x => f (rotE i a x)

lemma rotE_add (i : Fin 2) (a b : ℝ) (x : Vec3) : rotE i a (rotE i b x) = rotE i (a + b) x := by
  unfold rotE
  split_ifs
  · refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only [Real.sin_add, Real.cos_add] <;> ring
  · refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [Real.sin_add, Real.cos_add] <;> ring

lemma rotE_zero (i : Fin 2) (x : Vec3) : rotE i 0 x = x := Rt_zero i x

lemma rotE_reflect (i : Fin 2) (a : ℝ) (x : Vec3) : rotE i a (reflectTime x) = reflectTime (rotE i (-a) x) := by
  unfold rotE reflectTime
  split_ifs <;> (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Real.sin_neg, Real.cos_neg] <;> ring)

lemma rt_rt (i : Fin 2) (a b : ℝ) (f : Vec3 → ℝ) : rt i b (rt i a f) = rt i (a + b) f := funext fun x => congrArg f (rotE_add i a b x)

lemma rt_zero (i : Fin 2) (f : Vec3 → ℝ) : rt i 0 f = f := funext fun x => congrArg f (rotE_zero i x)

lemma refl_rt (i : Fin 2) (a : ℝ) (f : Vec3 → ℝ) : refl (rt i a f) = rt i (-a) (refl f) := funext fun x => congrArg f (rotE_reflect i a x)

/-- The rotation as a homeomorphism. -/
noncomputable def rotH (i : Fin 2) (a : ℝ) : Vec3 ≃ₜ Vec3 where
  toFun := rotE i a
  invFun := rotE i (-a)
  left_inv x := by rw [rotE_add, neg_add_cancel, rotE_zero]
  right_inv x := by rw [rotE_add, add_neg_cancel, rotE_zero]
  continuous_toFun := (RtL i a).continuous
  continuous_invFun := (RtL i (-a)).continuous

lemma isTest_rt {f : Vec3 → ℝ} (hf : IsTest f) (i : Fin 2) (a : ℝ) : IsTest (rt i a f) :=
  ⟨hf.1.comp (RtL i a).contDiff, hf.2.comp_homeomorph (rotH i a)⟩

lemma tsupport_rt (i : Fin 2) (a : ℝ) (f : Vec3 → ℝ) : tsupport (rt i a f) = rotE i a ⁻¹' tsupport f := tsupport_comp_eq_preimage f (rotH i a)

lemma isTest_refl {f : Vec3 → ℝ} (hf : IsTest f) : IsTest (refl f) := by
  refine ⟨hf.1.comp ?_, hasCompactSupport_reflect hf.2⟩
  unfold reflectTime; fun_prop

lemma isTest_linear {f g : Vec3 → ℝ} (hf : IsTest f) (hg : IsTest g) (a b : ℝ) : IsTest fun x => a * f x + b * g x := by
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), ?_⟩
  exact (hf.2.mul_left (f := fun _ => a)).add (hg.2.mul_left (f := fun _ => b))

lemma isTest_sum {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, IsTest (f l)) (t : Fin d → ℝ) : IsTest fun x => ∑ l, t l * f l x := by
  classical
  have h : ∀ s : Finset (Fin d), IsTest fun x => ∑ l ∈ s, t l * f l x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
    | insert l s hl ih =>
      have := isTest_linear (hf l) ih (t l) 1
      simpa only [Finset.sum_insert hl, one_mul] using this
  exact h Finset.univ

lemma tsupport_sum {d : ℕ} (f : Fin d → Vec3 → ℝ) (t : Fin d → ℝ) : tsupport (fun x => ∑ l, t l * f l x) ⊆ ⋃ l, tsupport (f l) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun l => isClosed_tsupport _)
  by_contra h
  apply hx
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [image_eq_zero_of_notMem_tsupport (fun h' => h (Set.mem_iUnion.2 ⟨l, h'⟩)), mul_zero]

lemma isPosTest_sum {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, IsPosTest (f l)) (t : Fin d → ℝ) : IsPosTest fun x => ∑ l, t l * f l x :=
  ⟨isTest_sum (fun l => (hf l).1) t, (tsupport_sum f t).trans (Set.iUnion_subset fun l => (hf l).2)⟩

section
variable {S : ScalingSequence}

lemma field_sum {k : ℕ} (hk : 0 < S.R k) {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, IsTest (f l)) (t : Fin d → ℝ) (σ : Spins) :
    S.field k (fun x => ∑ l, t l * f l x) σ = ∑ l, t l * S.field k (f l) σ := by
  classical
  have h : ∀ s : Finset (Fin d), HasCompactSupport (fun x => ∑ l ∈ s, t l * f l x) ∧ S.field k (fun x => ∑ l ∈ s, t l * f l x) σ = ∑ l ∈ s, t l * S.field k (f l) σ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : HasCompactSupport (fun _ : Vec3 => (0 : ℝ)) := HasCompactSupport.zero
      refine ⟨by simpa only [Finset.sum_empty] using h0, ?_⟩
      have := field_linear S k hk h0 h0 0 0 σ
      simpa only [Finset.sum_empty, zero_mul, add_zero] using this
    | insert l s hl ih =>
      have h1 := field_linear S k hk (hf l).2 ih.1 (t l) 1 σ
      have h2 : HasCompactSupport fun x => t l * f l x + 1 * ∑ l ∈ s, t l * f l x := ((hf l).2.mul_left (f := fun _ => t l)).add (ih.1.mul_left (f := fun _ => 1))
      simp only [one_mul] at h1 h2
      refine ⟨by simpa only [Finset.sum_insert hl] using h2, ?_⟩
      simp only [Finset.sum_insert hl]
      rw [h1, ih.2]
  exact (h Finset.univ).2

end

lemma polyGrowth_bdd {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) : PolyGrowth F :=
  ⟨hF, C, 0, fun x => by rw [pow_zero, mul_one]; exact hC x⟩

lemma polyGrowth_chr {d : ℕ} (t : Fin d → ℝ) : PolyGrowth (chr t) := polyGrowth_bdd (continuous_chr t) 1 fun x => (norm_chr t x).le

lemma polyGrowth_trig {d : ℕ} {p : (Fin d → ℝ) → ℂ} (hp : p ∈ trig d) : PolyGrowth p := by
  obtain ⟨C, hC⟩ := trig_bounded hp
  exact polyGrowth_bdd (trig_continuous hp) C hC

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The vector `e^{iX(f)} Ω`. -/
noncomputable def ex (f : Vec3 → ℝ) : T.H := T.locVec 1 (fun _ => f) (chr fun _ => 1)

lemma chr_one_apply (y : ℝ) : chr (fun _ : Fin 1 => (1 : ℝ)) (fun _ => y) = Complex.exp (Complex.I * (y : ℂ)) := by simp [chr]

/-- Characters of several fields are exponentials of one field. -/
lemma locVec_chr {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, IsPosTest (f l)) (t : Fin d → ℝ) : T.locVec d f (chr t) = ex T fun x => ∑ l, t l * f l x := by
  refine locVec_congr T hf (fun _ => isPosTest_sum hf t) (polyGrowth_chr t) (polyGrowth_chr _) ?_ ?_
  · filter_upwards [R_pos_ev T] with k hk σ
    have h1 := field_sum (S := S) hk (fun l => isTest_refl (hf l).1) t σ
    have h2 : (refl fun x => ∑ l, t l * f l x) = fun x => ∑ l, t l * refl (f l) x := rfl
    rw [chr_one_apply, h2, h1, chr]
  · filter_upwards [R_pos_ev T] with k hk σ
    rw [chr_one_apply, field_sum (S := S) hk (fun l => (hf l).1) t σ, chr]

/-- Scalar products of exponentials are limits of characteristic functions. -/
lemma ex_inner {f g : Vec3 → ℝ} (hf : IsPosTest f) (hg : IsPosTest g) :
    Tendsto (fun k => ∫ σ, chr (fun _ : Fin 1 => (1 : ℝ)) (fun _ => S.field k (fun x => 1 * g x + -1 * refl f x) σ) ∂(S.μ k)) atTop (𝓝 ⟪ex T f, ex T g⟫_ℂ) := by
  refine (T.locVec_inner 1 1 (fun _ => f) (fun _ => g) _ _ (fun _ => hf) (fun _ => hg) (polyGrowth_chr _) (polyGrowth_chr _)).congr' ?_
  filter_upwards [R_pos_ev T] with k hk
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change star (chr _ fun _ => S.field k (refl f) σ) * _ = _
  simp only
  rw [field_linear S k hk hg.1.2 (isTest_refl hf.1).2, ← chr_neg, chr, chr, chr, ← Complex.exp_add]
  congr 1
  simp
  ring

/-- **Rotations are symmetric.** -/
theorem ex_symm (hE : EuclideanInvariance S) (i : Fin 2) (a : ℝ) {f g : Vec3 → ℝ} (hf : IsPosTest f) (hg : IsPosTest g) (hf' : IsPosTest (rt i a f))
    (hg' : IsPosTest (rt i a g)) : ⟪ex T (rt i a f), ex T g⟫_ℂ = ⟪ex T f, ex T (rt i a g)⟫_ℂ := by
  have h1 := hE i a 1 (fun _ => fun x => 1 * g x + -1 * refl (rt i a f) x) (chr fun _ => 1) _ (fun _ => isTest_linear hg.1 (isTest_refl hf'.1) _ _) (continuous_chr _)
    ⟨1, fun x => (norm_chr _ x).le⟩ (ex_inner T hf' hg)
  refine tendsto_nhds_unique h1 ((ex_inner T hf hg').congr fun k => ?_)
  have h2 : (fun x => 1 * rt i a g x + -1 * refl f x) = fun x => 1 * g (rotE i a x) + -1 * refl (rt i a f) (rotE i a x) := by
    funext x
    have h3 : refl (rt i a f) (rotE i a x) = refl f x := by
      rw [refl_rt]
      change refl f (rotE i (-a) (rotE i a x)) = _
      rw [rotE_add, neg_add_cancel, rotE_zero]
    rw [h3]; rfl
  rw [h2]

/-! ### Continuity in the test -/

include T in
lemma second_moment {h : Vec3 → ℝ} (hh : IsPosTest h) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∫ σ, S.field k h σ ^ 2 ∂(S.μ k) ≤ B ∧ ∫ σ, S.field k (refl h) σ ^ 2 ∂(S.μ k) ≤ B := by
  have h1 := (vec_inner T 0 2 (fun _ => h) (fun _ => h) (fun _ => hh) (fun _ => hh)).norm
  have h2 := (vec_inner T 2 0 (fun _ => h) (fun _ => h) (fun _ => hh) (fun _ => hh)).norm
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_one, Finset.prod_const, Finset.card_univ, Finset.card_empty, pow_zero,
    Fintype.card_fin, Complex.norm_real] at h1 h2
  refine ⟨max (‖⟪vec T 0 fun _ => h, vec T 2 fun _ => h⟫_ℂ‖ + 1) (‖⟪vec T 2 fun _ => h, vec T 0 fun _ => h⟫_ℂ‖ + 1), by positivity, ?_⟩
  filter_upwards [h1.eventually_lt_const (lt_add_one _), h2.eventually_lt_const (lt_add_one _)] with k e1 e2
  exact ⟨((le_abs_self _).trans e1.le).trans (le_max_left _ _), ((le_abs_self _).trans e2.le).trans (le_max_right _ _)⟩

lemma second_moment_mono {k : ℕ} (hk : 0 < S.R k) {u h : Vec3 → ℝ} (hu : HasCompactSupport u) (hh : HasCompactSupport h) (ε : ℝ) (huh : ∀ x, |u x| ≤ ε * h x) :
    ∫ σ, S.field k u σ ^ 2 ∂(S.μ k) ≤ ε ^ 2 * ∫ σ, S.field k h σ ^ 2 ∂(S.μ k) := by
  have h1 := moment_mono S k hk (ι := Fin 2) (fun _ => u) (fun _ => fun x => ε * h x + 0 * h x) (fun _ => hu)
    (fun _ => (hh.mul_left (f := fun _ => ε)).add (hh.mul_left (f := fun _ => 0))) (fun _ x => by simpa using huh x)
  have h2 : ∀ σ, S.field k (fun x => ε * h x + 0 * h x) σ = ε * S.field k h σ := fun σ => by rw [field_linear S k hk hh hh]; ring
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h2, mul_pow] at h1
  rwa [integral_const_mul] at h1

/-- **The exponentials depend continuously on the test.** -/
theorem ex_dist {K : Set Vec3} (hK : IsCompact K) (hpos : K ⊆ {x | 0 < x.2.2}) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Vec3 → ℝ, IsTest f → IsTest g → tsupport f ⊆ K → tsupport g ⊆ K →
    ∀ ε : ℝ, 0 ≤ ε → (∀ x, |f x - g x| ≤ ε) → ‖ex T f - ex T g‖ ≤ C * ε := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := exists_bump hK (isOpen_lt continuous_const (by fun_prop) : IsOpen {x : Vec3 | 0 < x.2.2}) hpos
  obtain ⟨B, hB0, hB⟩ := second_moment T (h := h) ⟨⟨h1, h2⟩, h3⟩
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun f g hf hg hfK hgK ε hε hfg => ?_⟩
  have hfp : IsPosTest f := ⟨hf, hfK.trans hpos⟩
  have hgp : IsPosTest g := ⟨hg, hgK.trans hpos⟩
  let q : Fin 2 → Vec3 → ℝ := ![f, g]
  have hq : ∀ l, IsPosTest (q l) := fun l => by fin_cases l; exacts [hfp, hgp]
  let F : (Fin 2 → ℝ) → ℂ := fun x => chr ![1, 0] x + (-1) * chr ![0, 1] x
  have hF : PolyGrowth F := polyGrowth_add (polyGrowth_chr _) (polyGrowth_chr _) _
  have hv : T.locVec 2 q F = ex T f - ex T g := by
    rw [locVec_add T hq (polyGrowth_chr _) (polyGrowth_chr _), locVec_chr T hq, locVec_chr T hq, neg_one_smul, ← sub_eq_add_neg]
    congr 2 <;> (funext x; simp [q, Fin.sum_univ_two])
  have hFb : ∀ x, ‖F x‖ ≤ |x 0 - x 1| := fun x => by
    have e1 : F x = Complex.exp (Complex.I * (x 1 : ℂ)) * (Complex.exp (Complex.I * ((x 0 - x 1 : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      simp only [F, chr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add, neg_one_mul]
      rw [← sub_eq_add_neg]
      congr 2
      push_cast; ring
    rw [e1, norm_mul, mul_comm Complex.I (x 1 : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  set u : Vec3 → ℝ := fun x => 1 * f x + -1 * g x with hu
  have huc : IsTest u := isTest_linear hf hg _ _
  have huh : ∀ x, |u x| ≤ ε * h x := fun x => by
    by_cases hx : x ∈ K
    · rw [h5 x hx, mul_one]
      have : u x = f x - g x := by rw [hu]; ring
      rw [this]; exact hfg x
    · have e1 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hfK h')
      have e2 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hgK h')
      have : u x = 0 := by simp only [hu, e1, e2, mul_zero, add_zero]
      rw [this, abs_zero]
      exact mul_nonneg hε (h4 x).1
  have hlim := (T.locVec_inner 2 2 q q F F hq hq hF hF).norm
  have hle : ‖⟪T.locVec 2 q F, T.locVec 2 q F⟫_ℂ‖ ≤ ε ^ 2 * B := by
    refine le_of_tendsto hlim ?_
    filter_upwards [R_pos_ev T, hB] with k hk hBk
    have i1 : Integrable (fun σ => S.field k u σ ^ 2) (S.μ k) :=
      integrable_comp_fields hk (d := 1) (f := fun _ => u) (fun _ => huc.2) (F := fun x : Fin 1 → ℝ => x 0 ^ 2) (by fun_prop)
    have i2 : Integrable (fun σ => S.field k (refl u) σ ^ 2) (S.μ k) :=
      integrable_comp_fields hk (d := 1) (f := fun _ => refl u) (fun _ => (isTest_refl huc).2) (F := fun x : Fin 1 → ℝ => x 0 ^ 2) (by fun_prop)
    have e1 : ‖∫ σ, star (F fun i => S.field k (fun x => q i (reflectTime x)) σ) * F (fun i => S.field k (q i) σ) ∂(S.μ k)‖ ≤
        ∫ σ, (1 / 2 * S.field k (refl u) σ ^ 2 + 1 / 2 * S.field k u σ ^ 2) ∂(S.μ k) := by
      refine norm_integral_le_of_norm_le ((i2.const_mul _).add (i1.const_mul _)) (Eventually.of_forall fun σ => ?_)
      have a1 : S.field k u σ = S.field k f σ - S.field k g σ := by rw [hu, field_linear S k hk hf.2 hg.2]; ring
      have a2 : S.field k (refl u) σ = S.field k (refl f) σ - S.field k (refl g) σ := by
        have := field_linear S k hk (isTest_refl hf).2 (isTest_refl hg).2 1 (-1) σ
        change S.field k (fun x => 1 * refl f x + -1 * refl g x) σ = _
        rw [this]; ring
      have b1 : ‖F fun i => S.field k (q i) σ‖ ≤ |S.field k u σ| := by rw [a1]; exact hFb _
      have b2 : ‖F fun i => S.field k (fun x => q i (reflectTime x)) σ‖ ≤ |S.field k (refl u) σ| := by rw [a2]; exact hFb _
      rw [norm_mul, norm_star]
      refine (mul_le_mul b2 b1 (norm_nonneg _) (abs_nonneg _)).trans ?_
      nlinarith [sq_nonneg (|S.field k (refl u) σ| - |S.field k u σ|), sq_abs (S.field k (refl u) σ), sq_abs (S.field k u σ)]
    refine e1.trans ?_
    rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
    have m1 := second_moment_mono hk huc.2 h2 ε huh
    have m2 := second_moment_mono hk (isTest_refl huc).2 (hasCompactSupport_reflect h2) ε fun x => huh (reflectTime x)
    have n1 := mul_le_mul_of_nonneg_left hBk.1 (sq_nonneg ε)
    have n2 := mul_le_mul_of_nonneg_left hBk.2 (sq_nonneg ε)
    have m2' : ∫ σ, S.field k (refl u) σ ^ 2 ∂(S.μ k) ≤ ε ^ 2 * ∫ σ, S.field k (refl h) σ ^ 2 ∂(S.μ k) := m2
    linarith
  rw [hv, inner_self_eq_norm_sq_to_K, norm_pow] at hle
  have h6 : ‖((‖ex T f - ex T g‖ : ℝ) : ℂ)‖ = ‖ex T f - ex T g‖ := by rw [Complex.norm_real, norm_norm]
  have h7 : ‖ex T f - ex T g‖ ^ 2 ≤ ε ^ 2 * B := by rw [← h6]; exact hle
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hB0]
  linarith

end

end IsingCompleteness.LimB
