-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingVec
public import IsingCompleteness.Limit.EmbeddingRead

/-!
# The transfer operator after a local projection is close to an operator of finite rank

At one scale: the finite readings give an operator of the rank `W.q` whose distance from `e^{-sH} E_B` is at most `4 ε`. The step function of the conditional means has at
most the norm of the vector.
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section kernel
variable {S : ScalingSequence} {ι : Type} [Fintype ι] {k : ℕ}

/-- Moving the time, for the sigma-algebras of sets of sites. -/
theorem copy_move (s : ι → ℕ) {A A' : Set (ι × Site)} (h : ∀ z ∈ A, (z.1, (z.2.1, z.2.2.1, z.2.2.2 + (s z.1 : ℤ))) ∈ A') :
    Measurable[copyAlg A', copyAlg A] (shiftTime s) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  refine iSup_le fun z => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hz => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le (z.1, (z.2.1, z.2.2.1, z.2.2.2 + (s z.1 : ℤ))) (h z hz) le_rfl

theorem copyAlg_mono' {A A' : Set (ι × Site)} (h : A ⊆ A') : copyAlg A ≤ copyAlg A' := iSup₂_le fun z hz => le_iSup₂_of_le z (h hz) le_rfl

theorem integral_norm_le {X : (ι → Spins) → ℂ} (hX : MemLp X 2 (S.lawN ι k)) : ∫ σ, ‖X σ‖ ∂(S.lawN ι k) ≤ ‖vec S k X‖ := by
  refine (ReadingsAux.l1_le_l2 (S.lawN ι k) (fun σ => ‖X σ‖) (hX.integrable one_le_two).norm ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX) |>.trans' ?_).trans ?_
  · exact (integral_congr_ae (Eventually.of_forall fun σ => (abs_of_nonneg (norm_nonneg _)).symm)).le
  · rw [← norm_vec_sq hX, Real.sqrt_sq (norm_nonneg _)]

theorem vec_congr {X Y : (ι → Spins) → ℂ} (hX : MemLp X 2 (S.lawN ι k)) (h : X =ᵐ[S.lawN ι k] Y) : vec S k X = vec S k Y := by
  rw [vec_of hX, vec_of (hX.ae_eq h)]
  exact MemLp.toLp_congr _ _ h

theorem vec_coe (f : S.L2 ι k) : vec S k (f : (ι → Spins) → ℂ) = f := by
  rw [vec_of (Lp.memLp f)]; exact Lp.toLp_coeFn f _

/-- The defect of independence given a finite number of readings. -/
noncomputable def dfc {q : ℕ} (P : Measure (ι → Spins)) (p : Fin q → (ι → Spins) → ℝ) (f g : (ι → Spins) → ℝ) : ℝ :=
  ∫ σ, f σ * g σ ∂P - ∑ x, (∫ σ, f σ * p x σ ∂P) * (∫ σ, g σ * p x σ ∂P) / ∫ σ, p x σ ∂P

/-- The defect for complex functions. -/
theorem complex_defect {q : ℕ} (P : Measure (ι → Spins)) [IsProbabilityMeasure P] (p : Fin q → (ι → Spins) → ℝ) (hpm : ∀ x, Measurable (p x)) (hp0 : ∀ x σ, 0 ≤ p x σ)
    (hp1 : ∀ x σ, p x σ ≤ 1) {f g : (ι → Spins) → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u ∈ ({fun σ => (f σ).re, fun σ => (f σ).im} : Set ((ι → Spins) → ℝ)), ∀ v ∈ ({fun σ => (g σ).re, fun σ => (g σ).im} : Set ((ι → Spins) → ℝ)),
      |dfc P p u v| ≤ ε * (∫ σ, |u σ| ∂P) * ∫ σ, |v σ| ∂P) :
    ‖∫ σ, f σ * g σ ∂P - ∑ x, (∫ σ, f σ * (p x σ : ℂ) ∂P) * (∫ σ, g σ * (p x σ : ℂ) ∂P) / ((∫ σ, p x σ ∂P : ℝ) : ℂ)‖ ≤
      4 * ε * (∫ σ, ‖f σ‖ ∂P) * ∫ σ, ‖g σ‖ ∂P := by
  have hf1 := hf.integrable one_le_two
  have hg1 := hg.integrable one_le_two
  have fr : MemLp (fun σ => (f σ).re) 2 P := hf.re
  have fi : MemLp (fun σ => (f σ).im) 2 P := hf.im
  have gr : MemLp (fun σ => (g σ).re) 2 P := hg.re
  have gi : MemLp (fun σ => (g σ).im) 2 P := hg.im
  have hprod : ∀ {u v : (ι → Spins) → ℝ}, MemLp u 2 P → MemLp v 2 P → Integrable (fun σ => u σ * v σ) P := fun hu hv => hu.integrable_mul hv
  have hpi : ∀ {u : (ι → Spins) → ℝ}, Integrable u P → ∀ x, Integrable (fun σ => u σ * p x σ) P := fun hu x =>
    hu.mul_bdd (c := 1) (hpm x).aestronglyMeasurable (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_of_nonneg (hp0 x σ)]; exact hp1 x σ)
  have e1 : ∫ σ, f σ * g σ ∂P = ((∫ σ, (f σ).re * (g σ).re ∂P - ∫ σ, (f σ).im * (g σ).im ∂P : ℝ) : ℂ) +
      ((∫ σ, (f σ).re * (g σ).im ∂P + ∫ σ, (f σ).im * (g σ).re ∂P : ℝ) : ℂ) * Complex.I := by
    have e : ∀ σ, f σ * g σ = (((f σ).re * (g σ).re - (f σ).im * (g σ).im : ℝ) : ℂ) + (((f σ).re * (g σ).im + (f σ).im * (g σ).re : ℝ) : ℂ) * Complex.I := fun σ => by
      apply Complex.ext <;> simp
    simp only [e]
    rw [integral_add ((hprod fr gr).sub (hprod fi gi)).ofReal (((hprod fr gi).add (hprod fi gr)).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, integral_sub (hprod fr gr) (hprod fi gi), integral_add (hprod fr gi) (hprod fi gr)]
  have e2 : ∀ (u : (ι → Spins) → ℂ), Integrable u P → ∀ x, ∫ σ, u σ * (p x σ : ℂ) ∂P = ((∫ σ, (u σ).re * p x σ ∂P : ℝ) : ℂ) + ((∫ σ, (u σ).im * p x σ ∂P : ℝ) : ℂ) * Complex.I := by
    intro u hu x
    have e : ∀ σ, u σ * (p x σ : ℂ) = (((u σ).re * p x σ : ℝ) : ℂ) + (((u σ).im * p x σ : ℝ) : ℂ) * Complex.I := fun σ => by
      apply Complex.ext <;> simp
    simp only [e]
    rw [integral_add (hpi hu.re x).ofReal ((hpi hu.im x).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  have key : ∫ σ, f σ * g σ ∂P - ∑ x, (∫ σ, f σ * (p x σ : ℂ) ∂P) * (∫ σ, g σ * (p x σ : ℂ) ∂P) / ((∫ σ, p x σ ∂P : ℝ) : ℂ) =
      ((dfc P p (fun σ => (f σ).re) (fun σ => (g σ).re) - dfc P p (fun σ => (f σ).im) (fun σ => (g σ).im) : ℝ) : ℂ) +
        ((dfc P p (fun σ => (f σ).re) (fun σ => (g σ).im) + dfc P p (fun σ => (f σ).im) (fun σ => (g σ).re) : ℝ) : ℂ) * Complex.I := by
    simp only [e2 f hf1, e2 g hg1, e1, dfc]
    push_cast
    have e3 : ∀ x : Fin q, (((∫ σ, (f σ).re * p x σ ∂P : ℝ) : ℂ) + ((∫ σ, (f σ).im * p x σ ∂P : ℝ) : ℂ) * Complex.I) *
        (((∫ σ, (g σ).re * p x σ ∂P : ℝ) : ℂ) + ((∫ σ, (g σ).im * p x σ ∂P : ℝ) : ℂ) * Complex.I) / ((∫ σ, p x σ ∂P : ℝ) : ℂ) =
        ((∫ σ, (f σ).re * p x σ ∂P : ℝ) : ℂ) * ((∫ σ, (g σ).re * p x σ ∂P : ℝ) : ℂ) / ((∫ σ, p x σ ∂P : ℝ) : ℂ) -
          ((∫ σ, (f σ).im * p x σ ∂P : ℝ) : ℂ) * ((∫ σ, (g σ).im * p x σ ∂P : ℝ) : ℂ) / ((∫ σ, p x σ ∂P : ℝ) : ℂ) +
        (((∫ σ, (f σ).re * p x σ ∂P : ℝ) : ℂ) * ((∫ σ, (g σ).im * p x σ ∂P : ℝ) : ℂ) / ((∫ σ, p x σ ∂P : ℝ) : ℂ) +
          ((∫ σ, (f σ).im * p x σ ∂P : ℝ) : ℂ) * ((∫ σ, (g σ).re * p x σ ∂P : ℝ) : ℂ) / ((∫ σ, p x σ ∂P : ℝ) : ℂ)) * Complex.I := fun x => by
      linear_combination (((∫ σ, (f σ).im * p x σ ∂P : ℝ) : ℂ) * ((∫ σ, (g σ).im * p x σ ∂P : ℝ) : ℂ) / ((∫ σ, p x σ ∂P : ℝ) : ℂ)) * Complex.I_mul_I
    simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [key]
  have b : ∀ u ∈ ({fun σ => (f σ).re, fun σ => (f σ).im} : Set ((ι → Spins) → ℝ)), ∀ v ∈ ({fun σ => (g σ).re, fun σ => (g σ).im} : Set ((ι → Spins) → ℝ)),
      |dfc P p u v| ≤ ε * (∫ σ, ‖f σ‖ ∂P) * ∫ σ, ‖g σ‖ ∂P := by
    intro u hu v hv
    refine (h u hu v hv).trans ?_
    have h1 : ∫ σ, |u σ| ∂P ≤ ∫ σ, ‖f σ‖ ∂P := by
      rcases hu with rfl | rfl
      · exact integral_mono hf1.re.abs hf1.norm fun σ => Complex.abs_re_le_norm _
      · exact integral_mono hf1.im.abs hf1.norm fun σ => Complex.abs_im_le_norm _
    have h2 : ∫ σ, |v σ| ∂P ≤ ∫ σ, ‖g σ‖ ∂P := by
      rcases hv with rfl | rfl
      · exact integral_mono hg1.re.abs hg1.norm fun σ => Complex.abs_re_le_norm _
      · exact integral_mono hg1.im.abs hg1.norm fun σ => Complex.abs_im_le_norm _
    have h3 : 0 ≤ ∫ σ, |v σ| ∂P := integral_nonneg fun _ => abs_nonneg _
    have h4 : 0 ≤ ∫ σ, ‖f σ‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    gcongr
  have b1 := b _ (Or.inl rfl) _ (Or.inl rfl)
  have b2 := b _ (Or.inr rfl) _ (Or.inr rfl)
  have b3 := b _ (Or.inl rfl) _ (Or.inr rfl)
  have b4 := b _ (Or.inr rfl) _ (Or.inl rfl)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have c1 := abs_sub (dfc P p (fun σ => (f σ).re) (fun σ => (g σ).re)) (dfc P p (fun σ => (f σ).im) (fun σ => (g σ).im))
  have c2 := abs_add_le (dfc P p (fun σ => (f σ).re) (fun σ => (g σ).im)) (dfc P p (fun σ => (f σ).im) (fun σ => (g σ).re))
  linarith

/-- What the values of the readings have to satisfy at one scale. -/
structure ProbFam {q : ℕ} (S : ScalingSequence) (ι : Type) [Fintype ι] (p : Fin q → (ι → Spins) → ℝ) : Prop where
  meas : ∀ x, Measurable (p x)
  nonneg : ∀ x σ, 0 ≤ p x σ
  sum_one : ∀ σ, ∑ x, p x σ = 1

variable {q : ℕ} {p : Fin q → (ι → Spins) → ℝ}

theorem ProbFam.le_one (hp : ProbFam S ι p) (x : Fin q) (σ : ι → Spins) : p x σ ≤ 1 := by
  rw [← hp.sum_one σ]; exact Finset.single_le_sum (f := fun x => p x σ) (fun x _ => hp.nonneg x σ) (Finset.mem_univ x)

theorem ProbFam.memLp (hp : ProbFam S ι p) (x : Fin q) : MemLp (fun σ => (p x σ : ℂ)) 2 (S.lawN ι k) :=
  memLp_of_bdd (Complex.measurable_ofReal.comp (hp.meas x)) ⟨1, fun σ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x σ)]; exact hp.le_one x σ⟩

variable (S k p) in
/-- The conditional mean of `h` at the value `x`. -/
noncomputable def cval (h : S.L2 ι k) (x : Fin q) : ℂ := ((∫ σ, p x σ ∂(S.lawN ι k) : ℝ) : ℂ)⁻¹ * ⟪vec S k fun σ => (p x σ : ℂ), h⟫_ℂ

variable (S k p) in
/-- The step function of the conditional means. -/
noncomputable def stepF (h : S.L2 ι k) (σ : ι → Spins) : ℂ := ∑ x, cval S k p h x * (p x σ : ℂ)

theorem stepF_memLp (hp : ProbFam S ι p) (h : S.L2 ι k) : MemLp (stepF S k p h) 2 (S.lawN ι k) := memLp_finset_sum _ fun x _ => (hp.memLp x).const_mul _

theorem vec_stepF (hp : ProbFam S ι p) (h : S.L2 ι k) : vec S k (stepF S k p h) = ∑ x, cval S k p h x • vec S k fun σ => (p x σ : ℂ) :=
  (vec_sum Finset.univ _ _ fun x => hp.memLp x).symm

/-- **Jensen's inequality**: the step function has at most the norm of the vector. -/
theorem norm_stepF_le (hp : ProbFam S ι p) (h : S.L2 ι k) : ‖vec S k (stepF S k p h)‖ ≤ ‖h‖ := by
  set c := cval S k p h with hc
  set e : Fin q → ℝ := fun x => ∫ σ, p x σ ∂(S.lawN ι k) with he
  have hpi : ∀ x, Integrable (p x) (S.lawN ι k) := fun x => Integrable.of_bound (hp.meas x).aestronglyMeasurable 1 (Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x σ)]; exact hp.le_one x σ)
  have h1 : ∀ σ, ‖stepF S k p h σ‖ ^ 2 ≤ ∑ x, ‖c x‖ ^ 2 * p x σ := by
    intro σ
    set m := ∑ x, ‖c x‖ * p x σ with hm
    have a1 : ‖stepF S k p h σ‖ ≤ m := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x σ)]
    have a2 : 0 ≤ ∑ x, p x σ * (‖c x‖ - m) ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x σ) (sq_nonneg _)
    have a3 : ∑ x, p x σ * (‖c x‖ - m) ^ 2 = ∑ x, ‖c x‖ ^ 2 * p x σ - 2 * m * m + m ^ 2 := by
      have : ∀ x, p x σ * (‖c x‖ - m) ^ 2 = ‖c x‖ ^ 2 * p x σ - 2 * m * (‖c x‖ * p x σ) + m ^ 2 * p x σ := fun x => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_one, mul_one, ← hm]
    have a4 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    nlinarith
  have h2 : ‖vec S k (stepF S k p h)‖ ^ 2 ≤ ∑ x, ‖c x‖ ^ 2 * e x := by
    rw [norm_vec_sq (stepF_memLp hp h)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun σ => sq_nonneg _) (integrable_finset_sum _ fun x _ => (hpi x).const_mul _) (Eventually.of_forall h1)).trans ?_
    rw [integral_finset_sum _ fun x _ => (hpi x).const_mul _]
    exact (Finset.sum_congr rfl fun x _ => integral_const_mul _ _).le
  have h3 : ⟪vec S k (stepF S k p h), h⟫_ℂ = ((∑ x, ‖c x‖ ^ 2 * e x : ℝ) : ℂ) := by
    rw [vec_stepF hp, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_smul_left]
    by_cases hx : e x = 0
    · have : cval S k p h x = 0 := by unfold cval; change ((e x : ℝ) : ℂ)⁻¹ * _ = 0; rw [hx]; simp
      rw [this, hx]; simp
    · have hx' : ((e x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
      have e1 : ⟪vec S k fun σ => (p x σ : ℂ), h⟫_ℂ = (e x : ℂ) * c x := by
        change _ = (e x : ℂ) * (((e x : ℝ) : ℂ)⁻¹ * _)
        rw [mul_inv_cancel_left₀ hx']
      rw [e1, mul_left_comm, mul_comm (e x : ℂ)]
      congr 1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
  have h4 : ∑ x, ‖c x‖ ^ 2 * e x ≤ ‖vec S k (stepF S k p h)‖ * ‖h‖ := by
    have a1 := norm_inner_le_norm (𝕜 := ℂ) (vec S k (stepF S k p h)) h
    rw [h3, Complex.norm_real] at a1
    exact (le_abs_self _).trans a1
  by_contra hlt
  push Not at hlt
  have h5 := h2.trans h4
  have h6 := (norm_nonneg h).trans_lt hlt
  nlinarith

theorem norm_shift (s : ι → ℕ) (f : S.L2 ι k) : ‖S.compL2 k (shiftTime s) f‖ ≤ ‖f‖ := by
  unfold ScalingSequence.compL2
  split_ifs with h
  · exact (LinearIsometry.norm_map _ f).le
  · simp

/-- The heat operator after a local projection, in terms of the shifted vector. -/
theorem heat_EB (s : ι → ℕ) (B : Set (ι × Plane)) (f : S.L2 ι k) :
    S.heatN k s (S.EB k B f) = S.EB k Set.univ (S.compL2 k (shiftTime s) (S.EB k B f)) := by
  change S.EB k Set.univ (S.compL2 k (shiftTime s) (S.EB k Set.univ (S.EB k B f))) = _
  rw [show S.EB k Set.univ (S.EB k B f) = S.EB k B f from congrArg (fun T => T f) (EB_comp_of_subset S k B Set.univ (Set.subset_univ B)).2]

/-- **The operator is close to one of finite rank.** `Ns` are the sites of the shifted region and `Os` contains the rows at time zero. -/
theorem kernel_close (hp : ProbFam S ι p) (s : ι → ℕ) (B : Set (ι × Plane)) (Ns Os : Set (ι × Site))
    (hN : ∀ z ∈ onRow (S.R k) B, (z.1, (z.2.1, z.2.2.1, z.2.2.2 + (s z.1 : ℤ))) ∈ Ns) (hO : onRow (S.R k) (Set.univ : Set (ι × Plane)) ⊆ Os) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u v : (ι → Spins) → ℝ, Measurable[copyAlg Ns] u → Measurable[copyAlg Os] v → Integrable u (S.lawN ι k) → Integrable v (S.lawN ι k) →
      |dfc (S.lawN ι k) p u v| ≤ ε * (∫ σ, |u σ| ∂(S.lawN ι k)) * ∫ σ, |v σ| ∂(S.lawN ι k)) (f : S.L2 ι k) :
    ‖S.heatN k s (S.EB k B f) - S.EB k Set.univ (vec S k (stepF S k p (S.compL2 k (shiftTime s) (S.EB k B f))))‖ ≤ 4 * ε * ‖f‖ := by
  set u := S.compL2 k (shiftTime s) (S.EB k B f) with hu
  -- the representatives
  obtain ⟨w, hwm, hw⟩ := (EB_eq_self_iff S k B (S.EB k B f)).1 (EB_idem B f)
  have hwm' : Measurable w := hwm.mono (copyAlg_le _) le_rfl
  have hwL : MemLp w 2 (S.lawN ι k) := (Lp.memLp _).ae_eq hw
  set hh := w ∘ shiftTime s with hhh
  have hhm : Measurable[copyAlg Ns] hh := hwm.comp (copy_move s hN)
  have hhL : MemLp hh 2 (S.lawN ι k) := hwL.comp_measurePreserving (shiftTime_mp s)
  have huv : u = vec S k hh := by
    rw [hu, ← vec_coe (S.EB k B f), vec_congr (Lp.memLp _) hw, compL2_vec (shiftTime_mp s) hwL]
  have hun : ‖u‖ ≤ ‖f‖ := (norm_shift s _).trans (norm_EB_apply B f)
  rw [heat_EB, ← hu, ← _root_.map_sub]
  set v := u - vec S k (stepF S k p u) with hv
  set D := S.EB k Set.univ v with hD
  obtain ⟨g₀, hg₀m, hg₀⟩ := (EB_eq_self_iff S k Set.univ D).1 (EB_idem _ v)
  have hg₀L : MemLp g₀ 2 (S.lawN ι k) := (Lp.memLp _).ae_eq hg₀
  have hDv : D = vec S k g₀ := by rw [← vec_coe D]; exact vec_congr (Lp.memLp _) hg₀
  set g : (ι → Spins) → ℂ := fun σ => star (g₀ σ) with hg
  have hgm : Measurable[copyAlg Os] g := ((continuous_star.measurable (α := ℂ)).comp hg₀m).mono (copyAlg_mono' hO) le_rfl
  have hgL : MemLp g 2 (S.lawN ι k) := hg₀L.star
  have hgn : ∫ σ, ‖g σ‖ ∂(S.lawN ι k) ≤ ‖D‖ := by
    rw [hDv]
    refine le_trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)).le (integral_norm_le hg₀L)
    exact norm_star _
  have hhn : ∫ σ, ‖hh σ‖ ∂(S.lawN ι k) ≤ ‖f‖ := by rw [huv] at hun; exact (integral_norm_le hhL).trans hun
  -- the scalar product of the difference with itself
  have hDD : ⟪D, D⟫_ℂ = ⟪D, v⟫_ℂ := by
    have h1 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (EB_isSelfAdjoint S k (Set.univ : Set (ι × Plane)))) D v
    change ⟪S.EB k Set.univ D, v⟫_ℂ = ⟪D, S.EB k Set.univ v⟫_ℂ at h1
    rw [← hD, show S.EB k Set.univ D = D from EB_idem _ v] at h1
    exact h1.symm
  have e1 : ⟪D, u⟫_ℂ = ∫ σ, hh σ * g σ ∂(S.lawN ι k) := by
    rw [huv, hDv, inner_vec hg₀L hhL]
    exact integral_congr_ae (Eventually.of_forall fun σ => mul_comm _ _)
  have e2 : ∀ x, ⟪D, vec S k fun σ => (p x σ : ℂ)⟫_ℂ = ∫ σ, g σ * (p x σ : ℂ) ∂(S.lawN ι k) := fun x => by
    rw [hDv, inner_vec hg₀L (hp.memLp x)]
  have e3 : ∀ x, ⟪vec S k fun σ => (p x σ : ℂ), u⟫_ℂ = ∫ σ, hh σ * (p x σ : ℂ) ∂(S.lawN ι k) := fun x => by
    rw [huv, inner_vec (hp.memLp x) hhL]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [Complex.star_def, Complex.conj_ofReal]
    exact mul_comm _ _
  have e4 : ⟪D, v⟫_ℂ = ∫ σ, hh σ * g σ ∂(S.lawN ι k) - ∑ x, (∫ σ, hh σ * (p x σ : ℂ) ∂(S.lawN ι k)) * (∫ σ, g σ * (p x σ : ℂ) ∂(S.lawN ι k)) /
      ((∫ σ, p x σ ∂(S.lawN ι k) : ℝ) : ℂ) := by
    rw [hv, inner_sub_right, e1, vec_stepF hp, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_smul_right, e2, cval, e3]
    ring
  have hmr : ∀ {m : MeasurableSpace (ι → Spins)} {X : (ι → Spins) → ℂ}, Measurable[m] X → (Measurable[m] fun σ => (X σ).re) ∧ Measurable[m] fun σ => (X σ).im := fun hX =>
    ⟨Complex.measurable_re.comp hX, Complex.measurable_im.comp hX⟩
  have key := complex_defect (S.lawN ι k) p hp.meas hp.nonneg hp.le_one hhL hgL hε (by
    rintro a ha b hb
    have ha' : Measurable[copyAlg Ns] a ∧ Integrable a (S.lawN ι k) := by
      rcases ha with rfl | rfl
      exacts [⟨(hmr hhm).1, (hhL.integrable one_le_two).re⟩, ⟨(hmr hhm).2, (hhL.integrable one_le_two).im⟩]
    have hb' : Measurable[copyAlg Os] b ∧ Integrable b (S.lawN ι k) := by
      rcases hb with rfl | rfl
      exacts [⟨(hmr hgm).1, (hgL.integrable one_le_two).re⟩, ⟨(hmr hgm).2, (hgL.integrable one_le_two).im⟩]
    exact h a b ha'.1 hb'.1 ha'.2 hb'.2)
  rw [← e4, ← hDD, inner_self_eq_norm_sq_to_K] at key
  have e5 : ‖((‖D‖ : ℝ) : ℂ) ^ 2‖ = ‖D‖ ^ 2 := by rw [norm_pow, Complex.norm_real, norm_norm]
  have key' : ‖D‖ ^ 2 ≤ 4 * ε * ‖f‖ * ‖D‖ := by
    refine (e5.symm.le.trans key).trans ?_
    have h0 : 0 ≤ ∫ σ, ‖g σ‖ ∂(S.lawN ι k) := integral_nonneg fun _ => norm_nonneg _
    gcongr
  by_contra hlt
  push Not at hlt
  have h6 : 0 ≤ 4 * ε * ‖f‖ := by positivity
  nlinarith [h6.trans_lt hlt]

variable (S k p) in
/-- The operator of finite rank. -/
noncomputable def finOp (s : ι → ℕ) (B : Set (ι × Plane)) : S.L2 ι k →L[ℂ] S.L2 ι k :=
  ∑ x, (((∫ σ, p x σ ∂(S.lawN ι k) : ℝ) : ℂ)⁻¹ • (innerSL ℂ (vec S k fun σ => (p x σ : ℂ))).comp ((S.compL2 k (shiftTime s)).comp (S.EB k B))).smulRight
    (S.EB k Set.univ (vec S k fun σ => (p x σ : ℂ)))

theorem finOp_apply (hp : ProbFam S ι p) (s : ι → ℕ) (B : Set (ι × Plane)) (f : S.L2 ι k) :
    finOp S k p s B f = S.EB k Set.univ (vec S k (stepF S k p (S.compL2 k (shiftTime s) (S.EB k B f)))) := by
  rw [vec_stepF hp, _root_.map_sum, finOp, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [_root_.map_smul]
  rfl

theorem finOp_rank (s : ι → ℕ) (B : Set (ι × Plane)) : Module.Finite ℂ (LinearMap.range (finOp S k p s B).toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range (finOp S k p s B).toLinearMap) ≤ q := by
  set V := Submodule.span ℂ (Set.range fun x : Fin q => S.EB k Set.univ (vec S k fun σ => (p x σ : ℂ))) with hV
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hle : LinearMap.range (finOp S k p s B).toLinearMap ≤ V := by
    rintro _ ⟨f, rfl⟩
    change finOp S k p s B f ∈ V
    rw [finOp, ContinuousLinearMap.sum_apply]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans ?_⟩
  exact (finrank_range_le_card _).trans (Fintype.card_fin q).le

end kernel

end IsingCompleteness.Emb
