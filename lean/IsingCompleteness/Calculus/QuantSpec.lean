-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Quant
public import IsingCompleteness.Limit.BoostsHeat
public import IsingCompleteness.Limit.BoostsInst

/-!
# Cutoffs of the energies and momenta

A function of all energies and momenta that is one on the spectrum of the occupied states with total energy at most `Y₁` acts as the identity on every occupied state with energies at most `Y < Y₁`. There is no error. Such a function is used as a cutoff of the energies and momenta.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter MeasureTheory LimB
open scoped ContDiff Topology BigOperators InnerProductSpace SchwartzMap

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ι : Type} [Fintype ι]

/-- **Integrals of functions of the energies and momenta of the factors**, applied to a product vector: the norm is bounded by the supremum of the function on the spectrum. -/
theorem norm_integral_tp_le {R : Type} [MeasurableSpace R] {ν : Measure R} [SFinite ν] {G : R → ℂ} (hG : Integrable G ν) {B : R → ι → Bd T.H} {b : R → ι → Vec3 → ℂ} (hb : ∀ r i, Rep T (B r i) (b r i))
    (hbm : Measurable fun q : R × (ι → Vec3) => ∏ i, b q.1 i (q.2 i)) (hbi : ∀ r i, Measurable (b r i)) (hb1 : ∀ r i k, ‖b r i k‖ ≤ 1) (y : ι → T.H)
    (ht : Integrable (fun r => G r • (HT.tp fun i => B r i (y i) : T.HH ι)) ν) {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ᵐ k ∂(Measure.pi fun i => T.spec (y i)), ‖∫ r, G r * ∏ i, b r i (k i) ∂ν‖ ≤ ε) :
    ‖∫ r, G r • (HT.tp fun i => B r i (y i) : T.HH ι) ∂ν‖ ≤ ε * ∏ i, ‖y i‖ := by
  set 𝓜 : Measure (ι → Vec3) := Measure.pi fun i => T.spec (y i) with h𝓜
  let β : R → (ι → Vec3) → ℂ := fun r k => ∏ i, b r i (k i)
  let t : R → T.HH ι := fun r => HT.tp fun i => B r i (y i)
  have hβ1 : ∀ r k, ‖β r k‖ ≤ 1 := fun r k => by
    simp only [β]; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hb1 r i (k i)
  have hβm : ∀ r, Measurable (β r) := fun r => hbm.comp (measurable_const.prodMk measurable_id)
  have hinner : ∀ r r', ⟪t r, t r'⟫_ℂ = ∫ k, star (β r k) * β r' k ∂𝓜 := fun r r' => by
    have h1 : ∀ i, ⟪B r i (y i), B r' i (y i)⟫_ℂ = ∫ k, star (b r i k) * b r' i k ∂(T.spec (y i)) := fun i => by
      have h2 := (hb r i).adjoint.comp (hb r' i) (Complex.continuous_conj.measurable.comp (hbi r i)) (hbi r' i) 1 (fun k _ => by rw [RCLike.norm_conj]; exact hb1 r i k) (fun k _ => hb1 r' i k) (y i)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h2
      exact h2
    simp only [t]
    rw [HT.inner_tp]
    simp only [h1]
    rw [← integral_fintype_prod_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [β, star_prod, Finset.prod_mul_distrib]
  let h : (ι → Vec3) → ℂ := fun k => ∫ r, G r * β r k ∂ν
  have hint0 : Integrable (fun q : R × (ι → Vec3) => G q.1 * β q.1 q.2) (ν.prod 𝓜) := by
    refine (hG.norm.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : ι → Vec3 => (1 : ℝ)) 𝓜)).mono' (hG.aestronglyMeasurable.comp_fst.mul hbm.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hβ1 _ _) (norm_nonneg _)
  have hhi : Integrable h 𝓜 := hint0.integral_prod_right
  set Z : T.HH ι := ∫ r, G r • t r ∂ν with hZ
  have hF1 : ∀ r, ⟪t r, Z⟫_ℂ = ∫ k, star (β r k) * h k ∂𝓜 := fun r => by
    have e1 : ⟪t r, Z⟫_ℂ = ∫ r', G r' * ⟪t r, t r'⟫_ℂ ∂ν := by
      have := (innerSL ℂ (t r)).integral_comp_comm ht
      refine Eq.trans this.symm (integral_congr_ae (Eventually.of_forall fun r' => ?_))
      change ⟪t r, G r' • t r'⟫_ℂ = _
      rw [inner_smul_right]
    have hi : Integrable (Function.uncurry fun (r' : R) (k : ι → Vec3) => G r' * (star (β r k) * β r' k)) (ν.prod 𝓜) := by
      refine hint0.norm.mono' (hG.aestronglyMeasurable.comp_fst.mul (((Complex.continuous_conj.measurable.comp (hβm r)).comp measurable_snd).mul hbm).aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
      change ‖G q.1 * (star (β r q.2) * β q.1 q.2)‖ ≤ ‖G q.1 * β q.1 q.2‖
      rw [norm_mul, norm_mul, norm_mul, norm_star]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (hβ1 _ _)
    rw [e1]
    simp only [hinner, ← integral_const_mul]
    rw [integral_integral_swap hi]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [h]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r' => by ring)
  have hF2 : ⟪Z, Z⟫_ℂ = ∫ k, h k * star (h k) ∂𝓜 := by
    have e1 : ⟪Z, Z⟫_ℂ = ∫ r, G r * ⟪Z, t r⟫_ℂ ∂ν := by
      have := (innerSL ℂ Z).integral_comp_comm ht
      refine Eq.trans this.symm (integral_congr_ae (Eventually.of_forall fun r => ?_))
      change ⟪Z, G r • t r⟫_ℂ = _
      rw [inner_smul_right]
    have e2 : ∀ r, ⟪Z, t r⟫_ℂ = ∫ k, β r k * star (h k) ∂𝓜 := fun r => by
      rw [← inner_conj_symm, hF1, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp
    set Cg : ℝ := ∫ r, ‖G r‖ ∂ν with hCg
    have hhb : ∀ k, ‖h k‖ ≤ Cg := fun k => norm_integral_le_of_norm_le hG.norm (Eventually.of_forall fun r => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hβ1 _ _))
    have hi : Integrable (Function.uncurry fun (r : R) (k : ι → Vec3) => G r * (β r k * star (h k))) (ν.prod 𝓜) := by
      refine (hint0.norm.mul_const Cg).mono' (hG.aestronglyMeasurable.comp_fst.mul (hbm.aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable hhi.aestronglyMeasurable).comp_snd))
        (Eventually.of_forall fun q => ?_)
      change ‖G q.1 * (β q.1 q.2 * star (h q.2))‖ ≤ ‖G q.1 * β q.1 q.2‖ * Cg
      rw [← mul_assoc, norm_mul, norm_star]
      gcongr
      exact hhb _
    rw [e1]
    simp only [e2, ← integral_const_mul]
    rw [integral_integral_swap hi]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change ∫ r, G r * (β r k * star (h k)) ∂ν = h k * star (h k)
    simp only [h]
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun r => by ring)
  have hmass : 𝓜.real univ = (∏ i, ‖y i‖) ^ 2 := by
    rw [measureReal_def, h𝓜, Measure.pi_univ, ENNReal.toReal_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => spec_univ T (y i)
  have hsq : ‖Z‖ ^ 2 ≤ (ε * ∏ i, ‖y i‖) ^ 2 := by
    have e1 : ‖Z‖ ^ 2 = ‖⟪Z, Z⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [e1, hF2, mul_pow, ← hmass]
    refine norm_integral_le_of_norm_le_const (hs.mono fun k hk => ?_)
    rw [norm_mul, norm_star, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) hk 2
  exact le_of_sq_le_sq hsq (mul_nonneg hε (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- The energy-momentum of the factors is in the spectrum of the occupied states. -/
def InSpec (k : ι → Vec3) : Prop := ∀ i, 0 ≤ (k i).2.2 ∧ (k i).1 ^ 2 + (k i).2.1 ^ 2 ≤ (k i).2.2 ^ 2 ∧ T.m ≤ mass (k i)

theorem inSpec_ae {y : ι → T.H} (hy : ∀ i, ⟪T.vac, y i⟫_ℂ = 0) : ∀ᵐ k ∂(Measure.pi fun i => T.spec (y i)), InSpec T k := by
  refine eventually_all.2 fun i => ?_
  have h1 : ∀ᵐ k ∂(T.spec (y i)), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := T.spec_cone (y i)
  have h2 : ∀ᵐ k ∂(T.spec (y i)), T.m ≤ mass k := by
    have := T.gap (y i) (hy i)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with k hk using not_lt.1 hk
  have h3 := h1.and h2
  have h4 := (Measure.quasiMeasurePreserving_eval (μ := fun i => T.spec (y i)) i).ae h3
  filter_upwards [h4] with k hk using ⟨hk.1.1, hk.1.2, hk.2⟩

theorem rep_heat_pow (l : ℕ) : Rep T ((T.heat 1) ^ l) fun k => (Real.exp (-(l * max k.2.2 0)) : ℂ) := by
  have h0 : ∀ l : ℕ, Measurable fun k : Vec3 => (Real.exp (-(l * max k.2.2 0)) : ℂ) := fun l => by fun_prop
  have h1 : ∀ (l : ℕ) (k : Vec3), ‖(Real.exp (-(l * max k.2.2 0)) : ℂ)‖ ≤ 1 := fun l k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ (l : ℝ) * max k.2.2 0 := by positivity
    linarith
  induction l with
  | zero =>
    have h := rep_U T 0
    have e : T.U 0 = (T.heat 1) ^ 0 := by rw [T.U_zero]; rfl
    rw [e] at h
    refine h.congr fun k _ => ?_
    simp [mink]
  | succ l ih =>
    have h := ih.comp ((rep_heat T zero_le_one).congr (g' := fun k => (Real.exp (-((1 : ℕ) * max k.2.2 0)) : ℂ)) fun k hk => by
      rw [eE, max_eq_left hk]; push_cast; ring_nf) (h0 l) (h0 1) 1 (fun k _ => h1 l k) fun k _ => h1 1 k
    rw [pow_succ]
    refine h.congr fun k _ => ?_
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    push_cast; ring

theorem stepH_pow_tp (y : ι → T.H) (l : ℕ) : (T.stepH ι ^ l) (HT.tp y) = HT.tp fun i => (T.heat 1 ^ l) (y i) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ']
    change T.stepH ι ((T.stepH ι ^ l) (HT.tp y)) = _
    rw [ih, ScalingLimit.stepH, HT.map_tp]
    congr 1
    funext i
    rw [pow_succ']; rfl

theorem heat_pos : (T.heat 1).IsPositive := by
  refine ⟨?_, fun ψ => ?_⟩
  · exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (ContinuousLinearMap.isSelfAdjoint_iff'.2 (heat_adjoint T zero_le_one)))
  · have h := T.spec_heat ψ 1 zero_le_one
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, h, Complex.conj_ofReal]
    exact integral_nonneg fun k => (Real.exp_pos _).le

theorem integral_prod_fin {P₁ M : Type} [MeasurableSpace P₁] [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M] {μ₁ : Measure P₁} [SFinite μ₁] {N : ℕ} {f : P₁ × Fin N → M} (hf : Integrable f (μ₁.prod Measure.count)) :
    ∫ r, f r ∂(μ₁.prod Measure.count) = ∑ l, ∫ p, f (p, l) ∂μ₁ := by
  rw [integral_prod_symm _ hf, integral_count]

omit [Fintype ι] in
theorem norm_exp_neg_le {l : ℕ} (x : ℝ) : ‖(Real.exp (-(l * max x 0)) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ (l : ℝ) * max x 0 := by positivity
  linarith

theorem cont_tr (x : T.HH ι) : Continuous fun c : ι → Vec3 => HT.map (fun i => T.U (c i)) x :=
  HT.continuous_map_apply (E := fun _ : ι => T.H) (F := fun _ : ι => T.H) (fun i (c : ι → Vec3) => T.U (c i)) 1 (fun i c => opNorm_iso (T.U_norm _)) (fun i x => (T.U_cont x).comp (continuous_apply i)) x

theorem norm_tr (c : ι → Vec3) (x : T.HH ι) : ‖HT.map (fun i => T.U (c i)) x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun i => T.U_norm _) x

theorem norm_stepH_le : ‖T.stepH ι‖ ≤ 1 := (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact norm_heat_le T zero_le_one ψ)

theorem norm_stepH_pow_le (l : ℕ) (x : T.HH ι) : ‖(T.stepH ι ^ l) x‖ ≤ ‖x‖ := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [pow_succ']
    refine ((T.stepH ι).le_opNorm _).trans ?_
    calc ‖T.stepH ι‖ * ‖(T.stepH ι ^ l) x‖ ≤ 1 * ‖x‖ := by gcongr; exact norm_stepH_le T
      _ = _ := one_mul _

/-- An integral of translations and a polynomial of `e^{-H}`, applied to a product vector without vacuum components. -/
theorem norm_poly_le {P₁ : Type} [MeasurableSpace P₁] {μ₁ : Measure P₁} [SFinite μ₁] {G₁ : P₁ → ℂ} (hG₁ : Integrable G₁ μ₁) {c : P₁ → ι → Vec3} (hc : Measurable c) (q : Polynomial ℝ) {y : ι → T.H}
    (hy : ∀ i, ⟪T.vac, y i⟫_ℂ = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ k : ι → Vec3, InSpec T k → ‖(∫ p, G₁ p * Complex.exp (Complex.I * ((∑ i, mink (k i) (c p i) : ℝ) : ℂ)) ∂μ₁) * ((q.eval (Real.exp (-∑ i, (k i).2.2)) : ℝ) : ℂ)‖ ≤ ε) :
    ‖∫ p, G₁ p • HT.map (fun i => T.U (c p i)) (Polynomial.aeval (T.stepH ι) q (HT.tp y : T.HH ι)) ∂μ₁‖ ≤ ε * ∏ i, ‖y i‖ := by
  let N := q.natDegree + 1
  let G : P₁ × Fin N → ℂ := fun r => G₁ r.1 * (q.coeff r.2 : ℂ)
  let B : P₁ × Fin N → ι → Bd T.H := fun r i => (T.U (c r.1 i)).comp (T.heat 1 ^ (r.2 : ℕ))
  let b : P₁ × Fin N → ι → Vec3 → ℂ := fun r i k => Complex.exp (Complex.I * (mink k (c r.1 i) : ℝ)) * (Real.exp (-((r.2 : ℕ) * max k.2.2 0)) : ℂ)
  have hGi : Integrable G (μ₁.prod Measure.count) := hG₁.mul_prod (Integrable.of_finite (f := fun l : Fin N => (q.coeff l : ℂ)))
  have hb : ∀ r i, Rep T (B r i) (b r i) := fun r i =>
    (rep_U T (c r.1 i)).comp (rep_heat_pow T r.2) (by unfold mink; fun_prop) (by fun_prop) 1 (fun k _ => by rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le) fun k _ => norm_exp_neg_le _
  have hb1 : ∀ r i k, ‖b r i k‖ ≤ 1 := fun r i k => by
    change ‖Complex.exp (Complex.I * (mink k (c r.1 i) : ℝ)) * (Real.exp (-((r.2 : ℕ) * max k.2.2 0)) : ℂ)‖ ≤ 1
    rw [norm_mul, Dat.norm_cexp, one_mul]; exact norm_exp_neg_le _
  have hbi : ∀ r i, Measurable (b r i) := fun r i => by simp only [b]; unfold mink; fun_prop
  have hbm : Measurable fun q : (P₁ × Fin N) × (ι → Vec3) => ∏ i, b q.1 i (q.2 i) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have m1 : Measurable fun q : (P₁ × Fin N) × (ι → Vec3) => c q.1.1 i := (measurable_pi_apply i).comp (hc.comp (measurable_fst.comp measurable_fst))
    have m2 : Measurable fun q : (P₁ × Fin N) × (ι → Vec3) => q.2 i := (measurable_pi_apply i).comp measurable_snd
    have m3 : Measurable fun q : (P₁ × Fin N) × (ι → Vec3) => (((q.1.2 : Fin N) : ℕ) : ℝ) := (measurable_of_finite fun l : Fin N => ((l : ℕ) : ℝ)).comp (measurable_snd.comp measurable_fst)
    have m4 : Measurable fun q : (P₁ × Fin N) × (ι → Vec3) => mink (q.2 i) (c q.1.1 i) := by unfold mink; fun_prop
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp m4).const_mul _)).mul
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((m3.mul ((measurable_snd.comp (measurable_snd.comp m2)).max measurable_const)).neg)))
  let x : T.HH ι := HT.tp y
  let t : P₁ × Fin N → T.HH ι := fun r => HT.tp fun i => B r i (y i)
  have ht1 : ∀ r, t r = HT.map (fun i => T.U (c r.1 i)) ((T.stepH ι ^ (r.2 : ℕ)) x) := fun r => by
    change _ = HT.map (fun i => T.U (c r.1 i)) ((T.stepH ι ^ (r.2 : ℕ)) (HT.tp y))
    rw [stepH_pow_tp, HT.map_tp]; rfl
  have htm : StronglyMeasurable t := by
    have h1 : Continuous fun q : (ι → Vec3) × Fin N => HT.map (fun i => T.U (q.1 i)) ((T.stepH ι ^ (q.2 : ℕ)) x) :=
      continuous_apply₂ (A := fun q : (ι → Vec3) × Fin N => HT.map fun i => T.U (q.1 i)) (fun q x => norm_tr T q.1 x) (fun x => (cont_tr T x).comp continuous_fst)
        ((continuous_of_discreteTopology (f := fun l : Fin N => (T.stepH ι ^ (l : ℕ)) x)).comp continuous_snd)
    have h2 := h1.stronglyMeasurable.comp_measurable ((hc.comp measurable_fst).prodMk (measurable_snd : Measurable fun r : P₁ × Fin N => r.2))
    have h3 : t = fun r => HT.map (fun i => T.U (c r.1 i)) ((T.stepH ι ^ (r.2 : ℕ)) x) := funext ht1
    rw [h3]
    exact h2
  have hti : Integrable (fun r => G r • t r) (μ₁.prod Measure.count) := by
    refine (hGi.norm.mul_const ‖x‖).mono' (hGi.aestronglyMeasurable.smul htm.aestronglyMeasurable) (Eventually.of_forall fun r => ?_)
    rw [norm_smul, ht1, norm_tr]; gcongr; exact norm_stepH_pow_le T _ x
  have hval : ∫ p, G₁ p • HT.map (fun i => T.U (c p i)) (Polynomial.aeval (T.stepH ι) q x) ∂μ₁ = ∫ r, G r • t r ∂(μ₁.prod Measure.count) := by
    rw [integral_prod_fin hti, ← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have e2 : Polynomial.aeval (T.stepH ι) q = ∑ l : Fin N, q.coeff l • T.stepH ι ^ (l : ℕ) := by rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]
      change G₁ p • HT.map (fun i => T.U (c p i)) (Polynomial.aeval (T.stepH ι) q x) = ∑ l : Fin N, (G₁ p * (q.coeff l : ℂ)) • t (p, l)
      rw [e2, _root_.sum_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ht1, _root_.smul_apply, ← Complex.coe_smul, map_smul, smul_smul]
    · intro l _
      refine ((hG₁.mul_const (q.coeff l : ℂ)).norm.mul_const ‖x‖).mono' ((hG₁.mul_const (q.coeff l : ℂ)).aestronglyMeasurable.smul (htm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      change ‖(G₁ p * (q.coeff l : ℂ)) • t (p, l)‖ ≤ _
      rw [norm_smul, ht1, norm_tr]; gcongr; exact norm_stepH_pow_le T _ x
  change ‖∫ p, G₁ p • HT.map (fun i => T.U (c p i)) (Polynomial.aeval (T.stepH ι) q x) ∂μ₁‖ ≤ _
  rw [hval]
  refine norm_integral_tp_le T hGi hb hbm hbi hb1 y hti hε ?_
  filter_upwards [inSpec_ae T hy] with k hk
  refine le_trans (le_of_eq (congrArg norm ?_)) (hs k hk)
  -- the function at a point of the spectrum
  have hprod : ∀ r : P₁ × Fin N, ∏ i, b r i (k i) = Complex.exp (Complex.I * ((∑ i, mink (k i) (c r.1 i) : ℝ) : ℂ)) * ((Real.exp (-∑ i, (k i).2.2) ^ (r.2 : ℕ) : ℝ) : ℂ) := fun r => by
    change ∏ i, (Complex.exp (Complex.I * (mink (k i) (c r.1 i) : ℝ)) * (Real.exp (-((r.2 : ℕ) * max (k i).2.2 0)) : ℂ)) = _
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_prod, ← Real.exp_sum, ← Real.exp_nat_mul]
    congr 2
    · push_cast; rfl
    · congr 1
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
      congr 2
      exact Finset.sum_congr rfl fun i _ => max_eq_left (hk i).1
  have hGb : Integrable (fun r => G r * ∏ i, b r i (k i)) (μ₁.prod Measure.count) := by
    refine hGi.norm.mono' (hGi.aestronglyMeasurable.mul (hbm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (Eventually.of_forall fun r => ?_)
    rw [norm_mul, norm_prod]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hb1 r i (k i))
  rw [integral_prod_fin hGb, Polynomial.eval_eq_sum_range, Finset.sum_range, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change G₁ p * (q.coeff l : ℂ) * ∏ i, b (p, l) i (k i) = _
  rw [hprod]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
-- one long proof with many instances on the tensor product
/-- **Exact cutoffs of the energies and momenta.** `g` is the density of a function of the energies and momenta of the factors. If the function is one at all points of the spectrum of the occupied states with total energy at
most `Y₁`, its operator is the identity on the occupied states with energies at most `Y < Y₁`. -/
theorem cutoff_eq {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ] {g : P → ℂ} (hg : Integrable g μ) {a : P → ι → Vec3} (ha : Measurable a) {Y Y₁ : ℝ} (hY : Y < Y₁)
    (h1 : ∀ k : ι → Vec3, InSpec T k → ∑ i, (k i).2.2 ≤ Y₁ → ∫ p, g p * Complex.exp (Complex.I * ((∑ i, mink (k i) (a p i) : ℝ) : ℂ)) ∂μ = 1) (v : T.HH ι) (hv : T.Occupied v)
    (hE : EnergiesIn (T.stepH ι) (Set.Iic Y) v) : ∫ p, g p • HT.map (fun i => T.U (a p i)) v ∂μ = v := by
  have hApos : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => heat_pos T
  have hsa : IsSelfAdjoint (T.stepH ι) := hApos.isSelfAdjoint
  have hUi : ∀ x : T.HH ι, Integrable (fun p => g p • HT.map (fun i => T.U (a p i)) x) μ := fun x => by
    refine (hg.norm.mul_const ‖x‖).mono' (hg.aestronglyMeasurable.smul ((cont_tr T x).stronglyMeasurable.comp_measurable ha).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, norm_tr]
  set Cg : ℝ := ∫ p, ‖g p‖ ∂μ with hCg
  have hCg0 : 0 ≤ Cg := integral_nonneg fun _ => norm_nonneg _
  let Q : T.HH ι →L[ℂ] T.HH ι := LinearMap.mkContinuous
    { toFun := fun x => (∫ p, g p • HT.map (fun i => T.U (a p i)) x ∂μ) - x
      map_add' := fun x x' => by simp only [map_add, smul_add]; rw [integral_add (hUi x) (hUi x')]; abel
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply, smul_sub]; rw [← integral_smul]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun p => smul_comm _ _ _) } (Cg + 1) fun x => by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul]
    gcongr
    rw [hCg, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hg.norm.mul_const _) (Eventually.of_forall fun p => by rw [norm_smul, norm_tr])
  have hQ : ∀ x, Q x = (∫ p, g p • HT.map (fun i => T.U (a p i)) x ∂μ) - x := fun x => rfl
  have hQn : ∀ x, ‖Q x‖ ≤ (Cg + 1) * ‖x‖ := fun x => (Q.le_opNorm x).trans (by gcongr; exact LinearMap.mkContinuous_norm_le _ (by positivity) _)
  suffices hQv : Q v = 0 by rw [hQ, sub_eq_zero] at hQv; exact hQv
  -- a cutoff of the total energy
  let F : ℝ → ℝ := fun x => max 0 (min 1 ((x - Real.exp (-Y₁)) / (Real.exp (-Y) - Real.exp (-Y₁))))
  have hD : 0 < Real.exp (-Y) - Real.exp (-Y₁) := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have hFc : Continuous F := by fun_prop
  have hF1 : ∀ E ≤ Y, F (Real.exp (-E)) = 1 := fun E hE => by
    have : 1 ≤ (Real.exp (-E) - Real.exp (-Y₁)) / (Real.exp (-Y) - Real.exp (-Y₁)) := by
      rw [le_div_iff₀ hD, one_mul]
      have := Real.exp_le_exp.2 (neg_le_neg hE)
      linarith
    simp only [F]; rw [min_eq_left this]; norm_num
  have hF0 : ∀ E, Y₁ ≤ E → F (Real.exp (-E)) = 0 := fun E hE => by
    have : (Real.exp (-E) - Real.exp (-Y₁)) / (Real.exp (-Y) - Real.exp (-Y₁)) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hD.le
      have := Real.exp_le_exp.2 (neg_le_neg hE)
      linarith
    simp only [F]
    exact max_eq_left ((min_le_right _ _).trans this)
  have hFv : cfc F (T.stepH ι) v = v := by
    have h2 := hE (fun x => F x - 1) (hFc.sub continuous_const) fun E hE => by rw [hF1 E hE, sub_self]
    rw [cfc_sub (fun x => F x) (fun _ => (1 : ℝ)) (T.stepH ι) hFc.continuousOn continuousOn_const, cfc_const_one ℝ (T.stepH ι)] at h2
    exact sub_eq_zero.1 h2
  have key : ∀ y : ι → T.H, (∀ i, ⟪T.vac, y i⟫_ℂ = 0) → Q (cfc F (T.stepH ι) (HT.tp y)) = 0 := fun y hy => by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    set Py : ℝ := ∏ i, ‖y i‖ with hPy
    have hPy0 : 0 ≤ Py := Finset.prod_nonneg fun _ _ => norm_nonneg _
    set ε' : ℝ := ε / (2 * (Cg + 1) * (Py + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 F hFc.continuousOn ε' hε'0
    have hdiff : ‖cfc F (T.stepH ι) - Polynomial.aeval (T.stepH ι) q‖ ≤ ε' := by
      rw [← cfc_polynomial q (T.stepH ι), ← cfc_sub (fun x => F x) (fun x => q.eval x) (T.stepH ι) hFc.continuousOn q.continuous.continuousOn]
      refine norm_cfc_le hε'0.le fun x hx => ?_
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hq x (Clus.spectrum_unit hApos (norm_stepH_le T) hx)).le
    -- the operator minus the identity as one integral
    let c : P ⊕ Unit → ι → Vec3 := Sum.elim a fun _ => 0
    let G₁ : P ⊕ Unit → ℂ := Sum.elim g fun _ => -1
    have hG₁ : Integrable G₁ (μ.map Sum.inl + (Measure.dirac ()).map Sum.inr) :=
      integrable_add_measure.2 ⟨(Dat.emb_inl (α := P) (β := Unit)).integrable_map_iff.2 hg, (Dat.emb_inr (α := P) (β := Unit)).integrable_map_iff.2 (integrable_const (-1 : ℂ))⟩
    have hval : ∀ x : T.HH ι, Q x = ∫ p, G₁ p • HT.map (fun i => T.U (c p i)) x ∂(μ.map Sum.inl + (Measure.dirac ()).map Sum.inr) := fun x => by
      have h2 : Integrable (fun _ : Unit => (-1 : ℂ) • HT.map (fun i : ι => T.U ((0 : ι → Vec3) i)) x) (Measure.dirac ()) := integrable_const _
      rw [Dat.integral_sum_map (φ := fun p => G₁ p • HT.map (fun i => T.U (c p i)) x) (hUi x) h2]
      have h3 : HT.map (fun i : ι => T.U ((0 : ι → Vec3) i)) x = x := by
        have : (fun i : ι => T.U ((0 : ι → Vec3) i)) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun i => T.U_zero
        rw [this, HT.map_id]; rfl
      change _ = (∫ p, g p • HT.map (fun i => T.U (a p i)) x ∂μ) + ∫ _p : Unit, (-1 : ℂ) • HT.map (fun i : ι => T.U ((0 : ι → Vec3) i)) x ∂(Measure.dirac ())
      rw [h3, hQ]
      simp [sub_eq_add_neg]
    have hsmall : ‖Q (Polynomial.aeval (T.stepH ι) q (HT.tp y))‖ ≤ ((Cg + 1) * ε') * Py := by
      rw [hval]
      have hcm : Measurable c := measurable_fun_sum ha measurable_const
      refine norm_poly_le T hG₁ hcm q hy (by positivity) fun k hk => ?_
      have hm : Measurable fun p => ∑ i, mink (k i) (a p i) := Finset.measurable_sum _ fun i _ => by
        have := (measurable_pi_apply i).comp ha
        unfold mink; fun_prop
      have hχi : Integrable (fun p => g p * Complex.exp (Complex.I * ((∑ i, mink (k i) (a p i) : ℝ) : ℂ))) μ := by
        refine hg.norm.mono' (hg.aestronglyMeasurable.mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hm).const_mul _)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Dat.norm_cexp, mul_one]
      set χ : ℂ := ∫ p, g p * Complex.exp (Complex.I * ((∑ i, mink (k i) (a p i) : ℝ) : ℂ)) ∂μ with hχ
      have h3 : ∑ i, mink (k i) ((0 : ι → Vec3) i) = 0 := Finset.sum_eq_zero fun i _ => by simp [mink]
      have h2 : ∫ p, G₁ p * Complex.exp (Complex.I * ((∑ i, mink (k i) (c p i) : ℝ) : ℂ)) ∂(μ.map Sum.inl + (Measure.dirac ()).map Sum.inr) = χ - 1 := by
        have h4 : Integrable (fun _ : Unit => (-1 : ℂ) * Complex.exp (Complex.I * ((∑ i, mink (k i) ((0 : ι → Vec3) i) : ℝ) : ℂ))) (Measure.dirac ()) := integrable_const _
        rw [Dat.integral_sum_map (φ := fun p => G₁ p * Complex.exp (Complex.I * ((∑ i, mink (k i) (c p i) : ℝ) : ℂ))) hχi h4]
        change χ + ∫ _p : Unit, (-1 : ℂ) * Complex.exp (Complex.I * ((∑ i, mink (k i) ((0 : ι → Vec3) i) : ℝ) : ℂ)) ∂(Measure.dirac ()) = _
        rw [h3]
        simp [sub_eq_add_neg]
      rw [h2, norm_mul]
      have hE0 : 0 ≤ ∑ i, (k i).2.2 := Finset.sum_nonneg fun i _ => (hk i).1
      rcases le_or_gt (∑ i, (k i).2.2) Y₁ with hle | hgt
      · rw [hχ, h1 k hk hle, sub_self, norm_zero, zero_mul]; positivity
      · have h5 := hq _ ⟨(Real.exp_pos (-∑ i, (k i).2.2)).le, Real.exp_le_one_iff.2 (by linarith)⟩
        rw [hF0 _ hgt.le, sub_zero] at h5
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h4 : ‖χ - 1‖ ≤ Cg + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          gcongr
          exact norm_integral_le_of_norm_le hg.norm (Eventually.of_forall fun p => by rw [norm_mul, Dat.norm_cexp, mul_one])
        exact mul_le_mul h4 h5.le (abs_nonneg _) (by positivity)
    have e1 : Q (cfc F (T.stepH ι) (HT.tp y)) = Q ((cfc F (T.stepH ι) - Polynomial.aeval (T.stepH ι) q) (HT.tp y)) + Q (Polynomial.aeval (T.stepH ι) q (HT.tp y)) := by
      rw [← map_add, _root_.sub_apply, sub_add_cancel]
    rw [e1]
    have h5 : ‖Q ((cfc F (T.stepH ι) - Polynomial.aeval (T.stepH ι) q) (HT.tp y))‖ ≤ (Cg + 1) * (ε' * Py) := by
      refine (hQn _).trans ?_
      gcongr
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [HT.norm_tp]
      gcongr
    calc _ ≤ (Cg + 1) * (ε' * Py) + ((Cg + 1) * ε') * Py := (norm_add_le _ _).trans (add_le_add h5 hsmall)
      _ = ε * (Py / (Py + 1)) := by rw [hε']; field_simp; ring
      _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  have hop : (Q.comp (cfc F (T.stepH ι))).comp (T.occ (ι := ι)) = 0 := HT.ext_clm fun x => by
    change Q (cfc F (T.stepH ι) (T.occ (HT.tp x))) = 0
    rw [ScalingLimit.occ, HT.map_tp]
    refine key _ fun i => ?_
    simp [inner_sub_right, inner_smul_right, T.vac_norm]
  have h6 := DFunLike.congr_fun hop v
  change Q (cfc F (T.stepH ι) (T.occ v)) = 0 at h6
  rwa [hv, hFv] at h6

/-- **The cutoffs of the energies and momenta.** `η` maps the space `Y'` of the density to the parameters without positions, and the function is one on the spectrum of the occupied states with total energy at most `Y₁`.
Then the operator is the identity on families of occupied states with energies at most `Y < Y₁`. -/
theorem op_cutoff_eq {n : ℕ} (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) {W : Type} [Fintype W] {Y' : Type} [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] [FiniteDimensional ℝ Y'] [MeasurableSpace Y']
    [BorelSpace Y'] (g : 𝓢(Y', ℂ)) (η : Y' →L[ℝ] Par n) (hη : ∀ y i, η y (i, 3) = 0 ∧ η y (i, 4) = 0) {Y Y₁ : ℝ} (hY : Y < Y₁)
    (h1 : ∀ l : Par n, (∀ i, 0 ≤ l (i, 0) ∧ l (i, 1) ^ 2 + l (i, 2) ^ 2 ≤ l (i, 0) ^ 2 ∧ T.m ≤ √(l (i, 0) ^ 2 - (l (i, 1) ^ 2 + l (i, 2) ^ 2))) → ∑ i, l (i, 0) ≤ Y₁ →
      ∫ y, g y * Complex.exp (Complex.I * (⟪l, η y⟫_ℝ : ℝ)) = 1)
    (v : Fml W (T.HH ι)) (hv : ∀ w, T.Occupied (v w)) (hE : ∀ w, EnergiesIn (T.stepH ι) (Set.Iic Y) (v w)) : (Dat.ofLin (Fml W (T.HH ι)) g η).op (qRep T e z L hL W) v = v := by
  have : ProperSpace Y' := FiniteDimensional.proper ℝ Y'
  let a : Y' → ι → Vec3 := fun y i => (-(η y (e.symm i, 1)), -(η y (e.symm i, 2)), η y (e.symm i, 0))
  have hηc : ∀ q, Continuous fun y => η y q := fun q => (EuclideanSpace.proj q : Par n →L[ℝ] ℝ).continuous.comp η.continuous
  have ha : Measurable a := measurable_pi_iff.2 fun i => Measurable.prodMk (hηc (e.symm i, 1)).neg.measurable (Measurable.prodMk (hηc (e.symm i, 2)).neg.measurable (hηc (e.symm i, 0)).measurable)
  have hsec : SecondCountableTopologyEither Y' (Fml W (T.HH ι)) := ⟨Or.inl inferInstance⟩
  have hG : ∀ y x w, (qRep T e z L hL W).G (η y) x w = HT.map (fun i => T.U (a y i)) (x w) := fun y x w => by
    rw [qRep_G_apply]
    congr 2
    funext i
    exact rep₁_tr (z i) hL (hη y _).1 (hη y _).2
  have key : ∀ w, ∫ y, g y • HT.map (fun i => T.U (a y i)) (v w) = v w := fun w => by
    refine cutoff_eq T (g.integrable (μ := volume)) ha hY (fun k hk hkY => ?_) (v w) (hv w) (hE w)
    let l : Par n := WithLp.toLp 2 fun q => ![(k (e q.1)).2.2, (k (e q.1)).1, (k (e q.1)).2.1, 0, 0] q.2
    have h2 := h1 l (fun i => hk (e i)) (by
      refine le_trans (le_of_eq ?_) hkY
      exact e.sum_comp fun i => (k i).2.2)
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change g y * Complex.exp _ = g y * Complex.exp _
    congr 4
    have h3 : ⟪l, η y⟫_ℝ = ∑ i : Fin n, ∑ j : Fin 5, η y (i, j) * l (i, j) := by rw [PiLp.inner_apply, Fintype.sum_prod_type]; simp
    rw [h3, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : ∀ j, l (i, j) = ![(k (e i)).2.2, (k (e i)).1, (k (e i)).2.1, 0, 0] j := fun j => rfl
    simp only [Fin.sum_univ_five, h4, mink, a, Equiv.symm_apply_apply]
    simp
    ring
  refine PiLp.ext fun w => ?_
  rw [Dat.op_ofLin]
  let pw : Fml W (T.HH ι) →L[ℂ] T.HH ι := (ContinuousLinearMap.proj w).comp ((PiLp.continuousLinearEquiv 2 ℂ fun _ : W => T.HH ι) : Fml W (T.HH ι) →L[ℂ] (W → T.HH ι))
  have hi : Integrable fun y => g y • (qRep T e z L hL W).G (η y) v := by
    refine ((g.integrable (μ := volume)).norm.mul_const ‖v‖).mono' (g.continuous.smul (((qRep T e z L hL W).cont_G v).comp η.continuous)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_smul, (qRep T e z L hL W).norm_G]
  change pw (∫ y, g y • (qRep T e z L hL W).G (η y) v) = v w
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) (key w)
  change (g y • (qRep T e z L hL W).G (η y) v) w = _
  rw [PiLp.smul_apply, hG]

end

end IsingCompleteness.Quant
