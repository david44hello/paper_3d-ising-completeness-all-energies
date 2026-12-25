-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Inputs
public import IsingCompleteness.Proofs.SpanDense
public import IsingCompleteness.Proofs.SpanPropagate

/-!
# Local vectors as functions of the fields

`locVec d f F` is linear and monotone in `F` and depends only on the random variables. The exponentials `e^{iX(f)} Ω` depend continuously on the test.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

section
variable {S : ScalingSequence}

instance prob_mu (k : ℕ) : IsProbabilityMeasure (S.μ k) := (S.bulk k).1

/-- The reflected test. -/
def refl (f : Vec3 → ℝ) : Vec3 → ℝ := fun x => f (reflectTime x)

lemma measurable_field {k : ℕ} (hk : 0 < S.R k) {f : Vec3 → ℝ} (hf : HasCompactSupport f) : Measurable (S.field k f) := by
  have h : S.field k f = fun σ => ∑ i ∈ (finite_sites S k hk hf).toFinset, (S.fieldScale k)⁻¹ * f (pt S k i) * spin (σ i) :=
    funext fun σ => field_eq_sum S k _ (by rw [Set.Finite.coe_toFinset]) σ
  rw [h]
  exact Finset.measurable_sum _ fun i _ => (measurable_spin i).const_mul _

/-- The field is a bounded function on the lattice. -/
lemma bounded_field {k : ℕ} (hk : 0 < S.R k) {f : Vec3 → ℝ} (hf : HasCompactSupport f) : ∃ C : ℝ, ∀ σ, |S.field k f σ| ≤ C := by
  refine ⟨∑ i ∈ (finite_sites S k hk hf).toFinset, |(S.fieldScale k)⁻¹ * f (pt S k i)|, fun σ => ?_⟩
  rw [field_eq_sum S k (finite_sites S k hk hf).toFinset (by rw [Set.Finite.coe_toFinset]) σ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul _ (spin _), abs_spin, mul_one]

lemma measurable_fields {k : ℕ} (hk : 0 < S.R k) {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, HasCompactSupport (f l)) :
    Measurable fun σ => fun l => S.field k (f l) σ := measurable_pi_iff.2 fun l => measurable_field hk (hf l)

lemma bounded_fields {k : ℕ} (hk : 0 < S.R k) {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, HasCompactSupport (f l)) :
    ∃ C : ℝ, ∀ σ, ‖fun l => S.field k (f l) σ‖ ≤ C := by
  choose C hC using fun l => bounded_field hk (hf l)
  refine ⟨∑ l, |C l|, fun σ => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun l _ => abs_nonneg _)).2 fun l => ?_⟩
  exact ((hC l σ).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun l => |C l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l))

/-- Continuous functions of the fields are integrable on the lattice. -/
lemma integrable_comp_fields {k : ℕ} (hk : 0 < S.R k) {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, HasCompactSupport (f l)) {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {F : (Fin d → ℝ) → E} (hF : Continuous F) : Integrable (fun σ => F fun l => S.field k (f l) σ) (S.μ k) := by
  obtain ⟨C, hC⟩ := bounded_fields hk hf
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℝ) C).exists_bound_of_continuousOn hF.continuousOn
  have h1 : AEStronglyMeasurable (fun σ => F fun l => S.field k (f l) σ) (S.μ k) :=
    hF.comp_aestronglyMeasurable (measurable_fields hk hf).aestronglyMeasurable
  exact (integrable_const M).mono' h1 (Eventually.of_forall fun σ => hM _ (mem_closedBall_zero_iff.2 (hC σ)))

end

lemma R_pos_ev {S : ScalingSequence} (T : ScalingLimit S) : ∀ᶠ k in atTop, 0 < S.R k := T.R_tendsto.eventually_gt_atTop 0

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The scalar product of two local vectors with integrands that agree for large scales. -/
lemma inner_locVec_eq {d d' e e' : ℕ} {f : Fin d → Vec3 → ℝ} {f' : Fin d' → Vec3 → ℝ} {g : Fin e → Vec3 → ℝ} {g' : Fin e' → Vec3 → ℝ}
    {F : (Fin d → ℝ) → ℂ} {F' : (Fin d' → ℝ) → ℂ} {G : (Fin e → ℝ) → ℂ} {G' : (Fin e' → ℝ) → ℂ}
    (hf : ∀ i, IsPosTest (f i)) (hf' : ∀ i, IsPosTest (f' i)) (hg : ∀ i, IsPosTest (g i)) (hg' : ∀ i, IsPosTest (g' i))
    (hF : PolyGrowth F) (hF' : PolyGrowth F') (hG : PolyGrowth G) (hG' : PolyGrowth G')
    (h : ∀ᶠ k in atTop, ∀ σ, F (fun l => S.field k (refl (f l)) σ) = G fun l => S.field k (refl (g l)) σ)
    (h' : ∀ᶠ k in atTop, ∀ σ, F' (fun l => S.field k (f' l) σ) = G' fun l => S.field k (g' l) σ) :
    ⟪T.locVec d f F, T.locVec d' f' F'⟫_ℂ = ⟪T.locVec e g G, T.locVec e' g' G'⟫_ℂ := by
  refine tendsto_nhds_unique (T.locVec_inner d d' f f' F F' hf hf' hF hF') ((T.locVec_inner e e' g g' G G' hg hg' hG hG').congr' ?_)
  filter_upwards [h, h'] with k h1 h2
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have e1 := h1 σ
  have e2 := h2 σ
  change star (G fun l => S.field k (refl (g l)) σ) * G' _ = star (F fun l => S.field k (refl (f l)) σ) * F' _
  rw [e1, e2]

/-- A local vector depends only on the random variable. -/
lemma locVec_congr {d e : ℕ} {f : Fin d → Vec3 → ℝ} {g : Fin e → Vec3 → ℝ} {F : (Fin d → ℝ) → ℂ} {G : (Fin e → ℝ) → ℂ}
    (hf : ∀ i, IsPosTest (f i)) (hg : ∀ i, IsPosTest (g i)) (hF : PolyGrowth F) (hG : PolyGrowth G)
    (h : ∀ᶠ k in atTop, ∀ σ, F (fun l => S.field k (refl (f l)) σ) = G fun l => S.field k (refl (g l)) σ)
    (h' : ∀ᶠ k in atTop, ∀ σ, F (fun l => S.field k (f l) σ) = G fun l => S.field k (g l) σ) : T.locVec d f F = T.locVec e g G := by
  have e1 := inner_locVec_eq T hf hf hg hg hF hF hG hG h h'
  have e2 := inner_locVec_eq T hf hg hg hg hF hG hG hG h (Eventually.of_forall fun k σ => rfl)
  have e3 := inner_locVec_eq T hg hf hg hg hG hF hG hG (Eventually.of_forall fun k σ => rfl) h'
  have h0 : ⟪T.locVec d f F - T.locVec e g G, T.locVec d f F - T.locVec e g G⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, e1, e2, e3]; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

lemma polyGrowth_add {d : ℕ} {F G : (Fin d → ℝ) → ℂ} (hF : PolyGrowth F) (hG : PolyGrowth G) (c : ℂ) : PolyGrowth fun x => F x + c * G x := by
  obtain ⟨hFc, C, N, hC⟩ := hF
  obtain ⟨hGc, C', N', hC'⟩ := hG
  refine ⟨by fun_prop, |C| + ‖c‖ * |C'|, max N N', fun x => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h2 := pow_le_pow_right₀ h1 (le_max_left N N')
  have h3 := pow_le_pow_right₀ h1 (le_max_right N N')
  calc ‖F x + c * G x‖ ≤ ‖F x‖ + ‖c‖ * ‖G x‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ |C| * (1 + ‖x‖) ^ N + ‖c‖ * (|C'| * (1 + ‖x‖) ^ N') := by
      gcongr
      · exact (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      · exact (hC' x).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))
    _ ≤ |C| * (1 + ‖x‖) ^ max N N' + ‖c‖ * (|C'| * (1 + ‖x‖) ^ max N N') := by gcongr
    _ = _ := by ring

/-- Local vectors are linear in the function. -/
lemma locVec_add {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ i, IsPosTest (f i)) {F G : (Fin d → ℝ) → ℂ} (hF : PolyGrowth F) (hG : PolyGrowth G) (c : ℂ) :
    T.locVec d f (fun x => F x + c * G x) = T.locVec d f F + c • T.locVec d f G := by
  have key : ∀ {e : ℕ} (g : Fin e → Vec3 → ℝ) (H : (Fin e → ℝ) → ℂ), (∀ i, IsPosTest (g i)) → PolyGrowth H →
      ⟪T.locVec e g H, T.locVec d f fun x => F x + c * G x⟫_ℂ = ⟪T.locVec e g H, T.locVec d f F + c • T.locVec d f G⟫_ℂ := by
    intro e g H hg hH
    rw [inner_add_right, inner_smul_right]
    refine tendsto_nhds_unique (T.locVec_inner e d g f H _ hg hf hH (polyGrowth_add hF hG c)) (((T.locVec_inner e d g f H F hg hf hH hF).add
      ((T.locVec_inner e d g f H G hg hf hH hG).const_mul c)).congr' ?_)
    filter_upwards [R_pos_ev T] with k hk
    have hcg : ∀ l, HasCompactSupport (refl (g l)) := fun l => hasCompactSupport_reflect (hg l).1.2
    have hH' : Integrable (fun σ => star (H fun i => S.field k (refl (g i)) σ) * F fun i => S.field k (f i) σ) (S.μ k) := by
      have h1 : Continuous fun x : Fin (e + d) → ℝ => star (H fun i => x (Fin.castAdd d i)) * F fun i => x (Fin.natAdd e i) :=
        ((hH.1.comp (by fun_prop)).star).mul (hF.1.comp (by fun_prop))
      have h2 := integrable_comp_fields (S := S) hk (f := Fin.append (fun l => refl (g l)) f) (fun l => by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · rw [Fin.append_left]; exact hcg l
        · rw [Fin.append_right]; exact (hf l).1.2) h1
      simpa only [Fin.append_left, Fin.append_right] using h2
    have hG' : Integrable (fun σ => star (H fun i => S.field k (refl (g i)) σ) * G fun i => S.field k (f i) σ) (S.μ k) := by
      have h1 : Continuous fun x : Fin (e + d) → ℝ => star (H fun i => x (Fin.castAdd d i)) * G fun i => x (Fin.natAdd e i) :=
        ((hH.1.comp (by fun_prop)).star).mul (hG.1.comp (by fun_prop))
      have h2 := integrable_comp_fields (S := S) hk (f := Fin.append (fun l => refl (g l)) f) (fun l => by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · rw [Fin.append_left]; exact hcg l
        · rw [Fin.append_right]; exact (hf l).1.2) h1
      simpa only [Fin.append_left, Fin.append_right] using h2
    have h3 : ∫ σ, star (H fun i => S.field k (refl (g i)) σ) * (F (fun i => S.field k (f i) σ) + c * G fun i => S.field k (f i) σ) ∂(S.μ k) =
        ∫ σ, star (H fun i => S.field k (refl (g i)) σ) * F (fun i => S.field k (f i) σ) ∂(S.μ k) +
          c * ∫ σ, star (H fun i => S.field k (refl (g i)) σ) * G (fun i => S.field k (f i) σ) ∂(S.μ k) := by
      rw [← integral_const_mul, ← integral_add hH' (hG'.const_mul c)]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp only
      ring
    exact h3.symm
  set v := T.locVec d f fun x => F x + c * G x with hv
  set w := T.locVec d f F + c • T.locVec d f G with hw
  have h1 : ⟪v, v⟫_ℂ = ⟪v, w⟫_ℂ := key f _ hf (polyGrowth_add hF hG c)
  have h2 : ⟪w, v⟫_ℂ = ⟪w, w⟫_ℂ := by
    conv_lhs => rw [hw]
    conv_rhs => rw [show ⟪w, w⟫_ℂ = ⟪T.locVec d f F + c • T.locVec d f G, w⟫_ℂ by rw [← hw]]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, key f F hf hF, key f G hf hG]
  have h0 : ⟪v - w, v - w⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- **The monotone bound.** -/
lemma norm_locVec_mono {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ i, IsPosTest (f i)) {F : (Fin d → ℝ) → ℂ} {G : (Fin d → ℝ) → ℝ} (hF : PolyGrowth F)
    (hG : PolyGrowth fun x => (G x : ℂ)) (h : ∀ x, ‖F x‖ ≤ G x) : ‖T.locVec d f F‖ ≤ ‖T.locVec d f fun x => (G x : ℂ)‖ := by
  have h1 := (T.locVec_inner d d f f F F hf hf hF hF).norm
  have h2 := (T.locVec_inner d d f f _ _ hf hf hG hG).norm
  have hGc : Continuous G := by
    exact (Complex.continuous_re.comp hG.1).congr fun x => Complex.ofReal_re _
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [R_pos_ev T] with k hk
    have hcg : ∀ l, HasCompactSupport (refl (f l)) := fun l => hasCompactSupport_reflect (hf l).1.2
    have hi : Integrable (fun σ => G (fun i => S.field k (refl (f i)) σ) * G fun i => S.field k (f i) σ) (S.μ k) := by
      have h1 : Continuous fun x : Fin (d + d) → ℝ => G (fun i => x (Fin.castAdd d i)) * G fun i => x (Fin.natAdd d i) :=
        (hGc.comp (by fun_prop)).mul (hGc.comp (by fun_prop))
      have h2 := integrable_comp_fields (S := S) hk (f := Fin.append (fun l => refl (f l)) f) (fun l => by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · rw [Fin.append_left]; exact hcg l
        · rw [Fin.append_right]; exact (hf l).1.2) h1
      simpa only [Fin.append_left, Fin.append_right] using h2
    have h4 : ‖∫ σ, star (F fun i => S.field k (refl (f i)) σ) * F (fun i => S.field k (f i) σ) ∂(S.μ k)‖ ≤
        ∫ σ, G (fun i => S.field k (refl (f i)) σ) * G (fun i => S.field k (f i) σ) ∂(S.μ k) := by
      refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun σ => ?_)
      rw [norm_mul, norm_star]
      exact mul_le_mul (h _) (h _) (norm_nonneg _) ((norm_nonneg _).trans (h _))
    refine h4.trans ?_
    have h5 : ∫ σ, star ((G fun i => S.field k (refl (f i)) σ : ℝ) : ℂ) * ((G fun i => S.field k (f i) σ : ℝ) : ℂ) ∂(S.μ k) =
        ((∫ σ, G (fun i => S.field k (refl (f i)) σ) * G (fun i => S.field k (f i) σ) ∂(S.μ k) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp
    refine le_trans (le_abs_self _) (le_of_eq ?_)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h5]
    rfl)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_pow, norm_pow] at h3
  have h4 : ∀ a : ℝ, ‖((a : ℝ) : ℂ)‖ = |a| := fun a => Complex.norm_real a
  have h5 : |‖T.locVec d f F‖| ^ 2 ≤ |‖T.locVec d f fun x => (G x : ℂ)‖| ^ 2 := by
    rw [← h4, ← h4]; exact h3
  rw [abs_norm, abs_norm] at h5
  exact le_of_sq_le_sq h5 (norm_nonneg _)

end

end IsingCompleteness.LimB
