-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersRow
public import IsingCompleteness.Proofs.GevreyBump

/-!
# Vectors of bounded energy, on the limit theory and in the ultraproduct

`Cut y v`: the vector `v` is orthogonal to the vacuum and has energies at most `y`. `inj Em` is the embedding of the space of the theory into the ultraproduct of the rows of one copy.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Cutoffs times the exponential function -/

/-- There is a cutoff that is equal to `e^E` on a given interval. -/
lemma exists_exp_cutoff {m y : ℝ} (hm : 0 < m) : ∃ (Λ b : ℝ) (F : ℝ → ℝ), 1 ≤ Λ ∧ m / 2 < b ∧ F ∈ Gevrey Λ (m / 2) b ∧ ∀ x ∈ Set.Icc m y, F x = Real.exp x := by
  set Y := max m y with hY
  obtain ⟨A, θ, hA, hθ, -, hθ1⟩ := exists_gevrey_cutoff (m / 2) m Y (Y + 1) (by linarith) (le_max_left _ _) (by linarith)
  have hYm : m ≤ Y := le_max_left _ _
  have hE : 1 ≤ Real.exp (Y + 1) := Real.one_le_exp (by linarith)
  refine ⟨2 * A * Real.exp (Y + 1), Y + 1, fun x => θ x * Real.exp x, by nlinarith, by linarith, ⟨hθ.1.mul Real.contDiff_exp, fun x hx => hθ.2.1 (tsupport_mul_subset_left hx), fun k x => ?_⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ Set.Icc (m / 2) (Y + 1)
    · have h1 : iteratedDeriv k (fun x => θ x * Real.exp x) x = ∑ i ∈ Finset.range (k + 1), k.choose i * iteratedDeriv i θ x * iteratedDeriv (k - i) Real.exp x :=
        iteratedDeriv_mul (f := θ) (g := Real.exp) ((hθ.1.of_le (by exact_mod_cast le_top)).contDiffAt) (Real.contDiff_exp.contDiffAt)
      rw [h1]
      have h2 : ∀ i ∈ Finset.range (k + 1), |k.choose i * iteratedDeriv i θ x * iteratedDeriv (k - i) Real.exp x| ≤ k.choose i * (A ^ (k + 1) * (k.factorial : ℝ) ^ 2 * Real.exp (Y + 1)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.1 hi; omega
        have he : iteratedDeriv (k - i) Real.exp x = Real.exp x := by rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
        rw [he, abs_mul, abs_mul, Nat.abs_cast, Real.abs_exp, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ((hθ.2.2 i x).trans (mul_le_mul (pow_le_pow_right₀ hA (by omega)) ?_ (by positivity) (by positivity))) (Real.exp_le_exp.2 hx.2) (Real.exp_pos _).le (by positivity)) (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le hik) 2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
      rw [← Finset.sum_mul]
      have h3 : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
      rw [h3]
      have h4 : Real.exp (Y + 1) ≤ Real.exp (Y + 1) ^ (k + 1) := le_self_pow₀ hE (by omega)
      have h5 : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ k * (A ^ (k + 1) * (k.factorial : ℝ) ^ 2 * Real.exp (Y + 1)) ≤ 2 ^ (k + 1) * (A ^ (k + 1) * (k.factorial : ℝ) ^ 2 * Real.exp (Y + 1) ^ (k + 1)) :=
            mul_le_mul h5 (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow, mul_pow]; ring
    · have h0 : (fun x => θ x * Real.exp x) =ᶠ[nhds x] fun _ => 0 := by
        have h1 : x ∉ tsupport θ := fun h => hx (hθ.2.1 h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
        rw [hz]; simp
      rw [h0.iteratedDeriv_eq k]
      have h2 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
        cases k <;> simp [iteratedDeriv_const]
      rw [h2, abs_zero]; positivity
  · change θ x * Real.exp x = _
    rw [hθ1 x ⟨hx.1, hx.2.trans (le_max_right _ _)⟩, one_mul]

/-! ### The functional calculus -/

section
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- `e^{-H} (e^E F)(H) = F(H)` in both orders. -/
lemma funOf_exp {A : Y →L[ℂ] Y} (hA : IsSelfAdjoint A) {F G : ℝ → ℝ} (hG : Continuous (ofEnergy G)) (h : ∀ x, G x = Real.exp x * F x) :
    A.comp (funOf G A) = funOf F A ∧ (funOf G A).comp A = funOf F A := by
  have e : (fun x => x * ofEnergy G x) = ofEnergy F := by
    funext x
    unfold ofEnergy
    by_cases hx : x ≤ 0
    · rw [ite_eq_left hx, ite_eq_left hx, mul_zero]
    · rw [ite_eq_right hx, ite_eq_right hx, h, Real.exp_neg, Real.exp_log (not_le.1 hx), ← mul_assoc, mul_inv_cancel₀ (not_le.1 hx).ne', one_mul]
  constructor
  · change A * cfc (ofEnergy G) A = cfc (ofEnergy F) A
    rw [← e, cfc_mul (fun x => x) (ofEnergy G) A continuous_id.continuousOn hG.continuousOn, cfc_id' ℝ A]
  · change cfc (ofEnergy G) A * A = cfc (ofEnergy F) A
    have e' : (fun x => ofEnergy G x * x) = ofEnergy F := by rw [← e]; funext x; ring
    rw [← e', cfc_mul (ofEnergy G) (fun x => x) A hG.continuousOn continuous_id.continuousOn, cfc_id' ℝ A]

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-! ### `e^{-H}` and the spectral measure -/

variable (T) in
lemma heat_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ψ : T.H) : T.heat s (T.heat t ψ) = T.heat (s + t) ψ := by
  have htr : ∀ {f : Vec3 → ℝ}, IsPosTest f → IsPosTest (translate (0, 0, t) f) := by
    intro f hf
    have e : translate (0, 0, t) f = f ∘ (Homeomorph.subRight ((0, 0, t) : Vec3)) := rfl
    refine ⟨⟨hf.1.1.comp (contDiff_id.sub contDiff_const), ?_⟩, ?_⟩
    · rw [e]; exact hf.1.2.comp_homeomorph _
    · rw [e, tsupport_comp_eq_preimage]
      intro x hx
      have h2 : 0 < x.2.2 - t := hf.2 hx
      change 0 < x.2.2
      linarith
  let L : T.H →L[ℂ] T.H := T.heat s ∘L T.heat t - T.heat (s + t)
  have h1 : Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
      (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = T.locVec d f F} ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, f, F, hf, hF, rfl⟩
    change T.heat s (T.heat t (T.locVec d f F)) - T.heat (s + t) (T.locVec d f F) = 0
    rw [T.heat_locVec t d f F ht hf hF, T.heat_locVec s d _ F hs (fun i => htr (hf i)) hF, T.heat_locVec (s + t) d f F (add_nonneg hs ht) hf hF, sub_eq_zero]
    congr 1
    funext i x
    simp only [translate]
    congr 1
    ext
    · simp
    · simp
    · simp only [Prod.snd_sub]; ring
  have h2 := Submodule.topologicalClosure_minimal _ h1 L.isClosed_ker
  rw [T.locVec_dense] at h2
  exact sub_eq_zero.1 (h2 trivial : ψ ∈ LinearMap.ker L.toLinearMap)

variable (T) in
lemma heat_selfAdjoint : IsSelfAdjoint (T.heat 1) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have h : ⟪v, T.heat 1 v⟫_ℂ = _ := T.spec_heat v 1 zero_le_one
  change (starRingEnd ℂ) ⟪T.heat 1 v, v⟫_ℂ = ⟪T.heat 1 v, v⟫_ℂ
  rw [← inner_conj_symm (T.heat 1 v) v, h]
  simp only [Complex.conj_ofReal]

variable (T) in
lemma inner_heat_pow (n : ℕ) (ψ : T.H) : ⟪ψ, (T.heat 1 ^ n) ψ⟫_ℂ = ((∫ k, (Real.exp (-k.2.2)) ^ n ∂(T.spec ψ) : ℝ) : ℂ) := by
  have hp : ∀ n : ℕ, (T.heat 1 ^ (n + 1)) ψ = T.heat (n + 1) ψ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change T.heat 1 ((T.heat 1 ^ (n + 1)) ψ) = _
      rw [ih, heat_add T 1 (n + 1) zero_le_one (by positivity)]
      congr 2; push_cast; ring
  cases n with
  | zero =>
    have h := HR.spec_univ T ψ
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, h]
    change ⟪ψ, ψ⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  | succ n =>
    rw [hp, T.spec_heat ψ _ (by positivity)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring

lemma exp_mem (ψ : T.H) : ∀ᵐ k ∂(T.spec ψ), Real.exp (-k.2.2) ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by rw [ae_iff]; exact T.spec_cone ψ
  filter_upwards [h] with k hk
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hk.1])⟩

lemma integrable_expE {f : ℝ → ℝ} (hf : Continuous f) (ψ : T.H) : Integrable (fun k : Vec3 => f (Real.exp (-k.2.2))) (T.spec ψ) := by
  have := T.spec_finite ψ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp (by fun_prop)).aestronglyMeasurable M ?_
  filter_upwards [exp_mem ψ] with k hk using hM _ hk

lemma inner_aeval (p : Polynomial ℝ) (ψ : T.H) : ⟪ψ, (Polynomial.aeval (T.heat 1) p) ψ⟫_ℂ = ((∫ k, p.eval (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add]
    rw [_root_.add_apply, inner_add_right, hp, hq, integral_add (integrable_expE p.continuous ψ) (integrable_expE q.continuous ψ), Complex.ofReal_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, Complex.ofReal_mul, ← inner_heat_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change ⟪ψ, c • ((T.heat 1 ^ n) ψ)⟫_ℂ = _
    rw [← Complex.coe_smul, inner_smul_right]

/-- The functional calculus of `e^{-H}` in terms of the spectral measure. -/
lemma inner_cfc_heat {f : ℝ → ℝ} (hf : Continuous f) (ψ : T.H) : ⟪ψ, cfc f (T.heat 1) ψ⟫_ℂ = ((∫ k, f (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := by
  have hfin := T.spec_finite ψ
  set M : ℝ := max 1 ‖T.heat 1‖ with hM
  refine eq_of_forall_dist_le fun ε hε => ?_
  set c : ℝ := ‖ψ‖ ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hδ : 0 < ε / (2 * c + 1) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn _ hδ
  have e1 : ‖cfc f (T.heat 1) - Polynomial.aeval (T.heat 1) p‖ ≤ ε / (2 * c + 1) :=
    UltraCore.norm_cfc_sub_aeval_le (T.heat 1) (heat_selfAdjoint T) M (le_max_right _ _) f hf p _ hδ.le fun x hx => (hp x hx).le
  have e2 : ‖⟪ψ, cfc f (T.heat 1) ψ⟫_ℂ - ⟪ψ, (Polynomial.aeval (T.heat 1) p) ψ⟫_ℂ‖ ≤ ε / (2 * c + 1) * c := by
    rw [← inner_sub_right, ← _root_.sub_apply]
    calc _ ≤ ‖ψ‖ * ‖(cfc f (T.heat 1) - Polynomial.aeval (T.heat 1) p) ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (ε / (2 * c + 1) * ‖ψ‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ e1 _) (norm_nonneg _)
      _ = _ := by rw [hc]; ring
  have e3 : ‖((∫ k, p.eval (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) - ((∫ k, f (Real.exp (-k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ)‖ ≤ ε / (2 * c + 1) * c := by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← integral_sub (integrable_expE p.continuous ψ) (integrable_expE hf ψ)]
    refine (norm_integral_le_of_norm_le_const (C := ε / (2 * c + 1)) ?_).trans ?_
    · filter_upwards [exp_mem ψ] with k hk
      have hM1 : 1 ≤ M := le_max_left _ _
      exact (hp _ ⟨by linarith [hk.1], hk.2.trans hM1⟩).le
    · rw [HR.spec_univ]
  rw [dist_eq_norm]
  rw [inner_aeval] at e2
  calc _ ≤ ε / (2 * c + 1) * c + ε / (2 * c + 1) * c := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e2 e3)
    _ = ε * (2 * c / (2 * c + 1)) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by positivity)]; linarith) hε.le
    _ = ε := mul_one _

/-- The space of one factor. -/
noncomputable def un (T : ScalingLimit S) : T.HH Unit ≃ₗᵢ[ℂ] T.H := HT.unique (ι := Unit) (E := fun _ => T.H)

lemma un_map (B : T.H →L[ℂ] T.H) (v : T.HH Unit) : un T (HT.map (fun _ : Unit => B) v) = B (un T v) := by
  have h : ((un T).toLinearIsometry.toContinuousLinearMap).comp (HT.map (fun _ : Unit => B)) = B.comp (un T).toLinearIsometry.toContinuousLinearMap := by
    refine HT.ext_clm fun x => ?_
    change un T (HT.map (fun _ : Unit => B) (HT.tp x)) = B (un T (HT.tp x))
    rw [HT.map_tp]
    unfold un
    rw [HT.unique_tp, HT.unique_tp]
  exact congrArg (fun L => L v) h

lemma un_funOf {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) (v : T.HH Unit) : un T (funOf F (T.stepH Unit) v) = funOf F (T.heat 1) (un T v) := by
  have hs := heat_selfAdjoint T
  let φ := (un T).symm.conjStarAlgEquiv
  have hφ : ∀ B, φ B = (((un T).symm : T.H →L[ℂ] T.HH Unit).comp B).comp ((un T) : T.HH Unit →L[ℂ] T.H) := fun B => rfl
  have h1 : φ (T.heat 1) = T.stepH Unit := by
    ext w
    apply (un T).injective
    change un T ((un T).symm (T.heat 1 (un T w))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (un_map _ _).symm
  have h2 : φ (funOf F (T.heat 1)) = funOf F (T.stepH Unit) := by
    rw [← h1]
    have hc : Continuous φ := by
      have h3 : (φ : (T.H →L[ℂ] T.H) → (T.HH Unit →L[ℂ] T.HH Unit)) = fun B => (((un T).symm : T.H →L[ℂ] T.HH Unit).comp B).comp ((un T) : T.HH Unit →L[ℂ] T.H) := funext hφ
      rw [h3]
      exact (continuous_const.clm_comp continuous_id).clm_comp continuous_const
    exact StarAlgHomClass.map_cfc (S := ℂ) φ (ofEnergy F) (T.heat 1) hF.continuousOn hc hs (hs.map φ)
  rw [← h2]
  change un T ((un T).symm (funOf F (T.heat 1) (un T v))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-! ### Bounded energies -/

/-- Orthogonal to the vacuum, with energies at most `y`. -/
def Cut (T : ScalingLimit S) (y : ℝ) (v : T.H) : Prop := ⟪T.vac, v⟫_ℂ = 0 ∧ T.spec v {k | y < k.2.2} = 0

lemma measurableSet_high (y : ℝ) : MeasurableSet {k : Vec3 | y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)

/-- The energies of the states orthogonal to the vacuum are at least `m`. -/
lemma energy_ge {v : T.H} (h : ⟪T.vac, v⟫_ℂ = 0) : ∀ᵐ k ∂(T.spec v), T.m ≤ mass k ∧ T.m ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 ∧ 0 ≤ k.2.2 := by
  have h1 : ∀ᵐ k ∂(T.spec v), ¬ mass k < T.m := by rw [ae_iff]; simpa using T.gap v h
  have h2 : ∀ᵐ k ∂(T.spec v), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by rw [ae_iff]; exact T.spec_cone v
  filter_upwards [h1, h2] with k h3 h4
  have h5 := not_lt.1 h3
  refine ⟨h5, h5.trans ?_, h4.2, h4.1⟩
  unfold mass
  exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1])).trans (Real.sqrt_sq h4.1).le

/-- The norm of a function of the energy in terms of the spectral measure. -/
lemma norm_cfc_sq {g : ℝ → ℝ} (hg : Continuous g) (v : T.H) : ‖cfc g (T.heat 1) v‖ ^ 2 = ∫ k, g (Real.exp (-k.2.2)) ^ 2 ∂(T.spec v) := by
  have hs : IsSelfAdjoint (cfc g (T.heat 1)) := cfc_predicate _ _
  have h1 : ⟪v, cfc (fun x => g x ^ 2) (T.heat 1) v⟫_ℂ = ((‖cfc g (T.heat 1) v‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : cfc (fun x => g x ^ 2) (T.heat 1) = cfc g (T.heat 1) * cfc g (T.heat 1) := by
      rw [← cfc_mul g g (T.heat 1) hg.continuousOn hg.continuousOn]; congr 1; funext x; ring
    rw [h2]
    change ⟪v, cfc g (T.heat 1) (cfc g (T.heat 1) v)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.1 hs, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h3 := inner_cfc_heat (T := T) (f := fun x => g x ^ 2) (hg.pow 2) v
  rw [h1] at h3
  exact_mod_cast h3

/-- On vectors of bounded energy `e^{-H}` can be inverted by a cutoff. -/
lemma heat_inv {y : ℝ} {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) (h : ∀ x ∈ Set.Icc T.m y, F x = Real.exp x) {v : T.H} (hv : Cut T y v) :
    T.heat 1 (funOf F (T.heat 1) v) = v := by
  have hs := heat_selfAdjoint T
  have hg : Continuous fun x => x * ofEnergy F x - 1 := (continuous_id.mul hF).sub continuous_const
  have h1 : cfc (fun x => x * ofEnergy F x - 1) (T.heat 1) = T.heat 1 * funOf F (T.heat 1) - 1 := by
    rw [cfc_sub (fun x => x * ofEnergy F x) (fun _ => 1) (T.heat 1) (continuous_id.mul hF).continuousOn continuous_const.continuousOn,
      cfc_mul (fun x => x) (ofEnergy F) (T.heat 1) continuous_id.continuousOn hF.continuousOn, cfc_id' ℝ (T.heat 1), cfc_const_one ℝ (T.heat 1)]
    rfl
  have h2 := norm_cfc_sq hg v
  have h3 : ∫ k, (Real.exp (-k.2.2) * ofEnergy F (Real.exp (-k.2.2)) - 1) ^ 2 ∂(T.spec v) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have h4 : ∀ᵐ k ∂(T.spec v), ¬ y < k.2.2 := by rw [ae_iff]; simpa using hv.2
    filter_upwards [energy_ge hv.1, h4] with k h5 h6
    have h7 : ofEnergy F (Real.exp (-k.2.2)) = Real.exp k.2.2 := by
      unfold ofEnergy
      rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg, h _ ⟨h5.2.1, not_lt.1 h6⟩]
    rw [h7, ← Real.exp_add]; simp
  rw [h3, h1] at h2
  have h4 : T.heat 1 (funOf F (T.heat 1) v) - v = 0 := by simpa using h2
  exact sub_eq_zero.1 h4

lemma boost_vac (j : Fin 2) (η : ℝ) : T.boost j η T.vac = T.vac := by
  let f : SchwartzMap (Fin 0 → Vec3) ℂ := (HasCompactSupport.of_compactSpace (fun _ : Fin 0 → Vec3 => (1 : ℂ))).toSchwartzMap contDiff_const
  have hf : ∀ x, f x = 1 := fun _ => rfl
  have h0 := T.field_zero f
  rw [hf, one_smul] at h0
  have h1 := T.field_boost j η 0 f f (fun x => by rw [hf, hf])
  rwa [h0] at h1

/-- The derivative of the boosts keeps the energies bounded. -/
lemma cut_deriv {j : Fin 2} {y : ℝ} {v w : T.H} (hv : Cut T y v) (h : HasDerivAt (fun η => T.boost j η v) w 0) : Cut T (3 * y) w := by
  constructor
  · have h1 := (hasDerivAt_const (0 : ℝ) T.vac).inner ℂ h
    rw [inner_zero_left, add_zero] at h1
    have h2 : (fun η => ⟪T.vac, T.boost j η v⟫_ℂ) = fun _ => (0 : ℂ) := by
      funext η
      change ⟪T.vac, T.boost j η v⟫_ℂ = 0
      rw [← boost_vac j η, HR.boost_inner T j η, hv.1]
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · refine HR.spec_eq_zero T (measurableSet_high _) ?_
    have h1 : HasDerivAt (fun η => T.E {k | 3 * y < k.2.2} (T.boost j η v)) (T.E {k | 3 * y < k.2.2} w) 0 :=
      ((T.E {k | 3 * y < k.2.2}).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    have h2 : (fun η => T.E {k | 3 * y < k.2.2} (T.boost j η v)) =ᶠ[nhds 0] fun _ => (0 : T.H) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with η hη
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hη
      refine HR.E_eq_zero T (measurableSet_high _) ?_
      rw [HR.spec_boost_apply T j η v (measurableSet_high _)]
      have h4 : ∀ᵐ k ∂(T.spec v), ¬ y < k.2.2 := by rw [ae_iff]; simpa using hv.2
      have h5 : ∀ᵐ k ∂(T.spec v), ¬ (boostMap j η k ∈ {k : Vec3 | 3 * y < k.2.2}) := by
        filter_upwards [energy_ge hv.1, h4] with k h6 h7
        have hy := not_lt.1 h7
        have hc : Real.cosh η + |Real.sinh η| ≤ 3 := by
          rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_add_sinh]
          have := Real.exp_one_lt_d9
          exact (Real.exp_le_exp.2 hη.le).trans (by linarith)
        have h1' : |k.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.2.1]) h6.2.2.2
        have h2' : |k.2.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.1]) h6.2.2.2
        have hb : ∀ a : ℝ, |a| ≤ k.2.2 → Real.sinh η * a + Real.cosh η * k.2.2 ≤ 3 * y := by
          intro a ha
          have h8 : Real.sinh η * a ≤ |Real.sinh η| * k.2.2 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
          nlinarith [h6.2.2.2]
        change ¬ 3 * y < (boostMap j η k).2.2
        rw [not_lt]
        unfold boostMap
        split_ifs
        · exact hb _ h1'
        · exact hb _ h2'
      rw [ae_iff] at h5; simpa using h5
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const _ _)

/-! ### The embedding of one factor -/

variable (Em : T.Embedding ω)

/-- The embedding of the space of the theory into the ultraproduct. -/
noncomputable def inj : T.H →ₗᵢ[ℂ] S.KK ω Unit := (Em.emb Unit).comp (un T).symm.toLinearIsometry

lemma inj_un (v : T.HH Unit) : inj Em (un T v) = Em.emb Unit v := by
  change Em.emb Unit ((un T).symm (un T v)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

lemma emb_step (v : T.HH Unit) : Em.emb Unit (T.stepH Unit v) = KH S ω (Em.emb Unit v) := Em.emb_heat Unit (fun _ => 1) v fun _ => zero_le_one

lemma inj_heat (v : T.H) : inj Em (T.heat 1 v) = KH S ω (inj Em v) := by
  have h : T.heat 1 v = un T (T.stepH Unit ((un T).symm v)) := by
    rw [show T.stepH Unit = HT.map fun _ : Unit => T.heat 1 from rfl, un_map, LinearIsometryEquiv.apply_symm_apply]
  rw [h, inj_un, emb_step]; rfl

lemma inj_funOf {Λ a b : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) (v : T.H) : inj Em (funOf F (T.heat 1) v) = funOf F (KH S ω) (inj Em v) := by
  have h : funOf F (T.heat 1) v = un T (funOf F (T.stepH Unit) ((un T).symm v)) := by
    rw [un_funOf (gevrey_ofEnergy hF), LinearIsometryEquiv.apply_symm_apply]
  rw [h, inj_un, Em.emb_fun Unit F _ hF.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport F).trans hF.2.1)) (hF.2.1.trans fun x hx => lt_of_lt_of_le ha hx.1)]
  rfl

end

end IsingCompleteness.Fib
