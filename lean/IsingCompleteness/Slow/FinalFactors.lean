-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalMean
public import IsingCompleteness.Calculus.Defs

/-!
# Operators in the factors of a tensor product, and functions of the energies and momenta of the factors

`sumAt A` is the sum of the operators `A` in all factors. On families with at most `k₀` factors it gives a `Rep`. `total_le` compares functions of the energies and momenta of the factors:
the operators are nearly diagonal on small cells of energies and momenta.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### One factor -/

/-- The operator `A` in the factor `i`. -/
noncomputable def atF (i : ι) (A : T.H →L[ℂ] T.H) : T.HH ι →L[ℂ] T.HH ι :=
  HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) i A)

theorem atF_add (i : ι) (A B : T.H →L[ℂ] T.H) : atF i (A + B) = atF i A + atF i B := by
  unfold atF
  exact HT.map_update_add (E := fun _ : ι => T.H) (F := fun _ : ι => T.H) (fun _ => ContinuousLinearMap.id ℂ T.H) i A B

theorem atF_smul (i : ι) (c : ℂ) (A : T.H →L[ℂ] T.H) : atF i (c • A) = c • atF i A := by
  unfold atF
  exact HT.map_update_smul (E := fun _ : ι => T.H) (F := fun _ : ι => T.H) (fun _ => ContinuousLinearMap.id ℂ T.H) i c A

theorem update_comp (i : ι) (f g : ι → T.H →L[ℂ] T.H) (A B : T.H →L[ℂ] T.H) :
    (fun j => (Function.update f i A j).comp (Function.update g i B j)) = Function.update (fun j => (f j).comp (g j)) i (A.comp B) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

theorem atF_comp (i : ι) (A B : T.H →L[ℂ] T.H) : (atF i A).comp (atF i B) = atF i (A.comp B) := by
  rw [atF, atF, HT.map_comp, update_comp]; rfl

theorem atF_id (i : ι) : atF i (ContinuousLinearMap.id ℂ T.H) = ContinuousLinearMap.id ℂ (T.HH ι) := by
  rw [atF, Function.update_eq_self]; exact HT.map_id

theorem atF_pos (i : ι) {A : T.H →L[ℂ] T.H} (hA : A.IsPositive) : (atF i A).IsPositive := by
  refine HT.map_nonneg _ fun j => ?_
  by_cases hj : j = i
  · subst hj; simpa using hA
  · rw [Function.update_of_ne hj]; exact ContinuousLinearMap.isPositive_one

theorem norm_atF_le (i : ι) (A : T.H →L[ℂ] T.H) : ‖atF i A‖ ≤ ‖A‖ := by
  refine (HT.norm_map_le _).trans ?_
  calc ∏ j, ‖Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) i A j‖ ≤ ∏ j, (if j = i then ‖A‖ else 1) := by
        gcongr with j _
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj, if_neg hj]; exact ContinuousLinearMap.norm_id_le
    _ = ‖A‖ := by rw [Finset.prod_ite_eq' Finset.univ i fun _ => ‖A‖]; simp

omit [DecidableEq ι] in
theorem evol_eq (τ : ℝ) : (T.evol τ : T.HH ι →L[ℂ] T.HH ι) = HT.map fun _ => ev T τ := by
  unfold ScalingLimit.evol ev tm; rfl

theorem ev_norm (τ : ℝ) (x : T.H) : ‖ev T τ x‖ = ‖x‖ := T.U_norm _ x

omit [DecidableEq ι] in
theorem evol_norm (τ : ℝ) (v : T.HH ι) : ‖T.evol τ v‖ = ‖v‖ := by
  rw [evol_eq]; exact HT.norm_map_of_isometry _ (fun _ x => ev_norm τ x) v

theorem ev_adjoint (τ : ℝ) : ContinuousLinearMap.adjoint (ev T τ) = ev T (-τ) := by
  ext x; exact ext_inner_left ℂ fun y => by rw [ContinuousLinearMap.adjoint_inner_right, ev_inner]

theorem ev_neg_comp (τ : ℝ) : (ev T (-τ)).comp (ev T τ) = ContinuousLinearMap.id ℂ T.H := by
  ext x; exact ext_inner_left ℂ fun y => by
    rw [ContinuousLinearMap.comp_apply, ev_inner, ContinuousLinearMap.id_apply]
    exact (⟨(ev T τ).toLinearMap, ev_norm τ⟩ : T.H →ₗᵢ[ℂ] T.H).inner_map_map y x

theorem atF_evol (i : ι) (τ : ℝ) (A : T.H →L[ℂ] T.H) (v : T.HH ι) :
    ⟪T.evol τ v, atF i A (T.evol τ v)⟫_ℂ = ⟪v, atF i ((ev T (-τ)).comp (A.comp (ev T τ))) v⟫_ℂ := by
  have h : (ContinuousLinearMap.adjoint (T.evol τ : T.HH ι →L[ℂ] T.HH ι)).comp ((atF i A).comp (T.evol τ)) = atF i ((ev T (-τ)).comp (A.comp (ev T τ))) := by
    rw [evol_eq, HT.adjoint_map, atF, HT.map_comp, HT.map_comp, atF]
    congr 1; funext j
    rw [ev_adjoint]
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, ContinuousLinearMap.id_comp, ev_neg_comp]
  rw [← h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]

/-- The sum of the operators `A` in all factors. -/
noncomputable def sumAt (ι : Type) [Fintype ι] [DecidableEq ι] (A : T.H →L[ℂ] T.H) : T.HH ι →L[ℂ] T.HH ι := ∑ i : ι, atF i A

theorem norm_sumAt_le (A : T.H →L[ℂ] T.H) : ‖sumAt ι A‖ ≤ Fintype.card ι * ‖A‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_atF_le i A).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sumAt_pos {A : T.H →L[ℂ] T.H} (hA : A.IsPositive) : (sumAt ι A).IsPositive :=
  Finset.sum_induction _ (fun P : T.HH ι →L[ℂ] T.HH ι => P.IsPositive) (fun _ _ h h' => h.add h') ContinuousLinearMap.isPositive_zero fun i _ => atF_pos i hA

theorem qf_sumAt (A : T.H →L[ℂ] T.H) (v : T.HH ι) : qf (sumAt ι A) v = ∑ i, qf (atF i A) v := qf_sum _ _ _

end

/-! ### Families -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

theorem famMap_apply {I : Idx} (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ w, ‖A w‖ ≤ C) (v : T.Fam I) (w : I.W) : famMap T A v w = A w (v w) := by
  have h : ∃ B : T.Fam I →L[ℂ] T.Fam I, ∀ v w, B v w = A w (v w) := ⟨lp.mapCLM 2 A hC hA, fun v w => rfl⟩
  rw [famMap, dif_pos h]; exact h.choose_spec v w

theorem evolF_apply (I : Idx) (τ : ℝ) (v : T.Fam I) (w : I.W) : T.evolF I τ v w = T.evol τ (v w) :=
  famMap_apply (fun _ => T.evol τ) zero_le_one (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [evol_norm, one_mul]) v w

theorem fam_norm_sq {I : Idx} (v : T.Fam I) : HasSum (fun w => ‖v w‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) v v
  rw [inner_self_cast] at h
  have h1 : (fun w => ⟪v w, v w⟫_ℂ) = fun w => ((‖v w‖ ^ 2 : ℝ) : ℂ) := by funext w; exact inner_self_cast _
  rw [h1] at h
  exact_mod_cast h

theorem evolF_norm (I : Idx) (τ : ℝ) (v : T.Fam I) : ‖T.evolF I τ v‖ = ‖v‖ := by
  have h1 := fam_norm_sq (T.evolF I τ v)
  simp only [evolF_apply, evol_norm] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique (fam_norm_sq v))

/-- The operators `sumAt A` in the components with at most `k₀` factors. -/
noncomputable def famSum (J : Idx) (k₀ : ℕ) (A : T.H →L[ℂ] T.H) (w : J.W) : T.HH (J.ι w) →L[ℂ] T.HH (J.ι w) := if Fintype.card (J.ι w) ≤ k₀ then sumAt (J.ι w) A else 0

theorem norm_famSum_le (J : Idx) (k₀ : ℕ) (A : T.H →L[ℂ] T.H) (w : J.W) : ‖famSum J k₀ A w‖ ≤ k₀ * ‖A‖ := by
  unfold famSum
  split_ifs with h
  · refine (norm_sumAt_le A).trans ?_; gcongr
  · rw [norm_zero]; positivity

/-- The sum of the operators `A` in all factors, on the components with at most `k₀` factors. -/
noncomputable def sumOp (T : ScalingLimit S) (J : Idx) (k₀ : ℕ) (A : T.H →L[ℂ] T.H) : T.Fam J →L[ℂ] T.Fam J :=
  lp.mapCLM 2 (famSum J k₀ A) (K := k₀ * ‖A‖) (by positivity) (norm_famSum_le J k₀ A)

theorem sumOp_pos (J : Idx) (k₀ : ℕ) {A : T.H →L[ℂ] T.H} (hA : A.IsPositive) : (sumOp T J k₀ A).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun v => ?_
  have hp : ∀ w, (famSum J k₀ A w).IsPositive := fun w => by
    unfold famSum; split_ifs
    · exact sumAt_pos hA
    · exact ContinuousLinearMap.isPositive_zero
  have h := lp.hasSum_inner (𝕜 := ℂ) v (sumOp T J k₀ A v)
  have h1 : (fun w => ⟪v w, (sumOp T J k₀ A v) w⟫_ℂ) = fun w => ((qf (famSum J k₀ A w) (v w) : ℝ) : ℂ) := by
    funext w; exact form_real (hp w) (v w)
  rw [h1] at h
  have h2 := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at h2
  have h4 := h.unique (Complex.hasSum_ofReal.2 h2)
  have h5 : ⟪sumOp T J k₀ A v, v⟫_ℂ = ((⟪v, sumOp T J k₀ A v⟫_ℂ).re : ℂ) := by rw [← inner_conj_symm, h4, Complex.conj_ofReal, Complex.ofReal_re]
  rw [h5]
  exact ⟨by simp, by rw [RCLike.re_to_complex, Complex.ofReal_re]; exact h2.nonneg fun w => qf_nonneg (hp w) _⟩

/-- **The sum over the factors as a positive linear map.** -/
noncomputable def factorRep (T : ScalingLimit S) (J : Idx) (k₀ : ℕ) : Rep T (T.Fam J) where
  Φ :=
    { toFun := sumOp T J k₀
      map_add' := fun A B => by
        ext v w
        change famSum J k₀ (A + B) w (v w) = famSum J k₀ A w (v w) + famSum J k₀ B w (v w)
        unfold famSum
        split_ifs
        · simp only [sumAt, atF_add, Finset.sum_add_distrib, ContinuousLinearMap.add_apply]
        · simp
      map_smul' := fun c A => by
        ext v w
        change famSum J k₀ (c • A) w (v w) = c • famSum J k₀ A w (v w)
        unfold famSum
        split_ifs
        · simp only [sumAt, atF_smul, ← Finset.smul_sum, ContinuousLinearMap.smul_apply]
        · simp }
  V := fun τ => T.evolF J τ
  pos := fun _ hA => sumOp_pos J k₀ hA
  V_norm := fun τ v => evolF_norm J τ v
  cov := fun τ A v => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun w => ?_
    change ⟪T.evolF J τ v w, famSum J k₀ A w (T.evolF J τ v w)⟫_ℂ = ⟪v w, famSum J k₀ ((ev T (-τ)).comp (A.comp (ev T τ))) w (v w)⟫_ℂ
    rw [evolF_apply]
    unfold famSum
    split_ifs
    · simp only [sumAt, ContinuousLinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun i _ => atF_evol i τ A (v w)
    · simp

theorem factorRep_hasSum (J : Idx) (k₀ : ℕ) (A : T.H →L[ℂ] T.H) (v : T.Fam J) : HasSum (fun w => qf (famSum J k₀ A w) (v w)) (qf ((factorRep T J k₀).Φ A) v) :=
  Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) v ((factorRep T J k₀).Φ A v))

theorem factorRep_id_le (J : Idx) (k₀ : ℕ) (v : T.Fam J) : qf ((factorRep T J k₀).Φ (ContinuousLinearMap.id ℂ T.H)) v ≤ k₀ * ‖v‖ ^ 2 := by
  refine hasSum_le (fun w => ?_) (factorRep_hasSum J k₀ _ v) ((fam_norm_sq v).mul_left (k₀ : ℝ))
  unfold famSum
  split_ifs with h
  · rw [qf_sumAt]
    simp only [atF_id, qf_id, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  · simp only [qf, ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_re]; positivity

end

/-! ### Functions of the energies and momenta of the factors -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The translations by `a i` in the factors. -/
noncomputable def motN (T : ScalingLimit S) (a : ι → Vec3) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.U (a i)

omit [DecidableEq ι] in
theorem motN_norm (a : ι → Vec3) (v : T.HH ι) : ‖motN T a v‖ = ‖v‖ := HT.norm_map_of_isometry _ (fun i x => T.U_norm (a i) x) v

/-- The form of the operator `∫ h(a) ⨂ U(a_i) da`. The numbering `e` of the factors is given. -/
noncomputable def formF (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) (v : T.HH ι) : ℂ := ∫ a : Fin k → Vec3, h a * ⟪v, motN T (fun i => a (e i)) v⟫_ℂ

/-- The function of the energies and momenta `κ` that belongs to `h`. -/
noncomputable def hat (h : 𝓢(Fin k → Vec3, ℂ)) (κ : Fin k → Vec3) : ℂ := ∫ a : Fin k → Vec3, h a * ee (∑ j, mink (κ j) (a j))

omit [DecidableEq ι] in
theorem formF_integrable (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) (v v' : T.HH ι) : Integrable fun a : Fin k → Vec3 => h a * ⟪v, motN T (fun i => a (e i)) v'⟫_ℂ := by
  have hc : Continuous fun a : Fin k → Vec3 => motN T (fun i => a (e i)) v' :=
    HT.continuous_map_apply (fun i (a : Fin k → Vec3) => T.U (a (e i))) 1 (fun i a => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [T.U_norm, one_mul])
      (fun i x => (T.U_cont x).comp (continuous_apply (e i))) v'
  refine (h.integrable.norm.mul_const (‖v‖ * ‖v'‖)).mono' (h.continuous.mul (continuous_const.inner hc)).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [norm_mul]
  gcongr
  exact (norm_inner_le_norm _ _).trans (by rw [motN_norm])

/-- The translation by `a` is nearly a phase on a small cell of energies and momenta. -/
theorem U_on_cell {B : Set Vec3} (hB : MeasurableSet B) {b : Vec3} {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ κ ∈ B, ‖κ - b‖ ≤ δ) (a : Vec3) :
    ‖(T.U a).comp (T.E B) - ee (mink b a) • T.E B‖ ≤ 3 * δ * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  set φ := T.E B ψ with hφ
  set z := ee (mink b a) with hz
  haveI : IsFiniteMeasure (T.spec φ) := T.spec_finite φ
  have hsupp : ∀ᵐ κ ∂(T.spec φ), κ ∈ B := by
    rw [ae_iff]
    have : {κ | ¬ κ ∈ B} = Bᶜ := rfl
    rw [this, hφ, HR.spec_E_apply T hB hB.compl, Set.compl_inter_self, measure_empty]
  have hmink : ∀ κ, |mink κ a - mink b a| ≤ 3 * ‖κ - b‖ * ‖a‖ := fun κ => by
    have e : mink κ a - mink b a = (κ - b).2.2 * a.2.2 - (κ - b).1 * a.1 - (κ - b).2.1 * a.2.1 := by simp only [mink, Prod.fst_sub, Prod.snd_sub]; ring
    have k1 : |(κ - b).1| ≤ ‖κ - b‖ := norm_fst_le (κ - b)
    have k2 : |(κ - b).2.1| ≤ ‖κ - b‖ := (norm_fst_le (κ - b).2).trans (norm_snd_le (κ - b))
    have k3 : |(κ - b).2.2| ≤ ‖κ - b‖ := (norm_snd_le (κ - b).2).trans (norm_snd_le (κ - b))
    have a1 : |a.1| ≤ ‖a‖ := norm_fst_le a
    have a2 : |a.2.1| ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
    have a3 : |a.2.2| ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
    rw [e]
    calc _ ≤ |(κ - b).2.2| * |a.2.2| + |(κ - b).1| * |a.1| + |(κ - b).2.1| * |a.2.1| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ ‖κ - b‖ * ‖a‖ + ‖κ - b‖ * ‖a‖ + ‖κ - b‖ * ‖a‖ := by gcongr
      _ = _ := by ring
  -- the square of the norm as an integral
  have hint : Integrable (fun κ => ee (mink κ a)) (T.spec φ) :=
    (integrable_const (1 : ℝ)).mono' (ee_continuous.comp (HR.continuous_mink.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable (Eventually.of_forall fun _ => (ee_norm _).le)
  have h1 : ‖T.U a φ - z • φ‖ ^ 2 = ∫ κ, ‖ee (mink κ a) - z‖ ^ 2 ∂(T.spec φ) := by
    have hr : ∀ κ, ‖ee (mink κ a) - z‖ ^ 2 = 2 - 2 * ((starRingEnd ℂ) z * ee (mink κ a)).re := fun κ => by
      have := @norm_sub_sq ℂ ℂ _ _ _ (ee (mink κ a)) z
      rw [this, ee_norm, hz, ee_norm]
      have h2 : RCLike.re ⟪ee (mink κ a), ee (mink b a)⟫_ℂ = ((starRingEnd ℂ) (ee (mink b a)) * ee (mink κ a)).re := by
        rw [RCLike.inner_apply]
        simp only [RCLike.re_to_complex, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [h2]; ring
    have h3 : ∫ κ, ‖ee (mink κ a) - z‖ ^ 2 ∂(T.spec φ) = 2 * ‖φ‖ ^ 2 - 2 * ((starRingEnd ℂ) z * ⟪φ, T.U a φ⟫_ℂ).re := by
      have hi : Integrable (fun κ => ((starRingEnd ℂ) z * ee (mink κ a)).re) (T.spec φ) := (hint.const_mul ((starRingEnd ℂ) z)).re
      rw [integral_congr_ae (Eventually.of_forall hr), integral_sub (integrable_const _) (hi.const_mul 2), integral_const, HR.spec_univ, integral_const_mul]
      have h4 : ∫ κ, ((starRingEnd ℂ) z * ee (mink κ a)).re ∂(T.spec φ) = ((starRingEnd ℂ) z * ⟪φ, T.U a φ⟫_ℂ).re := by
        rw [HR.spec_ph]
        have := integral_re (hint.const_mul ((starRingEnd ℂ) z))
        rw [integral_const_mul] at this
        exact this
      rw [h4]; simp [mul_comm]
    rw [h3, @norm_sub_sq ℂ, T.U_norm, norm_smul, hz, ee_norm, one_mul]
    have h5 : RCLike.re ⟪T.U a φ, ee (mink b a) • φ⟫_ℂ = ((starRingEnd ℂ) (ee (mink b a)) * ⟪φ, T.U a φ⟫_ℂ).re := by
      rw [inner_smul_right, ← inner_conj_symm φ, ← map_mul]; exact (Complex.conj_re _).symm
    rw [h5]; ring
  have h6 : ‖T.U a φ - z • φ‖ ^ 2 ≤ (3 * δ * ‖a‖ * ‖φ‖) ^ 2 := by
    rw [h1, mul_pow, ← HR.spec_univ, mul_comm]
    have h7 := integral_mono_of_nonneg (μ := T.spec φ) (f := fun κ => ‖ee (mink κ a) - z‖ ^ 2) (g := fun _ => (3 * δ * ‖a‖) ^ 2) (Eventually.of_forall fun κ => by positivity)
      (integrable_const _) (by
        filter_upwards [hsupp] with κ hκ
        have h8 : ‖ee (mink κ a) - z‖ ≤ 3 * δ * ‖a‖ := (ee_sub_le _ _).trans ((hmink κ).trans (by gcongr; exact hb κ hκ))
        exact pow_le_pow_left₀ (norm_nonneg _) h8 2)
    rw [integral_const, smul_eq_mul] at h7
    exact h7
  have h9 : ‖T.U a φ - z • φ‖ ≤ 3 * δ * ‖a‖ * ‖φ‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6
  change ‖T.U a φ - z • φ‖ ≤ _
  refine h9.trans ?_
  gcongr
  exact HR.norm_E_le T hB ψ

/-- The projection to a product of cells. -/
noncomputable def cellN {β : Type} (T : ScalingLimit S) (ℬ : β → Set Vec3) (c : ι → β) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.E (ℬ (c i))

variable {β : Type} {ℬ : β → Set Vec3}

theorem prod_ee (r : ι → ℝ) : ∏ i, ee (r i) = ee (∑ i, r i) := by
  simp only [ee]; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]

/-- The translations are nearly phases on products of small cells. -/
theorem motN_on_cell (hℬ : ∀ b, MeasurableSet (ℬ b)) (c : ι → β) (b : ι → Vec3) {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ i, ∀ κ ∈ ℬ (c i), ‖κ - b i‖ ≤ δ) (a : ι → Vec3) :
    ‖(motN T a).comp (cellN T ℬ c) - ee (∑ i, mink (b i) (a i)) • cellN T ℬ c‖ ≤ Fintype.card ι * (3 * δ * ‖a‖) := by
  let f := HT.mapMulti (fun _ : ι => T.H) (fun _ => T.H)
  let m₁ : ι → T.H →L[ℂ] T.H := fun i => (T.U (a i)).comp (T.E (ℬ (c i)))
  let m₂ : ι → T.H →L[ℂ] T.H := fun i => ee (mink (b i) (a i)) • T.E (ℬ (c i))
  have h1 : (motN T a).comp (cellN T ℬ c) = f m₁ := HT.map_comp _ _
  have h2 : ee (∑ i, mink (b i) (a i)) • cellN T ℬ c = f m₂ := by
    rw [f.map_smul_univ (fun i => ee (mink (b i) (a i))) fun i => T.E (ℬ (c i)), prod_ee]; rfl
  rw [h1, h2]
  have hU : ∀ x : Vec3, ‖T.U x‖ ≤ 1 := fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [T.U_norm, one_mul]
  have n1 : ‖m₁‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀ (hU _) (norm_nonneg _) (norm_E_op_le (hℬ _)))
  have n2 : ‖m₂‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by rw [norm_smul, ee_norm, one_mul]; exact norm_E_op_le (hℬ _)
  have n3 : ‖m₁ - m₂‖ ≤ 3 * δ * ‖a‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (U_on_cell (hℬ (c i)) hδ (hb i) (a i)).trans (by gcongr; exact norm_le_pi_norm a i)
  refine (f.norm_image_sub_le_of_bound zero_le_one (fun m => by rw [one_mul]; exact HT.norm_map_le m) m₁ m₂).trans ?_
  rw [one_mul]
  calc _ ≤ Fintype.card ι * 1 ^ (Fintype.card ι - 1) * (3 * δ * ‖a‖) := by gcongr; exact max_le n1 n2
    _ = _ := by rw [one_pow, mul_one]

variable [Fintype β] [DecidableEq β]

omit [Fintype β] in
theorem cellN_idem (hℬ : ∀ b, MeasurableSet (ℬ b)) (c : ι → β) (v : T.HH ι) : cellN T ℬ c (cellN T ℬ c v) = cellN T ℬ c v := by
  rw [← ContinuousLinearMap.comp_apply, cellN, HT.map_comp]
  congr 2; funext i; ext ψ
  rw [ContinuousLinearMap.comp_apply, ← T.E_inter _ _ (hℬ _) (hℬ _), Set.inter_self]

omit [Fintype β] [DecidableEq β] in
theorem cellN_symm (hℬ : ∀ b, MeasurableSet (ℬ b)) (c : ι → β) (v v' : T.HH ι) : ⟪cellN T ℬ c v, v'⟫_ℂ = ⟪v, cellN T ℬ c v'⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (cellN T ℬ c) = cellN T ℬ c := by
    rw [cellN, HT.adjoint_map]; congr 1; funext i
    ext ψ; exact ext_inner_left ℂ fun φ => by rw [ContinuousLinearMap.adjoint_inner_right, T.E_symm _ (hℬ _)]
  rw [← h, ContinuousLinearMap.adjoint_inner_left, h]

omit [Fintype β] [DecidableEq β] in
theorem cellN_motN (hℬ : ∀ b, MeasurableSet (ℬ b)) (c : ι → β) (a : ι → Vec3) (v : T.HH ι) : cellN T ℬ c (motN T a v) = motN T a (cellN T ℬ c v) := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, cellN, motN, HT.map_comp, HT.map_comp]
  congr 2; funext i; ext ψ; exact HR.E_U T (hℬ _) (a i) ψ

/-- The projections to all products of cells add up to one. -/
theorem sum_cellN (hℬ : ∀ b, MeasurableSet (ℬ b)) (hd : ∀ b b', b ≠ b' → Disjoint (ℬ b) (ℬ b')) (hu : ⋃ b, ℬ b = Set.univ) (v : T.HH ι) : ∑ c : ι → β, cellN T ℬ c v = v := by
  have key : ∀ s : Finset β, ∑ b ∈ s, T.E (ℬ b) = T.E (⋃ b ∈ s, ℬ b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext ψ; simp [HR.E_empty]
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, ih, Finset.set_biUnion_insert]
      ext ψ
      rw [HR.E_union T (hℬ b) (s.measurableSet_biUnion fun j _ => hℬ j)]
      · rfl
      · exact Set.disjoint_iUnion₂_right.2 fun j hj => hd b j fun hij => hb (hij ▸ hj)
  have h1 : ∑ b, T.E (ℬ b) = ContinuousLinearMap.id ℂ T.H := by
    rw [key]; simp only [Finset.mem_univ, Set.iUnion_true, hu]; ext ψ; exact HR.E_univ T ψ
  have h2 := (HT.mapMulti (fun _ : ι => T.H) (fun _ => T.H)).map_sum (fun (_ : ι) (b : β) => T.E (ℬ b))
  rw [h1] at h2
  have h3 : (HT.mapMulti (fun _ : ι => T.H) fun _ => T.H) (fun _ => ContinuousLinearMap.id ℂ T.H) = ContinuousLinearMap.id ℂ (T.HH ι) := HT.map_id
  rw [h3] at h2
  have h4 := congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h2
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.sum_apply] at h4
  exact h4.symm

/-- Operators that commute with the projections to the cells have a form that is a sum over the cells. -/
theorem form_cells (hℬ : ∀ b, MeasurableSet (ℬ b)) (hd : ∀ b b', b ≠ b' → Disjoint (ℬ b) (ℬ b')) (hu : ⋃ b, ℬ b = Set.univ) (P : T.HH ι →L[ℂ] T.HH ι)
    (hP : ∀ (c : ι → β) v, cellN T ℬ c (P v) = P (cellN T ℬ c v)) (v : T.HH ι) : ⟪v, P v⟫_ℂ = ∑ c : ι → β, ⟪cellN T ℬ c v, P (cellN T ℬ c v)⟫_ℂ := by
  conv_lhs => rw [← sum_cellN hℬ hd hu (P v), inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cellN_symm hℬ, hP c v, hP c (cellN T ℬ c v), cellN_idem hℬ]

theorem formF_cells (hℬ : ∀ b, MeasurableSet (ℬ b)) (hd : ∀ b b', b ≠ b' → Disjoint (ℬ b) (ℬ b')) (hu : ⋃ b, ℬ b = Set.univ) (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) (v : T.HH ι) :
    formF e h v = ∑ c : ι → β, formF e h (cellN T ℬ c v) := by
  unfold formF
  rw [← integral_finsetSum _ fun c _ => formF_integrable e h _ _]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only
  rw [← Finset.mul_sum, form_cells hℬ hd hu (motN T fun i => a (e i)) (fun c v => cellN_motN hℬ c _ v) v]

theorem norm_cells (hℬ : ∀ b, MeasurableSet (ℬ b)) (hd : ∀ b b', b ≠ b' → Disjoint (ℬ b) (ℬ b')) (hu : ⋃ b, ℬ b = Set.univ) (v : T.HH ι) : ‖v‖ ^ 2 = ∑ c : ι → β, ‖cellN T ℬ c v‖ ^ 2 := by
  have h := form_cells hℬ hd hu (ContinuousLinearMap.id ℂ (T.HH ι)) (fun _ _ => rfl) v
  simp only [ContinuousLinearMap.id_apply, inner_self_cast] at h
  exact_mod_cast h

omit [DecidableEq ι] [Fintype β] in
/-- On a product of small cells the form is nearly the value of the function. -/
theorem formF_on_cell (hℬ : ∀ b, MeasurableSet (ℬ b)) (c : ι → β) (b : ι → Vec3) {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ i, ∀ κ ∈ ℬ (c i), ‖κ - b i‖ ≤ δ) (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) (v : T.HH ι) :
    ‖formF e h (cellN T ℬ c v) - hat h (fun j => b (e.symm j)) * ((‖cellN T ℬ c v‖ ^ 2 : ℝ) : ℂ)‖ ≤ (k * (3 * δ) * ∫ a, ‖a‖ ^ 1 * ‖h a‖) * ‖cellN T ℬ c v‖ ^ 2 := by
  classical
  set x := cellN T ℬ c v with hx
  have hi1 : Integrable fun a : Fin k → Vec3 => h a * ee (∑ j, mink (b (e.symm j)) (a j)) := by
    refine h.integrable.norm.mono' (h.continuous.mul (ee_continuous.comp ?_)).aestronglyMeasurable (Eventually.of_forall fun a => by rw [norm_mul, ee_norm, mul_one])
    exact continuous_finset_sum _ fun j _ => HR.continuous_mink.comp (continuous_const.prodMk (continuous_apply j))
  rw [hat, ← integral_mul_const, formF, ← integral_sub (formF_integrable e h x x) (hi1.mul_const _), ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((h.integrable_pow_mul volume 1).const_mul _).mul_const _) (Eventually.of_forall fun a => ?_)
  have h1 := motN_on_cell (T := T) hℬ c b hδ hb fun i => a (e i)
  have h2 : ∑ i, mink (b i) (a (e i)) = ∑ j, mink (b (e.symm j)) (a j) := by rw [← e.sum_comp]; simp
  rw [h2] at h1
  set z := ee (∑ j, mink (b (e.symm j)) (a j)) with hz
  have h3 : ‖motN T (fun i => a (e i)) x - z • x‖ ≤ k * (3 * δ * ‖a‖) * ‖x‖ := by
    have h4 : motN T (fun i => a (e i)) x - z • x = ((motN T fun i => a (e i)).comp (cellN T ℬ c) - z • cellN T ℬ c) x := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, hx, cellN_idem hℬ]
    rw [h4]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    refine h1.trans ?_
    rw [Fintype.card_congr e, Fintype.card_fin]
    gcongr
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm a (e i)
  have h5 : h a * ⟪x, motN T (fun i => a (e i)) x⟫_ℂ - h a * z * ((‖x‖ ^ 2 : ℝ) : ℂ) = h a * ⟪x, motN T (fun i => a (e i)) x - z • x⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, inner_self_cast]; ring
  rw [h5, norm_mul]
  calc _ ≤ ‖h a‖ * (‖x‖ * (k * (3 * δ * ‖a‖) * ‖x‖)) := by gcongr; exact (norm_inner_le_norm _ _).trans (by gcongr)
    _ = _ := by ring

end

end IsingCompleteness.Fin6
