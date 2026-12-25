-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalCells

/-!
# Means over the time that are nearly invariant

`Rep T K` is a positive linear map `Φ` from the operators of the theory to the operators of a Hilbert space `K`, together with an evolution on `K`; for families of tensor products `Φ A` is the sum
of the operators `A` in all factors. If a curve `w` in `K` nearly follows the evolution, the mean of the form of `Φ (F t F)` is small, where `F` is the projection to
all masses except finitely many masses of particles.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The real part of the form of an operator. -/
noncomputable def qf (P : K →L[ℂ] K) (x : K) : ℝ := (⟪x, P x⟫_ℂ).re

theorem qf_add (P Q : K →L[ℂ] K) (x : K) : qf (P + Q) x = qf P x + qf Q x := by simp [qf, inner_add_right]

theorem qf_sub (P Q : K →L[ℂ] K) (x : K) : qf (P - Q) x = qf P x - qf Q x := by simp [qf, inner_sub_right]

theorem qf_smul (c : ℝ) (P : K →L[ℂ] K) (x : K) : qf ((c : ℂ) • P) x = c * qf P x := by
  rw [qf, qf, ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]

theorem qf_sum {ι : Type*} (s : Finset ι) (P : ι → K →L[ℂ] K) (x : K) : qf (∑ i ∈ s, P i) x = ∑ i ∈ s, qf (P i) x := by simp [qf, inner_sum]

theorem qf_le (P : K →L[ℂ] K) (x : K) : |qf P x| ≤ ‖P‖ * ‖x‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc ‖x‖ * ‖P x‖ ≤ ‖x‖ * (‖P‖ * ‖x‖) := by gcongr; exact P.le_opNorm x
    _ = _ := by ring

theorem qf_id (x : K) : qf (ContinuousLinearMap.id ℂ K) x = ‖x‖ ^ 2 := by
  rw [qf, ContinuousLinearMap.id_apply, inner_self_cast, Complex.ofReal_re]

theorem qf_diff (P : K →L[ℂ] K) (x y : K) : |qf P x - qf P y| ≤ ‖P‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have e : ⟪x, P x⟫_ℂ - ⟪y, P y⟫_ℂ = ⟪x, P (x - y)⟫_ℂ + ⟪x - y, P y⟫_ℂ := by simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  have h : |qf P x - qf P y| ≤ ‖⟪x, P (x - y)⟫_ℂ + ⟪x - y, P y⟫_ℂ‖ := by
    rw [← e, qf, qf, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  refine h.trans ((norm_add_le _ _).trans ?_)
  have h1 : ‖⟪x, P (x - y)⟫_ℂ‖ ≤ ‖x‖ * (‖P‖ * ‖x - y‖) := (norm_inner_le_norm _ _).trans (by gcongr; exact P.le_opNorm _)
  have h2 : ‖⟪x - y, P y⟫_ℂ‖ ≤ ‖x - y‖ * (‖P‖ * ‖y‖) := (norm_inner_le_norm _ _).trans (by gcongr; exact P.le_opNorm _)
  linarith

theorem qf_nonneg {P : K →L[ℂ] K} (h : P.IsPositive) (x : K) : 0 ≤ qf P x := by
  have := (ContinuousLinearMap.isPositive_iff_complex _).1 h x
  have h3 : ⟪x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by rw [← inner_conj_symm, ← this.1]; exact Complex.conj_ofReal _
  rw [qf, h3]; exact this.2

/-- The form of a positive operator is real. -/
theorem form_real {P : K →L[ℂ] K} (h : P.IsPositive) (x : K) : ⟪x, P x⟫_ℂ = (qf P x : ℂ) := by
  have := (ContinuousLinearMap.isPositive_iff_complex _).1 h x
  have h3 : ⟪x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by rw [← inner_conj_symm, ← this.1]; exact Complex.conj_ofReal _
  rw [qf, h3]; exact this.1.symm

theorem norm_le_of_qf {P : K →L[ℂ] K} (h : P.IsPositive) {c : ℝ} (hc : 0 ≤ c) (hP : ∀ x, qf P x ≤ c * ‖x‖ ^ 2) : ‖P‖ ≤ 2 * c := by
  refine norm_le_of_form hc fun x => ?_
  rw [form_real h, Complex.norm_real, Real.norm_of_nonneg (qf_nonneg h x)]; exact hP x

theorem qf_continuous (P : K →L[ℂ] K) : Continuous (qf P) := by unfold qf; fun_prop

/-- The mean of a function over the times `[0, t]`. -/
noncomputable def mean (t : ℝ) (f : ℝ → ℝ) : ℝ := t⁻¹ * ∫ s in (0 : ℝ)..t, f s

theorem mean_mono {t : ℝ} (ht : 0 < t) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ s ∈ Set.Icc 0 t, f s ≤ g s) : mean t f ≤ mean t g := by
  unfold mean
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.le (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) (inv_nonneg.2 ht.le)

theorem mean_const {t : ℝ} (ht : 0 < t) (c : ℝ) : mean t (fun _ => c) = c := by
  unfold mean; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp

theorem mean_add {t : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : mean t (fun s => f s + g s) = mean t f + mean t g := by
  unfold mean; rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_add]

theorem mean_const_mul {t : ℝ} (c : ℝ) (f : ℝ → ℝ) : mean t (fun s => c * f s) = c * mean t f := by
  unfold mean; rw [intervalIntegral.integral_const_mul]; ring

theorem mean_sum {t : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : mean t (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean t (f i) := by
  unfold mean; rw [intervalIntegral.integral_finset_sum fun i hi => (hf i hi).intervalIntegrable _ _, Finset.mul_sum]

theorem mean_nonneg {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ s ∈ Set.Icc 0 t, 0 ≤ f s) : 0 ≤ mean t f := by
  rw [← mean_const ht 0]; exact mean_mono ht continuous_const hf h

/-- The mean changes little if the time is shifted. -/
theorem mean_shift {t j M : ℝ} (ht : 0 < t) (hj : 0 ≤ j) {f : ℝ → ℝ} (hf : Continuous f) (hM : ∀ s ∈ Set.Icc 0 (t + j), |f s| ≤ M) : |mean t f - mean t fun s => f (s + j)| ≤ 2 * j * M / t := by
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have h1 : ∫ s in (0 : ℝ)..t, f (s + j) = ∫ s in j..(t + j), f s := by rw [intervalIntegral.integral_comp_add_right, zero_add]
  have h2 : (∫ s in (0 : ℝ)..t, f s) - ∫ s in j..(t + j), f s = (∫ s in (0 : ℝ)..j, f s) - ∫ s in t..(t + j), f s := by
    have a := intervalIntegral.integral_add_adjacent_intervals (hi 0 j) (hi j (t + j))
    have b := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t + j))
    linarith
  have h3 : ‖∫ s in (0 : ℝ)..j, f s‖ ≤ M * |j - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
    rw [Set.uIoc_of_le hj] at hs; exact hM s ⟨hs.1.le, hs.2.trans (by linarith)⟩
  have h4 : ‖∫ s in t..(t + j), f s‖ ≤ M * |t + j - t| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
    rw [Set.uIoc_of_le (by linarith)] at hs; exact hM s ⟨ht.le.trans hs.1.le, hs.2⟩
  rw [sub_zero, abs_of_nonneg hj, Real.norm_eq_abs] at h3
  rw [add_sub_cancel_left, abs_of_nonneg hj, Real.norm_eq_abs] at h4
  unfold mean
  rw [← mul_sub, h1, h2, abs_mul, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  gcongr
  exact (abs_sub _ _).trans (by linarith)

end

/-- A positive linear map from the operators of the theory to the operators of `K`, and an evolution on `K` that belongs to the evolution of the theory. -/
structure Rep {S : ScalingSequence} (T : ScalingLimit S) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  /-- the map -/
  Φ : (T.H →L[ℂ] T.H) →ₗ[ℂ] (K →L[ℂ] K)
  /-- the evolution -/
  V : ℝ → K →L[ℂ] K
  pos : ∀ A, A.IsPositive → (Φ A).IsPositive
  V_norm : ∀ τ x, ‖V τ x‖ = ‖x‖
  cov : ∀ τ A x, ⟪V τ x, Φ A (V τ x)⟫_ℂ = ⟪x, Φ ((ev T (-τ)).comp (A.comp (ev T τ))) x⟫_ℂ

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T)

/-! ### Projections of the theory -/

theorem E_isPositive {A : Set Vec3} (hA : MeasurableSet A) : (T.E A).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun ψ => ?_
  have h : ⟪T.E A ψ, ψ⟫_ℂ = ((T.spec ψ).real A : ℂ) := by rw [T.E_symm A hA, T.spec_E A hA]
  rw [h]; exact ⟨by simp, by simp [measureReal_nonneg]⟩

theorem qf_E {A : Set Vec3} (hA : MeasurableSet A) (ψ : T.H) : qf (T.E A) ψ = ‖T.E A ψ‖ ^ 2 := by
  rw [HR.norm_E_sq T hA, qf, ← T.spec_E A hA, Complex.ofReal_re]

/-- `E A E` for a projection `E` of energy and momentum and a positive operator `A`. -/
theorem sandwich_pos {A : Set Vec3} (hA : MeasurableSet A) {B : T.H →L[ℂ] T.H} (hB : B.IsPositive) : ((T.E A).comp (B.comp (T.E A))).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun ψ => ?_
  have h : ⟪((T.E A).comp (B.comp (T.E A))) ψ, ψ⟫_ℂ = ⟪B (T.E A ψ), T.E A ψ⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, T.E_symm A hA]
  rw [h]; exact (ContinuousLinearMap.isPositive_iff_complex _).1 hB _

theorem qf_sandwich {A : Set Vec3} (hA : MeasurableSet A) (B : T.H →L[ℂ] T.H) (ψ : T.H) : qf ((T.E A).comp (B.comp (T.E A))) ψ = qf B (T.E A ψ) := by
  rw [qf, qf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← T.E_symm A hA]

theorem norm_E_op_le {A : Set Vec3} (hA : MeasurableSet A) : ‖T.E A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact HR.norm_E_le T hA ψ

theorem norm_sandwich_le {A : Set Vec3} (hA : MeasurableSet A) (B : T.H →L[ℂ] T.H) : ‖(T.E A).comp (B.comp (T.E A))‖ ≤ ‖B‖ := by
  calc _ ≤ ‖T.E A‖ * ‖B.comp (T.E A)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖B‖ * 1) := by
        gcongr
        · exact norm_E_op_le hA
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact norm_E_op_le hA)
    _ = _ := by ring

/-- `F t F`: the compact operators at rest between the projections to the masses outside of `D`. -/
noncomputable def cutOp {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (D : Finset ℝ) : T.H →L[ℂ] T.H :=
  (offMass T D).comp ((fibOp X ht hb).comp (offMass T D))

theorem measurable_off (D : Finset ℝ) : MeasurableSet {k : Vec3 | mass k ∈ (D : Set ℝ)ᶜ} := measurable_mass D.measurableSet.compl

theorem cutOp_pos {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (hp : ∀ p, (t p).IsPositive) (D : Finset ℝ) : (cutOp X ht hb D).IsPositive :=
  sandwich_pos (measurable_off D) (fibOp_nonneg X ht hb hp)

theorem norm_cutOp_le {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (D : Finset ℝ) : ‖cutOp X ht hb D‖ ≤ ‖fibOp X ht hb‖ :=
  norm_sandwich_le (measurable_off D) _

/-- The operators with fibers do not connect different cells of momenta. -/
theorem cutOp_cells {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (D : Finset ℝ) {A B : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Disjoint A B) (φ ψ : T.H) : ⟪onMom T A φ, cutOp X ht hb D (onMom T B ψ)⟫_ℂ = 0 := by
  have hc : ∀ (C : Set (ℝ × ℝ)), MeasurableSet C → ∀ z, offMass T D (onMom T C z) = onMom T C (offMass T D z) := fun C hC z =>
    HR.E_comm T (measurable_off D) (measurable_momSet hC) z
  have h1 : ⟪onMom T A φ, cutOp X ht hb D (onMom T B ψ)⟫_ℂ = ⟪onMom T A (offMass T D φ), fibOp X ht hb (onMom T B (offMass T D ψ))⟫_ℂ := by
    rw [cutOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, offMass, ← T.E_symm _ (measurable_off D), ← offMass, hc A hA, hc B hB]
  rw [h1, inner_fibOp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [toFun_E_mom X hA (offMass T D φ), toFun_E_mom X hB (offMass T D ψ)] with p h2 h3
  by_cases hp : p ∈ A
  · have := h3 (Set.disjoint_left.1 h hp)
    change ⟪_, t p (X.toFun (T.E {k | mom k ∈ B} (offMass T D ψ)) p)⟫_ℂ = 0
    rw [this, map_zero, inner_zero_right]
  · change ⟪X.toFun (T.E {k | mom k ∈ A} (offMass T D φ)) p, _⟫_ℂ = 0
    rw [h2 hp, inner_zero_left]

/-- The sum of the projections to finitely many disjoint cells of momenta and to the rest is one. -/
theorem sum_onMom {r : ℕ} {A : Fin r → Set (ℝ × ℝ)} (hA : ∀ i, MeasurableSet (A i)) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (ψ : T.H) :
    ψ = ∑ i, onMom T (A i) ψ + onMom T (⋃ i, A i)ᶜ ψ := by
  classical
  have key : ∀ s : Finset (Fin r), ∑ i ∈ s, onMom T (A i) ψ = onMom T (⋃ i ∈ s, A i) ψ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [onMom, HR.E_empty]
    | insert i s hi ih =>
      have hs : MeasurableSet (⋃ i ∈ s, A i) := s.measurableSet_biUnion fun j _ => hA j
      rw [Finset.sum_insert hi, ih, Finset.set_biUnion_insert, onMom, onMom, onMom, ← HR.E_union T (measurable_momSet (hA i)) (measurable_momSet hs)]
      · rfl
      · exact Set.disjoint_left.2 fun k h1 h2 => by
          obtain ⟨j, hj, hkj⟩ := Set.mem_iUnion₂.1 h2
          exact Set.disjoint_left.1 (hd i j fun hij => hi (hij ▸ hj)) h1 hkj
  have hU : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have h1 := key Finset.univ
  simp only [Finset.mem_univ, Set.iUnion_true] at h1
  rw [h1, onMom, onMom, ← HR.E_union T (measurable_momSet hU) (measurable_momSet hU.compl) (Set.disjoint_left.2 fun k h2 h3 => h3 h2)]
  have : {k : Vec3 | mom k ∈ ⋃ i, A i} ∪ {k | mom k ∈ (⋃ i, A i)ᶜ} = Set.univ := by ext k; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_univ, iff_true]; exact em _
  rw [this, HR.E_univ]

theorem ev_onMom {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (τ : ℝ) (ψ : T.H) : onMom T A (ev T τ ψ) = ev T τ (onMom T A ψ) := HR.E_U T (measurable_momSet hA) _ ψ

theorem ev_inner (τ : ℝ) (φ ψ : T.H) : ⟪φ, ev T (-τ) ψ⟫_ℂ = ⟪ev T τ φ, ψ⟫_ℂ := by
  unfold ev; rw [HR.U_adjoint, tm_neg, neg_neg]

/-- **The mean over the time of `F t F`, for curves that nearly follow the evolution.** The finite set of masses `D₁`, the number `N₁` of times and the error `η` depend on the compact operators, on the bound `R` of the
momenta, on the bound `k₀` of `Φ 1` and on `ε` only. -/
theorem end_one {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (hc : ∀ p, IsCompactOperator (t p)) (hp : ∀ p, (t p).IsPositive) (R k₀ : ℝ) (hk₀ : 0 ≤ k₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ D₁ : Finset ℝ, (∀ μ ∈ D₁, X.pr {μ} ≠ 0) ∧ ∃ (N₁ : ℕ) (η : ℝ), 0 < η ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (ρ : Rep T K),
      (∀ x, qf (ρ.Φ (ContinuousLinearMap.id ℂ T.H)) x ≤ k₀ * ‖x‖ ^ 2) → ∀ (w : ℝ → K) (t₀ : ℝ), 0 < t₀ → Continuous w → N₁ / t₀ ≤ η → (∀ s ∈ Set.Icc 0 (t₀ + N₁), ‖w s‖ ≤ 2) →
      (∀ j : ℕ, j ≤ N₁ → ∀ s ∈ Set.Icc 0 t₀, ‖ρ.V j (w s) - w (s + j)‖ ≤ η) → (mean t₀ fun s => qf (ρ.Φ (onMom T (Metric.closedBall 0 R)ᶜ)) (w s)) ≤ η →
        ∀ D₂ : Finset ℝ, D₁ ⊆ D₂ → (mean t₀ fun s => qf (ρ.Φ (cutOp X ht hb D₂)) (w s)) ≤ ε := by
  classical
  obtain ⟨D₁, hD₁, r, N, A, hN, hA, hd, hcov, hmean⟩ := fiber_mean_cells X ht hc R (ε := ε / (8 * (k₀ + 1))) (by positivity)
  set M := ‖fibOp X ht hb‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  let N₁ : ℕ := ∑ i, N i
  have hNi : ∀ i, N i ≤ N₁ := fun i => Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let Q : ℝ := r * (2 * (M * k₀) * 12) + M + 1
  have hQ : 0 < Q := by positivity
  refine ⟨D₁, hD₁, N₁, ε / (2 * Q), by positivity, ?_⟩
  intro K _ _ ρ hρ w t₀ ht₀ hw hNt hw2 hV hR D₂ hD
  set η := ε / (2 * Q) with hη
  have hη0 : 0 < η := by positivity
  set B := cutOp X ht hb D₂ with hB
  have hBpos : B.IsPositive := cutOp_pos X ht hb hp D₂
  have hBM : ‖B‖ ≤ M := norm_cutOp_le X ht hb D₂
  let U : Set (ℝ × ℝ) := (⋃ i, A i)ᶜ
  have hU : MeasurableSet U := (MeasurableSet.iUnion hA).compl
  let C : Set (ℝ × ℝ) → T.H →L[ℂ] T.H := fun A => (onMom T A).comp (B.comp (onMom T A))
  have hCpos : ∀ A, MeasurableSet A → (C A).IsPositive := fun A hA => sandwich_pos (measurable_momSet hA) hBpos
  -- monotonicity of `Φ`
  have hmono : ∀ P P' : T.H →L[ℂ] T.H, (P' - P).IsPositive → ∀ x, qf (ρ.Φ P) x ≤ qf (ρ.Φ P') x := fun P P' h x => by
    have := qf_nonneg (ρ.pos _ h) x
    rw [map_sub, qf_sub] at this; linarith
  have hpos_of : ∀ P P' : T.H →L[ℂ] T.H, P.IsPositive → P'.IsPositive → (∀ ψ, qf P ψ ≤ qf P' ψ) → (P' - P).IsPositive := fun P P' h h' hle => by
    refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun ψ => ?_
    have h1 : ⟪(P' - P) ψ, ψ⟫_ℂ = ((qf P' ψ - qf P ψ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, ContinuousLinearMap.sub_apply, inner_sub_right, form_real h, form_real h', ← Complex.ofReal_sub, Complex.conj_ofReal]
    rw [h1]; exact ⟨by simp, by simpa using hle ψ⟩
  have hidpos : (ContinuousLinearMap.id ℂ T.H).IsPositive := ContinuousLinearMap.isPositive_one
  have hsmulpos : ∀ (c : ℝ) (P : T.H →L[ℂ] T.H), 0 ≤ c → P.IsPositive → ((c : ℂ) • P).IsPositive := fun c P hc h => by
    refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun ψ => ?_
    have h1 : ⟪((c : ℂ) • P) ψ, ψ⟫_ℂ = ((c * qf P ψ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, ContinuousLinearMap.smul_apply, inner_smul_right, form_real h, ← Complex.ofReal_mul, Complex.conj_ofReal]
    rw [h1]; exact ⟨by simp, by simpa using mul_nonneg hc (qf_nonneg h ψ)⟩
  -- the norm of `Φ (C A)`
  have hCnorm : ∀ A, MeasurableSet A → ‖ρ.Φ (C A)‖ ≤ 2 * (M * k₀) := fun A hA => by
    refine norm_le_of_qf (ρ.pos _ (hCpos A hA)) (by positivity) fun x => ?_
    have h1 : ((M : ℂ) • ContinuousLinearMap.id ℂ T.H - C A).IsPositive := by
      refine hpos_of _ _ (hCpos A hA) (hsmulpos M _ hM0 hidpos) fun ψ => ?_
      rw [qf_smul, qf_id]
      exact (le_abs_self _).trans ((qf_le _ _).trans (by gcongr; exact (norm_sandwich_le (measurable_momSet hA) B).trans hBM))
    refine (hmono _ _ h1 x).trans ?_
    rw [map_smul, qf_smul, mul_assoc]
    gcongr; exact hρ x
  -- the decomposition into cells
  have hdec : B = ∑ i, C (A i) + C U := by
    refine form_ext fun ψ => ?_
    have h1 := sum_onMom (T := T) hA hd ψ
    have h2 : ∀ (a b : T.H), ⟪a, B b⟫_ℂ = ⟪a, B b⟫_ℂ := fun _ _ => rfl
    have hoff : ∀ i, ⟪onMom T (A i) ψ, B (onMom T U ψ)⟫_ℂ = 0 := fun i => cutOp_cells X ht hb D₂ (hA i) hU (Set.disjoint_left.2 fun x hx hx' => hx' (Set.mem_iUnion.2 ⟨i, hx⟩)) ψ ψ
    have hoff' : ∀ i, ⟪onMom T U ψ, B (onMom T (A i) ψ)⟫_ℂ = 0 := fun i => cutOp_cells X ht hb D₂ hU (hA i) (Set.disjoint_left.2 fun x hx hx' => hx (Set.mem_iUnion.2 ⟨i, hx'⟩)) ψ ψ
    have hoff'' : ∀ i j, i ≠ j → ⟪onMom T (A i) ψ, B (onMom T (A j) ψ)⟫_ℂ = 0 := fun i j hij => cutOp_cells X ht hb D₂ (hA i) (hA j) (hd i j hij) ψ ψ
    have hin : ∀ A, MeasurableSet A → ⟪ψ, C A ψ⟫_ℂ = ⟪onMom T A ψ, B (onMom T A ψ)⟫_ℂ := fun A hA => by
      change ⟪ψ, T.E _ (B (onMom T A ψ))⟫_ℂ = _
      rw [← T.E_symm _ (measurable_momSet hA)]; rfl
    have g1 : ⟪∑ i, onMom T (A i) ψ, B (onMom T U ψ)⟫_ℂ = 0 := by rw [sum_inner]; exact Finset.sum_eq_zero fun i _ => hoff i
    have g2 : ⟪onMom T U ψ, B (∑ i, onMom T (A i) ψ)⟫_ℂ = 0 := by rw [map_sum, inner_sum]; exact Finset.sum_eq_zero fun i _ => hoff' i
    have g3 : ⟪ψ, B ψ⟫_ℂ = ∑ i, ⟪onMom T (A i) ψ, ∑ j, B (onMom T (A j) ψ)⟫_ℂ + ⟪onMom T U ψ, B (onMom T U ψ)⟫_ℂ := by
      conv_lhs => rw [h1]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, g1, g2, add_zero, zero_add, map_sum, sum_inner]
    rw [g3, ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.sum_apply, inner_sum, hin U hU]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, hin _ (hA i)]
    exact Finset.sum_eq_single i (fun j _ hj => hoff'' i j hj.symm) (by simp)
  -- one cell
  have hcell : ∀ i, (mean t₀ fun s => qf (ρ.Φ (C (A i))) (w s)) ≤ ε / (8 * (k₀ + 1)) * (mean t₀ fun s => qf (ρ.Φ (onMom T (A i))) (w s)) + 2 * (M * k₀) * 12 * η := by
    intro i
    set P := ρ.Φ (C (A i)) with hP
    have hPn := hCnorm (A i) (hA i)
    have hPn' : 0 ≤ 2 * (M * k₀) := by positivity
    have hcont : ∀ P : K →L[ℂ] K, Continuous fun s => qf P (w s) := fun P => (qf_continuous P).comp hw
    let G : ℕ → T.H →L[ℂ] T.H := fun j => (ev T (-(j : ℝ))).comp ((C (A i)).comp (ev T j))
    -- one time
    have h1 : ∀ j < N i, (mean t₀ fun s => qf P (w s)) ≤ (mean t₀ fun s => qf (ρ.Φ (G j)) (w s)) + 2 * (M * k₀) * 12 * η := by
      intro j hj
      have hjN : j ≤ N₁ := hj.le.trans (hNi i)
      have hjN' : (j : ℝ) ≤ N₁ := by exact_mod_cast hjN
      have h2 := mean_shift (j := j) (M := 2 * (M * k₀) * 4) ht₀ (Nat.cast_nonneg j) (hcont P) fun s hs => by
        refine (qf_le _ _).trans ?_
        have := hw2 s ⟨hs.1, hs.2.trans (by linarith)⟩
        calc ‖P‖ * ‖w s‖ ^ 2 ≤ 2 * (M * k₀) * 2 ^ 2 := by gcongr
          _ = _ := by norm_num
      have h3 : (mean t₀ fun s => qf P (w (s + j))) ≤ mean t₀ fun s => qf (ρ.Φ (G j)) (w s) + 2 * (M * k₀) * 4 * η := by
        refine mean_mono ht₀ ((qf_continuous P).comp (hw.comp (continuous_id.add continuous_const))) ((hcont _).add continuous_const) fun s hs => ?_
        have h4 : qf (ρ.Φ (G j)) (w s) = qf P (ρ.V j (w s)) := by rw [qf, qf, ρ.cov]
        have h5 := qf_diff P (w (s + j)) (ρ.V j (w s))
        have h6 : ‖w (s + j)‖ ≤ 2 := hw2 _ ⟨add_nonneg hs.1 (Nat.cast_nonneg j), by linarith [hs.2]⟩
        have h7 : ‖ρ.V j (w s)‖ ≤ 2 := by rw [ρ.V_norm]; exact hw2 s ⟨hs.1, hs.2.trans (by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)])⟩
        have h8 : ‖w (s + j) - ρ.V j (w s)‖ ≤ η := by rw [norm_sub_rev]; exact hV j hjN s hs
        have h9 : ‖P‖ * (‖w (s + j)‖ + ‖ρ.V j (w s)‖) * ‖w (s + j) - ρ.V j (w s)‖ ≤ 2 * (M * k₀) * (2 + 2) * η := by gcongr
        rw [h4]
        have := (abs_le.1 (h5.trans h9)).2
        linarith
      rw [mean_add (hcont _) continuous_const, mean_const ht₀] at h3
      have h10 : 2 * (j : ℝ) * (2 * (M * k₀) * 4) / t₀ ≤ 2 * (M * k₀) * 8 * η := by
        have : (j : ℝ) / t₀ ≤ η := (by gcongr : (j : ℝ) / t₀ ≤ N₁ / t₀).trans hNt
        calc _ = 2 * (M * k₀) * 8 * ((j : ℝ) / t₀) := by ring
          _ ≤ _ := by gcongr
      have := (abs_le.1 (h2.trans h10)).2
      linarith
    -- the mean over the times
    have hNpos : (0 : ℝ) < N i := by exact_mod_cast hN i
    have h2 : (mean t₀ fun s => qf P (w s)) ≤ (N i : ℝ)⁻¹ * ∑ j ∈ Finset.range (N i), (mean t₀ fun s => qf (ρ.Φ (G j)) (w s)) + 2 * (M * k₀) * 12 * η := by
      have h3 : ∑ j ∈ Finset.range (N i), (mean t₀ fun s => qf P (w s)) ≤ ∑ j ∈ Finset.range (N i), ((mean t₀ fun s => qf (ρ.Φ (G j)) (w s)) + 2 * (M * k₀) * 12 * η) :=
        Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hNpos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, mul_add, ← mul_assoc (N i : ℝ)⁻¹ (N i : ℝ), inv_mul_cancel₀ hNpos.ne', one_mul] at h4
      exact h4
    refine h2.trans (add_le_add ?_ le_rfl)
    -- the operator inequality
    have hGpos : ∀ j, (G j).IsPositive := fun j => by
      refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun ψ => ?_
      have h1 : ⟪G j ψ, ψ⟫_ℂ = ⟪C (A i) (ev T j ψ), ev T j ψ⟫_ℂ := by
        rw [← inner_conj_symm]
        change (starRingEnd ℂ) ⟪ψ, ev T (-(j : ℝ)) (C (A i) (ev T j ψ))⟫_ℂ = _
        rw [ev_inner, inner_conj_symm]
      rw [h1]; exact (ContinuousLinearMap.isPositive_iff_complex _).1 (hCpos _ (hA i)) _
    have h5 : (N i : ℝ)⁻¹ * ∑ j ∈ Finset.range (N i), (mean t₀ fun s => qf (ρ.Φ (G j)) (w s)) =
        mean t₀ fun s => qf (ρ.Φ (((N i : ℝ)⁻¹ : ℂ) • ∑ j ∈ Finset.range (N i), G j)) (w s) := by
      rw [← mean_sum _ fun j _ => hcont _, ← mean_const_mul]
      congr 1; funext s
      rw [map_smul, map_sum, ← Complex.ofReal_inv, qf_smul, qf_sum]
    have h6 : ε / (8 * (k₀ + 1)) * (mean t₀ fun s => qf (ρ.Φ (onMom T (A i))) (w s)) = mean t₀ fun s => qf (ρ.Φ (((ε / (8 * (k₀ + 1)) : ℝ) : ℂ) • onMom T (A i))) (w s) := by
      rw [← mean_const_mul]; congr 1; funext s; rw [map_smul, qf_smul]
    rw [h5, h6]
    refine mean_mono ht₀ (hcont _) (hcont _) fun s _ => hmono _ _ (hpos_of _ _ ?_ (hsmulpos _ _ (by positivity) (E_isPositive (measurable_momSet (hA i)))) fun ψ => ?_) _
    · rw [← Complex.ofReal_inv]
      refine hsmulpos _ _ (by positivity) ?_
      exact Finset.sum_induction _ (fun P : T.H →L[ℂ] T.H => P.IsPositive) (fun _ _ h h' => h.add h') ContinuousLinearMap.isPositive_zero fun j _ => hGpos j
    · have hE : qf (onMom T (A i)) ψ = ‖onMom T (A i) ψ‖ ^ 2 := qf_E (measurable_momSet (hA i)) ψ
      rw [← Complex.ofReal_inv, qf_smul, qf_smul, qf_sum]
      change _ ≤ _ * qf (onMom T (A i)) ψ
      rw [hE]
      refine le_trans (le_of_eq ?_) (cell_mean X ht hb (hA i) (by positivity) (hmean D₂ hD i) ψ)
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h7 : qf (G j) ψ = qf B (onMom T (A i) (ev T j ψ)) := by
        have h8 : qf (G j) ψ = qf (C (A i)) (ev T j ψ) := by
          rw [qf, qf]
          change (⟪ψ, ev T (-(j : ℝ)) (C (A i) (ev T j ψ))⟫_ℂ).re = _
          rw [ev_inner]
        rw [h8]; exact qf_sandwich (measurable_momSet (hA i)) B _
      rw [h7, ev_onMom (hA i), hB, cutOp, offMass, qf_sandwich (measurable_off D₂)]; rfl
  -- the rest of the momenta
  have hcont : ∀ P : K →L[ℂ] K, Continuous fun s => qf P (w s) := fun P => (qf_continuous P).comp hw
  have hrest : (mean t₀ fun s => qf (ρ.Φ (C U)) (w s)) ≤ M * η := by
    have h1 : ((M : ℂ) • onMom T (Metric.closedBall 0 R)ᶜ - C U).IsPositive := by
      refine hpos_of _ _ (hCpos U hU) (hsmulpos M _ hM0 (E_isPositive (measurable_momSet measurableSet_closedBall.compl))) fun ψ => ?_
      rw [qf_smul, onMom, qf_E (measurable_momSet measurableSet_closedBall.compl)]
      change qf ((T.E {k | mom k ∈ U}).comp (B.comp (T.E {k | mom k ∈ U}))) ψ ≤ _
      rw [qf_sandwich (measurable_momSet hU)]
      refine (le_abs_self _).trans ((qf_le _ _).trans ?_)
      have h2 : ‖T.E {k | mom k ∈ U} ψ‖ ≤ ‖T.E {k | mom k ∈ (Metric.closedBall 0 R)ᶜ} ψ‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _) |> fun h => h
        rw [HR.norm_E_sq T (measurable_momSet hU), HR.norm_E_sq T (measurable_momSet measurableSet_closedBall.compl)]
        exact measureReal_mono fun k hk h3 => hk (hcov h3)
      gcongr
    calc _ ≤ mean t₀ fun s => M * qf (ρ.Φ (onMom T (Metric.closedBall 0 R)ᶜ)) (w s) := by
          refine mean_mono ht₀ (hcont _) ((hcont _).const_mul M |>.congr fun _ => rfl) fun s _ => ?_
          have := hmono _ _ h1 (w s)
          rwa [map_smul, qf_smul] at this
      _ = M * mean t₀ fun s => qf (ρ.Φ (onMom T (Metric.closedBall 0 R)ᶜ)) (w s) := mean_const_mul _ _
      _ ≤ _ := by gcongr
  -- the sum over the cells
  have hsum : ∑ i, (mean t₀ fun s => qf (ρ.Φ (onMom T (A i))) (w s)) ≤ k₀ * 4 := by
    rw [← mean_sum _ fun i _ => hcont _, ← mean_const ht₀ (k₀ * 4)]
    refine mean_mono ht₀ (continuous_finset_sum _ fun i _ => hcont _) continuous_const fun s hs => ?_
    have h1 : (ContinuousLinearMap.id ℂ T.H - ∑ i, onMom T (A i)).IsPositive := by
      have : ContinuousLinearMap.id ℂ T.H - ∑ i, onMom T (A i) = onMom T U := by
        ext ψ
        have h2 := sum_onMom (T := T) hA hd ψ
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply]
        exact sub_eq_of_eq_add' h2
      rw [this]; exact E_isPositive (measurable_momSet hU)
    have h2 := hmono _ _ h1 (w s)
    rw [map_sum, qf_sum] at h2
    have h3 := hw2 s ⟨hs.1, hs.2.trans (by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)])⟩
    calc _ ≤ k₀ * ‖w s‖ ^ 2 := h2.trans (hρ _)
      _ ≤ k₀ * 2 ^ 2 := by gcongr
      _ = _ := by norm_num
  have hfin : (mean t₀ fun s => qf (ρ.Φ B) (w s)) = ∑ i, (mean t₀ fun s => qf (ρ.Φ (C (A i))) (w s)) + mean t₀ fun s => qf (ρ.Φ (C U)) (w s) := by
    rw [← mean_sum _ fun i _ => hcont _, ← mean_add (continuous_finset_sum _ fun i _ => hcont _) (hcont _)]
    congr 1; funext s
    conv_lhs => rw [hdec]
    rw [map_add, map_sum, qf_add, qf_sum]
  rw [hfin]
  have h1 : ∑ i, (mean t₀ fun s => qf (ρ.Φ (C (A i))) (w s)) ≤ ε / (8 * (k₀ + 1)) * (k₀ * 4) + r * (2 * (M * k₀) * 12 * η) := by
    calc _ ≤ ∑ i, (ε / (8 * (k₀ + 1)) * (mean t₀ fun s => qf (ρ.Φ (onMom T (A i))) (w s)) + 2 * (M * k₀) * 12 * η) := Finset.sum_le_sum fun i _ => hcell i
      _ = ε / (8 * (k₀ + 1)) * ∑ i, (mean t₀ fun s => qf (ρ.Φ (onMom T (A i))) (w s)) + r * (2 * (M * k₀) * 12 * η) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have h2 : ε / (8 * (k₀ + 1)) * (k₀ * 4) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h3 : r * (2 * (M * k₀) * 12 * η) + M * η ≤ ε / 2 := by
    calc _ ≤ Q * η := by simp only [Q]; nlinarith
      _ = ε / 2 := by rw [hη]; field_simp
  linarith

end

end IsingCompleteness.Fin6
