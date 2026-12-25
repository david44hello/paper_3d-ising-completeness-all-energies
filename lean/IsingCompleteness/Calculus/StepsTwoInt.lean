-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoBase

/-!
# Two cuttings: integrals over the small and over the large motions

`mInt` is the integral over a set of parameters of motions in groups. For matrices of functions with the bounds of the calculus such integrals define bounded operators of families, and the integrals over the parameters above `L^{2δ}` are negligible.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

/-! ### Sums over families with values in Hilbert spaces -/

section vec
variable {α β : Type} {F : β → Type} [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)] [∀ j, CompleteSpace (F j)]

/-- **The Schur test for vectors**: `e a z` is at most `b a z * ε a`. -/
theorem vec_schur (e : α → (z : β) → F z) (b : α → β → ℝ) (ε : α → ℝ) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hb0 : ∀ a z, 0 ≤ b a z) (hr : ∀ a, ∀ s : Finset β, ∑ z ∈ s, b a z ≤ B) (hc : ∀ z, ∀ s : Finset α, ∑ a ∈ s, b a z ≤ B)
    (hε : ∀ a, 0 ≤ ε a) (he : ∀ a z, ‖e a z‖ ≤ b a z * ε a) (hεE : ∀ s : Finset α, ∑ a ∈ s, ε a ^ 2 ≤ E ^ 2) (d : lp F 2) (hd : ∀ z, HasSum (fun a => e a z) (d z)) : ‖d‖ ≤ B * E := by
  let M : ∀ (a : α) (z : β), ℂ →L[ℂ] F z := fun a z => ContinuousLinearMap.toSpanSingleton ℂ ((((ε a)⁻¹ : ℝ) : ℂ) • e a z)
  have hM : ∀ a z (x : ℂ), M a z x = x • (((ε a)⁻¹ : ℝ) : ℂ) • e a z := fun a z x => rfl
  have hMb : ∀ a z (x : ℂ), ‖M a z x‖ ≤ b a z * ‖x‖ := fun a z x => by
    rw [hM, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hε a)), mul_comm (b a z)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases eq_or_lt_of_le (hε a) with h | h
    · rw [← h, inv_zero, zero_mul]; exact hb0 a z
    · rw [inv_mul_le_iff₀ h, mul_comm]; exact he a z
  obtain ⟨A, hA, hAv⟩ := schur (E := fun _ : α => ℂ) M b B hB hMb hb0 hr hc
  obtain ⟨v, hv, hvn⟩ := exists_lp (F := fun _ : α => ℂ) (fun a => (ε a : ℂ)) (E ^ 2) fun s => by
    simpa [Complex.norm_real, sq_abs] using hεE s
  have hAd : A v = d := by
    refine lp.ext (funext fun z => ?_)
    rw [(hAv v z).2, ← (hd z).tsum_eq]
    refine tsum_congr fun a => ?_
    rw [hM, hv]
    rcases eq_or_lt_of_le (hε a) with h | h
    · have h1 := he a z
      rw [← h, mul_zero] at h1
      rw [← h, norm_le_zero_iff.1 h1, smul_zero, smul_zero]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul]
  rw [← hAd]
  refine (A.le_of_opNorm_le hA v).trans (mul_le_mul_of_nonneg_left ?_ hB)
  exact (abs_le_of_sq_le_sq hvn hE) |> le_of_abs_le

end vec

/-! ### Integrals of motions in groups -/

section int
variable {n n' : ℕ}

/-- The small motions. -/
def smallM (n : ℕ) (ρ : ℝ) : Set (Fin n → Par) := {a | ∀ i, ‖a i‖ ≤ ρ}

theorem smallM_meas (n : ℕ) (ρ : ℝ) : MeasurableSet (smallM n ρ) := by
  have h : smallM n ρ = ⋂ i, {a : Fin n → Par | ‖a i‖ ≤ ρ} := by ext a; simp [smallM]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const).measurableSet

variable {S : ScalingSequence} (T : ScalingLimit S)

theorem integrable_group {D : (Fin n → Par) → ℂ} (hD : Integrable D) (π : Fin n' → Fin n) (z : Fin n → Plane) (L : ℝ) (x : T.HH (Fin n')) : Integrable fun a => D a • T.expoN (z ∘ π) L (a ∘ π) x := by
  have hc : Continuous fun a : Fin n → Par => T.expoN (z ∘ π) L (a ∘ π) x := (expoN_continuous T (z ∘ π) L x).comp (continuous_pi fun i => continuous_apply (π i))
  refine hD.norm.mul_const ‖x‖ |>.mono' (hD.aestronglyMeasurable.smul hc.aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
  rw [norm_smul, expoN_norm]

/-- The integral over the parameters `A` of the motions in the groups of `π`, with the density of `G`. -/
noncomputable def mInt (π : Fin n' → Fin n) (A : Set (Fin n → Par)) (G : (Fin n → Pt) → ℂ) (z : Fin n → Plane) (L : ℝ) : T.HH (Fin n') →L[ℂ] T.HH (Fin n') := by
  classical exact if h : ∃ M : T.HH (Fin n') →L[ℂ] T.HH (Fin n'), ∀ x, M x = ∫ a in A, hatF G a • T.expoN (z ∘ π) L (a ∘ π) x then h.choose else 0

theorem mInt_spec {G : (Fin n → Pt) → ℂ} (hD : Integrable (hatF G)) (π : Fin n' → Fin n) (A : Set (Fin n → Par)) (z : Fin n → Plane) (L : ℝ) (x : T.HH (Fin n')) :
    mInt T π A G z L x = ∫ a in A, hatF G a • T.expoN (z ∘ π) L (a ∘ π) x := by
  let M : T.HH (Fin n') →ₗ[ℂ] T.HH (Fin n') :=
    { toFun := fun x => ∫ a in A, hatF G a • T.expoN (z ∘ π) L (a ∘ π) x
      map_add' := fun x y => by
        rw [← integral_add (integrable_group T hD π z L x).integrableOn (integrable_group T hD π z L y).integrableOn]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_add, smul_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul]; rw [smul_comm]) }
  have h : ∃ M : T.HH (Fin n') →L[ℂ] T.HH (Fin n'), ∀ x, M x = ∫ a in A, hatF G a • T.expoN (z ∘ π) L (a ∘ π) x := by
    refine ⟨M.mkContinuous (∫ a in A, ‖hatF G a‖) fun x => ?_, fun x => rfl⟩
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, expoN_norm])
  have h1 : mInt T π A G z L = h.choose := by unfold mInt; exact dite_eq_left h
  rw [h1]
  exact h.choose_spec x

theorem mInt_norm {G : (Fin n → Pt) → ℂ} (hD : Integrable (hatF G)) (π : Fin n' → Fin n) (A : Set (Fin n → Par)) (z : Fin n → Plane) (L : ℝ) (x : T.HH (Fin n')) :
    ‖mInt T π A G z L x‖ ≤ (∫ a in A, ‖hatF G a‖) * ‖x‖ := by
  rw [mInt_spec T hD]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, expoN_norm])

/-- The small and the large motions together. -/
theorem mInt_split {G : (Fin n → Pt) → ℂ} (hD : Integrable (hatF G)) (π : Fin n' → Fin n) (ρ : ℝ) (z : Fin n → Plane) (L : ℝ) (x : T.HH (Fin n')) :
    ∫ a, hatF G a • T.expoN (z ∘ π) L (a ∘ π) x = mInt T π (smallM n ρ) G z L x + mInt T π (smallM n ρ)ᶜ G z L x := by
  rw [mInt_spec T hD, mInt_spec T hD]
  exact (integral_add_compl (smallM_meas n ρ) (integrable_group T hD π z L x)).symm

/-- The integrals commute with bounded operators that commute with the motions. -/
theorem mInt_occ {G : (Fin n → Pt) → ℂ} (hD : Integrable (hatF G)) (π : Fin n' → Fin n) (A : Set (Fin n → Par)) (z : Fin n → Plane) (L : ℝ) (x : T.HH (Fin n')) :
    T.occ (mInt T π A G z L x) = mInt T π A G z L (T.occ x) := by
  rw [mInt_spec T hD, mInt_spec T hD, ← ContinuousLinearMap.integral_comp_comm _ (integrable_group T hD π z L x).integrableOn]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul]; rw [occ_expoN])

end int

/-! ### The masses of the densities -/

section mass
variable {R lam A : ℝ} {K : ℕ → ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ}

theorem set_row (h : IsMat R K lam A z z' F) (Sm : Set (Fin n → Par)) (w : W) (s : Finset W') : ∑ w' ∈ s, ∫ a in Sm, ‖hatF (F w w') a‖ ≤ massC R K n * A * lam ^ (5 * n) :=
  (Finset.sum_le_sum fun w' _ => setIntegral_le_integral (h.hat_integrable w w').norm (Eventually.of_forall fun a => norm_nonneg _)).trans (h.mass_row w s)

theorem set_col (h : IsMat R K lam A z z' F) (Sm : Set (Fin n → Par)) (w' : W') (s : Finset W) : ∑ w ∈ s, ∫ a in Sm, ‖hatF (F w w') a‖ ≤ massC R K n * A * lam ^ (5 * n) :=
  (Finset.sum_le_sum fun w _ => setIntegral_le_integral (h.hat_integrable w w').norm (Eventually.of_forall fun a => norm_nonneg _)).trans (h.mass_col w' s)

/-- The constant in the bound for the large motions. -/
noncomputable def tailC (R : ℝ) (K : ℕ → ℝ) (n N : ℕ) : ℝ := hatC R K n (5 * n + 1 + N) * profC (Fin n) (5 * n + 1)

theorem tailC_nonneg (R : ℝ) (K : ℕ → ℝ) (n N : ℕ) : 0 ≤ tailC R K n N := mul_nonneg (hatC_nonneg _ _ _ _) (profC_nonneg _)

theorem prof_tail {lam : ℝ} (hl : 0 < lam) (M N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {a : Fin n → Par} (ha : a ∉ smallM n ρ) : prof (M + N) lam a ≤ (lam / ρ) ^ N * prof M lam a := by
  have h1 : ρ < ‖a‖ := by
    have : ¬ ∀ i, ‖a i‖ ≤ ρ := ha
    push Not at this
    obtain ⟨i, hi⟩ := this
    exact hi.trans_le (norm_le_pi_norm a i)
  set x := 1 + ‖lam⁻¹ • a‖ with hx
  have hx1 : ρ / lam ≤ x := by
    rw [hx, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_eq_div]
    have : ρ / lam ≤ ‖a‖ / lam := by gcongr
    linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have e1 : prof (M + N) lam a = (x ^ N)⁻¹ * prof M lam a := by
    unfold prof
    rw [← hx, Real.rpow_neg hx0.le, Real.rpow_neg hx0.le, Real.rpow_natCast, Real.rpow_natCast, pow_add, mul_inv, mul_comm]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (prof_nonneg _ _ _)
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  rw [inv_le_comm₀ hx0 (by positivity), inv_div]
  exact hx1

theorem tail_int (N : ℕ) {ρ C : ℝ} (hl : 0 < lam) (hρ : 0 < ρ) (hC : 0 ≤ C) {ι : Type} (s : Finset ι) (g : ι → (Fin n → Par) → ℂ) (hg : ∀ i, Integrable (g i)) (hb : ∀ a, ∑ i ∈ s, ‖g i a‖ ≤ C * prof (5 * n + 1 + N) lam a) :
    ∑ i ∈ s, ∫ a in (smallM n ρ)ᶜ, ‖g i a‖ ≤ C * (lam / ρ) ^ N * (lam ^ (5 * n) * profC (Fin n) (5 * n + 1)) := by
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) hl
  rw [← integral_finsetSum _ fun i _ => (hg i).norm.integrableOn]
  have h1 : ∫ a in (smallM n ρ)ᶜ, ∑ i ∈ s, ‖g i a‖ ≤ ∫ a in (smallM n ρ)ᶜ, C * (lam / ρ) ^ N * prof (5 * n + 1) lam a := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => (hg i).norm).integrableOn (hp.const_mul _).integrableOn (smallM_meas n ρ).compl fun a ha => ?_
    refine (hb a).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (prof_tail hl _ N hρ ha) hC
  refine h1.trans ((setIntegral_le_integral (hp.const_mul _) (Eventually.of_forall fun a => ?_)).trans (le_of_eq ?_))
  · have := prof_nonneg (ν := Fin n) (5 * n + 1) lam a
    simp only [Pi.zero_apply]
    positivity
  · rw [integral_const_mul, prof_integral _ hl, Fintype.card_fin]

theorem tail_row (h : IsMat R K lam A z z' F) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (w : W) (s : Finset W') : ∑ w' ∈ s, ∫ a in (smallM n ρ)ᶜ, ‖hatF (F w w') a‖ ≤ tailC R K n N * A * (lam / ρ) ^ N * lam ^ (5 * n) :=
  (tail_int N h.lam_pos hρ (mul_nonneg (hatC_nonneg _ _ _ _) h.amp) s (fun w' => hatF (F w w')) (fun w' => h.hat_integrable w w') fun a => h.hat_row _ w s a).trans (le_of_eq (by unfold tailC; ring))

theorem tail_col (h : IsMat R K lam A z z' F) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (w' : W') (s : Finset W) : ∑ w ∈ s, ∫ a in (smallM n ρ)ᶜ, ‖hatF (F w w') a‖ ≤ tailC R K n N * A * (lam / ρ) ^ N * lam ^ (5 * n) :=
  (tail_int N h.lam_pos hρ (mul_nonneg (hatC_nonneg _ _ _ _) h.amp) s (fun w => hatF (F w w')) (fun w => h.hat_integrable w w') fun a => h.hat_col _ w' s a).trans (le_of_eq (by unfold tailC; ring))

/-! ### The operators of families -/

variable {S : ScalingSequence} (T : ScalingLimit S) {n' : ℕ}

/-- The operator between families for the integrals over the parameters `Sm`. -/
noncomputable def intOp (π : Fin n' → Fin n) (Sm : Set (Fin n → Par)) (z : W → Fin n → Plane) (L : ℝ) (F : W → W' → (Fin n → Pt) → ℂ) : T.Fam (Idx.pts W n') →L[ℂ] T.Fam (Idx.pts W' n') :=
  matOp T (I := Idx.pts W n') (J := Idx.pts W' n') fun w w' => mInt T π Sm (F w w') (z w) L

theorem intOp_spec (h : IsMat R K lam A z z' F) (π : Fin n' → Fin n) (Sm : Set (Fin n → Par)) (L : ℝ) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ w, ∀ s : Finset W', ∑ w' ∈ s, ∫ a in Sm, ‖hatF (F w w') a‖ ≤ B)
    (hc : ∀ w', ∀ s : Finset W, ∑ w ∈ s, ∫ a in Sm, ‖hatF (F w w') a‖ ≤ B) :
    ‖intOp T π Sm z L F‖ ≤ B ∧ ∀ (v : T.Fam (Idx.pts W n')) (w' : W'), HasSum (fun w => mInt T π Sm (F w w') (z w) L (v w)) ((intOp T π Sm z L F v) w') := by
  obtain ⟨h1, h2⟩ := matOp_schur T (I := Idx.pts W n') (J := Idx.pts W' n') (fun w w' => mInt T π Sm (F w w') (z w) L) (fun w w' => ∫ a in Sm, ‖hatF (F w w') a‖) B hB
    (fun w w' x => mInt_norm T (h.hat_integrable w w') π Sm (z w) L x) (fun w w' => integral_nonneg fun a => norm_nonneg _) hr hc
  refine ⟨h1, fun v w' => ?_⟩
  have h3 := (h2 v w').1.of_norm.hasSum
  rwa [← (h2 v w').2] at h3

end mass

end Steps
end IsingCompleteness
