-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneAna

/-!
# Motions with a time and a translation of its own in every factor

`complex_tool`: an estimate for the operators `e^{-t ∑ β_i H_i}`, `t > 0`, on vectors with bounded energies gives an estimate for `e^{-iτ ∑ β_i H_i}`, with weights `0 ≤ β_i ≤ M`. The price is the factor `e^{Y M}` and the power `1 / 20`.
Then the operators `Kheat` and `Kmove` on the ultraproduct: adjoints, the projection to the limit theory, and the exact covariance of the product maps under translations.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

section weights
variable {S : ScalingSequence} (T : ScalingLimit S) {ι : Type} [Fintype ι]

/-- `e^{-ζ ∑ β_i H_i}`. -/
noncomputable def DW (β : ι → ℝ) (ζ : ℂ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => D T (β i * ζ)

/-- `e^{-iτ ∑ β_i H_i}`. -/
noncomputable def evW (β : ι → ℝ) (τ : ℝ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.U (0, 0, -(β i * τ))

theorem re_mul_nonneg {b : ℝ} (hb : 0 ≤ b) {ζ : ℂ} (hζ : 0 ≤ ζ.re) : 0 ≤ ((b : ℂ) * ζ).re := by rw [Complex.re_ofReal_mul]; positivity

theorem differentiableAt_DW {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) {ζ : ℂ} (hζ : 0 < ζ.re) : DifferentiableAt ℂ (DW T β) ζ := by
  classical
  let M : ContinuousMultilinearMap ℂ (fun _ : ι => T.H →L[ℂ] T.H) (T.HH ι →L[ℂ] T.HH ι) :=
    (HT.mapMulti (fun _ : ι => T.H) (fun _ : ι => T.H)).mkContinuous 1 fun A => by rw [one_mul]; exact HT.norm_map_le A
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ => fun i : ι => D T (β i * ζ)) ζ := differentiableAt_pi.2 fun i => by
    rcases (hβ i).eq_or_lt with h0 | h0
    · rw [← h0]; simp only [Complex.ofReal_zero, zero_mul]; exact differentiableAt_const _
    · have h2 : 0 < ((β i : ℂ) * ζ).re := by rw [Complex.re_ofReal_mul]; positivity
      exact (differentiableAt_D T h2).comp ζ (differentiableAt_id.const_mul _)
  exact (M.hasFDerivAt _).differentiableAt.comp ζ h1

theorem norm_DW_le {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖DW T β ζ‖ ≤ 1 :=
  (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_D_le T (re_mul_nonneg (hβ i) hζ))

theorem DW_comp {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) : (DW T β ζ).comp (DW T β ζ') = DW T β (ζ + ζ') := by
  rw [DW, DW, HT.map_comp]
  exact congrArg HT.map (funext fun i => by rw [D_comp T (re_mul_nonneg (hβ i) hζ) (re_mul_nonneg (hβ i) hζ'), ← mul_add])

theorem DW_ofReal (β : ι → ℝ) (t : ℝ) : DW T β t = T.heatH fun i => β i * t := by
  rw [DW, ScalingLimit.heatH]
  exact congrArg HT.map (funext fun i => by rw [← Complex.ofReal_mul, D_ofReal])

theorem DW_I (β : ι → ℝ) (τ : ℝ) : DW T β (τ * Complex.I) = evW T β τ := by
  rw [DW, evW]
  refine congrArg HT.map (funext fun i => ?_)
  have h1 : (β i : ℂ) * (τ * Complex.I) = ((β i * τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : (((β i * τ : ℝ) : ℂ) * Complex.I).re = 0 := Complex.re_ofReal_mul _ _ |>.trans (by simp)
  have h3 : (((β i * τ : ℝ) : ℂ) * Complex.I).im = β i * τ := Complex.im_ofReal_mul _ _ |>.trans (by simp)
  rw [h1, D, h2, h3, heat_zero, ContinuousLinearMap.comp_id]

theorem DN_pow (M : ℕ) : T.stepH ι ^ M = DN T (M : ℂ) := by
  have h1 : T.stepH ι = DN T (1 : ℂ) := by
    have h := DN_ofReal T (ι := ι) 1
    rw [Complex.ofReal_one] at h
    rw [h]; rfl
  induction M with
  | zero =>
    have h2 : (fun _ : ι => D T ((0 : ℕ) : ℂ)) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun _ => by
      have h := D_ofReal T 0
      rw [Complex.ofReal_zero] at h
      rw [Nat.cast_zero, h, heat_zero]
    rw [pow_zero, DN, h2, HT.map_id]; rfl
  | succ M ih =>
    have h2 : DN T ((M + 1 : ℕ) : ℂ) = (DN T (ι := ι) (M : ℂ)).comp (DN T 1) := by rw [DN_comp T (by simp) (by simp)]; push_cast; rfl
    rw [pow_succ, ih, h2, ← h1]; rfl

/-- A vector with bounded energies has a past. -/
theorem exists_pastW {β : ι → ℝ} {M : ℕ} (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ M) {Y : ℝ} {y : T.HH ι} (h : EnergiesIn (T.stepH ι) (Set.Iic Y) y) :
    ∃ g : T.HH ι, ‖g‖ ≤ Real.exp (Y * M) * ‖y‖ ∧ DW T β 1 g = y := by
  obtain ⟨f, h1, h2⟩ := Clus.energy_inv (stepH_isPositive T ι) h M
  have hβ' : ∀ i, 0 ≤ (M : ℝ) - β i := fun i => sub_nonneg.2 (hβ i).2
  refine ⟨DW T (fun i => M - β i) 1 f, ?_, ?_⟩
  · exact ((ContinuousLinearMap.le_of_opNorm_le _ (norm_DW_le T hβ' (by simp)) f).trans (le_of_eq (one_mul _))).trans h2
  · have h3 : (fun i => (D T (β i * 1)).comp (D T (((M : ℝ) - β i : ℝ) * 1))) = fun _ : ι => D T (M : ℂ) := funext fun i => by
      rw [D_comp T (re_mul_nonneg (hβ i).1 (by simp)) (re_mul_nonneg (hβ' i) (by simp))]
      congr 1; push_cast; ring
    have h4 : (DW T β 1).comp (DW T (fun i => (M : ℝ) - β i) 1) = DN T (M : ℂ) := by
      rw [DW, DW, HT.map_comp, h3]; rfl
    have h5 := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A f) h4
    exact h5.trans (by rw [← DN_pow]; exact h1)

theorem evW_norm (β : ι → ℝ) (τ : ℝ) (x : T.HH ι) : ‖evW T β τ x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun _ ψ => T.U_norm _ ψ) x

/-- **From real to imaginary times, with weights.** -/
theorem complex_tool {ν X : Type} [Fintype ν] [NormedAddCommGroup X] [NormedSpace ℂ X] (A₁ : T.HH ι →L[ℂ] X) (A₂ : T.HH ν →L[ℂ] X) {a : ℝ} (ha : 1 ≤ a) (h₁ : ∀ u, ‖A₁ u‖ ≤ a * ‖u‖) (h₂ : ∀ u, ‖A₂ u‖ ≤ a * ‖u‖)
    {β : ι → ℝ} {β' : ν → ℝ} {M : ℕ} (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ M) (hβ' : ∀ i, 0 ≤ β' i ∧ β' i ≤ M) {Y : ℝ} (hY : 0 ≤ Y) {z : T.HH ι} {x : T.HH ν}
    (hz : EnergiesIn (T.stepH ι) (Set.Iic Y) z) (hx : EnergiesIn (T.stepH ν) (Set.Iic Y) x) {Q ε : ℝ} (hzQ : ‖z‖ ≤ Q) (hxQ : ‖x‖ ≤ Q) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : ∀ t : ℝ, 0 < t → ‖A₁ (T.heatH (fun i => β i * t) z) + A₂ (T.heatH (fun i => β' i * t) x)‖ ≤ ε * Q) {τ : ℝ} (hτ : |τ| = 1) :
    ‖A₁ (evW T β τ z) + A₂ (evW T β' τ x)‖ ≤ 2 * a * Real.exp (Y * M) * ε ^ (1 / 20 : ℝ) * Q := by
  rcases ((norm_nonneg z).trans hzQ).eq_or_lt with hQ0 | hQ
  · have hz0 : z = 0 := norm_le_zero_iff.1 (hzQ.trans hQ0.symm.le)
    have hx0 : x = 0 := norm_le_zero_iff.1 (hxQ.trans hQ0.symm.le)
    rw [hz0, hx0, ← hQ0]; simp
  obtain ⟨g₁, hg₁, e₁⟩ := exists_pastW T hβ hz
  obtain ⟨g₂, hg₂, e₂⟩ := exists_pastW T hβ' hx
  have b₁ := fun i => (hβ i).1
  have b₂ := fun i => (hβ' i).1
  set E := Real.exp (Y * M) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set K := 2 * a * E * Q with hK
  have hK0 : 0 < K := by positivity
  have hKQ : Q ≤ K := by
    have h3 : 1 ≤ 2 * a * E := by nlinarith
    rw [hK]; exact le_mul_of_one_le_left hQ.le h3
  let h : ℂ → X := fun ζ => ((K⁻¹ : ℝ) : ℂ) • (A₁ (DW T β (ζ + 1) g₁) + A₂ (DW T β' (ζ + 1) g₂))
  have hn : ∀ w : X, ‖((K⁻¹ : ℝ) : ℂ) • w‖ = K⁻¹ * ‖w‖ := fun w => by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hK0.le)]
  have hd : DifferentiableOn ℂ h {ζ | -1 < ζ.re} := fun ζ hζ => by
    have h3 : 0 < (ζ + 1).re := by have : -1 < ζ.re := hζ; simp; linarith
    have h4 : DifferentiableAt ℂ (fun ζ : ℂ => DW T β (ζ + 1) g₁) ζ := ((differentiableAt_DW T b₁ h3).comp ζ (differentiableAt_id.add_const 1)).clm_apply (differentiableAt_const g₁)
    have h5 : DifferentiableAt ℂ (fun ζ : ℂ => DW T β' (ζ + 1) g₂) ζ := ((differentiableAt_DW T b₂ h3).comp ζ (differentiableAt_id.add_const 1)).clm_apply (differentiableAt_const g₂)
    exact (((A₁.differentiableAt.comp ζ h4).add (A₂.differentiableAt.comp ζ h5)).const_smul ((K⁻¹ : ℝ) : ℂ)).differentiableWithinAt
  have hb : ∀ ζ : ℂ, -1 < ζ.re → ‖h ζ‖ ≤ 1 := fun ζ hζ => by
    have h3 : 0 ≤ (ζ + 1).re := by simp; linarith
    change ‖((K⁻¹ : ℝ) : ℂ) • _‖ ≤ 1
    rw [hn, inv_mul_le_iff₀ hK0, mul_one]
    have h4 : ‖DW T β (ζ + 1) g₁‖ ≤ E * Q := ((ContinuousLinearMap.le_of_opNorm_le _ (norm_DW_le T b₁ h3) g₁).trans (le_of_eq (one_mul _))).trans (hg₁.trans (mul_le_mul_of_nonneg_left hzQ (by positivity)))
    have h5 : ‖DW T β' (ζ + 1) g₂‖ ≤ E * Q := ((ContinuousLinearMap.le_of_opNorm_le _ (norm_DW_le T b₂ h3) g₂).trans (le_of_eq (one_mul _))).trans (hg₂.trans (mul_le_mul_of_nonneg_left hxQ (by positivity)))
    calc _ ≤ a * (E * Q) + a * (E * Q) := (norm_add_le _ _).trans (add_le_add ((h₁ _).trans (mul_le_mul_of_nonneg_left h4 (by linarith))) ((h₂ _).trans (mul_le_mul_of_nonneg_left h5 (by linarith))))
      _ = K := by rw [hK]; ring
  have hr' : ∀ t : ℝ, 0 < t → ‖h t‖ ≤ ε := fun t ht => by
    have h3 : DW T β ((t : ℂ) + 1) g₁ = T.heatH (fun i => β i * t) z := by
      rw [← DW_comp T b₁ (by simpa using ht.le) (by simp), ContinuousLinearMap.comp_apply, e₁, DW_ofReal]
    have h4 : DW T β' ((t : ℂ) + 1) g₂ = T.heatH (fun i => β' i * t) x := by
      rw [← DW_comp T b₂ (by simpa using ht.le) (by simp), ContinuousLinearMap.comp_apply, e₂, DW_ofReal]
    change ‖((K⁻¹ : ℝ) : ℂ) • _‖ ≤ ε
    rw [hn, inv_mul_le_iff₀ hK0, h3, h4]
    exact (hr t ht).trans (by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left hKQ hε.le)
  have hτ0 : τ ≠ 0 := fun h => by rw [h, abs_zero] at hτ; norm_num at hτ
  have hfin := small_times h ε hε hε1 hd hb hr' τ hτ.le hτ0
  have h3 : DW T β ((τ : ℂ) * Complex.I + 1) g₁ = evW T β τ z := by
    rw [← DW_comp T b₁ (by simp) (by simp), ContinuousLinearMap.comp_apply, e₁, DW_I]
  have h4 : DW T β' ((τ : ℂ) * Complex.I + 1) g₂ = evW T β' τ x := by
    rw [← DW_comp T b₂ (by simp) (by simp), ContinuousLinearMap.comp_apply, e₂, DW_I]
  change ‖((K⁻¹ : ℝ) : ℂ) • _‖ ≤ _ at hfin
  rw [hn, inv_mul_le_iff₀ hK0, h3, h4] at hfin
  exact hfin.trans (le_of_eq (by rw [hK]; ring))

end weights

/-! ### The operators on the ultraproduct -/

section back
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]

theorem back_inner (f : S.KK ω ι) (u : T.HH ι) : ⟪Em.back ι f, u⟫_ℂ = ⟪f, Em.emb ι u⟫_ℂ := ContinuousLinearMap.adjoint_inner_left (Em.emb ι).toContinuousLinearMap u f

theorem Kheat_adj (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (t : ι → ℝ) : ContinuousLinearMap.adjoint (S.Kheat ω t) = S.Kheat ω t := by
  obtain ⟨k₀, h⟩ := row_facts T hIn
  have hB := LimB.opBdd_heat S (ι := ι) fun k i => ⌈t i * S.R k⌉₊
  unfold ScalingSequence.Kheat
  rw [Ultra.adjoint_map _ hB]
  refine Ultra.map_congr _ _ hB.adjoint hB (tendsto_const_nhds.congr' ?_)
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  have h1 := ContinuousLinearMap.isSelfAdjoint_iff'.1 ((h k hk ι).heat_pos fun i => ⌈t i * S.R k⌉₊).isSelfAdjoint
  rw [h1, sub_self, norm_zero]

theorem heatH_adj {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : ContinuousLinearMap.adjoint (T.heatH t) = T.heatH t := by
  rw [ScalingLimit.heatH, HT.adjoint_map]; exact congrArg HT.map (funext fun i => heat_adjoint T (ht i))

theorem heatH_norm {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (x : T.HH ι) : ‖T.heatH t x‖ ≤ ‖x‖ := by
  have h : ‖T.heatH t‖ ≤ 1 := (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact norm_heat_le T (ht i) ψ)
  simpa using (T.heatH t).le_of_opNorm_le h x

theorem back_heat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (f : S.KK ω ι) : Em.back ι (S.Kheat ω t f) = T.heatH t (Em.back ι f) := by
  refine ext_inner_right ℂ fun u => ?_
  have h1 : ⟪S.Kheat ω t f, Em.emb ι u⟫_ℂ = ⟪f, S.Kheat ω t (Em.emb ι u)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, Kheat_adj hIn hω]
  have h2 : ⟪T.heatH t (Em.back ι f), u⟫_ℂ = ⟪Em.back ι f, T.heatH t u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, heatH_adj ht]
  rw [back_inner, h1, h2, back_inner, Em.emb_heat ι t u ht]

theorem moveH_norm (b : ι → Plane) (x : T.HH ι) : ‖T.moveH b x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun _ ψ => T.U_norm _ ψ) x

theorem moveH_neg (b : ι → Plane) (x : T.HH ι) : T.moveH b (T.moveH (-b) x) = x := by
  have h : (T.moveH b).comp (T.moveH (-b)) = ContinuousLinearMap.id ℂ (T.HH ι) := by
    rw [ScalingLimit.moveH, ScalingLimit.moveH, HT.map_comp, ← HT.map_id]
    refine congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun ψ => ?_)
    rw [ContinuousLinearMap.comp_apply, ← T.U_add, ← T.U_zero]
    congr 2
    ext <;> simp
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) h

theorem opBdd_Kmove (S : ScalingSequence) (b : ι → Plane) : Ultra.OpBdd fun k => S.moveN k fun i : ι => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋) := ⟨1, fun k => norm_compL2_le S k _⟩

theorem Kmove_norm (hω : (ω : Filter ℕ) ≤ atTop) (b : ι → Plane) (f : S.KK ω ι) : ‖S.Kmove ω b f‖ = ‖f‖ := by
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  have hB := opBdd_Kmove (ι := ι) S b
  unfold ScalingSequence.Kmove
  rw [Ultra.map_mk _ hB x hx]
  refine tendsto_nhds_unique (Ultra.norm_mk _ (hB.apply hx)) ((Ultra.norm_mk x hx).congr fun k => ?_)
  exact (RowsAux.compL2_norm (RowsAux.mp_space S k _) (x k)).symm

theorem back_move (hω : (ω : Filter ℕ) ≤ atTop) (b : ι → Plane) (f : S.KK ω ι) : T.moveH b (Em.back ι f) = Em.back ι (S.Kmove ω b f) := by
  have key : ∀ u' : T.HH ι, ⟪T.moveH b (Em.back ι f), T.moveH b u'⟫_ℂ = ⟪Em.back ι (S.Kmove ω b f), T.moveH b u'⟫_ℂ := fun u' => by
    have h1 := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.moveH b)).1 (moveH_norm b) (Em.back ι f) u'
    have h2 := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (S.Kmove ω b)).1 (Kmove_norm hω b) f (Em.emb ι u')
    rw [back_inner, Em.emb_move]
    exact h1.trans ((back_inner Em f u').trans h2.symm)
  refine ext_inner_right ℂ fun u => ?_
  have h3 := key (T.moveH (-b) u)
  rwa [moveH_neg] at h3

end back

/-! ### Translations of product maps -/

section moves
variable {S : ScalingSequence} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem measurable_shift (R : ℕ) (hR : 0 < R) (c : ι → ℤ × ℤ) {B B' : Set (ι × Plane)} (h : ∀ x : ι × Plane, (x.1, x.2 - (((c x.1).1 : ℝ) / R, ((c x.1).2 : ℝ) / R)) ∈ B → x ∈ B') :
    Measurable[copyAlg (onRow R B'), copyAlg (onRow R B)] (shiftSpace c) := by
  have hR' : (R : ℝ) ≠ 0 := (Nat.cast_pos.2 hR).ne'
  refine Clus.measurable_copyAlg_of fun z hz => ⟨(z.1, (z.2.1 + (c z.1).1, z.2.2.1 + (c z.1).2, z.2.2.2)), ⟨hz.1, h _ ?_⟩, fun _ => rfl⟩
  have e1 : (((z.2.1 + (c z.1).1 : ℤ) : ℝ) / R - ((c z.1).1 : ℝ) / R) = (z.2.1 : ℝ) / R := by push_cast; ring
  have e2 : (((z.2.2.1 + (c z.1).2 : ℤ) : ℝ) / R - ((c z.1).2 : ℝ) / R) = (z.2.2.1 : ℝ) / R := by push_cast; ring
  simp only [Prod.mk_sub_mk]
  rw [e1, e2]
  exact hz.2

/-- The covariance of the readings under lattice translations. -/
theorem moveN_read {k : ℕ} (hR : 0 < S.R k) {β : ι → κ} {B B' : Set (ι × Plane)} (h : S.IsReading k β B (S.readN k β B)) (h' : S.IsReading k β B' (S.readN k β B')) (c : κ → ℤ × ℤ)
    (hB : ∀ x : ι × Plane, (x.1, x.2 - (((c (β x.1)).1 : ℝ) / S.R k, ((c (β x.1)).2 : ℝ) / S.R k)) ∈ B → x ∈ B') :
    (S.moveN k c).comp (S.readN k β B) = (S.readN k β B').comp ((S.moveN k (c ∘ β)).comp (S.EB k B)) := by
  refine Clus.eq_of_bdd fun f M hM => ?_
  obtain ⟨g, g1, ⟨C, g2⟩, g3⟩ := Clus.bdd_rep (onRow (S.R k) B) f hM
  have h1 : S.readN k β B (S.EB k B f) =ᵐ[S.lawN κ k] fun σ => g fun i => σ (β i) := h.2 g g1.measurable ⟨C, g2⟩ _ g3
  have h2 : S.readN k β B f = S.readN k β B (S.EB k B f) := congrArg (fun A : S.L2 ι k →L[ℂ] S.L2 κ k => A f) h.1.symm
  have m1 := RowsAux.mp_space S k c
  have m2 := RowsAux.mp_space S k (c ∘ β)
  have h3 : S.moveN k c (S.readN k β B f) =ᵐ[S.lawN κ k] fun σ => g fun i => shiftSpace c σ (β i) := by
    rw [h2]
    exact (RowsAux.compL2_ae m1 _).trans (m1.quasiMeasurePreserving.ae_eq_comp h1)
  have h4 : S.moveN k (c ∘ β) (S.EB k B f) =ᵐ[S.lawN ι k] fun σ => g (shiftSpace (c ∘ β) σ) :=
    (RowsAux.compL2_ae m2 _).trans (m2.quasiMeasurePreserving.ae_eq_comp g3)
  have h5 := h'.2 (fun σ => g (shiftSpace (c ∘ β) σ)) (g1.measurable.comp (measurable_shift (S.R k) hR (c ∘ β) hB)) ⟨C, fun σ => g2 _⟩ _ h4
  exact Lp.ext (h3.trans h5.symm)

/-- **The covariance of the product maps** on the ultraproduct. -/
theorem K_move_read {T : ScalingLimit S} {ω : Ultrafilter ℕ} (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D ρ : ℝ) (B : Set (ι × Plane))
    (b : κ → Plane), d₀ ≤ D → Covered p B → SeparatedBy β D B → C * (p * (2 * ⌈D / 3⌉₊ + 1) ^ 2) * Real.exp (-(T.m / 18 * D)) ≤ 1 / 2 → (∀ i, ‖b i‖ ≤ ρ) → ρ + 1 ≤ D / 3 →
      ∀ f : S.KK ω ι, S.Kmove ω b (S.Kread ω β B f) = S.Kread ω β (nbhd (D / 3) B) (S.Kmove ω (b ∘ β) (S.KE ω B f)) := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := prop_products T hIn (T.m / 2) (half_pos hm) (half_lt_self hm)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (T.R_tendsto.eventually_ge_atTop 1)
  refine ⟨C, 3 * d₀, hC, by linarith, fun ι κ _ _ β p D ρ B b hD hB hs hp hb hρ f => ?_⟩
  have hD0 : 0 < D := by linarith
  set p' : ℕ := p * (2 * ⌈D / 3⌉₊ + 1) ^ 2 with hp'
  have hp'c : (p' : ℝ) = p * (2 * ⌈D / 3⌉₊ + 1) ^ 2 := by rw [hp']; push_cast; ring
  have hpp : (p : ℝ) ≤ p' := by
    rw [hp'c]
    refine le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ?_)
    have : (0 : ℝ) ≤ ⌈D / 3⌉₊ := Nat.cast_nonneg _
    linarith
  have hcov' : Covered p' (nbhd (D / 3) B) := Clus.Covered.nbhd' hB (Nat.le_ceil _)
  have h1 : C * p * Real.exp (-(T.m / 2 * (D / 3))) ≤ 1 / 2 := by
    refine le_trans ?_ hp
    rw [← hp'c]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hpp hC.le) (Real.exp_le_exp.2 (by nlinarith [mul_pos hm hD0])) (Real.exp_pos _).le (by positivity)
  have h2 : C * p' * Real.exp (-(T.m / 2 * (D / 3 / 3))) ≤ 1 / 2 := by
    rw [hp'c, show T.m / 2 * (D / 3 / 3) = T.m / 18 * D by ring]; exact hp
  have hB' : ∀ k ≥ k₀, _ := fun k hk => h k hk ι κ β p D B (by linarith) hB hs h1
  have hN' : ∀ k ≥ k₀, _ := fun k hk => h k hk ι κ β p' (D / 3) (nbhd (D / 3) B) (by linarith) hcov' (separated_nbhd hs) h2
  have bJ : Ultra.OpBdd fun k => S.readN k β B := opBdd_of_large (C := 2) (k₀ := k₀) fun k hk => (hB' k hk).2.1
  have bN : Ultra.OpBdd fun k => S.readN k β (nbhd (D / 3) B) := opBdd_of_large (C := 2) (k₀ := k₀) fun k hk => (hN' k hk).2.1
  have bE := LimB.opBdd_EB S (ι := ι) B
  have bM := opBdd_Kmove (ι := κ) S b
  have bM' := opBdd_Kmove (ι := ι) S (b ∘ β)
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  unfold ScalingSequence.Kread ScalingSequence.KE ScalingSequence.Kmove
  rw [Ultra.map_mk _ bJ x hx, Ultra.map_mk _ bM _ (bJ.apply hx), Ultra.map_mk _ bE x hx, Ultra.map_mk _ bM' _ (bE.apply hx), Ultra.map_mk _ bN _ (bM'.apply (bE.apply hx))]
  refine mk_eq_of_ev (bM.apply (bJ.apply hx)) (bN.apply (bM'.apply (bE.apply hx))) ?_
  filter_upwards [hω (eventually_ge_atTop (max k₀ k₁))] with k hk
  have hk0 := (le_max_left _ _).trans hk
  have hR1 : 1 ≤ S.R k := hk₁ k ((le_max_right _ _).trans hk)
  have hR : (1 : ℝ) ≤ S.R k := by exact_mod_cast hR1
  have hfl : ∀ a : ℝ, |(⌊a * S.R k⌋ : ℝ) / S.R k| ≤ |a| + 1 := fun a => by
    have h3 := Int.floor_le (a * S.R k)
    have h4 := Int.lt_floor_add_one (a * S.R k)
    have h5 : |(⌊a * S.R k⌋ : ℝ) / S.R k - a| ≤ 1 := by
      have h6 : (⌊a * S.R k⌋ : ℝ) / S.R k - a = ((⌊a * S.R k⌋ : ℝ) - a * S.R k) / S.R k := by field_simp
      rw [h6, abs_div, abs_of_pos (show (0 : ℝ) < S.R k by linarith), div_le_one (by linarith), abs_le]
      constructor <;> linarith
    have h7 := abs_sub_abs_le_abs_sub ((⌊a * S.R k⌋ : ℝ) / S.R k) a
    linarith
  have h3 := moveN_read hR1 (hB' k hk0).1 (hN' k hk0).1 (fun i => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋)) fun x hx => ⟨_, hx, ?_⟩
  · exact congrArg (fun A : S.L2 ι k →L[ℂ] S.L2 κ k => A (x k)) h3
  · simp only
    rw [dist_eq_norm, sub_sub_cancel]
    have h4 := norm_prod_le_iff.1 (hb (β x.1))
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact (hfl _).trans (by have := h4.1; rw [Real.norm_eq_abs] at this; linarith)
    · exact (hfl _).trans (by have := h4.2; rw [Real.norm_eq_abs] at this; linarith)

/-- Translations move the regions. -/
theorem K_move_KE {ω : Ultrafilter ℕ} (T : ScalingLimit S) (hω : (ω : Filter ℕ) ≤ atTop) (b : ι → Plane) (ρ : ℝ) (hb : ∀ i, ‖b i‖ ≤ ρ) (A : Set (ι × Plane)) (f : S.KK ω ι) :
    S.KE ω (nbhd (ρ + 1) A) (S.Kmove ω b (S.KE ω A f)) = S.Kmove ω b (S.KE ω A f) := by
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (T.R_tendsto.eventually_ge_atTop 1)
  have bE := LimB.opBdd_EB S (ι := ι) A
  have bE' := LimB.opBdd_EB S (ι := ι) (nbhd (ρ + 1) A)
  have bM := opBdd_Kmove (ι := ι) S b
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  unfold ScalingSequence.KE ScalingSequence.Kmove
  rw [Ultra.map_mk _ bE x hx, Ultra.map_mk _ bM _ (bE.apply hx), Ultra.map_mk _ bE' _ (bM.apply (bE.apply hx))]
  refine mk_eq_of_ev (bE'.apply (bM.apply (bE.apply hx))) (bM.apply (bE.apply hx)) ?_
  filter_upwards [hω (eventually_ge_atTop k₁)] with k hk
  have hR1 : 1 ≤ S.R k := hk₁ k hk
  have hR : (1 : ℝ) ≤ S.R k := by exact_mod_cast hR1
  have hfl : ∀ a : ℝ, |(⌊a * S.R k⌋ : ℝ) / S.R k| ≤ |a| + 1 := fun a => by
    have h3 := Int.floor_le (a * S.R k)
    have h4 := Int.lt_floor_add_one (a * S.R k)
    have h5 : |(⌊a * S.R k⌋ : ℝ) / S.R k - a| ≤ 1 := by
      have h6 : (⌊a * S.R k⌋ : ℝ) / S.R k - a = ((⌊a * S.R k⌋ : ℝ) - a * S.R k) / S.R k := by field_simp
      rw [h6, abs_div, abs_of_pos (show (0 : ℝ) < S.R k by linarith), div_le_one (by linarith), abs_le]
      constructor <;> linarith
    have h7 := abs_sub_abs_le_abs_sub ((⌊a * S.R k⌋ : ℝ) / S.R k) a
    linarith
  set c : ι → ℤ × ℤ := fun i => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋) with hc
  have h1 := congrArg (fun P : S.L2 ι k →L[ℂ] S.L2 ι k => P (x k)) (RowsAux.moveN_EB (S := S) hR1 c A)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [h1]
  have hsub : {y : ι × Plane | (y.1, y.2 - (((c y.1).1 : ℝ) / S.R k, ((c y.1).2 : ℝ) / S.R k)) ∈ A} ⊆ nbhd (ρ + 1) A := ?_
  · exact congrArg (fun P : S.L2 ι k →L[ℂ] S.L2 ι k => P (S.moveN k c (x k))) (EB_comp_of_subset S k _ _ hsub).2
  refine fun y hy => ⟨_, hy, ?_⟩
  rw [dist_eq_norm, sub_sub_cancel]
  have h4 := norm_prod_le_iff.1 (hb y.1)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact (hfl _).trans (by have := h4.1; rw [Real.norm_eq_abs] at this; linarith)
  · exact (hfl _).trans (by have := h4.2; rw [Real.norm_eq_abs] at this; linarith)

/-- The tails of a moved vector. -/
theorem tl_move {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) (hω : (ω : Filter ℕ) ≤ atTop) (b : ι → Plane) (ρ : ℝ) (hb : ∀ i, ‖b i‖ ≤ ρ) (A : Set (ι × Plane)) (x : T.HH ι) :
    tl Em (nbhd (ρ + 1) A) (T.moveH b x) ≤ tl Em A x := by
  unfold tl
  rw [Em.emb_move]
  set f := Em.emb ι x with hf
  have e : S.Kmove ω b f - S.KE ω (nbhd (ρ + 1) A) (S.Kmove ω b f) = S.Kmove ω b (f - S.KE ω A f) - S.KE ω (nbhd (ρ + 1) A) (S.Kmove ω b (f - S.KE ω A f)) := by
    rw [map_sub (S.Kmove ω b), map_sub (S.KE ω (nbhd (ρ + 1) A)), K_move_KE T hω b ρ hb A f]; abel
  rw [e]
  exact (norm_sub_KE_le S _ _).trans (le_of_eq (Kmove_norm hω b _))

end moves

end StepsOne
end IsingCompleteness
