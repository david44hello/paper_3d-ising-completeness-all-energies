-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinTotals
public import IsingCompleteness.Slow.FinalKinTower
public import IsingCompleteness.Slow.FinalKinVirial

/-!
# The kinetic energy of the factors on the image of a tower

`kin_state`: on a state the kinetic energy of the factors is at most the kinetic energy of the clusters plus a multiple of the weight of the clusters that join factors.
`kin_curve`: on the image of a tower this weight is small, so the kinetic energy of the factors is bounded by the function `qF` of the virial estimate.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

namespace Kin

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

theorem kin_nonneg {m Y r : ℝ} (hm : 0 < m) {n : ℕ} {l : Fin n → Pt} (hl : Adm m Y l) : 0 ≤ Z.kin r l :=
  Finset.sum_nonneg fun a _ => mul_nonneg (wt_nonneg Z r l a) (Finset.sum_nonneg fun D _ => mul_nonneg (Finset.sum_nonneg fun c _ => (hl.pos hm c).le) (sq_nonneg _))

/-- The pointwise inequality for the symbols. -/
theorem momF_le {m Y r : ℝ} (hm : 0 < m) (hY : 0 < Y) (hr : 0 < r) {φ : ∀ k, (Fin k → Vec3) → ℝ} {k₀ : ℕ} (hφ : ∀ k, 1 ≤ k → ∀ κ : Fin k → Vec3, (∀ j, 0 ≤ (κ j).2.2) → φ k κ ≤ kinF κ) (J : Idx) (w : J.W) (n : ℕ) (o : Fin n → J.ι w) (l : Fin n → Pt)
    (hl : Adm m Y l) : momF φ k₀ J w n o l ≤ Z.kin r l + 32 * Y * mixL Z m Y r J w n o l := by
  have h0 : 0 ≤ 32 * Y * mixL Z m Y r J w n o l := mul_nonneg (by positivity) (mixG_nonneg o l)
  unfold momF
  split_ifs with hk
  · refine (hφ _ hk.1 _ fun j => ?_).trans ?_
    · have hj : kap (Fintype.equivFin (J.ι w) ∘ o) l j = _ := sum_toV (Finset.univ.filter fun c => (Fintype.equivFin (J.ι w) ∘ o) c = j) l
      rw [hj]
      change (0 : ℝ) ≤ ∑ c with (Fintype.equivFin (J.ι w) ∘ o) c = j, (l c).1
      exact Finset.sum_nonneg fun c _ => (hl.pos hm c).le
    · rw [kinF_kap]
      refine (kinO_le_kin (Z := Z) hm hr hl _).trans ?_
      rw [mixG_inj (Fintype.equivFin (J.ι w)).injective]
      exact le_rfl
  · exact add_nonneg (kin_nonneg hm hl) h0

/-- `e^{-M^{1/20}}` is smaller than `1 / M`. -/
theorem ev_exp_inv : ∀ᶠ M : ℝ in atTop, Real.exp (-(M ^ (1 / 20 : ℝ))) ≤ 1 / M := by
  filter_upwards [Virial.ev_exp 1 1 one_pos (show (0 : ℝ) < 1 / 20 by norm_num), eventually_gt_atTop 0] with M h1 h2
  rw [Real.rpow_one, one_mul, one_mul] at h1
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le h2 h1

/-- **The kinetic energy of the factors on a state.** -/
theorem kin_state (hm : P.m = T.m) (h : CutFits Z P c C) (k₀ : ℕ) (hK : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (hhK : ∀ k, ∀ κ ∈ goods k T.m P.Y, hat (hK k) κ = (kinF κ : ℂ)) :
    ∃ D Λ : ℝ, 0 ≤ D ∧ 1 ≤ Λ ∧ ∀ M ≥ Λ, ∀ (J : Idx) (B : Reg J) (x : T.Fam J), IsCell M B → IsState Em 1 M (P.Y / 2) 4 B x →
      qf (famOp T J k₀ hK) x ≤ qf (𝒞.op M B (Virial.dg J fun _ l => Z.kin M l)) x + 32 * P.Y * qf (𝒞.op M B (dl J (mixL Z P.m P.Y M J))) x + D * M ^ (-(P.δ / 4)) := by
  have hF := h.farH
  have hδ := P.δ_pos
  have hδ1 := delta_le_one P
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hs : P.ε₀ ≤ c := by linarith [P.ε₀_small, h.sep, P.ε₀_pos, h.c_pos]
  -- the functions
  have h1 : ∀ k, ∃ (h' : 𝓢(Fin k → Vec3, ℂ)) (φ : (Fin k → Vec3) → ℝ), 1 ≤ k → ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ κ, hat h' κ = (φ κ : ℂ)) ∧ (∀ κ ∈ goods k T.m P.Y, φ κ = kinF κ) ∧
      ∀ κ : Fin k → Vec3, (∀ j, 0 ≤ (κ j).2.2) → φ κ ≤ kinF κ := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨h', φ, h2⟩ := exists_kinS T.m_pos P.Y k hk
      exact ⟨h', φ, fun _ => h2⟩
    · exact ⟨hK k, fun _ => 0, fun h => absurd h hk⟩
  choose h' φ hφ using h1
  obtain ⟨K₁, hK₁⟩ := exists_momF_LF (m := P.m) (Y := P.Y) P.m_pos P.Y_large (φ := φ) (k₀ := k₀) fun k hk _ => ⟨(hφ k hk).1, (hφ k hk).2.1⟩
  obtain ⟨K₂, hK₂⟩ := exists_mix_LF hF
  obtain ⟨K₃, -, hK₃⟩ := Virial.exists_weights_RF hF
  have n1 : ∀ N, 0 ≤ K₁ N := (hK₁ Idx.one c 1).nn
  have n2 : ∀ N, 0 ≤ K₂ N := (hK₂ Idx.one 1 1 one_pos le_rfl).nn
  have n3 : ∀ N, 0 ≤ K₃ N := (hK₃ 1 1 one_pos le_rfl).1.nn
  let K : ℕ → ℝ := fun N => K₁ N + K₂ N + K₃ N
  have m1 : ∀ N, K₁ N ≤ K N := fun N => by simp only [K]; linarith [n2 N, n3 N]
  have m2 : ∀ N, K₂ N ≤ K N := fun N => by simp only [K]; linarith [n1 N, n3 N]
  have m3 : ∀ N, K₃ N ≤ K N := fun N => by simp only [K]; linarith [n1 N, n2 N]
  obtain ⟨Dt, Lt, hDt, hLt, htot⟩ := exists_totals 𝒞 (φ := φ) (h := h') (k₀ := k₀) (fun k hk _ => (hφ k hk).2.2.1) hs fun J L => hK₁ J c L
  obtain ⟨Dm, Lm, hDm, hLm, hmono⟩ := exists_mono 𝒞 K hs 1 one_pos
  obtain ⟨Ll, hLl, hlin⟩ := exists_linear 𝒞 K hs
  obtain ⟨Le, hLe⟩ := eventually_atTop.1 ev_exp_inv
  have hH := hBound_nonneg k₀ hK
  have hH' := hBound_nonneg k₀ h'
  let A : ℝ := 1 + |32 * P.Y| * 1
  have hA : 0 ≤ A := by positivity
  refine ⟨52 * hBound k₀ hK + 52 * hBound k₀ h' + Dt + Dm * (1 + A), Lt + Lm + Ll + |Le|, by positivity, by linarith [abs_nonneg Le], fun M hM J B x hB hx => ?_⟩
  have b0 := abs_nonneg Le
  have b1 : Lt ≤ M := by linarith
  have b2 : Lm ≤ M := by linarith
  have b3 : Ll ≤ M := by linarith
  have b4 : Le ≤ M := by linarith [le_abs_self Le]
  have hM1 : 1 ≤ M := hLt.trans b1
  have hM0 : 0 < M := by linarith
  have hinv : 0 < 1 / M := by positivity
  have hinv1 : 1 / M ≤ 1 := (div_le_one hM0).2 hM1
  -- a regular vector near the state
  obtain ⟨w', hw1, hw2⟩ := near_regular (P := P) hx (by linarith)
  have hw3 : ‖x - w'‖ ≤ 4 * (1 / M) := hw1.trans (mul_le_mul_of_nonneg_left (hLe M b4) (by norm_num))
  have hxn : ‖x‖ ≤ 4 := hx.norm
  have hwn : ‖w'‖ ≤ 9 := by
    have := norm_sub_norm_le w' x
    rw [norm_sub_rev] at this
    linarith
  have q1 : ∀ g : ∀ k, 𝓢(Fin k → Vec3, ℂ), ‖famOp T J k₀ g‖ * (‖x‖ + ‖w'‖) * ‖x - w'‖ ≤ 52 * hBound k₀ g * (1 / M) := fun g => by
    have := hBound_nonneg k₀ g
    calc _ ≤ hBound k₀ g * (4 + 9) * (4 * (1 / M)) := by gcongr; exact norm_famOp_le J k₀ g
      _ = _ := by ring
  have e1 := (abs_le.1 ((qf_diff (famOp T J k₀ hK) x w').trans (q1 hK))).2
  have e2 := (abs_le.1 ((qf_diff (famOp T J k₀ h') x w').trans (q1 h'))).1
  have e3 : qf (famOp T J k₀ hK) w' = qf (famOp T J k₀ h') w' := qf_famOp_congr (Y := P.Y) (fun k hk _ κ hκ => by rw [hhK k κ hκ, (hφ k hk).2.2.1, (hφ k hk).2.2.2.1 κ hκ]) hw2
  have e4 := (abs_le.1 (htot M b1 J B x hB hx)).1
  -- the inequality of the symbols
  have f1 : LF P.m P.Y K c M 1 (momF φ k₀ J) := (hK₁ J c M).mono m1 le_rfl hM0.le le_rfl
  have f2 : LF P.m P.Y K c M 1 (mixL Z P.m P.Y M J) := (hK₂ J M M hM0 le_rfl).mono m2 le_rfl hM0.le le_rfl
  have f3 : LF P.m P.Y K c M 1 (I := J) (fun _ n _ l => Z.kin M l) := (LF.of_RF (hK₃ M M hM0 le_rfl).2 J).mono m3 le_rfl hM0.le le_rfl
  have f4 := f2.smul (32 * P.Y)
  have e5 := hmono M b2 J B x 1 A _ _ f1 (f3.add f4) (fun w n o l hl _ => momF_le P.m_pos hY0 hM0 (fun k hk => (hφ k hk).2.2.2.2) J w n o l hl) hB hx
  rw [(hlin M b3 J B x 1 _ _ _ f3 f4 hB).1, (hlin M b3 J B x 1 1 _ _ f2 f2 hB).2 (32 * P.Y)] at e5
  -- the small terms
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = M ^ (-(P.δ / 4)) := ⟨_, rfl⟩
  have z1 : 1 / M ≤ τ := by
    rw [hτ, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have z2 : M ^ (-(P.δ / 2)) ≤ τ := by
    rw [hτ]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have w1 : 52 * hBound k₀ hK * (1 / M) ≤ 52 * hBound k₀ hK * τ := by gcongr
  have w2 : 52 * hBound k₀ h' * (1 / M) ≤ 52 * hBound k₀ h' * τ := by gcongr
  have w3 : Dt / M ≤ Dt * τ := by
    calc Dt / M = Dt * (1 / M) := by ring
      _ ≤ _ := by gcongr
  have w4 : Dm * (1 + A) * M ^ (-(P.δ / 2)) ≤ Dm * (1 + A) * τ := by gcongr
  have w5 : (52 * hBound k₀ hK + 52 * hBound k₀ h' + Dt + Dm * (1 + A)) * τ = 52 * hBound k₀ hK * τ + 52 * hBound k₀ h' * τ + Dt * τ + Dm * (1 + A) * τ := by ring
  have e6 : qf (𝒞.op M B (Virial.dg J fun _ l => Z.kin M l)) x = qf (𝒞.op M B (dl J fun _ n _ l => Z.kin M l)) x := rfl
  rw [← hτ, w5, e6]
  linarith

/-- The tower above the threshold `2^k L` as a tower of the virial estimate with the base `2^k L`. -/
theorem towerK_eq {L : ℝ} (hL : 1 ≤ L) (C₃ : ℝ) (k : ℕ) (t : ℝ) :
    towerK 𝒞 Z C₃ L k t = Virial.tw 𝒞 Z C₃ (2 ^ k * L) (2 ^ 0 * (2 ^ k * L)) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) := by
  rw [pow_zero, one_mul]
  unfold towerK Virial.tw
  rw [Virial.scalesM_self, ← scalesAt_upper hL]
  rfl

/-- For one factor the weight of the clusters that join factors vanishes. -/
theorem exists_mixQ_one : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (r : ℝ) (B : Reg Idx.one) (v : T.Fam Idx.one), IsCell L B → mixQ 𝒞 Z L r B v = 0 := by
  obtain ⟨L₀, h⟩ := op_zero 𝒞 fun _ => 0
  refine ⟨L₀, fun L hL r B v hB => ?_⟩
  have h1 : dl Idx.one (mixL Z P.m P.Y r Idx.one) = fun (_ : Idx.one.W) (_ : Idx.one.W) _ _ _ _ => 0 := by
    funext a b n o t l
    by_contra h0
    obtain ⟨h2, h3⟩ := diag_ne h0
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h2
    obtain rfl := eq_of_heq h4
    refine h0 ?_
    unfold dl
    rw [diag_self _ a o h3]
    haveI : Subsingleton (Idx.one.ι a) := inferInstanceAs (Subsingleton Unit)
    unfold mixL
    rw [mixG_const o l, Complex.ofReal_zero]
  unfold mixQ
  rw [h1, h L hL Idx.one Idx.one B hB]
  simp [qf]

/-- The comparison for one tower `R` and one vector `v` near a vector `u''`. The estimates for `R` are the hypotheses. -/
theorem kin_image (k₀ : ℕ) (hK : ∀ k, 𝓢(Fin k → Vec3, ℂ)) {M Ds Dt Dn Dn' D₁ eps : ℝ} (hM1 : 1 ≤ M) (hDn : 0 ≤ Dn) (hDn' : 0 ≤ Dn') (hD₁ : 0 ≤ D₁) (heps : eps ≤ 1 / M) (R : Tower T Idx.one)
    (hstate : ∀ x : T.Fam R.J, IsCell M R.reg → IsState Em 1 M (P.Y / 2) 4 R.reg x →
      qf (famOp T R.J k₀ hK) x ≤ qf (𝒞.op M R.reg (Virial.dg R.J fun _ l => Z.kin M l)) x + 32 * P.Y * qf (𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))) x + Ds * M ^ (-(P.δ / 4)))
    (n1 : IsCell M R.reg → ‖𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))‖ ≤ Dn * 1) (n2 : IsCell M R.reg → ‖𝒞.op M R.reg (Virial.dg R.J fun _ l => Z.kin M l)‖ ≤ Dn' * 1)
    (hTn : ‖R.map‖ ≤ 2) (hreg : Virial.Ball (Real.exp (M ^ (1 / 100 : ℝ))) R.reg) {v u'' : T.Fam Idx.one} (hvn : ‖v‖ ≤ 1) (hu''n : ‖u''‖ ≤ 2) (hnear : ‖v - u''‖ ≤ eps)
    (hxex : ∃ x : T.Fam R.J, IsState Em 1 M (P.Y / 2) 4 R.reg x ∧ ‖R.map v - x‖ ≤ 2 * eps + 4 * D₁ / M ^ 3) (hmix : mixT 𝒞 Z M R u'' ≤ 3 * Dt * M ^ (-(P.δ / 4))) :
    qf (famOp T R.J k₀ hK) (R.map v) ≤ qf (𝒞.op M R.reg (Virial.dg R.J fun _ l => Z.kin M l)) (R.map v) +
      (6 * hBound k₀ hK * (2 + 4 * D₁) + Ds + 6 * Dn' * (2 + 4 * D₁) + 32 * P.Y * (3 * Dt + 8 * Dn * (4 + 4 * D₁))) * M ^ (-(P.δ / 4)) := by
  have hδ := P.δ_pos
  have hδ1 := delta_le_one P
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hM0 : 0 < M := by linarith
  have hH := hBound_nonneg k₀ hK
  obtain ⟨x, hx, hxd'⟩ := hxex
  have hRv : ∀ z : T.Fam Idx.one, ‖R.map z‖ ≤ 2 * ‖z‖ := fun z => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
  have hcell : IsCell M R.reg := hreg.isCell (Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg hM0.le (1 / 100 : ℝ)]))
  have hxn : ‖x‖ ≤ 4 := hx.norm
  have hwn : ‖R.map v‖ ≤ 2 := (hRv v).trans (by linarith)
  have hun : ‖R.map u''‖ ≤ 4 := (hRv u'').trans (by linarith)
  -- the distances
  have hinv : 0 < 1 / M := by positivity
  have d1 : ‖R.map v - x‖ ≤ (2 + 4 * D₁) * (1 / M) := by
    refine hxd'.trans ?_
    have h1 : 4 * D₁ / M ^ 3 ≤ 4 * D₁ * (1 / M) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hM0 (le_self_pow₀ hM1 (by norm_num))) (by positivity)
    linarith
  have d2 : ‖R.map u'' - x‖ ≤ (4 + 4 * D₁) * (1 / M) := by
    have h1 : R.map u'' - x = -(R.map (v - u'')) + (R.map v - x) := by rw [map_sub]; abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have h2 := (hRv (v - u'')).trans (mul_le_mul_of_nonneg_left (hnear.trans heps) zero_le_two)
    linarith
  -- the comparisons
  have e1 := hstate x hcell hx
  have e2 := (abs_le.1 (qf_diff (famOp T R.J k₀ hK) (R.map v) x)).2
  have e2' : ‖famOp T R.J k₀ hK‖ * (‖R.map v‖ + ‖x‖) * ‖R.map v - x‖ ≤ 6 * hBound k₀ hK * (2 + 4 * D₁) * (1 / M) := by
    calc _ ≤ hBound k₀ hK * (2 + 4) * ((2 + 4 * D₁) * (1 / M)) := by gcongr; exact norm_famOp_le _ k₀ hK
      _ = _ := by ring
  have e3 := (abs_le.1 (qf_diff (𝒞.op M R.reg (Virial.dg R.J fun _ l => Z.kin M l)) (R.map v) x)).1
  have e3' : ‖𝒞.op M R.reg (Virial.dg R.J fun _ l => Z.kin M l)‖ * (‖R.map v‖ + ‖x‖) * ‖R.map v - x‖ ≤ 6 * Dn' * (2 + 4 * D₁) * (1 / M) := by
    have h1 := n2 hcell
    calc _ ≤ (Dn' * 1) * (2 + 4) * ((2 + 4 * D₁) * (1 / M)) := by gcongr
      _ = _ := by ring
  have e4 := (abs_le.1 (qf_diff (𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))) (R.map u'') x)).1
  have e4' : ‖𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))‖ * (‖R.map u''‖ + ‖x‖) * ‖R.map u'' - x‖ ≤ 8 * Dn * (4 + 4 * D₁) * (1 / M) := by
    have h1 := n1 hcell
    calc _ ≤ (Dn * 1) * (4 + 4) * ((4 + 4 * D₁) * (1 / M)) := by gcongr
      _ = _ := by ring
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = M ^ (-(P.δ / 4)) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact Real.rpow_nonneg hM0.le _
  have z1 : 1 / M ≤ τ := by
    rw [hτ, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have e5 : qf (𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))) (R.map u'') ≤ 3 * Dt * τ := by
    rw [hτ]; exact hmix
  have e6 : 32 * P.Y * qf (𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))) x ≤ 32 * P.Y * (3 * Dt * τ + 8 * Dn * (4 + 4 * D₁) * τ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 8 * Dn * (4 + 4 * D₁) * (1 / M) ≤ 8 * Dn * (4 + 4 * D₁) * τ := by gcongr
    linarith
  have w1 : 6 * hBound k₀ hK * (2 + 4 * D₁) * (1 / M) ≤ 6 * hBound k₀ hK * (2 + 4 * D₁) * τ := by gcongr
  have w2 : 6 * Dn' * (2 + 4 * D₁) * (1 / M) ≤ 6 * Dn' * (2 + 4 * D₁) * τ := by gcongr
  rw [← hτ] at e1 ⊢
  have w3 : (6 * hBound k₀ hK * (2 + 4 * D₁) + Ds + 6 * Dn' * (2 + 4 * D₁) + 32 * P.Y * (3 * Dt + 8 * Dn * (4 + 4 * D₁))) * τ =
      6 * hBound k₀ hK * (2 + 4 * D₁) * τ + Ds * τ + 6 * Dn' * (2 + 4 * D₁) * τ + 32 * P.Y * (3 * Dt * τ + 8 * Dn * (4 + 4 * D₁) * τ) := by ring
  rw [w3]
  linarith

/-- **The kinetic energy of the factors on the image of a tower.** -/
theorem kin_curve (hm : P.m = T.m) (h : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) (k₀ : ℕ) (hK : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (hhK : ∀ k, ∀ κ ∈ goods k T.m P.Y, hat (hK k) κ = (kinF κ : ℂ)) :
    ∃ D Λ : ℝ, 0 ≤ D ∧ 1 ≤ Λ ∧ ∀ L ≥ 1, ∀ k : ℕ, Λ ≤ 2 ^ k * L → ∀ u : T.Fam Idx.one, Late Em P u → ∀ᶠ t in atTop, ∀ s ∈ Set.Icc 0 t,
      qf (famOp T _ k₀ hK) (curveK 𝒞 Z C₃ L k t u s) ≤ Virial.qF 𝒞 Z C₃ (2 ^ k * L) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) u s + D * (2 ^ k * L) ^ (-(P.δ / 4)) := by
  have hF := h.farH
  have hδ := P.δ_pos
  have hδ1 := delta_le_one P
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hs : P.ε₀ ≤ c := by linarith [P.ε₀_small, h.sep, P.ε₀_pos, h.c_pos]
  obtain ⟨Ds, L₁, hDs, hL₁, hstate⟩ := kin_state 𝒞 hm h k₀ hK hhK
  obtain ⟨Dt, L₂, hDt, hL₂, hmix⟩ := mix_tower 𝒞 h hC₃
  obtain ⟨r, hr, D₁, L₃, hD₁, hL₃, hcut⟩ := Virial.exists_cutConst 𝒞 h C₃ hC₃
  obtain ⟨L₄, hL₄, hfac⟩ := Virial.ev_all (Virial.ev_facts C₃ D₁ P.δ_pos hr)
  obtain ⟨L₅, hone⟩ := exists_mixQ_one (Z := Z) 𝒞
  obtain ⟨K₂, hK₂⟩ := exists_mix_LF hF
  obtain ⟨K₃, -, hK₃⟩ := Virial.exists_weights_RF hF
  obtain ⟨Dn, L₆, hDn, hL₆, hnorm⟩ := exists_norm 𝒞 K₂ hs
  obtain ⟨Dn', L₇, hDn', hL₇, hnorm'⟩ := Virial.exists_op_norm 𝒞 K₃ hs
  have hH := hBound_nonneg k₀ hK
  refine ⟨6 * hBound k₀ hK * (2 + 4 * D₁) + Ds + 6 * Dn' * (2 + 4 * D₁) + 32 * P.Y * (3 * Dt + 8 * Dn * (4 + 4 * D₁)), L₁ + L₂ + L₃ + L₄ + |L₅| + L₆ + L₇, by positivity, by linarith [abs_nonneg L₅], fun L hL k hk u hu => ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 ^ k * L := ⟨_, rfl⟩
  rw [← hMdef] at hk ⊢
  have b0 := abs_nonneg L₅
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have b5 : L₅ ≤ M := by linarith [le_abs_self L₅]
  obtain ⟨hu1, c', hc', t₁, hlate⟩ := hu
  have hsmall : ∀ᶠ t : ℝ in atTop, Real.exp (-(t ^ (P.δ / 5))) ≤ 1 / M :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (show 0 < P.δ / 5 by positivity))).eventually (ge_mem_nhds (by positivity))
  filter_upwards [Virial.ev_large (L := M) (δ := P.δ) (ε := 1) (c₅ := 1) (c'' := c') (ℓ := 1) (M + 1) 0 hM1 hδ one_pos one_pos hc' one_pos, hsmall, eventually_ge_atTop t₁] with t hlarge heps ht₁ s hsI
  have ht1 := hlarge.one
  have ht0 : 0 < t := by linarith
  -- the tower
  have hcut0 : Virial.CutConst 𝒞 Z C₃ D₁ r M := hcut.mono (by linarith)
  have hfac0 : ∀ x ≥ M, Virial.ScaleFacts C₃ D₁ P.δ r x := fun x hx => hfac x (by linarith)
  have hLam : nextScale M (4 * t ^ (1 + P.δ)) ≤ 2 ^ (⌈t⌉₊ + 1) * (2 ^ 0 * M) := by
    have h1 : (⌈t⌉₊ : ℝ) ≤ 2 ^ ⌈t⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈t⌉₊)).le
    have h2 : (2 : ℝ) ^ (⌈t⌉₊ + 1) = 2 ^ ⌈t⌉₊ * 2 := pow_succ _ _
    have h3 := Nat.le_ceil t
    have h4 : (0 : ℝ) < 2 ^ ⌈t⌉₊ := by positivity
    have h5 : (2 : ℝ) ^ (⌈t⌉₊ + 1) ≤ 2 ^ (⌈t⌉₊ + 1) * (2 ^ 0 * M) := le_mul_of_one_le_right (by positivity) (by simpa using hM1)
    linarith [hlarge.lamt]
  have hball := ballReg_ball (4 * t ^ (1 + P.δ))
  have hTf := Virial.tower_facts (Em := Em) 𝒞 hD₁ hcut0 hM1 hfac0 le_rfl 0 (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) Idx.one (ballReg (4 * t ^ (1 + P.δ))) hLam hball
  have hTn := (tw_norm 𝒞 hcut0 hM1 hfac0 le_rfl 0 (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) Idx.one (ballReg (4 * t ^ (1 + P.δ))) hLam hball).1
  have hTm := hmix M (by linarith) 0 (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) Idx.one (ballReg (4 * t ^ (1 + P.δ))) hLam hball
  -- the state
  have hx1 : M < nextScale M (4 * t ^ (1 + P.δ)) := by linarith [hlarge.lamR]
  have hlogx := (hfac0 _ hx1.le).log
  obtain ⟨u'', hst'', hnear⟩ := hlate t ht₁ s hsI.1 (by linarith [hsI.2])
  have hsub : ∀ w, ballReg (2 * t ^ (1 + P.δ)) w ⊆ ballReg (4 * t ^ (1 + P.δ)) w := fun w z hz => by
    have h1 : dist z.2 0 ≤ 2 * t ^ (1 + P.δ) := hz
    have h2 : 0 ≤ t ^ (1 + P.δ) := by positivity
    change dist z.2 0 ≤ 4 * t ^ (1 + P.δ)
    linarith
  have hNS := Virial.nearS_of (X := 4 * t ^ (1 + P.δ)) hc' hM1 (Virial.Gf_ge_one hlogx) (Virial.Gf_le_two hlogx) hst'' hsub hlarge.rate hnear
  have hTS := hNS.ts 0 (by simpa using hx1)
  have hTm' := hTm u'' hTS
  have hdeps : 0 ≤ Real.exp (-(t ^ (P.δ / 5))) := (Real.exp_pos _).le
  have hxex : ∃ x : T.Fam (Virial.tw 𝒞 Z C₃ M (2 ^ 0 * M) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ)))).J,
      IsState Em 1 (2 ^ 0 * M) (P.Y / 2) 4 (Virial.tw 𝒞 Z C₃ M (2 ^ 0 * M) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ)))).reg x ∧
        ‖(Virial.tw 𝒞 Z C₃ M (2 ^ 0 * M) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ)))).map (T.evolF Idx.one s u) - x‖ ≤ 2 * Real.exp (-(t ^ (P.δ / 5))) + 4 * D₁ / (2 ^ 0 * M) ^ 3 := by
    obtain ⟨x, -, hx, -, hxd, -, -⟩ := hTf.pair (T.evolF Idx.one s u) (T.evolF Idx.one s u) u'' u'' _ ‖u'' - T.evolF Idx.one 1 u''‖ hdeps (norm_nonneg _) hTS hTS hnear hnear le_rfl
    exact ⟨x, hx, hxd.trans (Virial.Ed_le hD₁ (by simpa using hM0) hdeps (Virial.Gf_le_two hlogx))⟩
  have hreg := hTf.ball
  -- the names of the statement
  have hR : towerK 𝒞 Z C₃ L k t = Virial.tw 𝒞 Z C₃ M (2 ^ 0 * M) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) := by rw [hMdef]; exact towerK_eq 𝒞 hL C₃ k t
  have hqF : Virial.qF 𝒞 Z C₃ M (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) u s = qf (𝒞.op M (towerK 𝒞 Z C₃ L k t).reg (Virial.dg (towerK 𝒞 Z C₃ L k t).J fun _ l => Z.kin M l)) (curveK 𝒞 Z C₃ L k t u s) := by
    rw [hMdef]; exact qF_upper 𝒞 hL C₃ k t u s
  rw [hqF]
  rw [← hR] at hTn hTm' hreg hxex
  rw [pow_zero, one_mul] at hTm' hreg hxex
  -- the weight of the clusters that join factors
  have hres : max M (nextScale M (4 * t ^ (1 + P.δ))) ≤ resS M (nextScale M (4 * t ^ (1 + P.δ))) := max_le_resS hM1
  have hresM : M ≤ resS M (nextScale M (4 * t ^ (1 + P.δ))) := (le_max_left _ _).trans hres
  have hcell1 : IsCell (resS M (nextScale M (4 * t ^ (1 + P.δ)))) (ballReg (4 * t ^ (1 + P.δ))) :=
    (Virial.ball_next hM1 ((le_max_right _ _).trans hres) hball).isCell (Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg (hM0.le.trans hresM) (1 / 100 : ℝ)]))
  have hmix' : mixT 𝒞 Z M (towerK 𝒞 Z C₃ L k t) u'' ≤ 3 * Dt * M ^ (-(P.δ / 4)) := by
    rw [hone _ (b5.trans hresM) _ _ _ hcell1, zero_add] at hTm'
    refine hTm'.trans ?_
    have h1 : 0 ≤ max M (nextScale M (4 * t ^ (1 + P.δ))) ^ (-(P.δ / 4)) := Real.rpow_nonneg (hM0.le.trans (le_max_left _ _)) _
    have h2 := mul_nonneg hDt h1
    linarith
  exact kin_image 𝒞 k₀ hK hM1 hDn hDn' hD₁ heps (towerK 𝒞 Z C₃ L k t) (fun x => hstate M (by linarith) _ _ x) (fun hc => hnorm M (by linarith) _ _ 1 _ (hK₂ _ M M hM0 le_rfl) hc) (fun hc => hnorm' M (by linarith) _ _ 1 _ (hK₃ M M hM0 le_rfl).2 hc)
    hTn hreg (by rw [evolF_norm]; exact hu1) hst''.norm hnear hxex hmix'

end

end Kin

end IsingCompleteness.Fin6
