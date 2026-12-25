-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialPoint

/-!
# One cluster in every factor

The proof of `opGrid_one_point`.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### One name -/

/-- The terms of the operator with one cell for every factor. `W` is a vector that lives on the cells. -/
lemma term_bound (hω : (ω : Filter ℕ) ≤ atTop) {𝒯 : Cutting} {ι : Type} [Fintype ι] {c : ι → 𝒯.Z} {n : ℕ} (q : Names 𝒯 (ι := ι) (oneCell c) n) (hq : Function.Bijective q.fac) {A : Set (ι × Plane)} (hA : ∀ x ∈ A, x.2 ∈ 𝒯.D (c x.1))
    (L : ℝ) (G : (Fin n → Pt) → ℂ) {y W : T.HH ι} {e₁ g ε ε' : ℝ} (hy : T.Occupied y) (hg : 0 ≤ g) (h1 : ‖T.quant (fun j => 𝒯.z (c (Equiv.ofBijective q.fac hq j))) L G (rix T (Equiv.ofBijective q.fac hq) y) - rix T (Equiv.ofBijective q.fac hq) W‖ ≤ e₁)
    (h2 : ∀ x, ‖T.quant (fun j => 𝒯.z (c (Equiv.ofBijective q.fac hq j))) L G x‖ ≤ g * ‖x‖) (h3 : ‖Em.emb ι y - S.KE ω A (Em.emb ι y)‖ ≤ ε) (h4 : ‖Em.emb ι W - S.KE ω A (Em.emb ι W)‖ ≤ ε') :
    ‖Em.readH q.fac q.cell (T.quant q.base L G (Em.part q.fac q.cell y)) - W‖ ≤ e₁ + g * ε + ε' := by
  set e := Equiv.ofBijective q.fac hq with he
  have hb : q.base = fun j => 𝒯.z (c (e j)) := funext fun j => congrArg 𝒯.z (mem_oneCell.1 (q.2.2 j))
  have hef : q.fac = ⇑e := rfl
  set Ac := Clus.imgReg e (ownCells q.cell) with hAc
  have hsub : A ⊆ Ac := fun x hx => by
    refine ⟨e.symm x.1, e.apply_symm_apply _, ?_⟩
    change x.2 ∈ 𝒯.D (q.1 (e.symm x.1)).2
    rw [mem_oneCell.1 (q.2.2 (e.symm x.1))]
    have h5 : (q.1 (e.symm x.1)).1 = x.1 := e.apply_symm_apply x.1
    rw [h5]; exact hA x hx
  have h3' := (LimB.norm_sub_KE_mono S hsub (Em.emb ι y)).trans h3
  have h4' := (LimB.norm_sub_KE_mono S hsub (Em.emb ι W)).trans h4
  have e1 : Em.part q.fac q.cell y = rix T e (T.occ (Em.back ι (S.KE ω Ac (Em.emb ι y)))) := by rw [hef]; exact part_equiv Em hω e q.cell y
  have e2 : ∀ X, Em.readH q.fac q.cell X = Em.back ι (S.KE ω Ac (Em.emb ι ((rix T e).symm X))) := fun X => by rw [hef]; exact readH_equiv Em hω e q.cell X
  have hbk : ∀ x : T.HH ι, ‖Em.back ι (S.KE ω Ac (Em.emb ι x)) - x‖ ≤ ‖Em.emb ι x - S.KE ω Ac (Em.emb ι x)‖ := fun x => by
    have : Em.back ι (S.KE ω Ac (Em.emb ι x)) - x = -Em.back ι (Em.emb ι x - S.KE ω Ac (Em.emb ι x)) := by rw [map_sub, back_emb]; abel
    rw [this, norm_neg]; exact norm_back_le Em _
  have hp : ‖Em.part q.fac q.cell y - rix T e y‖ ≤ ε := by
    rw [e1, ← map_sub, LinearIsometryEquiv.norm_map]
    have : T.occ (Em.back ι (S.KE ω Ac (Em.emb ι y))) - y = T.occ (Em.back ι (S.KE ω Ac (Em.emb ι y)) - y) := by rw [map_sub, hy]
    rw [this]
    exact (norm_occ_le _).trans ((hbk y).trans h3')
  set X := T.quant q.base L G (Em.part q.fac q.cell y) with hX
  have hXb : ‖X - rix T e W‖ ≤ e₁ + g * ε := by
    rw [← hb] at h1 h2
    have : X - rix T e W = (T.quant q.base L G (rix T e y) - rix T e W) + T.quant q.base L G (Em.part q.fac q.cell y - rix T e y) := by rw [map_sub]; abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add h1 ((h2 _).trans (mul_le_mul_of_nonneg_left hp hg)))
  have e3 : Em.readH q.fac q.cell X - W = Em.back ι (S.KE ω Ac (Em.emb ι ((rix T e).symm (X - rix T e W)))) + (Em.back ι (S.KE ω Ac (Em.emb ι W)) - W) := by
    rw [e2, map_sub ((rix T e).symm), LinearIsometryEquiv.symm_apply_apply, map_sub, map_sub, map_sub]; abel
  rw [e3]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((hbk W).trans h4'))
  refine (norm_back_le Em _).trans ((LimB.norm_KE_apply_le S _ _).trans ?_)
  rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]; exact hXb

/-! ### Moments of Schwartz functions, and the ordered products -/

lemma schwartz_moment {ι : Type} [Fintype ι] (h : 𝓢(ι → Mv, ℂ)) (M : ℕ) : Integrable fun a : ι → Mv => (1 + ‖a‖) ^ M * ‖h a‖ := by
  have h1 : Integrable fun a : ι → Mv => ‖a‖ ^ M * ‖h a‖ := h.integrable_pow_mul volume M
  have h2 : Integrable fun a : ι → Mv => ‖h a‖ := h.integrable.norm
  refine ((h2.add h1).const_mul (2 ^ M)).mono' (((continuous_const.add continuous_norm).pow M).mul h.continuous.norm).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  have ha := norm_nonneg a
  rw [Real.norm_of_nonneg (by positivity)]
  have h4 : (1 + ‖a‖) ^ M ≤ 2 ^ M * (1 + ‖a‖ ^ M) := by
    rcases le_total ‖a‖ 1 with h | h
    · calc (1 + ‖a‖) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha M])
    · calc (1 + ‖a‖) ^ M ≤ (2 * ‖a‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ M * ‖a‖ ^ M := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + ‖a‖) ^ M * ‖h a‖ ≤ 2 ^ M * (1 + ‖a‖ ^ M) * ‖h a‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = _ := by simp only [Pi.add_apply]; ring

lemma smallMotion_norm {ι : Type} [Fintype ι] (L : ℝ) (a : ι → Mv) (x : T.HH ι) : ‖T.smallMotion L a x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun i => small1_norm L (a i)) x

lemma small1_continuous (L : ℝ) (v : T.H) : Continuous fun a : Mv => small1 T L a v := by
  have h1 : ∀ a : Mv, small1 T L a = T.mot ((fun x => x + a.1) ∘ boostMap 0 (a.2.1 / L) ∘ boostMap 1 (a.2.2 / L)) := fun a => by
    rw [T.mot_comp (.trans _) ((Poin.boost _ _).comp (.boost _ _)), T.mot_comp (.boost _ _) (.boost _ _), T.mot_trans, T.mot_boost, T.mot_boost]; rfl
  simp only [h1]
  refine T.mot_continuous (fun a : Mv => (fun x => x + a.1) ∘ boostMap 0 (a.2.1 / L) ∘ boostMap 1 (a.2.2 / L)) (fun a => (Poin.trans _).comp ((Poin.boost _ _).comp (.boost _ _))) (fun x => ?_) v
  simp only [Function.comp_apply, boostMap, if_pos, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
  fun_prop

lemma smallMotion_integrable {ι : Type} [Fintype ι] (L : ℝ) {h : (ι → Mv) → ℂ} (hh : Integrable h) (x : T.HH ι) : Integrable fun a : ι → Mv => h a • T.smallMotion L a x := by
  have hc : Continuous fun a : ι → Mv => T.smallMotion L a x :=
    HT.continuous_map_apply (fun i (a : ι → Mv) => small1 T L (a i)) 1 (fun i a => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [small1_norm, one_mul]) (fun i v => (small1_continuous L v).comp (continuous_apply i)) x
  exact hh.smul_bdd ‖x‖ hc.aestronglyMeasurable (Eventually.of_forall fun a => (smallMotion_norm L a x).le)

/-! ### The operators for the cutting with one cell for every factor -/

/-- The scale for `one_core`. -/
lemma core_scale {K₀ s c₂ δ : ℝ} (hs : 0 < s) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ L₀ : ℝ, ∀ L ≥ L₀, 1 ≤ L ∧ (3 + K₀) * L ^ (1 / 2 : ℝ) ≤ s * L ∧ Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(1 / 2) : ℝ) ∧
    L ^ (-(1 : ℝ)) ≤ L ^ (-(1 / 2) : ℝ) ∧ ((K₀ + 3) * L ^ (1 / 2 : ℝ) + (2 * L ^ δ) ^ 2) / L ≤ (K₀ + 7) * L ^ (-(1 / 2) : ℝ) ∧ K₀ * L ^ (1 / 2 : ℝ) ≤ L := by
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1, rpow_small (3 + K₀) hs (by norm_num : (1 / 2 : ℝ) < 1), asy_neg 0 (1 / 2) hc₂ (by norm_num : (0 : ℝ) < 1 / 20), rpow_small K₀ one_pos (by norm_num : (1 / 2 : ℝ) < 1)] with L a1 a2 a3 a4
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_zero, one_mul] at a3
  rw [Real.rpow_one] at a2 a4
  rw [one_mul] at a4
  refine ⟨a1, a2, a3, Real.rpow_le_rpow_of_exponent_le a1 (by norm_num), ?_, a4⟩
  have e1 : (2 * L ^ δ) ^ 2 ≤ 4 * L ^ (1 / 2 : ℝ) := by
    have : (L ^ δ) ^ 2 = L ^ (δ * 2) := by rw [Real.rpow_mul hL0.le, Real.rpow_two]
    rw [mul_pow, this]
    have : L ^ (δ * 2) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le a1 (by linarith)
    linarith
  have e2 : L ^ (1 / 2 : ℝ) / L = L ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_iff hL0.ne', ← Real.rpow_add_one hL0.ne']; norm_num
  calc ((K₀ + 3) * L ^ (1 / 2 : ℝ) + (2 * L ^ δ) ^ 2) / L ≤ ((K₀ + 3) * L ^ (1 / 2 : ℝ) + 4 * L ^ (1 / 2 : ℝ)) / L := by gcongr
    _ = (K₀ + 7) * (L ^ (1 / 2 : ℝ) / L) := by ring
    _ = _ := by rw [e2]

set_option maxHeartbeats 1600000 in
-- the constants of all the pieces
/-- **The operators of the two symbols** on the state after the cutoff of the energy: the symbol `f` gives the mean of the translations, and the symbol one gives the state itself. `K₀` is the constant of the cells. -/
theorem one_core (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) (ι : Type) [Fintype ι] (hι : Fintype.card ι ≤ P.n₀) (h : 𝓢(ι → Mv, ℂ)) : ∀ c > 0, ∃ C L₀ : ℝ, 0 < C ∧ ∀ L ≥ L₀,
    ∀ (𝒯 : Cutting) (c' : ι → 𝒯.Z) (z : ι → Plane) (q : ℝ) (v₁ : T.HH ι) (Ψ : ∀ n : ℕ, (Fin n → ι) → (Fin n → ι) → (Fin n → Pt) → ℂ) (Φ : ∀ n : ℕ, (Fin n → ι) → (Fin n → ι) → (Fin n → Pt) → ℂ),
      (∀ i x, dist x (z i) ≤ 5 * L ^ (1 / 2 : ℝ) → x ∈ 𝒯.D (c' i)) → (∀ i, dist (𝒯.z (c' i)) (z i) ≤ cellK ι * L ^ (1 / 2 : ℝ)) → (∀ i, dist (z i) 0 ≤ L ^ (1 + P.δ)) → 0 ≤ q → ‖v₁‖ ≤ q → T.Occupied v₁ →
      ‖Em.emb ι v₁ - S.KE ω (balls z fun _ => 2 * L ^ (1 / 2 : ℝ)) (Em.emb ι v₁)‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) →
      (∀ n o t l, ¬(o = t ∧ Function.Surjective o) → Ψ n o t l = 0) → (∀ n o t l, ¬(o = t ∧ Function.Surjective o) → Φ n o t l = 0) →
      (∀ (o : Fin (Fintype.card ι) ≃ ι) l, Room P.m P.Y (1 / 6) l → Ψ _ o o l = ∫ a, h a * Complex.exp (Complex.I * ((∑ i, ((l (o.symm i)).1 * (a i).1.2.2 - (l (o.symm i)).2.1 0 * (a i).1.1 - (l (o.symm i)).2.1 1 * (a i).1.2.1 +
        (l (o.symm i)).1 * ((l (o.symm i)).2.2 0 * (a i).2.1 + (l (o.symm i)).2.2 1 * (a i).2.2) / L) : ℝ) : ℂ))) →
      (∀ (o : Fin (Fintype.card ι) → ι) l, Function.Surjective o → Φ _ o o l = 1) →
        ‖entry Em 𝒟 𝒯 L (oneCell c') (oneCell c') Φ (T.ecut 𝒟.φ ι v₁) - T.ecut 𝒟.φ ι v₁‖ ≤ C * (q * L ^ (-(1 / 2) : ℝ)) ∧
        ‖entry Em 𝒟 𝒯 L (oneCell c') (oneCell c') Ψ (T.ecut 𝒟.φ ι v₁) - ∫ a, h a • UN T (fun i => shp (𝒯.z (c' i)) L (a i)) (T.ecut 𝒟.φ ι v₁)‖ ≤ C * (q * L ^ (-(1 / 2) : ℝ)) ∧
        ‖(∫ a, h a • T.smallMotion L a (T.ecut 𝒟.φ ι v₁)) - ∫ a, h a • UN T (fun i => shp (𝒯.z (c' i)) L (a i)) (T.ecut 𝒟.φ ι v₁)‖ ≤ C * (q * L ^ (-(1 / 2) : ℝ)) := by
  intro c hc
  have hδ1 : P.δ ≤ 1 / 1000 := by
    have h1 := P.δ_small
    have h2 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
    have h3 : (1 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [P.δ_pos]
  obtain ⟨s, hs, hcut⟩ := cut_one Em hIn hω hm 𝒟
  obtain ⟨Cn, hCn, hname⟩ := name_diff Em hIn hω
  obtain ⟨Cs, hCs, hsmall⟩ := small_diffN Em hIn hω
  obtain ⟨C₂, c₂, L₃, hC₂, hc₂, hsm⟩ := smooth_state Em hIn hω 𝒟 c hc
  obtain ⟨C₃, L₄, hC₃, hcut'⟩ := hcut c₂ hc₂
  obtain ⟨M, C₄, L₅, hC₄, hloc⟩ := mean_loc Em hIn hω (21 / 20 * P.Y) P.n₀ P.δ_pos hδ1 c₂ hc₂
  set K₀ := cellK ι with hK₀
  have hK := cellK_pos ι
  obtain ⟨L₆, h6⟩ := core_scale (K₀ := K₀) hs hc₂ P.δ_pos hδ1
  -- the moments
  set F := cutB 𝒟 (Fintype.card ι) with hF
  have hFs := cutB_smooth 𝒟 (Fintype.card ι)
  have hFc := cutB_compact 𝒟 (Fintype.card ι)
  have hhi : Integrable h := h.integrable
  set H₀ := ∫ a, ‖h a‖ with hH₀
  set H₂ := ∫ a : ι → Mv, (1 + ‖a‖) ^ 2 * ‖h a‖ with hH₂
  set H₄ := ∫ a : ι → Mv, (1 + ‖a‖) ^ 4 * ‖h a‖ with hH₄
  set HM := ∫ a : ι → Mv, (1 + ‖a‖) ^ M * ‖h a‖ with hHM
  set G₀ := ∫ a', ‖hatF F a'‖ with hG₀
  set G₂ := ∫ a' : Fin (Fintype.card ι) → Mv, (1 + ‖a'‖) ^ 2 * ‖hatF F a'‖ with hG₂
  have pH₀ : 0 ≤ H₀ := integral_nonneg fun _ => norm_nonneg _
  have pH₂ : 0 ≤ H₂ := integral_nonneg fun _ => by positivity
  have pH₄ : 0 ≤ H₄ := integral_nonneg fun _ => by positivity
  have pHM : 0 ≤ HM := integral_nonneg fun _ => by positivity
  have pG₀ : 0 ≤ G₀ := integral_nonneg fun _ => norm_nonneg _
  have pG₂ : 0 ≤ G₂ := integral_nonneg fun _ => by positivity
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  set k₁ := n * Cn * (4 * G₂ * H₂ * (C₂ * (K₀ + 7)) + 2 * G₀ * H₀ * C₂) + H₀ * (C₃ * C₂) with hk₁
  set k₂ := k₁ + H₀ * G₀ * C₂ + C₄ * (H₀ + HM) * C₂ with hk₂
  set k₃ := C₃ * C₂ + G₀ * C₂ + C₂ with hk₃
  set k₅ := n * Cs * (C₂ * (K₀ + 7) * H₄ + C₂ * H₀) with hk₅
  have pk₁ : 0 ≤ k₁ := by positivity
  have pk₂ : 0 ≤ k₂ := by positivity
  have pk₃ : 0 ≤ k₃ := by positivity
  have pk₅ : 0 ≤ k₅ := by positivity
  refine ⟨k₂ + k₃ + k₅ + 1, max L₃ (max L₄ (max L₅ L₆)), by positivity, fun L hL 𝒯 c' z q v₁ Ψ Φ hD hbase hz hq hv₁ hocc₁ hloc₁ hΨ hΦ hΨf hΦ1 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL3, hL4, hL5, hL6⟩ := hL
  obtain ⟨hL1, b1, b2, b3, b4, b5⟩ := h6 L hL6
  have hL0 : 0 < L := by linarith
  set w := L ^ (-(1 / 2) : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hL0 _
  set r := L ^ (1 / 2 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hL1 (by norm_num)
  set y := T.ecut 𝒟.φ ι v₁ with hy
  let z' : ι → Plane := fun i => 𝒯.z (c' i)
  set R := (K₀ + 3) * r with hR
  set ε := C₂ * q * Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) with hε
  set Q := q * w with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hC₂q : 0 ≤ C₂ * q := by positivity
  obtain ⟨hSm, hyloc, hyen⟩ := hsm L hL3 ι z z' R q v₁ hι hq hv₁ hloc₁ fun i => by
    have := hbase i
    rw [dist_comm] at this
    rw [hR]; change 3 * r + dist (z i) (𝒯.z (c' i)) ≤ _; linarith
  have hyn : ‖y‖ ≤ C₂ * q := hSm.norm_le
  have hyocc : T.Occupied y := by change T.occ y = y; rw [hy, ← ecut_occ, hocc₁]
  have hε1 : ε ≤ C₂ * Q := by rw [hε, hQ, ← mul_assoc]; exact mul_le_mul_of_nonneg_left b2 hC₂q
  have hε0 : 0 ≤ ε := by positivity
  -- the points
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hδL : 1 ≤ L ^ P.δ := Real.one_le_rpow hL1 P.δ_pos.le
  have hϱ : 1 ≤ 2 * L ^ P.δ := by linarith
  have hz' : ∀ i, ‖z' i‖ ≤ 2 * L ^ P.δ * L := fun i => by
    have e1 : L ^ (1 + P.δ) = L ^ P.δ * L := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    have e2 := hz i
    rw [e1] at e2
    calc ‖z' i‖ = dist (𝒯.z (c' i)) 0 := (dist_zero_right _).symm
      _ ≤ dist (𝒯.z (c' i)) (z i) + dist (z i) 0 := dist_triangle _ _ _
      _ ≤ K₀ * r + L ^ P.δ * L := add_le_add (hbase i) e2
      _ ≤ L + L ^ P.δ * L := by linarith
      _ ≤ L ^ P.δ * L + L ^ P.δ * L := by nlinarith
      _ = _ := by ring
  -- the regions
  have hA3 : ∀ x ∈ balls z fun _ => 3 * r, x.2 ∈ 𝒯.D (c' x.1) := fun x hx => hD x.1 x.2 (le_trans (show dist x.2 (z x.1) ≤ 3 * r from hx) (by linarith))
  have hA5 : ∀ x ∈ balls z fun _ => 5 * r, x.2 ∈ 𝒯.D (c' x.1) := fun x hx => hD x.1 x.2 hx
  have hsub35 : (balls z fun _ => 3 * r) ⊆ balls z fun _ => 5 * r := fun x hx => le_trans (show dist x.2 (z x.1) ≤ 3 * r from hx) (show 3 * r ≤ 5 * r by linarith)
  have hyloc5 : ‖Em.emb ι y - S.KE ω (balls z fun _ => 5 * r) (Em.emb ι y)‖ ≤ ε := (LimB.norm_sub_KE_mono S hsub35 _).trans hyloc
  -- the quantized cutoffs
  have hone : ∀ e : Fin (Fintype.card ι) ≃ ι, ‖T.quant (fun j => z' (e j)) L F (rix T e y) - rix T e y‖ ≤ C₃ * C₂ * Q := fun e => by
    have h7 := hcut' L hL4 (Fintype.card ι) ι e z' (C₂ * q) y hι hC₂q hyn hyocc hyen ((LimB.norm_sub_KE_mono S (fun x hx => ?_) _).trans hyloc)
    · refine h7.trans ?_
      calc C₃ * (C₂ * q * L ^ (-(1 : ℝ))) ≤ C₃ * (C₂ * q * w) := by gcongr
        _ = _ := by rw [hQ]; ring
    · have h8 := hbase x.1
      rw [dist_comm] at h8
      have h9 : dist x.2 (z x.1) ≤ 3 * r := hx
      change dist x.2 (𝒯.z (c' x.1)) ≤ s * L
      exact (dist_triangle _ (z x.1) _).trans (le_trans (by linarith) b1)
  have hFq : ∀ e : Fin (Fintype.card ι) ≃ ι, ∀ x, ‖T.quant (fun j => z' (e j)) L F x‖ ≤ G₀ * ‖x‖ := fun e x => quant_norm_int _ L (hatF_integrable hFs hFc) x
  set W := ∫ a, h a • UN T (fun i => shp (z' i) L (a i)) y with hW
  have hWloc := hloc L hL5 ι z z' h (C₂ * q) y hι hhi h.continuous (schwartz_moment h M) hz' hC₂q hyn hyocc hyen hyloc
  refine ⟨?_, ?_, ?_⟩
  · -- the symbol one
    have h7 : ∀ q₀ : Names 𝒯 (ι := ι) (oneCell c') (Fintype.card ι), Function.Bijective q₀.fac →
        ‖Em.readH q₀.fac q₀.cell (T.quant q₀.base L (𝒟.blk L q₀.base (Φ _ q₀.fac q₀.fac)) (Em.part q₀.fac q₀.cell y)) - y‖ ≤ k₃ * Q := fun q₀ hq₀ => by
      have e1 : 𝒟.blk L q₀.base (Φ _ q₀.fac q₀.fac) = F := funext fun l => by rw [blk_eq, hΦ1 _ _ hq₀.2, mul_one]
      rw [e1]
      refine (term_bound Em hω q₀ hq₀ hA5 L F hyocc pG₀ (hone _) (hFq _) hyloc5 hyloc5).trans ?_
      calc C₃ * C₂ * Q + G₀ * ε + ε ≤ C₃ * C₂ * Q + G₀ * (C₂ * Q) + C₂ * Q := by gcongr
        _ = _ := by rw [hk₃]; ring
    refine (entry_near Em 𝒟 L hι hΦ y y h7).trans (mul_le_mul_of_nonneg_right (by linarith) hQ0)
  · -- the symbol `f`
    have h7 : ∀ q₀ : Names 𝒯 (ι := ι) (oneCell c') (Fintype.card ι), Function.Bijective q₀.fac →
        ‖Em.readH q₀.fac q₀.cell (T.quant q₀.base L (𝒟.blk L q₀.base (Ψ _ q₀.fac q₀.fac)) (Em.part q₀.fac q₀.cell y)) - W‖ ≤ k₂ * Q := fun q₀ hq₀ => by
      set e := Equiv.ofBijective q₀.fac hq₀ with he
      have hb : q₀.base = fun j => z' (e j) := funext fun j => congrArg 𝒯.z (mem_oneCell.1 (q₀.2.2 j))
      have e1 : 𝒟.blk L q₀.base (Ψ _ q₀.fac q₀.fac) = symG F h (sig e z' L) := by
        rw [hb]; exact blk_point 𝒟 hL0 e z' (hΨf e)
      rw [e1]
      have hσ := sig_continuous e z' L
      have h8 := hname (Fin (Fintype.card ι)) ι F h hFs hFc hhi h.continuous (schwartz_moment h 2) e z' R (C₂ * q) ε (2 * L ^ P.δ) (C₃ * C₂ * Q) y hSm hR1 hϱ L hL1 hz' (hone e)
      have h9 : ∀ x, ‖T.quant (fun j => z' (e j)) L (symG F h (sig e z' L)) x‖ ≤ H₀ * G₀ * ‖x‖ := fun x =>
        (quant_norm_int _ L (hatF_symG_integrable hFs hFc hhi h.continuous hσ) x).trans (mul_le_mul_of_nonneg_right (hatF_symG_norm hFs hFc hhi h.continuous hσ) (norm_nonneg _))
      refine (term_bound Em hω q₀ hq₀ hA5 L _ hyocc (mul_nonneg pH₀ pG₀) h8 h9 hyloc5 hWloc).trans ?_
      have i1 : C₂ * q * ((R + (2 * L ^ P.δ) ^ 2) / L) ≤ C₂ * (K₀ + 7) * Q := by
        calc _ ≤ C₂ * q * ((K₀ + 7) * w) := mul_le_mul_of_nonneg_left b4 hC₂q
          _ = _ := by rw [hQ]; ring
      calc n * Cn * (4 * G₂ * H₂ * (C₂ * q * ((R + (2 * L ^ P.δ) ^ 2) / L)) + 2 * G₀ * H₀ * ε) + H₀ * (C₃ * C₂ * Q) + H₀ * G₀ * ε + C₄ * (H₀ + HM) * (C₂ * q * w)
          ≤ n * Cn * (4 * G₂ * H₂ * (C₂ * (K₀ + 7) * Q) + 2 * G₀ * H₀ * (C₂ * Q)) + H₀ * (C₃ * C₂ * Q) + H₀ * G₀ * (C₂ * Q) + C₄ * (H₀ + HM) * (C₂ * q * w) := by gcongr
        _ = k₂ * Q := by rw [hk₂, hk₁, hQ]; ring
    refine (entry_near Em 𝒟 L hι hΨ y W h7).trans (mul_le_mul_of_nonneg_right (by linarith) hQ0)
  · -- the ordered products
    have hBc : Continuous fun a : ι → Mv => UN T (fun i => shp (z' i) L (a i)) y := UN_continuous (continuous_pi fun i => (shp_continuous _ L).comp (continuous_apply i)) y
    have j3 : Integrable fun a : ι → Mv => h a • UN T (fun i => shp (z' i) L (a i)) y := hhi.smul_bdd ‖y‖ hBc.aestronglyMeasurable (Eventually.of_forall fun a => (UN_norm _ y).le)
    rw [hW, ← integral_sub (smallMotion_integrable L hhi y) j3]
    have j4 : Integrable fun a : ι → Mv => n * Cs * (C₂ * (K₀ + 7) * Q) * ((1 + ‖a‖) ^ 4 * ‖h a‖) + n * Cs * (C₂ * Q) * ‖h a‖ := ((schwartz_moment h 4).const_mul _).add (hhi.norm.const_mul _)
    refine (norm_integral_le_of_norm_le j4 (Eventually.of_forall fun a => ?_)).trans ?_
    · rw [← smul_sub, norm_smul]
      have h7 := hsmall ι z' R (C₂ * q) ε (2 * L ^ P.δ) y hSm hR1 hϱ L hL1 hz' a
      have i1 : C₂ * q * ((1 + ‖a‖) ^ 4 * (R + (2 * L ^ P.δ) ^ 2) / L) ≤ C₂ * (K₀ + 7) * Q * (1 + ‖a‖) ^ 4 := by
        calc _ = C₂ * q * (1 + ‖a‖) ^ 4 * ((R + (2 * L ^ P.δ) ^ 2) / L) := by ring
          _ ≤ C₂ * q * (1 + ‖a‖) ^ 4 * ((K₀ + 7) * w) := mul_le_mul_of_nonneg_left b4 (by positivity)
          _ = _ := by rw [hQ]; ring
      calc ‖h a‖ * _ ≤ ‖h a‖ * (n * (Cs * (C₂ * q * ((1 + ‖a‖) ^ 4 * (R + (2 * L ^ P.δ) ^ 2) / L) + ε))) := mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
        _ ≤ ‖h a‖ * (n * (Cs * (C₂ * (K₀ + 7) * Q * (1 + ‖a‖) ^ 4 + C₂ * Q))) := by gcongr
        _ = _ := by ring
    · rw [integral_add ((schwartz_moment h 4).const_mul _) (hhi.norm.const_mul _), integral_const_mul, integral_const_mul]
      calc _ = k₅ * Q := by rw [hk₅]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hQ0

end

end IsingCompleteness.Spc
