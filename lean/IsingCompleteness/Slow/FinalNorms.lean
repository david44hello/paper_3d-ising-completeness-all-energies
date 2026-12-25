-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTower
public import IsingCompleteness.Slow.FinalZero
public import IsingCompleteness.Slow.FinalRegular

/-!
# Step 1: norms, regular vectors and the evolution in time for the towers above a threshold

`late_start` gives the states with which a tower begins, for all late times at once. `step_curve_proof` is the statement `StepCurve`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-! ### The first scale of a tower is small compared with the time -/

/-- `4 t^{1+δ}` is much smaller than `exp ((t^g / 2)^{1/100})`. -/
theorem ev_radius (δ : ℝ) {g : ℝ} (hg : 0 < g) : ∀ᶠ t : ℝ in atTop, 4 * t ^ (1 + δ) ≤ Real.exp ((t ^ g / 2) ^ (1 / 100 : ℝ)) := by
  have h1 : Tendsto (fun t : ℝ => (t ^ g / 2) ^ (1 / 100 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp ((tendsto_rpow_atTop hg).atTop_div_const two_pos)
  -- `t^{1+δ}` is a power of `x = (t^g / 2)^{1/100}` up to a constant
  let s : ℝ := 100 * (1 + δ) / g
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos).comp h1
  filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * 2 ^ ((1 + δ) / g)) by positivity)), eventually_gt_atTop 0] with t ht ht0
  simp only [Function.comp_apply] at ht
  have h3 : ((t ^ g / 2) ^ (1 / 100 : ℝ)) ^ s = t ^ (1 + δ) / 2 ^ ((1 + δ) / g) := by
    have h4 : (1 / 100 : ℝ) * s = (1 + δ) / g := by simp only [s]; field_simp
    rw [← Real.rpow_mul (by positivity), h4, Real.div_rpow (by positivity) two_pos.le, ← Real.rpow_mul ht0.le, mul_div_cancel₀ _ hg.ne']
  rw [h3, neg_mul, one_mul, Real.exp_neg, ← div_eq_mul_inv, div_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at ht
  have h5 : 0 < (2 : ℝ) ^ ((1 + δ) / g) := by positivity
  have h6 : t ^ (1 + δ) * 4 * 2 ^ ((1 + δ) / g) < Real.exp ((t ^ g / 2) ^ (1 / 100 : ℝ)) * 2 ^ ((1 + δ) / g) := by linarith
  linarith [lt_of_mul_lt_mul_right h6 h5.le]

theorem ev_nextScale {L : ℝ} (hL : 1 ≤ L) (δ : ℝ) {g : ℝ} (hg : 0 < g) : ∀ᶠ t : ℝ in atTop, nextScale L (4 * t ^ (1 + δ)) ≤ t ^ g := by
  filter_upwards [ev_radius δ hg, (tendsto_rpow_atTop hg).eventually_ge_atTop L] with t h1 h2
  obtain ⟨j, hj, -, hmin⟩ := nextScale_spec hL (4 * t ^ (1 + δ))
  rw [hj]
  rcases j with _ | j
  · simpa using h2
  · by_contra h3
    have h4 : t ^ g / 2 ≤ 2 ^ j * L := by rw [pow_succ] at h3; linarith [not_le.1 h3]
    have h5 : (0 : ℝ) ≤ t ^ g / 2 := by linarith
    have := hmin j (h1.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow h5 h4 (by norm_num))))
    omega

theorem topS_upper {P : CalcParam} {C₃ L : ℝ} (hL : 1 ≤ L) (k : ℕ) {g : ℝ} (hg : 0 < g) : ∀ᶠ t : ℝ in atTop, topS (2 ^ k * L) (upper P C₃ L k t) ≤ t ^ g := by
  classical
  filter_upwards [ev_nextScale hL P.δ (show 0 < g / 3 by positivity), (tendsto_rpow_atTop hg).eventually_ge_atTop (2 ^ k * L), eventually_ge_atTop 0] with t h1 h2 h3
  have h4 : nextScale L (4 * t ^ (1 + P.δ)) ^ 3 ≤ t ^ g := by
    calc _ ≤ (t ^ (g / 3)) ^ 3 := pow_le_pow_left₀ (by linarith [le_nextScale hL (4 * t ^ (1 + P.δ))]) h1 3
      _ = t ^ g := by rw [← Real.rpow_natCast, ← Real.rpow_mul h3]; congr 1; push_cast; ring
  unfold upper scalesAt
  by_cases h5 : nextScale L (4 * t ^ (1 + P.δ)) ≤ L
  · have : scales C₃ L (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) = [] := by unfold scales; rw [if_pos h5]
    rw [this]; exact h2
  · have : scales C₃ L (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) = nextScale L (4 * t ^ (1 + P.δ)) ^ 3 :: scales C₃ L ⌈t⌉₊ (C₃ * nextScale L (4 * t ^ (1 + P.δ)) ^ 3) := by
      conv_lhs => unfold scales
      rw [if_neg h5]
    rw [this]
    by_cases h6 : (2 ^ k * L) ^ 3 < nextScale L (4 * t ^ (1 + P.δ)) ^ 3
    · rw [List.takeWhile_cons_of_pos (by simpa using h6)]; exact h4
    · rw [List.takeWhile_cons_of_neg (by simpa using h6)]; exact h2

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### The states with which a tower begins -/

/-- At all late times the vectors of the evolution are nearly states for the first cut. -/
theorem late_start {u : T.Fam Idx.one} (hu : Late Em P u) {top : ℝ → ℝ} (h0 : ∀ᶠ t in atTop, 0 ≤ top t) (htop : ∀ᶠ t in atTop, top t ≤ t ^ (1 / 2 : ℝ)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, ∀ s ∈ Set.Icc 0 (t + 1), ∃ u'' : T.Fam Idx.one, IsState Em 1 (top t) (P.Y / 4) 2 (ballReg (4 * t ^ (1 + P.δ))) u'' ∧ ‖T.evolF Idx.one s u - u''‖ ≤ b := by
  obtain ⟨-, c', hc', t₁, h1⟩ := hu
  have h2 : ∀ᶠ t : ℝ in atTop, 1 / c' ≤ t ^ (1 / 40 : ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h3 : ∀ᶠ t : ℝ in atTop, Real.exp (-(t ^ (P.δ / 5))) ≤ b :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (by have := P.δ_pos; positivity : 0 < P.δ / 5))).eventually (ge_mem_nhds hb))
  filter_upwards [h0, htop, h2, h3, eventually_ge_atTop t₁, eventually_gt_atTop 0] with t a1 a2 a3 a4 a5 a6 s hs
  obtain ⟨u'', h4, h5⟩ := h1 t a5 s hs.1 hs.2
  have hsub : ∀ w, ballReg (2 * t ^ (1 + P.δ)) w ⊆ ballReg (4 * t ^ (1 + P.δ)) w := fun w x hx => by
    have : 0 ≤ t ^ (1 + P.δ) := by positivity
    exact le_trans (show dist x.2 0 ≤ 2 * t ^ (1 + P.δ) from hx) (by linarith)
  refine ⟨u'', IsState.relax (h4.widen hsub h4.norm le_rfl) le_rfl le_rfl ?_, h5.trans a4⟩
  have e1 : top t ^ (1 / 20 : ℝ) ≤ t ^ (1 / 40 : ℝ) := by
    calc _ ≤ (t ^ (1 / 2 : ℝ)) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow a1 a2 (by norm_num)
      _ = _ := by rw [← Real.rpow_mul a6.le]; norm_num
  have e2 : t ^ (1 / 20 : ℝ) = t ^ (1 / 40 : ℝ) * t ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add a6]; norm_num
  have e3 : 1 ≤ c' * t ^ (1 / 40 : ℝ) := by rwa [div_le_iff₀' hc'] at a3
  have e4 : 0 ≤ t ^ (1 / 40 : ℝ) := by positivity
  rw [one_mul, e2]; nlinarith

theorem topS_nonneg {C₃ M : ℝ} (hM : 1 ≤ M) {ρs : List ℝ} {X : ℝ} (h : Adm C₃ M ρs X) : 0 ≤ topS M ρs := by
  rcases ρs with _ | ⟨ρ, r⟩
  · change 0 ≤ M; linarith
  · change 0 ≤ ρ; nlinarith [h.1]

theorem ballReg_inBalls (X : ℝ) : InBalls X (ballReg X) := fun _ => ⟨fun _ => 0, fun _ hx => hx⟩

/-! ### Regular vectors near a state -/

/-- The projection to the components with at least one factor and to occupied vectors. -/
noncomputable def occC (T : ScalingLimit S) (J : Idx) (j : J.W) : T.HH (J.ι j) →L[ℂ] T.HH (J.ι j) := if 1 ≤ Fintype.card (J.ι j) then T.occ else 0

theorem norm_occC_le (J : Idx) (j : J.W) : ‖occC T J j‖ ≤ 1 := by
  unfold occC
  split_ifs
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_occ_le v
  · rw [norm_zero]; exact zero_le_one

noncomputable def occF (T : ScalingLimit S) (J : Idx) : T.Fam J →L[ℂ] T.Fam J := lp.mapCLM 2 (occC T J) zero_le_one (norm_occC_le J)

theorem norm_occF_le (J : Idx) (v : T.Fam J) : ‖occF T J v‖ ≤ ‖v‖ := by
  calc _ ≤ ‖occF T J‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by gcongr; exact lp.norm_mapCLM_le _ _ _ _
    _ = _ := one_mul _

theorem norm_sub_le_of_components {J : Idx} {v v' : T.Fam J} {w : T.Fam J} (h : ∀ j, ‖v j - v' j‖ ≤ ‖w j‖) : ‖v - v'‖ ≤ ‖w‖ := by
  have h1 := hasSum_le (fun j => pow_le_pow_left₀ (norm_nonneg _) (h j) 2) (fam_norm_sq (v - v')) (fam_norm_sq w)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **A vector near a state is near a regular vector**, if its components without factors vanish. -/
theorem near_regular (hm : P.m = T.m) {J : Idx} {M Y₁ q : ℝ} {B : Reg J} {v w : T.Fam J} (hw : IsState Em 1 M Y₁ q B w) (hY : Y₁ < P.Y) (h0 : ∀ j, Fintype.card (J.ι j) = 0 → v j = 0) :
    ∃ w', ‖v - w'‖ ≤ ‖v - w‖ + q * Real.exp (-(M ^ (1 / 20 : ℝ))) ∧ RegFam P.Y (maxF P) w' := by
  obtain ⟨u, hu, hu'⟩ := hw.energy
  rw [one_mul] at hu'
  refine ⟨occF T J u, ?_, fun j => ?_⟩
  · -- first to `occF w`
    have h1 : ‖v - occF T J w‖ ≤ ‖v - w‖ := norm_sub_le_of_components fun j => by
      change ‖v j - occC T J j (w j)‖ ≤ ‖v j - w j‖
      unfold occC
      split_ifs with h
      · have := hw.occupied j
        rw [show T.occ (w j) = w j from this]
      · rw [h0 j (by omega)]; simp
    have h2 : ‖occF T J w - occF T J u‖ ≤ q * Real.exp (-(M ^ (1 / 20 : ℝ))) := by rw [← map_sub]; exact (norm_occF_le J _).trans hu'
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  · change Regular P.Y (occC T J j (u j)) ∧ (occC T J j (u j) ≠ 0 → _)
    unfold occC
    split_ifs with h
    · have hocc : T.Occupied (T.occ (u j)) := occ_idem (u j)
      have hE : EnergiesIn (T.stepH (J.ι j)) (Set.Iic Y₁) (T.occ (u j)) := energiesIn_comm stepH_pos.isSelfAdjoint stepH_occ (hu j)
      refine ⟨regular_of_state hY hocc hE, fun hne => ⟨h, ?_⟩⟩
      have h3 := card_of_state hocc hE hne
      have h4 : (Fintype.card (J.ι j) : ℝ) ≤ P.Y / P.m := by rw [le_div_iff₀ P.m_pos, hm]; linarith
      exact_mod_cast h4.trans (Nat.le_ceil _)
    · exact ⟨fun i => by simp, fun hne => absurd rfl hne⟩

/-- `e^{-M^{1/20}}` is smaller than `M^{-a}`. -/
theorem ev_exp_small (a : ℝ) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, Real.exp (-(M ^ (1 / 20 : ℝ))) ≤ M ^ (-a) := by
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 * a) 1 one_pos).comp (tendsto_rpow_atTop (y := (1 / 20 : ℝ)) (by norm_num))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds one_pos))
  refine ⟨max 1 M₀, le_max_left _ _, fun M hM => ?_⟩
  have h3 := hM₀ M ((le_max_right _ _).trans hM)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hM)
  simp only [Function.comp_apply] at h3
  rw [← Real.rpow_mul hM0.le, show (1 / 20 : ℝ) * (20 * a) = a by ring, neg_mul, one_mul] at h3
  have h4 : 0 < M ^ a := Real.rpow_pos_of_pos hM0 _
  rw [Real.rpow_neg hM0.le, ← one_div, le_div_iff₀ h4, mul_comm]
  exact h3.le

/-! ### The step -/

/-- Everything that a tower does with the curve of a late vector, at all late times. `x` is the common bound of the errors. -/
theorem tower_curve (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 4 ≤ L₀ ∧ ∀ L ≥ L₀, 2 * D * L ^ (-(P.δ / 4)) ≤ 1 / 8 ∧ ∀ (k : ℕ),
    ∀ᶠ t in atTop, Adm C₃ (2 ^ k * L) (upper P C₃ L k t) (4 * t ^ (1 + P.δ)) ∧
      MapFacts Em P (2 ^ k * L) (D * errS (P.δ / 4) (upper P C₃ L k t)) (logS (upper P C₃ L k t)) (topS (2 ^ k * L) (upper P C₃ L k t)) (ballReg (4 * t ^ (1 + P.δ))) (towerK 𝒞 Z C₃ L k t).reg (towerK 𝒞 Z C₃ L k t).map ∧
      0 ≤ D * errS (P.δ / 4) (upper P C₃ L k t) ∧ D * errS (P.δ / 4) (upper P C₃ L k t) ≤ 2 * D * (2 ^ k * L) ^ (-(P.δ / 4)) ∧ 0 ≤ logS (upper P C₃ L k t) ∧ logS (upper P C₃ L k t) ≤ 1 / 2 := by
  have ha : 0 < P.δ / 4 := by have := P.δ_pos; positivity
  obtain ⟨D, L₁, hD, hL₁, h1⟩ := tower_facts 𝒞 h hC₃
  obtain ⟨L₂, hL₂, h2⟩ := adm_upper P C₃
  obtain ⟨L₃, hL₃, h3⟩ := errS_le ha
  obtain ⟨L₄, hL₄, h4⟩ := logS_le
  have h5 : Tendsto (fun L : ℝ => 2 * D * L ^ (-(P.δ / 4))) atTop (nhds (2 * D * 0)) := (tendsto_rpow_neg_atTop ha).const_mul _
  rw [mul_zero] at h5
  obtain ⟨L₅, h5⟩ := eventually_atTop.1 (h5.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  let L₀ := max L₂ (max (max L₁ L₃) (max L₄ L₅))
  refine ⟨D, L₀, hD, hL₂.trans (le_max_left _ _), fun L hL => ?_⟩
  have b : max (max L₁ L₃) (max L₄ L₅) ≤ L := (le_max_right _ _).trans hL
  have b1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans b
  have b3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans b
  have b4 : L₄ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans b
  have b5 : L₅ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans b
  have hL4 : 4 ≤ L := (hL₂.trans (le_max_left _ _)).trans hL
  refine ⟨h5 L b5, fun k => ?_⟩
  have hM : L ≤ 2 ^ k * L := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  filter_upwards [h2 L ((le_max_left _ _).trans hL) k] with t ht
  have e1 := h3 (b3.trans hM) ht
  refine ⟨ht, h1 _ (b1.trans hM) _ _ _ _ (ballReg_inBalls _) ht, mul_nonneg hD (errS_nonneg (by linarith) ht), ?_, h4 (b4.trans hM) ht⟩
  calc _ ≤ D * (2 * (2 ^ k * L) ^ (-(P.δ / 4))) := mul_le_mul_of_nonneg_left e1 hD
    _ = _ := by ring

/-- **Step 1.** -/
theorem step_curve_proof (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hm : P.m = T.m) (h : CutFits Z P c C) : ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepCurve 𝒞 Z C₃ L := by
  refine ⟨C + 3, fun C₃ hC₃ => ?_⟩
  obtain ⟨D, L₁, hD, hL₁, h1⟩ := tower_curve 𝒞 h hC₃
  obtain ⟨L₂, hL₂, h2⟩ := tower_cutLike 𝒞 h C₃
  obtain ⟨L₃, hL₃, h3⟩ := ev_exp_small (P.δ / 4)
  refine ⟨max L₁ (max L₂ L₃), fun L hL => ?_⟩
  have b1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have b2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL4 : 4 ≤ L := hL₁.trans b1
  obtain ⟨hsmall, h1⟩ := h1 L b1
  have hδ := P.δ_pos
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  refine ⟨100 * D + 100, P.δ / 4, by positivity, by positivity, fun k u hu => ?_⟩
  set M : ℝ := 2 ^ k * L with hMdef
  have hM : L ≤ M := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have hM0 : 0 < M := by linarith
  set x : ℝ := M ^ (-(P.δ / 4)) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hM0 _
  have hxL : x ≤ L ^ (-(P.δ / 4)) := Real.rpow_le_rpow_of_nonpos (by linarith) hM (by linarith)
  have hDx : 2 * D * x ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hxL (by positivity)).trans hsmall
  have htop0 : ∀ᶠ t in atTop, 0 ≤ topS M (upper P C₃ L k t) := (h1 k).mono fun t ht => topS_nonneg (by linarith) ht.1
  filter_upwards [h1 k, late_start hu htop0 (topS_upper (by linarith) k (by norm_num)) hx0] with t ⟨hadm, hT, hE0, hE, hΛ0, hΛ⟩ hstart
  set E := D * errS (P.δ / 4) (upper P C₃ L k t) with hEdef
  set Λ := logS (upper P C₃ L k t) with hΛdef
  have hE8 : E ≤ 1 / 8 := hE.trans hDx
  have hexpE : Real.exp E ≤ 2 := by
    calc Real.exp E ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 hE8
      _ ≤ 2 := by have := Real.exp_bound' (x := 1 / 8) (n := 2) (by norm_num) (by norm_num) (by norm_num); norm_num [Finset.sum_range_succ] at this ⊢; linarith
  have hexpΛ : Real.exp Λ ≤ 2 := by
    calc Real.exp Λ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hΛ
      _ ≤ 2 := by have := Real.exp_bound' (x := 1 / 2) (n := 3) (by norm_num) (by norm_num) (by norm_num); norm_num [Finset.sum_range_succ] at this ⊢; linarith
  have hYΛ : Real.exp Λ * (P.Y / 4) ≤ P.Y / 2 := by nlinarith
  obtain ⟨orig, par, hcut⟩ := h2 M (b2.trans hM) (upper P C₃ L k t) Idx.one (ballReg (4 * t ^ (1 + P.δ))) _ (ballReg_inBalls _) hadm
  refine ⟨hT.norm.trans hexpE, fun s hs => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hstart s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨v₁, hv₁, hv₁'⟩ := hstart (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmap : ∀ p p' : T.Fam Idx.one, ‖p - p'‖ ≤ x → ‖(towerK 𝒞 Z C₃ L k t).map p - (towerK 𝒞 Z C₃ L k t).map p'‖ ≤ 2 * x := fun p p' hp => by
    rw [← map_sub]; exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hT.norm.trans hexpE) hp (norm_nonneg _) two_pos.le)
  constructor
  · -- a regular vector near the image
    obtain ⟨w, hw, hw'⟩ := hT.state v (P.Y / 4) 2 (by positivity) (hYΛ.trans (by linarith)) hv
    obtain ⟨w', hw1, hw2⟩ := near_regular (v := curveK 𝒞 Z C₃ L k t u s) hm hw (by linarith) fun j hj => by
      by_contra hne
      have h4 := hcut.surj _ j hne
      have hempty : IsEmpty ((towerK 𝒞 Z C₃ L k t).J.ι j) := Fintype.card_eq_zero_iff.1 hj
      obtain ⟨i, -⟩ := h4 (() : Unit)
      exact hempty.false i
    refine ⟨w', hw1.trans ?_, hw2⟩
    have c1 : ‖curveK 𝒞 Z C₃ L k t u s - w‖ ≤ 2 * x + E * Real.exp E * 2 :=
      (norm_sub_le_norm_sub_add_norm_sub _ ((towerK 𝒞 Z C₃ L k t).map v) _).trans (add_le_add (hmap _ _ hv') hw')
    have c2 : E * Real.exp E * 2 ≤ 8 * D * x := by
      calc E * Real.exp E * 2 ≤ (2 * D * x) * 2 * 2 := by gcongr
        _ = _ := by ring
    have c3 : Real.exp E * 2 * Real.exp (-(M ^ (1 / 20 : ℝ))) ≤ 4 * x := by
      calc _ ≤ 2 * 2 * x := by gcongr; exact h3 M (b3.trans hM)
        _ = _ := by ring
    have c4 : 0 ≤ D * x := by positivity
    nlinarith
  · -- the evolution
    have hd : ‖v₁ - T.evolF Idx.one 1 v‖ ≤ 2 * x := by
      have e1 : T.evolF Idx.one (s + 1) u = T.evolF Idx.one 1 (T.evolF Idx.one s u) := by
        rw [← toFam_vec (T.evolF Idx.one (s + 1) u), ← toFam_vec (T.evolF Idx.one 1 (T.evolF Idx.one s u)), vec_evolF, vec_evolF, vec_evolF]
        congr 1; unfold ev; rw [← T.U_add, tm_add, show -(s + 1) = -1 + -s by ring]
      have e2 : v₁ - T.evolF Idx.one 1 v = -(T.evolF Idx.one (s + 1) u - v₁) + T.evolF Idx.one 1 (T.evolF Idx.one s u - v) := by rw [map_sub, ← e1]; abel
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, evolF_norm]; linarith
    have c1 := hT.evol v v₁ (P.Y / 4) 2 _ (by positivity) (hYΛ.trans (by linarith)) hv hv₁ hd
    have c2 := hmap _ _ hv'
    have c3 := hmap _ _ hv₁'
    have c4 : Real.exp E * (2 * x + 5 * E * 2) ≤ 2 * (2 * x + 5 * (2 * D * x) * 2) := by gcongr
    have e3 : T.evolF _ 1 (curveK 𝒞 Z C₃ L k t u s) - curveK 𝒞 Z C₃ L k t u (s + 1) = T.evolF _ 1 ((towerK 𝒞 Z C₃ L k t).map (T.evolF Idx.one s u) - (towerK 𝒞 Z C₃ L k t).map v) +
        -((towerK 𝒞 Z C₃ L k t).map v₁ - T.evolF _ 1 ((towerK 𝒞 Z C₃ L k t).map v)) + -((towerK 𝒞 Z C₃ L k t).map (T.evolF Idx.one (s + 1) u) - (towerK 𝒞 Z C₃ L k t).map v₁) := by
      rw [map_sub]; unfold curveK; abel
    rw [e3]
    refine norm_add₃_le.trans ?_
    rw [evolF_norm, norm_neg, norm_neg]
    have c5 : 0 ≤ D * x := by positivity
    nlinarith

end

end IsingCompleteness.Fin6
