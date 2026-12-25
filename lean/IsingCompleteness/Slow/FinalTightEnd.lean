-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTightSel

/-!
# Step 4 from the key estimate: the end

`point_count`, `point_off` and `point_one` are the three claims of `StepTight` at one time. `step_tight_of_key` puts them together.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### Small facts -/

theorem numF_diff {J : Idx} (k₀ : ℕ) (v w : T.Fam J) : |numF k₀ v - numF k₀ w| ≤ k₀ * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  refine (qf_diff _ _ _).trans ?_
  have h : ‖(factorRep T J k₀).Φ (ContinuousLinearMap.id ℂ T.H)‖ ≤ k₀ := (norm_factorRep_le J k₀ _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ContinuousLinearMap.norm_id_le)
  gcongr

/-- A projection to components: the form is the square of the norm. -/
theorem compP_inner {J : Idx} (p : J.W → Prop) (v : T.Fam J) : ⟪compP T J p v, v⟫_ℂ = ((‖compP T J p v‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_self_cast, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  by_cases h : p j
  · rw [compP_pos h]
  · rw [compP_neg h, inner_zero_left, inner_zero_left]

theorem qf_cardProj {J : Idx} (n : ℕ) (v : T.Fam J) : qf (cardProj T J n) v = ‖cardProj T J n v‖ ^ 2 := by
  have h := compP_inner (fun j => Fintype.card (J.ι j) = n) v
  rw [← cardProj_eq] at h
  rw [qf, ← inner_conj_symm, h, Complex.conj_ofReal, Complex.ofReal_re]

theorem atF_unit (A : T.H →L[ℂ] T.H) (v : T.HH Unit) : ⟪v, atF (ι := Unit) () A v⟫_ℂ = ⟪HT.unique (ι := Unit) (E := fun _ => T.H) v, A (HT.unique (ι := Unit) (E := fun _ => T.H) v)⟫_ℂ := by
  have h2 : atF (ι := Unit) () A = HT.map fun _ : Unit => A := by unfold atF; congr 1
  rw [h2, ← unique_map]
  exact ((HT.unique (ι := Unit) (E := fun _ => T.H)).inner_map_map _ _).symm

/-- The only factor of a family with one component and one factor. -/
def oneSel : ∀ j : Idx.one.W, Option (Idx.one.ι j) := fun _ => some (() : Unit)

theorem qf_oneSel (A : T.H →L[ℂ] T.H) (x : T.Fam Idx.one) : qf (selOp T Idx.one oneSel A) x = (⟪vec x, A (vec x)⟫_ℂ).re := by
  refine (selOp_hasSum Idx.one oneSel A x).unique ?_
  have h : ∀ j : Idx.one.W, qf (selC Idx.one oneSel A j) (x j) = (⟪vec x, A (vec x)⟫_ℂ).re := fun j => congrArg Complex.re (atF_unit A (x ()))
  simp only [h]
  exact hasSum_unique (β := Unit) fun _ => (⟪vec x, A (vec x)⟫_ℂ).re

/-- The components of the image that come from components with one factor. -/
theorem one_le_cut {I J : Idx} {W : T.Fam I →L[ℂ] T.Fam J} {orig : J.W → I.W} {par : ∀ j, J.ι j → I.ι (orig j)} (hW : CutLike W orig par) (v : T.Fam I) :
    ‖W (cardProj T I 1 v)‖ ^ 2 ≤ ‖compP T J (isCut orig) (W v)‖ ^ 2 + ‖cardProj T J 1 (W v)‖ ^ 2 := by
  classical
  rw [cardProj_eq (J := J)]
  refine hasSum_le (fun j => ?_) (cutLike_card hW v 1) ((compP_hasSum (p := isCut orig) (W v)).add (compP_hasSum (p := fun j => Fintype.card (J.ι j) = 1) (W v)))
  have h0 : 0 ≤ ‖W v j‖ ^ 2 := sq_nonneg _
  by_cases h1 : Fintype.card (I.ι (orig j)) = 1
  · by_cases h2 : Fintype.card (J.ι j) = 1
    · rw [if_pos h1, if_pos h2]
      exact le_add_of_nonneg_left (by split_ifs <;> linarith)
    · have h3 : isCut orig j := fun h => h2 (h.trans h1)
      rw [if_pos h1, if_pos h3, if_neg h2, add_zero]
  · rw [if_neg h1]
    exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)

/-! ### The three claims at one time -/

variable {J J' : Idx} {k₀ : ℕ} {η : ℝ} {A : T.Fam Idx.one →L[ℂ] T.Fam J} {W : T.Fam J →L[ℂ] T.Fam J'} {K : T.Fam J' →L[ℂ] T.Fam J} {orig : J'.W → J.W} {x v₀ : T.Fam Idx.one} {ŵ : T.Fam J}

/-- The constant of the errors in the counting. -/
noncomputable def cntK (k₀ : ℕ) : ℝ := (k₀ + 1) * k₀ * 320 + (k₀ + 1) * 1089 + 180 * k₀

theorem cntK_nonneg (k₀ : ℕ) : 0 ≤ cntK k₀ := by unfold cntK; positivity

theorem TwoMaps.norm_image (h : TwoMaps k₀ η A W K orig x v₀ ŵ) (hx : ‖x‖ ≤ 1) : ‖A x‖ ≤ 2 :=
  (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul h.norm_A hx (norm_nonneg _) two_pos.le).trans (by norm_num))

theorem TwoMaps.norm_W_le (h : TwoMaps k₀ η A W K orig x v₀ ŵ) {p : T.Fam J} {d : ℝ} (hd : ‖p‖ ≤ d) : ‖W p‖ ≤ 2 * d :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h.norm_W hd (norm_nonneg _) two_pos.le)

/-- **The number of the factors.** -/
theorem point_count (h : TwoMaps k₀ η A W K orig x v₀ ŵ) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 8) (hx : ‖x‖ ≤ 1) :
    numF k₀ (A x) + ‖compP T J' (isCut orig) (W ŵ)‖ ^ 2 ≤ numF k₀ (W (A x)) + cntK k₀ * η := by
  obtain ⟨yr, hy1, hy2⟩ := h.high
  obtain ⟨par, hcut⟩ := h.cut
  have h1 := count_cuts hcut k₀ (by positivity) h.low hy1
  have hk : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have hw := h.norm_image hx
  have h2 : |numF k₀ (A x) - numF k₀ ŵ| ≤ k₀ * 6 * (6 * η) := (numF_diff k₀ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [h.size]) hk) h.near (norm_nonneg _) (by positivity))
  have h3 : |numF k₀ (W ŵ) - numF k₀ (W (A x))| ≤ k₀ * 12 * (12 * η) := by
    refine (numF_diff k₀ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [h.norm_W_le h.size, h.norm_W_le hw]) hk) ?_ (norm_nonneg _) (by positivity))
    rw [← map_sub, ← neg_sub, map_neg, norm_neg]
    linarith [h.norm_W_le h.near]
  have h4 : ‖W ŵ - yr‖ ^ 2 ≤ 1089 * η := by
    have := pow_le_pow_left₀ (norm_nonneg _) hy2 2
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ k₀ + 1 by positivity)
  have h6 := (abs_le.1 h2).2
  have h7 := (abs_le.1 h3).2
  have h8 : cntK k₀ * η = (k₀ + 1) * k₀ * (320 * η) + (k₀ + 1) * (1089 * η) + k₀ * 6 * (6 * η) + k₀ * 12 * (12 * η) := by unfold cntK; ring
  rw [h8]
  linarith

/-- **The masses outside of `D` in one selected factor.** -/
theorem point_sel (h : TwoMaps k₀ η A W K orig x v₀ ŵ) (hx : ‖x‖ ≤ 1) {F : T.H →L[ℂ] T.H} {D : Finset ℝ} {C₁ ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (s : ∀ w, Option (J.ι w))
    (key : ∀ b : T.Fam J, (∀ w, s w = none → b w = 0) → ‖⟪b, K (compP T J' (fun j => ¬ isCut orig j) (W ŵ))⟫_ℂ‖ ≤ C₁ * 4 * Real.sqrt (qf (selOp T J s F) b) + ε₁ * 4 * ‖b‖) :
    qf (selOp T J s (offMass T D)) (A x) ≤ 4 * C₁ * Real.sqrt (qf (selOp T J s ((offMass T D).comp (F.comp (offMass T D)))) (A x)) + 4 * ‖compP T J' (isCut orig) (W ŵ)‖ + 8 * ε₁ + 92 * η := by
  have hw := h.norm_image hx
  set w := A x
  set b := selOp T J s (offMass T D) w with hb
  have hD := measurable_off D
  have hbn : ‖b‖ ≤ 2 := by
    have e1 : ‖selOp T J s (offMass T D)‖ ≤ 1 := (lp.norm_mapCLM_le _ _ _ _).trans (norm_E_op_le hD)
    exact (ContinuousLinearMap.le_of_opNorm_le _ e1 w).trans (by rw [one_mul]; exact hw)
  have hb0 : ∀ w', s w' = none → b w' = 0 := fun w' h' => by
    rw [hb, selOp_apply]; unfold selC; rw [h']; rfl
  have hbb : ⟪b, w⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := selOp_proj J s hD w
  have hA1 : qf (selOp T J s (offMass T D)) w = ‖b‖ ^ 2 := by rw [qf, ← inner_conj_symm, hbb, Complex.conj_ofReal, Complex.ofReal_re]
  have hF1 : qf (selOp T J s F) b = qf (selOp T J s ((offMass T D).comp (F.comp (offMass T D)))) w := by
    have e0 : ∀ z : T.Fam J, ⟪selOp T J s (offMass T D) w, z⟫_ℂ = ⟪w, selOp T J s (offMass T D) z⟫_ℂ := fun z => selOp_symm J s (A := offMass T D) (E_isPositive hD) w z
    rw [qf, qf, hb, e0, selOp_comp, selOp_comp, ContinuousLinearMap.comp_assoc]
  have k1 := key b hb0
  rw [hF1] at k1
  -- the four parts of `⟪b, w⟫`
  set y := W ŵ with hy
  set q₁ := compP T J' (fun j => ¬ isCut orig j) y
  set q₂ := compP T J' (isCut orig) y
  have hsplit : q₂ + q₁ = y := compP_add y
  have e1 : ⟪b, w⟫_ℂ = ⟪b, K q₁⟫_ℂ + ⟪b, K q₂⟫_ℂ + -⟪b, K y - ŵ⟫_ℂ + ⟪b, w - ŵ⟫_ℂ := by
    rw [← hsplit, map_add]
    simp only [inner_sub_right, inner_add_right]; ring
  have n2 : ‖⟪b, K q₂⟫_ℂ‖ ≤ 2 * (2 * ‖q₂‖) := (norm_inner_le_norm _ _).trans (mul_le_mul hbn (ContinuousLinearMap.le_of_opNorm_le _ h.norm_K _) (norm_nonneg _) two_pos.le)
  have n3 : ‖⟪b, K y - ŵ⟫_ℂ‖ ≤ 2 * (40 * η) := (norm_inner_le_norm _ _).trans (mul_le_mul hbn h.inv (norm_nonneg _) two_pos.le)
  have n4 : ‖⟪b, w - ŵ⟫_ℂ‖ ≤ 2 * (6 * η) := (norm_inner_le_norm _ _).trans (mul_le_mul hbn h.near (norm_nonneg _) two_pos.le)
  have n5 : ‖b‖ ^ 2 = ‖⟪b, w⟫_ℂ‖ := by rw [hbb, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have n6 : ε₁ * 4 * ‖b‖ ≤ 8 * ε₁ := by nlinarith
  rw [hA1, n5, e1]
  refine ((norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)).trans ?_
  rw [norm_neg]
  linarith

/-- **The part with one factor.** `V` is the whole tower, `K₁` its adjoint. -/
theorem point_one (h : TwoMaps k₀ η A W K orig x v₀ ŵ) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 8) (hx : ‖x‖ ≤ 1) (hxv : ‖x - v₀‖ ≤ η) {J₁ : Idx} {V : T.Fam Idx.one →L[ℂ] T.Fam J₁} {K₁ : T.Fam J₁ →L[ℂ] T.Fam Idx.one} {orig₁ : J₁.W → Idx.one.W} {Λ top : ℝ} {B : Reg Idx.one}
    (hv₀ : IsState Em 1 top (P.Y / 4) 2 B v₀) (hY : Real.exp Λ * (P.Y / 4) ≤ P.Y) (hback : BackFacts Em P η Λ top B V K₁) (hV : ‖V‖ ≤ 2) (hVW : ‖cardProj T J₁ 1 (V v₀)‖ = ‖cardProj T J' 1 (W (A v₀))‖) {F : T.H →L[ℂ] T.H} {C₁ ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (key : ‖⟪x, K₁ (compP T J₁ (fun j => ¬ isCut orig₁ j) (V v₀))⟫_ℂ‖ ≤ C₁ * 2 * Real.sqrt (qf (selOp T Idx.one oneSel F) x) + ε₁ * 2 * ‖x‖) :
    qf (cardProj T J 1) (A x) ≤ 2 * C₁ * Real.sqrt (⟪vec x, F (vec x)⟫_ℂ).re + ‖compP T J' (isCut orig) (W ŵ)‖ ^ 2 + 2 * ε₁ + 620 * η := by
  have hYpos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  rw [qf_oneSel] at key
  -- the part of the whole tower without cuts
  set z := compP T J₁ (fun j => ¬ isCut orig₁ j) (V v₀) with hz
  have hv₀n := hv₀.norm
  have hVv : ‖V v₀‖ ≤ 4 := (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hV hv₀n (norm_nonneg _) two_pos.le).trans (by norm_num))
  have hzn : ‖z‖ ≤ 4 := (norm_compP_le _).trans hVv
  have k1 := hback.adj v₀ (P.Y / 4) 2 (by positivity) hY hv₀ z
  have k1' : ‖⟪z, V v₀⟫_ℂ - ⟪K₁ z, v₀⟫_ℂ‖ ≤ 80 * η := by
    refine k1.trans ?_
    calc 5 * η * Real.exp (4 * η) * 2 * ‖z‖ ≤ 5 * η * 2 * 2 * 4 := by gcongr; exact exp_half_le (by linarith)
      _ = _ := by ring
  have hKz : ‖K₁ z‖ ≤ 8 := (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hback.norm.trans (exp_half_le (by linarith))) hzn (norm_nonneg _) two_pos.le).trans (by norm_num))
  have k2 : ‖⟪K₁ z, v₀ - x⟫_ℂ‖ ≤ 8 * η := (norm_inner_le_norm _ _).trans (mul_le_mul hKz (by rw [norm_sub_rev]; exact hxv) (norm_nonneg _) (by norm_num))
  have k3 : ‖z‖ ^ 2 ≤ 2 * C₁ * Real.sqrt (⟪vec x, F (vec x)⟫_ℂ).re + 2 * ε₁ + 88 * η := by
    have e1 : ‖z‖ ^ 2 = ‖⟪z, V v₀⟫_ℂ‖ := by rw [hz, compP_inner, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have e2 : ⟪z, V v₀⟫_ℂ = (⟪z, V v₀⟫_ℂ - ⟪K₁ z, v₀⟫_ℂ) + ⟪K₁ z, v₀ - x⟫_ℂ + ⟪K₁ z, x⟫_ℂ := by rw [inner_sub_right]; ring
    have e3 : ‖⟪K₁ z, x⟫_ℂ‖ ≤ C₁ * 2 * Real.sqrt (⟪vec x, F (vec x)⟫_ℂ).re + ε₁ * 2 * ‖x‖ := by rw [norm_inner_symm]; exact key
    have e4 : ε₁ * 2 * ‖x‖ ≤ 2 * ε₁ := by nlinarith
    rw [e1, e2]
    refine norm_add₃_le.trans ?_
    linarith
  -- the same part of the image of the second map
  have k4 : ‖z‖ = ‖cardProj T J' 1 (W (A v₀))‖ := by
    have e2 : (fun j => ¬ isCut orig₁ j) = fun j => Fintype.card (J₁.ι j) = 1 := funext fun j => propext (by
      unfold isCut
      rw [not_not]
      exact Eq.congr_right Fintype.card_unit)
    rw [← hVW, cardProj_eq, hz, e2]
  obtain ⟨par, hcut⟩ := h.cut
  have hlow := h.low 1
  have k5 := one_le_cut hcut ŵ
  have k6 : ‖cardProj T J' 1 (W ŵ)‖ ≤ ‖z‖ + 8 * η := by
    rw [k4]
    have e1 : ‖cardProj T J' 1 (W ŵ) - cardProj T J' 1 (W (A v₀))‖ ≤ 8 * η := by
      rw [← map_sub, ← map_sub]
      have e2 : ‖cardProj T J' 1 (W (ŵ - A v₀))‖ ≤ ‖W (ŵ - A v₀)‖ := by rw [cardProj_eq]; exact norm_compP_le _
      have e3 := h.norm_W_le (p := ŵ - A v₀) (d := 4 * η) (by rw [norm_sub_rev]; exact h.near₀)
      linarith
    linarith [norm_sub_norm_le (cardProj T J' 1 (W ŵ)) (cardProj T J' 1 (W (A v₀)))]
  have k7 : ‖cardProj T J' 1 (W ŵ)‖ ^ 2 ≤ ‖z‖ ^ 2 + 128 * η := by
    have := pow_le_pow_left₀ (norm_nonneg _) k6 2
    nlinarith [norm_nonneg z]
  -- back to the vector `A x`
  have k8 : ‖cardProj T J 1 (A x)‖ ≤ ‖cardProj T J 1 ŵ‖ + 6 * η := by
    have e2 : ‖cardProj T J 1 (A x - ŵ)‖ ≤ ‖A x - ŵ‖ := by rw [cardProj_eq]; exact norm_compP_le _
    rw [map_sub] at e2
    linarith [norm_sub_norm_le (cardProj T J 1 (A x)) (cardProj T J 1 ŵ), h.near]
  have k9 : ‖cardProj T J 1 ŵ‖ ≤ 4 := by rw [cardProj_eq]; exact (norm_compP_le _).trans h.size
  have k10 : ‖cardProj T J 1 (A x)‖ ^ 2 ≤ ‖cardProj T J 1 ŵ‖ ^ 2 + 84 * η := by
    have := pow_le_pow_left₀ (norm_nonneg _) k8 2
    nlinarith [norm_nonneg (cardProj T J 1 ŵ)]
  rw [qf_cardProj]
  linarith

/-! ### The errors of a long tower -/

/-- For large scales all errors of the towers over admissible lists are at most `η`. -/
theorem exists_small (P : CalcParam) {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η) : ∃ M₀ : ℝ, 3 ≤ M₀ ∧ ∀ M ≥ M₀, 8 * Real.exp (-(M ^ (1 / 20 : ℝ))) ≤ η ∧ ∀ (C₃ : ℝ) (l : List ℝ) (X₀ : ℝ), Adm C₃ M l X₀ →
    0 ≤ errS (P.δ / 4) l ∧ D * errS (P.δ / 4) l ≤ η ∧ 0 ≤ logS l ∧ logS l ≤ 1 / 2 := by
  have ha : 0 < P.δ / 4 := by have := P.δ_pos; positivity
  obtain ⟨L₃, hL₃, h3⟩ := errS_le ha
  obtain ⟨L₄, hL₄, h4⟩ := logS_le
  obtain ⟨L₆, hL₆, h6⟩ := ev_exp_small (P.δ / 4)
  have h7 : Tendsto (fun M : ℝ => (2 * D + 8) * M ^ (-(P.δ / 4))) atTop (nhds ((2 * D + 8) * 0)) := (tendsto_rpow_neg_atTop ha).const_mul _
  rw [mul_zero] at h7
  obtain ⟨L₇, h7⟩ := eventually_atTop.1 (h7.eventually (ge_mem_nhds hη))
  refine ⟨max (max L₃ L₄) (max L₆ L₇), hL₄.trans ((le_max_right _ _).trans (le_max_left _ _)), fun M hM => ?_⟩
  have b3 : L₃ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have b4 : L₄ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have b6 : L₆ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have b7 : L₇ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : 1 ≤ M := by linarith
  have hsm := h7 M b7
  have hMa : 0 ≤ M ^ (-(P.δ / 4)) := Real.rpow_nonneg (by linarith) _
  have e1 := h6 M b6
  refine ⟨by nlinarith, fun C₃ l X₀ hl => ?_⟩
  have e2 := h3 b3 hl
  have e3 := mul_le_mul_of_nonneg_left e2 hD
  exact ⟨errS_nonneg hM1 hl, by nlinarith, h4 b4 hl⟩

/-- **The two towers** for a list `ρs ++ σs`: everything that the three claims need. -/
theorem exists_twoTowers (𝒞 : Calculus Em P) (hm : P.m = T.m) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 8) : ∃ M₀ : ℝ, 3 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ (ρs σs : List ℝ) (B : Reg Idx.one) (X₀ : ℝ),
    InBalls X₀ B → Adm C₃ M (ρs ++ σs) X₀ → ∀ x v₀ : T.Fam Idx.one, ‖x - v₀‖ ≤ η → IsState Em 1 (topS M (ρs ++ σs)) (P.Y / 4) 2 B v₀ →
      ∃ ŵ, TwoMaps (maxF P) η (𝒞.tower Z C₃ ρs Idx.one B).map (𝒞.tower Z C₃ σs _ (𝒞.tower Z C₃ ρs Idx.one B).reg).map (𝒞.back Z C₃ σs _ (𝒞.tower Z C₃ ρs Idx.one B).reg) (𝒞.orig Z C₃ σs _ (𝒞.tower Z C₃ ρs Idx.one B).reg) x v₀ ŵ ∧
        ∃ Y', 0 ≤ Y' ∧ Real.exp (logS σs) * Y' ≤ P.Y / 2 ∧ IsState Em 1 (topS M σs) Y' 4 (𝒞.tower Z C₃ ρs Idx.one B).reg ŵ := by
  obtain ⟨D₁, L₁, hD₁, hL₁, h1⟩ := tower_facts 𝒞 hZ hC₃
  obtain ⟨D₂, L₂, hD₂, hL₂, h2⟩ := tower_back 𝒞 hZ hC₃
  obtain ⟨L₅, hL₅, h5⟩ := tower_orig 𝒞 hZ C₃
  obtain ⟨L₆, hL₆, h6⟩ := exists_small P (add_nonneg hD₁ hD₂) hη
  refine ⟨max (max L₁ L₂) (max L₅ L₆), hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun M hM ρs σs B X₀ hB hadm x v₀ hx hv₀ => ?_⟩
  have b1 : L₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have b2 : L₂ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have b5 : L₅ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have b6 : L₆ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨hadm₁, hadm₂⟩ := adm_split hM1 hadm
  have hMt : M ≤ topS M σs := by
    rcases σs with _ | ⟨σ, r⟩
    · exact le_rfl
    · exact (le_self_pow₀ hM1 (by norm_num : (2 : ℕ) ≠ 0)).trans hadm₂.1
  obtain ⟨hexp, hsm⟩ := h6 M b6
  obtain ⟨s0, s1, s2, s3⟩ := hsm C₃ _ _ hadm₂
  obtain ⟨-, hsm'⟩ := h6 (topS M σs) (b6.trans hMt)
  obtain ⟨t0, t1, t2, t3⟩ := hsm' C₃ _ _ hadm₁
  obtain ⟨-, -, -, l3⟩ := hsm C₃ _ _ hadm
  rw [logS_append] at l3
  have hB₂ := tower_inBalls 𝒞 Z C₃ ρs Idx.one B X₀ hB
  obtain ⟨p₁, hc₁⟩ := h5 (topS M σs) (b5.trans hMt) ρs Idx.one B X₀ hB hadm₁
  obtain ⟨p₂, hc₂⟩ := h5 M b5 σs _ _ _ hB₂ hadm₂
  rw [topS_append] at hv₀
  have g : ∀ (D s : ℝ), D ≤ D₁ + D₂ → 0 ≤ s → (D₁ + D₂) * s ≤ η → D * s ≤ η := fun D s hD hs h => (mul_le_mul_of_nonneg_right hD hs).trans h
  exact exists_twoMaps hm (h1 _ (b1.trans hMt) ρs Idx.one B X₀ hB hadm₁) (h1 M b1 σs _ _ _ hB₂ hadm₂) (h2 M b2 σs _ _ _ hB₂ hadm₂) (mul_nonneg hD₁ t0) (mul_nonneg hD₁ s0) (mul_nonneg hD₂ s0)
    (g D₁ _ (by linarith) t0 t1) (g D₁ _ (by linarith) s0 s1) (g D₂ _ (by linarith) s0 s1) hη1 t2 s2 l3 hexp hc₁ hc₂ hx hv₀

/-- The whole tower and its adjoint. -/
theorem exists_whole (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 8) : ∃ M₀ : ℝ, 3 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ (l : List ℝ) (B : Reg Idx.one) (X₀ : ℝ), InBalls X₀ B → Adm C₃ M l X₀ →
    Real.exp (logS l) * (P.Y / 4) ≤ P.Y / 2 ∧ BackFacts Em P η (logS l) (topS M l) B (𝒞.tower Z C₃ l Idx.one B).map (𝒞.back Z C₃ l Idx.one B) ∧ ‖(𝒞.tower Z C₃ l Idx.one B).map‖ ≤ 2 := by
  obtain ⟨D₁, L₁, hD₁, hL₁, h1⟩ := tower_facts 𝒞 hZ hC₃
  obtain ⟨D₂, L₂, hD₂, hL₂, h2⟩ := tower_back 𝒞 hZ hC₃
  obtain ⟨L₆, hL₆, h6⟩ := exists_small P (add_nonneg hD₁ hD₂) hη
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  refine ⟨max L₁ (max L₂ L₆), hL₁.trans (le_max_left _ _), fun M hM l B X₀ hB hadm => ?_⟩
  have b1 : L₁ ≤ M := (le_max_left _ _).trans hM
  have b2 : L₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have b6 : L₆ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨s0, s1, s2, s3⟩ := (h6 M b6).2 C₃ _ _ hadm
  have g : ∀ D : ℝ, D ≤ D₁ + D₂ → D * errS (P.δ / 4) l ≤ η := fun D hD => (mul_le_mul_of_nonneg_right hD s0).trans s1
  have hbk := h2 M b2 l Idx.one B X₀ hB hadm
  have hE0 : 0 ≤ D₂ * errS (P.δ / 4) l := mul_nonneg hD₂ s0
  have hEη := g D₂ (by linarith)
  have hmono : 5 * (D₂ * errS (P.δ / 4) l) * Real.exp (4 * (D₂ * errS (P.δ / 4) l)) ≤ 5 * η * Real.exp (4 * η) :=
    mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by linarith)
  refine ⟨by have := exp_half_le s3; nlinarith, ⟨hbk.norm.trans (Real.exp_le_exp.2 hEη), fun v Y' q hY' hY hv => (hbk.inv v Y' q hY' hY hv).trans (mul_le_mul_of_nonneg_right hmono ((norm_nonneg v).trans hv.norm)),
    fun v Y' q hY' hY hv y => (hbk.adj v Y' q hY' hY hv y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono ((norm_nonneg v).trans hv.norm)) (norm_nonneg _))⟩, ?_⟩
  exact (h1 M b1 l Idx.one B X₀ hB hadm).norm.trans (exp_half_le ((g D₁ (by linarith)).trans (by linarith)))

/-! ### The step -/

/-- **The three claims together**, at one time. -/
theorem tight_at (X : Wigner T) (tw : TwoMaps k₀ η A W K orig x v₀ ŵ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8) (hx1 : ‖x‖ ≤ 1) {C₁ ε₁ ε : ℝ} (hC₁ : 0 ≤ C₁) (hε₁ : 0 ≤ ε₁) (small₁ : cntK k₀ * η ≤ ε) (small₂ : k₀ * (8 * ε₁ + 92 * η) ≤ ε) (small₃ : 2 * ε₁ + 620 * η ≤ ε)
    {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (htp : ∀ p, (t p).IsPositive)
    (hsel : ∀ (s : ∀ w, Option (J.ι w)) (b : T.Fam J), (∀ w, s w = none → b w = 0) → ‖⟪b, K (compP T J' (fun j => ¬ isCut orig j) (W ŵ))⟫_ℂ‖ ≤ C₁ * 4 * Real.sqrt (qf (selOp T J s (fibOp X ht hb)) b) + ε₁ * 4 * ‖b‖)
    (hone : qf (cardProj T J 1) (A x) ≤ 2 * C₁ * Real.sqrt (⟪vec x, fibOp X ht hb (vec x)⟫_ℂ).re + ‖compP T J' (isCut orig) (W ŵ)‖ ^ 2 + 2 * ε₁ + 620 * η) {N' : ℝ} (hN' : N' = numF k₀ (W (A x))) :
    numF k₀ (A x) ≤ N' + ε ∧
      (∀ D : Finset ℝ, qf ((factorRep T J k₀).Φ (offMass T D)) (A x) ≤ (4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8) * Real.sqrt (qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (A x)) + (4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8) * Real.sqrt (N' - numF k₀ (A x) + ε) + ε) ∧
      qf (cardProj T J 1) (A x) ≤ (4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8) * Real.sqrt ‖⟪vec x, fibOp X ht hb (vec x)⟫_ℂ‖ + (4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8) * Real.sqrt (N' - numF k₀ (A x) + ε) + ε := by
  have hk : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have hkC : 0 ≤ (k₀ : ℝ) * C₁ := mul_nonneg hk hC₁
  have hcount := point_count tw hη0 hη1 hx1
  rw [← hN'] at hcount
  have hp8 : ‖compP T J' (isCut orig) (W ŵ)‖ ≤ 8 := (norm_compP_le _).trans ((tw.norm_W_le tw.size).trans (by norm_num))
  have hpsel := fun (D : Finset ℝ) (s : ∀ w, Option (J.ι w)) => point_sel (C₁ := C₁) tw hx1 (D := D) (F := fibOp X ht hb) hε₁ s (hsel s)
  obtain ⟨p, hp⟩ : ∃ p, p = ‖compP T J' (isCut orig) (W ŵ)‖ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact norm_nonneg _
  simp only [← hp] at hcount hp8 hone hpsel
  obtain ⟨N, hN⟩ : ∃ N, N = numF k₀ (A x) := ⟨_, rfl⟩
  rw [← hN] at hcount ⊢
  have hp2 : p ^ 2 ≤ N' - N + ε := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.sqrt (N' - N + ε) := ⟨_, rfl⟩
  have hpδ : p ≤ δ := by rw [hδ]; exact Real.le_sqrt_of_sq_le hp2
  have hδ0 : 0 ≤ δ := hp0.trans hpδ
  rw [← hδ]
  refine ⟨by nlinarith [sq_nonneg p], fun D => ?_, ?_⟩
  · -- the masses outside of `D`
    have hcp := cutOp_pos X ht hb htp D
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (A x) := ⟨_, rfl⟩
    have hsel' : ∀ m ∈ Finset.range k₀, qf (selOp T J (selN J k₀ m) (offMass T D)) (A x) ≤ 4 * C₁ * Real.sqrt Q + 4 * p + 8 * ε₁ + 92 * η := fun m hm' => by
      have h2 : qf (selOp T J (selN J k₀ m) (cutOp X ht hb D)) (A x) ≤ Q := by
        rw [hQ, factorRep_selN]
        exact Finset.single_le_sum (f := fun m => qf (selOp T J (selN J k₀ m) (cutOp X ht hb D)) (A x)) (fun m _ => selOp_nonneg _ _ hcp _) hm'
      have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (show 0 ≤ 4 * C₁ by positivity)
      refine (hpsel D (selN J k₀ m)).trans ?_
      exact add_le_add (add_le_add (add_le_add h3 le_rfl) le_rfl) le_rfl
    rw [factorRep_selN, ← hQ]
    refine (Finset.sum_le_card_nsmul _ _ _ hsel').trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have hs0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
    have e1 : (k₀ : ℝ) * (4 * C₁ * Real.sqrt Q + 4 * p + 8 * ε₁ + 92 * η) = 4 * k₀ * C₁ * Real.sqrt Q + 4 * k₀ * p + k₀ * (8 * ε₁ + 92 * η) := by ring
    rw [e1]
    have e2 : 4 * k₀ * C₁ * Real.sqrt Q ≤ (4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8) * Real.sqrt Q := mul_le_mul_of_nonneg_right (by linarith) hs0
    have e3 : 4 * k₀ * p ≤ (4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8) * δ := mul_le_mul (by linarith) hpδ hp0 (by linarith)
    linarith
  · -- the part with one factor
    refine hone.trans ?_
    have e2 : Real.sqrt (⟪vec x, fibOp X ht hb (vec x)⟫_ℂ).re ≤ Real.sqrt ‖⟪vec x, fibOp X ht hb (vec x)⟫_ℂ‖ := Real.sqrt_le_sqrt (Complex.re_le_norm _)
    have e3 := mul_le_mul (show 2 * C₁ ≤ 4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8 by linarith) e2 (Real.sqrt_nonneg _) (by linarith)
    have e4 : p ^ 2 ≤ (4 * k₀ * C₁ + 4 * k₀ + 2 * C₁ + 8) * δ := by
      calc p ^ 2 = p * p := sq p
        _ ≤ 8 * δ := mul_le_mul hp8 hpδ hp0 (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hδ0
    linarith

/-- The small numbers for a given `ε`. -/
theorem exists_numbers (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ ε₁ η : ℝ, 0 < ε₁ ∧ 0 < η ∧ η ≤ 1 / 8 ∧ cntK k₀ * η ≤ ε ∧ k₀ * (8 * ε₁ + 92 * η) ≤ ε ∧ 2 * ε₁ + 620 * η ≤ ε := by
  have hk : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have hKn := cntK_nonneg k₀
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = cntK k₀ + 620 + 92 * (k₀ + 1) := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hη0 : 0 < min (1 / 8) (ε / (4 * K₁)) := lt_min (by norm_num) (by positivity)
  have hKη : K₁ * min (1 / 8) (ε / (4 * K₁)) ≤ ε / 4 := by
    calc _ ≤ K₁ * (ε / (4 * K₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK₁0.le
      _ = ε / 4 := by field_simp
  have hε₁0 : 0 < ε / (16 * (k₀ + 1)) := by positivity
  have hε₁' : (k₀ + 1) * (ε / (16 * (k₀ + 1))) = ε / 16 := by field_simp
  refine ⟨ε / (16 * (k₀ + 1)), min (1 / 8) (ε / (4 * K₁)), hε₁0, hη0, min_le_left _ _, ?_⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (1 / 8) (ε / (4 * K₁)) := ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (16 * ((k₀ : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hη] at hη0 hKη ⊢
  rw [← hε₁] at hε₁0 hε₁' ⊢
  rw [hK₁] at hKη
  have h1 : 0 ≤ cntK k₀ * η := mul_nonneg hKn hη0.le
  have h2 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg hk hη0.le
  have h3 : 0 ≤ (k₀ : ℝ) * ε₁ := mul_nonneg hk hε₁0.le
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Step 4 from the key estimate.** -/
theorem step_tight_of_key (X : Wigner T) (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hm : P.m = T.m) (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) (hkey : KeyTight X 𝒞 Z C₃) : ∃ L₀ : ℝ, ∀ L ≥ L₀, StepTight X 𝒞 Z C₃ L := by
  obtain ⟨C₁, hC₁, hkey⟩ := hkey
  obtain ⟨L₀, hL₀, hadm⟩ := adm_upper P C₃
  refine ⟨L₀, fun L hL => ?_⟩
  have hL4 : 4 ≤ L := hL₀.trans hL
  have hL1 : 1 ≤ L := by linarith
  have hY4 : 0 ≤ P.Y / 4 := by have := P.m_pos.trans_le P.Y_large; positivity
  refine ⟨4 * maxF P * C₁ + 4 * maxF P + 2 * C₁ + 8, by positivity, fun ε hε => ?_⟩
  obtain ⟨ε₁, η, hε₁0, hη0, hη1, small₁, small₂, small₃⟩ := exists_numbers (maxF P) hε
  obtain ⟨M₀, hkey⟩ := hkey ε₁ hε₁0
  obtain ⟨M₁, -, htwo⟩ := exists_twoTowers 𝒞 hm hZ hC₃ hη0 hη1
  obtain ⟨M₂, -, hwhole⟩ := exists_whole 𝒞 hZ hC₃ hη0 hη1
  -- the threshold
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * L) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith)
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.1 (h2.eventually_ge_atTop (max M₀ (max M₁ M₂)))
  refine ⟨k₃, fun k' hk' => ?_⟩
  have hMM := hk₃ k' hk'
  have hM1 : 1 ≤ 2 ^ k' * L := hL1.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two))
  obtain ⟨t, ht, hb, htp, hkey⟩ := hkey (2 ^ k' * L) ((le_max_left _ _).trans hMM)
  refine ⟨t, ht, hb, htp, fun k hkk u hu => ?_⟩
  have htop0 : ∀ᶠ τ in atTop, 0 ≤ topS (2 ^ k' * L) (upper P C₃ L k' τ) := (hadm L hL k').mono fun τ h => topS_nonneg hM1 h
  filter_upwards [hadm L hL k', late_start hu htop0 (topS_upper hL1 k' (by norm_num)) hη0] with τ hAdm hst s hs
  obtain ⟨v₀, hv₀, hxv⟩ := hst s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨σs, hσ⟩ := upper_split P C₃ (L := L) (by linarith) hkk τ
  have hx1 : ‖T.evolF Idx.one s u‖ ≤ 1 := by rw [evolF_norm]; exact hu.1
  rw [hσ] at hAdm hv₀
  have hB := ballReg_inBalls (4 * τ ^ (1 + P.δ))
  obtain ⟨ŵ, tw, Y', hY'0, hY'Y, hŵ⟩ := htwo _ (((le_max_left _ _).trans (le_max_right _ _)).trans hMM) (upper P C₃ L k τ) σs _ _ hB hAdm _ v₀ hxv hv₀
  obtain ⟨hYV, hbk, hVn⟩ := hwhole _ (((le_max_right _ _).trans (le_max_right _ _)).trans hMM) (upper P C₃ L k τ ++ σs) _ _ hB hAdm
  have hBr := tower_inBalls 𝒞 Z C₃ (upper P C₃ L k τ) Idx.one _ _ hB
  have hAσ := (adm_split hM1 hAdm).2
  have happ := tower_append 𝒞 Z C₃ σs (upper P C₃ L k τ) Idx.one (ballReg (4 * τ ^ (1 + P.δ)))
  have hone := point_one tw hη0.le hη1 hx1 hxv hv₀ (by linarith) hbk hVn (congrArg (fun R : Tower T Idx.one => ‖cardProj T R.J 1 (R.map v₀)‖) happ) (F := fibOp X ht hb) hε₁0.le
    (hkey (upper P C₃ L k τ ++ σs) Idx.one _ _ hB hAdm v₀ (P.Y / 4) 2 hY4 hYV hv₀ oneSel _ fun w h => absurd h (Option.some_ne_none _))
  -- the number of the factors for the smaller threshold
  have hN' : numF (maxF P) (curveK 𝒞 Z C₃ L k' τ u s) = numF (maxF P) ((𝒞.tower Z C₃ σs _ (𝒞.tower Z C₃ (upper P C₃ L k τ) Idx.one (ballReg (4 * τ ^ (1 + P.δ)))).reg).map ((𝒞.tower Z C₃ (upper P C₃ L k τ) Idx.one (ballReg (4 * τ ^ (1 + P.δ)))).map (T.evolF Idx.one s u))) :=
    ((congrArg (fun l : List ℝ => numF (maxF P) ((𝒞.tower Z C₃ l Idx.one (ballReg (4 * τ ^ (1 + P.δ)))).map (T.evolF Idx.one s u))) hσ).trans
      (congrArg (fun R : Tower T Idx.one => numF (maxF P) (R.map (T.evolF Idx.one s u))) happ))
  have key := tight_at X tw hη0.le hη1 hx1 hC₁ hε₁0.le small₁ small₂ small₃ ht hb (fun p => (htp p).2) (fun s' b hb0 => hkey σs _ _ _ hBr hAσ ŵ Y' 4 hY'0 hY'Y hŵ s' b hb0) hone hN'
  rw [vec_evolF] at key
  exact key

end

end IsingCompleteness.Fin6
