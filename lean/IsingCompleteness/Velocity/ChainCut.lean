-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainEnergy

/-!
# States at late times with a sharp bound of the energies

`late_states` approximates the evolution of a vector with energies at most `y` by states with energies at most `2 y`. A cutoff of the energy keeps states localized, so every bound `y' > y` is possible.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

lemma gevrey_zero {Λ a b : ℝ} {φ : ℝ → ℝ} (hφ : φ ∈ Gevrey Λ a b) : ∀ E, E ∉ Set.Icc a b → φ E = 0 := fun _ hE => image_eq_zero_of_notMem_tsupport fun h => hE (hφ.2.1 h)

lemma norm_funOf_le {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) {φ : ℝ → ℝ} (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) : ‖funOf φ A‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun x _ => ?_
  unfold ofEnergy
  split_ifs
  · simp
  · rw [Real.norm_of_nonneg (h01 _).1]; exact (h01 _).2

lemma covered_ball (ι : Type) [Fintype ι] {r : ℝ} {m : ℕ} (hr : r ≤ m) : Covered (Fintype.card ι * (2 * m + 1) ^ 2) {x : ι × Plane | dist x.2 0 ≤ r} := by
  have h1 : Covered (Fintype.card ι) {x : ι × Plane | x.2 = 0} := Clus.covered_of_fintype (fun i : ι => ((i, 0) : ι × Plane)) fun x hx => ⟨x.1, rfl, by
    rw [show x.2 = 0 from hx, dist_self]; exact zero_le_one⟩
  obtain ⟨z, hz⟩ := Clus.Covered.nbhd' h1 hr
  exact ⟨z, fun x hx => hz x ⟨0, rfl, hx⟩⟩

/-- **A cutoff of the energy keeps vectors localized.** -/
lemma cut_tail (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {a b Λ : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {φ : ℝ → ℝ} (hφ : φ ∈ Gevrey Λ a b) (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    ∃ C c d₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (B : Set (ι × Plane)) (v : T.HH ι), d₀ ≤ s → 0 ≤ s → Covered p B →
      ‖Em.emb ι (funOf φ (T.stepH ι) v) - S.KE ω (nbhd s B) (Em.emb ι (funOf φ (T.stepH ι) v))‖ ≤ C * p * Real.exp (-(c * Real.sqrt s)) * ‖v‖ + ‖Em.emb ι v - S.KE ω B (Em.emb ι v)‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, hql⟩ := lem_ql_fun T hIn a b ha hab
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hφz := gevrey_zero hφ
  have hφo := continuous_ofEnergy hφ.1.continuous hφz
  refine ⟨C * Λ ^ 3, c / Real.sqrt Λ, d₀, by positivity, by positivity, fun ι _ p s B v hs hs0 hp => ?_⟩
  set x := Em.emb ι v with hx
  have hemb : Em.emb ι (funOf φ (T.stepH ι) v) = funOf φ (S.Kheat ω fun _ : ι => 1) x :=
    Em.emb_fun ι φ v hφ.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans hφ.2.1)) (hφ.2.1.trans fun E hE => lt_of_lt_of_le ha hE.1)
  rw [hemb]
  set K := funOf φ (S.Kheat ω fun _ : ι => 1) with hK
  have hstep : ∀ k, ‖S.step1 ι k‖ ≤ 1 := fun _ => RowsAux.heatN_norm _
  have hφB : Ultra.OpBdd fun k => funOf φ (S.step1 ι k) := ⟨1, fun k => norm_funOf_le _ h01⟩
  have h1 : K = Ultra.map ω fun k => funOf φ (S.step1 ι k) := by rw [hK, Kheat_one]; exact map_funOf_step1 hIn hω hφo
  have hoB := Ultra.opBdd_id.sub (opBdd_EB (S := S) (nbhd s B))
  have h2 : (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd s B)).comp (K.comp (S.KE ω B)) =
      Ultra.map ω fun k => (ContinuousLinearMap.id ℂ (S.L2 ι k) - S.EB k (nbhd s B)).comp ((funOf φ (S.step1 ι k)).comp (S.EB k B)) := by
    rw [h1]
    unfold ScalingSequence.KE
    rw [Ultra.map_comp _ _ hφB (opBdd_EB _), ← Ultra.map_id (E := fun k => S.L2 ι k), ← Ultra.map_sub _ _ Ultra.opBdd_id (opBdd_EB _), Ultra.map_comp _ _ hoB (hφB.comp (opBdd_EB _))]
  have h3 : ‖(ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd s B)).comp (K.comp (S.KE ω B))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) := by
    rw [h2]
    refine Ultra.norm_map_le _ (hoB.comp (hφB.comp (opBdd_EB _))) _ (hω ?_)
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact hql k hk ι p s Λ φ B hs hΛ hφ hp
  have h4 := ContinuousLinearMap.le_of_opNorm_le _ h3 x
  have h5 : c * Real.sqrt (s / Λ) = c / Real.sqrt Λ * Real.sqrt s := by rw [Real.sqrt_div hs0]; ring
  have h6 : K x - S.KE ω (nbhd s B) (K x) = (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd s B)).comp (K.comp (S.KE ω B)) x + (K (x - S.KE ω B x) - S.KE ω (nbhd s B) (K (x - S.KE ω B x))) := by
    change _ = (K (S.KE ω B x) - S.KE ω (nbhd s B) (K (S.KE ω B x))) + _
    simp only [map_sub]
    abel
  have h7 : ‖x‖ = ‖v‖ := (Em.emb ι).norm_map v
  rw [h6]
  refine (norm_add_le _ _).trans (add_le_add (h4.trans (le_of_eq ?_)) ((norm_sub_KE_le _ _).trans ?_))
  · rw [h5, h7]; ring
  · exact (K.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_funOf_le _ h01))

/-- `e^{-H}` fixes the vacuum. -/
lemma heat_vac : T.heat 1 T.vac = T.vac := by
  have h1 : cfc (fun x : ℝ => x - 1) (T.heat 1) T.vac = 0 := by
    refine cfc_heat_ae (by fun_prop) ?_
    rw [spec_vac]
    refine (ae_dirac_iff ?_).2 (by simp)
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hs := Fib.heat_selfAdjoint T
  rw [cfc_sub (fun x : ℝ => x) (fun _ => 1) (T.heat 1) continuous_id.continuousOn continuous_const.continuousOn, cfc_id' ℝ (T.heat 1), cfc_const_one ℝ (T.heat 1)] at h1
  exact sub_eq_zero.1 h1

/-- `e^{-H}` commutes with the translations. -/
lemma heat_U (a : Vec3) (x : T.H) : T.heat 1 (T.U a x) = T.U a (T.heat 1 x) := by
  have h := HR.clm_eq_of_form T (A := T.U (-a) ∘L T.heat 1 ∘L T.U a) (B := T.heat 1) (fun φ => by
    change ⟪φ, T.U (-a) (T.heat 1 (T.U a φ))⟫_ℂ = _
    rw [← HR.U_adjoint, T.spec_heat _ 1 zero_le_one, HR.spec_U_eq, T.spec_heat _ 1 zero_le_one]) x
  rw [← h]
  exact (HR.U_cancel_neg T a _).symm

lemma stepH_occ {ι : Type} [Fintype ι] : Commute (T.stepH ι) (T.occ (ι := ι)) := by
  change (T.stepH ι).comp (T.occ (ι := ι)) = (T.occ (ι := ι)).comp (T.stepH ι)
  rw [occ_eq, ScalingLimit.stepH, HT.map_comp, HT.map_comp]
  congr 1
  funext i
  refine ContinuousLinearMap.ext fun x => ?_
  change T.heat 1 (Qv T x) = Qv T (T.heat 1 x)
  have h1 : ⟪T.vac, T.heat 1 x⟫_ℂ = ⟪T.vac, x⟫_ℂ := by
    have h2 := (Fib.heat_selfAdjoint T).isSymmetric T.vac x
    change ⟪T.heat 1 T.vac, x⟫_ℂ = ⟪T.vac, T.heat 1 x⟫_ℂ at h2
    rw [← h2, heat_vac]
  rw [Qv_apply, Qv_apply, map_sub, map_smul, heat_vac, h1]

lemma funOf_occupied {ι : Type} [Fintype ι] (φ : ℝ → ℝ) {v : T.HH ι} (hv : T.Occupied v) : T.Occupied (funOf φ (T.stepH ι) v) := by
  have h1 : Commute (funOf φ (T.stepH ι)) (T.occ (ι := ι)) := stepH_occ.cfc_real _
  have h2 := congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h1.eq
  change funOf φ (T.stepH ι) (T.occ v) = T.occ (funOf φ (T.stepH ι) v) at h2
  rw [ScalingLimit.Occupied, ← h2, show T.occ v = v from hv]

lemma funOf_energies {ι : Type} [Fintype ι] {Λ a b : ℝ} {φ : ℝ → ℝ} (hφ : φ ∈ Gevrey Λ a b) (v : T.HH ι) : EnergiesIn (T.stepH ι) (Set.Iic b) (funOf φ (T.stepH ι) v) := by
  intro g hg h0
  have hφo := continuous_ofEnergy hφ.1.continuous (gevrey_zero hφ)
  have hs : IsSelfAdjoint (T.stepH ι) := stepH_selfAdjoint
  have h2 : cfc g (T.stepH ι) * funOf φ (T.stepH ι) = 0 := by
    unfold funOf
    rw [← cfc_mul g (ofEnergy φ) (T.stepH ι) hg.continuousOn hφo.continuousOn]
    have h3 : (fun t => g t * ofEnergy φ t) = fun _ => (0 : ℝ) := funext fun t => by
      by_cases ht : t ≤ 0
      · unfold ofEnergy; rw [ite_eq_left ht, mul_zero]
      · have ht' := not_le.1 ht
        by_cases hE : -Real.log t ≤ b
        · have h4 := h0 _ hE
          rw [neg_neg, Real.exp_log ht'] at h4
          rw [h4, zero_mul]
        · unfold ofEnergy; rw [ite_eq_right ht, gevrey_zero hφ _ fun h => hE h.2, mul_zero]
    rw [h3, cfc_const_zero ℝ (T.stepH ι)]
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h2

/-- A function of the energy that vanishes above `3 m / 4` is zero on occupied vectors. -/
lemma cfc_below_gap {ι : Type} [Fintype ι] [Nonempty ι] {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x ≤ Real.exp (-(3 / 4 * T.m)), f x = 0) {v : T.HH ι} (hv : T.Occupied v) : cfc f (T.stepH ι) v = 0 := by
  have hs : IsSelfAdjoint (T.stepH ι) := stepH_selfAdjoint
  have hm := T.m_pos
  refine occupied_eq_zero (y := 3 / 4 * T.m) ?_ ?_ ?_
  · have h2 : Commute (cfc f (T.stepH ι)) (T.occ (ι := ι)) := stepH_occ.cfc_real _
    have h3 := congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h2.eq
    change cfc f (T.stepH ι) (T.occ v) = T.occ (cfc f (T.stepH ι) v) at h3
    rw [ScalingLimit.Occupied, ← h3, show T.occ v = v from hv]
  · intro g hg h1
    have h2 : cfc g (T.stepH ι) * cfc f (T.stepH ι) = 0 := by
      rw [← cfc_mul g f (T.stepH ι) hg.continuousOn hf.continuousOn, ← cfc_const_zero ℝ (T.stepH ι)]
      congr 1
      funext x
      by_cases hx : x ≤ Real.exp (-(3 / 4 * T.m))
      · rw [h0 x hx, mul_zero]
      · have hx1 : 0 < x := (Real.exp_pos _).trans (not_le.1 hx)
        have h3 := h1 (-Real.log x) (by
          have := (Real.le_log_iff_exp_le hx1).2 (not_le.1 hx).le
          exact neg_le.1 this)
        rw [neg_neg, Real.exp_log hx1] at h3
        rw [h3, zero_mul]
    exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h2
  · have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    nlinarith

/-- The cutoff does not change occupied vectors on whose energies it is one. -/
lemma funOf_fix {ι : Type} [Fintype ι] [Nonempty ι] {Λ a b y : ℝ} {φ : ℝ → ℝ} (hφ : φ ∈ Gevrey Λ a b) (h1 : ∀ x ∈ Set.Icc (T.m / 2) y, φ x = 1) {v : T.HH ι} (hv : T.Occupied v)
    (hE : EnergiesIn (T.stepH ι) (Set.Iic y) v) : funOf φ (T.stepH ι) v = v := by
  have hφo := continuous_ofEnergy hφ.1.continuous (gevrey_zero hφ)
  have hs : IsSelfAdjoint (T.stepH ι) := stepH_selfAdjoint
  have hm := T.m_pos
  obtain ⟨g, hg, hg1, hg0⟩ := exists_step (y₁ := T.m / 2) (y₂ := 3 / 4 * T.m) (by linarith)
  have hF : Continuous fun x => ofEnergy φ x - 1 := hφo.sub continuous_const
  have hF1 : Continuous fun x => (ofEnergy φ x - 1) * (1 - g x) := hF.mul (continuous_const.sub hg)
  have hF2 : Continuous fun x => (ofEnergy φ x - 1) * g x := hF.mul hg
  have e1 : cfc (fun x => (ofEnergy φ x - 1) * (1 - g x)) (T.stepH ι) v = 0 := cfc_below_gap hF1 (fun x hx => by rw [hg1 x hx, sub_self, mul_zero]) hv
  have e2 : cfc (fun x => (ofEnergy φ x - 1) * g x) (T.stepH ι) v = 0 := by
    refine hE _ hF2 fun E hEy => ?_
    have hEy' : E ≤ y := hEy
    by_cases hE2 : T.m / 2 ≤ E
    · rw [ofEnergy_exp, h1 E ⟨hE2, hEy'⟩, sub_self, zero_mul]
    · rw [hg0 _ (Real.exp_le_exp.2 (neg_le_neg (not_le.1 hE2).le)), mul_zero]
  have e3 : cfc (fun x => ofEnergy φ x - 1) (T.stepH ι) v = 0 := by
    have e4 : (fun x => ofEnergy φ x - 1) = fun x => (ofEnergy φ x - 1) * (1 - g x) + (ofEnergy φ x - 1) * g x := by funext x; ring
    rw [e4, cfc_add (a := T.stepH ι) (fun x => (ofEnergy φ x - 1) * (1 - g x)) (fun x => (ofEnergy φ x - 1) * g x) hF1.continuousOn hF2.continuousOn, _root_.add_apply, e1, e2, add_zero]
  rw [cfc_sub (ofEnergy φ) (fun _ => (1 : ℝ)) (T.stepH ι) hφo.continuousOn continuousOn_const, cfc_const_one ℝ (T.stepH ι)] at e3
  exact sub_eq_zero.1 e3

/-! ### States -/

section states
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma comp1_single (x : T.HH ι) : T.comp1 (sgl T x) = x := by
  have h := @famSingle_self S T (Idx.single ι) ()
  exact h x

lemma comp1_evolF (t : ℝ) (z : T.Fam (Idx.single ι)) : T.comp1 (T.evolF (Idx.single ι) t z) = T.evol t (T.comp1 z) := by
  have h := @evolF_apply S T (Idx.single ι)
  exact h t z ()

lemma fam_ext {v w : T.Fam (Idx.single ι)} (h : T.comp1 v = T.comp1 w) : v = w := by
  ext x
  exact h

lemma tsum_unit (f : Unit → ℝ) : ∑' w, f w = f () := tsum_eq_single () fun w hw => absurd rfl hw

lemma tailSq_single (B : Reg (Idx.single ι)) (v : T.Fam (Idx.single ι)) : tailSq Em B v = ‖Em.emb ι (T.comp1 v) - S.KE ω (ι := ι) (B ()) (Em.emb ι (T.comp1 v))‖ ^ 2 := tsum_unit _

lemma norm_single (v : T.Fam (Idx.single ι)) : ‖v‖ = ‖T.comp1 v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((norm_sq_fam v).trans (tsum_unit _))

/-- A family with one component. -/
lemma single_eta (v : T.Fam (Idx.single ι)) : v = sgl T (T.comp1 v) := fam_ext (comp1_single _).symm

lemma occupied_single {x : T.HH ι} (h : T.Occupied x) : ∀ w, T.Occupied (sgl T x w) := by
  have h1 : T.Occupied (T.comp1 (sgl T x)) := by rw [comp1_single]; exact h
  exact fun _ => h1

lemma energies_single {x : T.HH ι} {s : Set ℝ} (h : EnergiesIn (T.stepH ι) s x) : ∀ w, EnergiesIn (T.stepH ((Idx.single ι).ι w)) s (sgl T x w) := by
  have h1 : EnergiesIn (T.stepH ι) s (T.comp1 (sgl T x)) := by rw [comp1_single]; exact h
  exact fun _ => h1

lemma ev_zero (t : ℝ) : ev T (0 : T.HH ι) t = 0 := (congrArg (T.evolF (Idx.single ι) t) (map_zero (sgl T))).trans (map_zero _)

lemma tendsto_poly_exp {C c : ℝ} (hc : 0 < c) : ∀ᶠ t : ℝ in atTop, C * t ^ 4 * Real.exp (-(c * t ^ (1 / 2 : ℝ))) ≤ Real.exp (-(1 * t ^ (1 / 20 : ℝ))) := by
  have h1 : Tendsto (fun t : ℝ => t ^ (9 / 20 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have e1 := (isLittleO_exp_neg_mul_rpow_atTop (half_pos hc) (-8)).comp_tendsto (tendsto_rpow_atTop (y := (1 / 2 : ℝ)) (by norm_num))
  have e2 := e1.bound (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [e2, h1.eventually_ge_atTop (2 / c), eventually_gt_atTop 0] with t a1 a2 h0
  simp only [Function.comp] at a1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), ← Real.rpow_mul h0.le] at a1
  have h3 : t ^ ((1 / 2 : ℝ) * (-8)) = (t ^ 4)⁻¹ := by
    rw [show (1 / 2 : ℝ) * (-8) = -(4 : ℕ) by norm_num, Real.rpow_neg h0.le, Real.rpow_natCast]
  rw [h3] at a1
  have h4 : t ^ (1 / 2 : ℝ) = t ^ (9 / 20 : ℝ) * t ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add h0]; norm_num
  have h5 : 1 * t ^ (1 / 20 : ℝ) ≤ c / 2 * t ^ (1 / 2 : ℝ) := by
    rw [h4, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hc] at a2; linarith
  have h6 : Real.exp (-(c * t ^ (1 / 2 : ℝ))) = Real.exp (-(c / 2) * t ^ (1 / 2 : ℝ)) * Real.exp (-(c / 2 * t ^ (1 / 2 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  rw [h6]
  have h7 : 0 < t ^ 4 := by positivity
  have h8 : C * t ^ 4 * Real.exp (-(c / 2) * t ^ (1 / 2 : ℝ)) ≤ 1 := by
    have b1 : C * t ^ 4 * Real.exp (-(c / 2) * t ^ (1 / 2 : ℝ)) ≤ |C| * t ^ 4 * (1 / (|C| + 1) * (t ^ 4)⁻¹) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h7.le) (Real.exp_pos _).le).trans ?_
      exact mul_le_mul_of_nonneg_left a1 (by positivity)
    refine b1.trans ?_
    have b2 : |C| * t ^ 4 * (1 / (|C| + 1) * (t ^ 4)⁻¹) = |C| / (|C| + 1) := by field_simp
    rw [b2, div_le_one (by positivity)]
    linarith
  calc C * t ^ 4 * (Real.exp (-(c / 2) * t ^ (1 / 2 : ℝ)) * Real.exp (-(c / 2 * t ^ (1 / 2 : ℝ)))) = (C * t ^ 4 * Real.exp (-(c / 2) * t ^ (1 / 2 : ℝ))) * Real.exp (-(c / 2 * t ^ (1 / 2 : ℝ))) := by ring
    _ ≤ 1 * Real.exp (-(c / 2 * t ^ (1 / 2 : ℝ))) := mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.2 (neg_le_neg h5)

variable (ι) in
/-- **The cutoff of a state is a state**, on slightly larger balls and with the energies of the cutoff. -/
lemma cut_state (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a b Λ : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {φ : ℝ → ℝ} (hφ : φ ∈ Gevrey Λ a b) (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∀ᶠ t : ℝ in atTop, ∀ (v : T.Fam (Idx.single ι)) (Y' q : ℝ), IsState Em c t Y' q (fun _ => {x | dist x.2 0 ≤ 2 * t ^ (1 + δ)}) v →
      IsState Em c' t b q (mid δ t (Idx.single ι)) (sgl T (funOf φ (T.stepH ι) (T.comp1 v))) := by
  obtain ⟨C, c₁, d₀, hC, hc₁, h⟩ := cut_tail Em hIn hω ha hab hΛ hφ h01
  have hcm : 0 < min c 1 := lt_min hc one_pos
  obtain ⟨L₀, -, hL₀⟩ := exists_absorb 2 (min c 1) hcm
  refine ⟨min c 1 / 2, by positivity, ?_⟩
  filter_upwards [tendsto_poly_exp (C := C * (Fintype.card ι * 100)) hc₁, eventually_ge_atTop L₀, eventually_ge_atTop 1, eventually_ge_atTop d₀] with t a1 a2 a3 a4 v Y' q hv
  have ht0 : 0 < t := one_pos.trans_le a3
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  set r := t ^ (1 + δ) with hr
  have hr1 : t ≤ r := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le a3 (by linarith)
  have hr2 : r ≤ t ^ 2 := by
    rw [← Real.rpow_natCast t 2]
    exact Real.rpow_le_rpow_of_exponent_le a3 (by push_cast; linarith)
  have hr0 : 0 < r := by positivity
  set B : Set (ι × Plane) := {x | dist x.2 0 ≤ 2 * r} with hB
  have hcov := covered_ball ι (r := 2 * r) (m := ⌈2 * r⌉₊) (Nat.le_ceil _)
  have hvn : ‖T.comp1 v‖ ≤ q := by rw [← norm_single]; exact hv.norm
  have h1 := h ι _ r B (T.comp1 v) (a4.trans hr1) hr0.le hcov
  have h2 : ‖Em.emb ι (T.comp1 v) - S.KE ω B (Em.emb ι (T.comp1 v))‖ ≤ q * Real.exp (-(c * t ^ (1 / 20 : ℝ))) := by
    have b1 := hv.tail
    rw [tailSq_single] at b1
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 b1
  have hsub : nbhd r B ⊆ mid δ t (Idx.single ι) () := by
    rintro x ⟨y, hy, hxy⟩
    have b1 : dist y 0 ≤ 2 * r := hy
    change dist x.2 0 ≤ 3 * r
    linarith [dist_triangle x.2 y 0]
  have hp : ((Fintype.card ι * (2 * ⌈2 * r⌉₊ + 1) ^ 2 : ℕ) : ℝ) ≤ Fintype.card ι * 100 * t ^ 4 := by
    push_cast
    have b1 : (⌈2 * r⌉₊ : ℝ) ≤ 2 * r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have b2 : (2 * (⌈2 * r⌉₊ : ℝ) + 1) ≤ 10 * t ^ 2 := by
      have : 1 ≤ t ^ 2 := one_le_pow₀ a3
      nlinarith
    have b3 : (2 * (⌈2 * r⌉₊ : ℝ) + 1) ^ 2 ≤ (10 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) b2 2
    calc (Fintype.card ι : ℝ) * (2 * (⌈2 * r⌉₊ : ℝ) + 1) ^ 2 ≤ Fintype.card ι * (10 * t ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : C * ((Fintype.card ι * (2 * ⌈2 * r⌉₊ + 1) ^ 2 : ℕ) : ℝ) * Real.exp (-(c₁ * Real.sqrt r)) ≤ Real.exp (-(1 * t ^ (1 / 20 : ℝ))) := by
    refine le_trans ?_ a1
    have b1 : t ^ (1 / 2 : ℝ) ≤ Real.sqrt r := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow ht0.le hr1 (by norm_num)
    calc _ ≤ C * (Fintype.card ι * 100 * t ^ 4) * Real.exp (-(c₁ * t ^ (1 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  have hfin : ‖Em.emb ι (funOf φ (T.stepH ι) (T.comp1 v)) - S.KE ω (ι := ι) (mid δ t (Idx.single ι) ()) (Em.emb ι (funOf φ (T.stepH ι) (T.comp1 v)))‖ ≤ q * Real.exp (-(min c 1 / 2 * t ^ (1 / 20 : ℝ))) := by
    refine (norm_sub_KE_mono hsub _).trans (h1.trans ?_)
    have ht20 : 0 ≤ t ^ (1 / 20 : ℝ) := by positivity
    have b1 : Real.exp (-(1 * t ^ (1 / 20 : ℝ))) ≤ Real.exp (-(min c 1 * t ^ (1 / 20 : ℝ))) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) ht20))
    have b2 : Real.exp (-(c * t ^ (1 / 20 : ℝ))) ≤ Real.exp (-(min c 1 * t ^ (1 / 20 : ℝ))) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) ht20))
    calc _ ≤ Real.exp (-(min c 1 * t ^ (1 / 20 : ℝ))) * q + q * Real.exp (-(min c 1 * t ^ (1 / 20 : ℝ))) :=
          add_le_add (mul_le_mul (h3.trans b1) hvn (norm_nonneg _) (Real.exp_pos _).le) (h2.trans (mul_le_mul_of_nonneg_left b2 hq))
      _ = q * (2 * Real.exp (-(min c 1 * t ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hL₀ t a2) hq
  have hself := comp1_single (T := T) (funOf φ (T.stepH ι) (T.comp1 v))
  exact
    { occupied := occupied_single (funOf_occupied φ (hv.occupied ()))
      energy := ⟨sgl T (funOf φ (T.stepH ι) (T.comp1 v)), energies_single (funOf_energies hφ _), by rw [sub_self, norm_zero]; positivity⟩
      norm := ((sgl T).norm_map _).trans_le
        (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_funOf_le _ h01))).trans hvn)
      summable := by
        have : Finite (Idx.single ι).W := inferInstanceAs (Finite Unit)
        exact Summable.of_finite
      tail := by
        rw [tailSq_single, hself]
        exact pow_le_pow_left₀ (norm_nonneg _) hfin 2 }

/-- **The evolution of a vector is asymptotically a state**, with every bound of the energies above the one of the vector. -/
theorem as_evol {P : CalcParam} [Nonempty ι] (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) {u : T.HH ι} (hu : T.Occupied u) {y y' : ℝ} (hy : y < y') (hyY : y ≤ P.Y / 8) (hE : EnergiesIn (T.stepH ι) (Set.Iic y) u) :
    AS Em P.δ y' (ev T u) := by
  have hm0 := T.m_pos
  by_cases hmy : y < T.m
  · -- there is no such vector
    have h0 : u = 0 := occupied_eq_zero hu hE (by
      have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      nlinarith)
    refine fun ε hε => ⟨1, one_pos, 0, Eventually.of_forall fun t => ⟨0, ?_, ?_⟩⟩
    · exact
        { occupied := fun w => map_zero _
          energy := ⟨0, fun w => energies_zero _ _, by simp⟩
          norm := by simp
          summable := by simp
          tail := by unfold tailSq; simp }
    · rw [h0, ev_zero, sub_zero, norm_zero]; exact hε.le
  have hmy' := not_lt.1 hmy
  have hδ1 : P.δ ≤ 1 := by
    have h1 := P.δ_small
    have h2 := P.δ_pos
    have h3 : 1 ≤ 1 + P.Y / P.m := by have := P.m_pos; have := P.m_pos.trans_le P.Y_large; linarith [div_pos this P.m_pos]
    have h4 : (1 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ h3
    nlinarith
  obtain ⟨Λ, φ, hΛ, hφ, h01, hφ1⟩ := exists_gevrey_cutoff (T.m / 4) (T.m / 2) y y' (by linarith) (by linarith) hy
  set u₀ : T.Fam (Idx.single ι) := sgl T u with hu₀
  have hself : T.comp1 u₀ = u := comp1_single u
  intro ε hε
  obtain ⟨u', c', t₀, hc', hu', -, hst⟩ := late_states (Em := Em) hIn hω hm ι u₀ (by rw [hself]; exact hu) y hyY (by rw [hself]; exact hE) (ε / 2) (half_pos hε)
  obtain ⟨c'', hc'', hcut⟩ := cut_state Em ι hIn.lattice hω P.δ_pos hδ1 (by linarith) (by linarith) hΛ hφ h01 hc'
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(t ^ (P.δ / 5)))) atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (by linarith [P.δ_pos]))
  refine ⟨c'', hc'', ‖u₀‖ + 1, ?_⟩
  filter_upwards [hcut, hexp.eventually_lt_const (half_pos hε), eventually_ge_atTop t₀, eventually_ge_atTop 0] with t a1 a2 a3 a4
  obtain ⟨u'', hu1, hu2⟩ := hst t a3 t a4 (by linarith)
  refine ⟨_, a1 u'' _ _ hu1, ?_⟩
  -- the cutoff commutes with the evolution and fixes `u`
  have hcomm : Commute (T.stepH ι) (T.evol (ι := ι) t) := by
    change (T.stepH ι).comp (T.evol t) = (T.evol t).comp (T.stepH ι)
    rw [ScalingLimit.stepH, ScalingLimit.evol, HT.map_comp, HT.map_comp]
    congr 1
    funext i
    exact ContinuousLinearMap.ext fun x => heat_U _ x
  have h1 : funOf φ (T.stepH ι) (T.evol t u) = T.evol t u := by
    have h2 : Commute (funOf φ (T.stepH ι)) (T.evol (ι := ι) t) := hcomm.cfc_real _
    have h3 := congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L u) h2.eq
    change funOf φ (T.stepH ι) (T.evol t u) = T.evol t (funOf φ (T.stepH ι) u) at h3
    rw [h3, funOf_fix hφ hφ1 hu hE]
  have h2 : ev T u t = sgl T (funOf φ (T.stepH ι) (T.evol t u)) := by
    rw [h1]
    have h3 : T.comp1 (ev T u t) = T.evol t u := (comp1_evolF t u₀).trans (congrArg (T.evol t) hself)
    rw [← h3]
    exact single_eta _
  have h5 : ev T u t - sgl T (funOf φ (T.stepH ι) (T.comp1 u'')) = sgl T (funOf φ (T.stepH ι) (T.evol t u - T.comp1 u'')) := by rw [h2, map_sub, map_sub]
  rw [h5]
  refine ((sgl T).norm_map _).trans_le ?_
  refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_funOf_le _ h01)).trans ?_)
  have h3 : T.evol t u - T.comp1 u'' = T.comp1 (T.evolF (Idx.single ι) t u₀ - u'') := by
    have h6 : T.comp1 (T.evolF (Idx.single ι) t u₀) = T.evol t u := (comp1_evolF t u₀).trans (congrArg (T.evol t) hself)
    rw [← h6]; rfl
  rw [h3, ← norm_single]
  have h4 : ‖T.evolF (Idx.single ι) t u₀ - T.evolF (Idx.single ι) t u'‖ ≤ ε / 2 := by rw [← map_sub, norm_evolF]; exact hu'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)

end states

end IsingCompleteness.VelMain
