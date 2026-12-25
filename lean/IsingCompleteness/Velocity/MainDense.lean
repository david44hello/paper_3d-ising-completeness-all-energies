-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainLocal

/-!
# Strongly localized vectors: energy cutoffs, translations, density
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-! ### Functions of the energy -/

lemma continuous_ofEnergy {F : ℝ → ℝ} {a b : ℝ} (hF : Continuous F) (h0 : ∀ x, x ∉ Set.Icc a b → F x = 0) : Continuous (ofEnergy F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x < Real.exp (-b)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds hx] with z hz
    unfold ofEnergy
    split_ifs with h
    · rfl
    · refine (h0 _ fun hm => ?_).symm
      have h1 := Real.log_lt_log (not_le.1 h) hz
      rw [Real.log_exp] at h1
      linarith [hm.2]
  · have hx0 : 0 < x := (Real.exp_pos _).trans_le (not_lt.1 hx)
    refine (hF.continuousAt.comp (Real.continuousAt_log hx0.ne').neg).congr ?_
    filter_upwards [eventually_gt_nhds hx0] with z hz
    unfold ofEnergy
    rw [ite_eq_right (not_le.2 hz)]
    rfl

lemma ofEnergy_exp (F : ℝ → ℝ) (E : ℝ) : ofEnergy F (Real.exp (-E)) = F E := by
  unfold ofEnergy
  rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg]

/-- A function of the energy that vanishes almost everywhere for the spectral measure of `x` vanishes on `x`. -/
lemma cfc_heat_ae {x : T.H} {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ᵐ k ∂(T.spec x), g (Real.exp (-k.2.2)) = 0) : cfc g (T.heat 1) x = 0 := by
  have hsa : IsSelfAdjoint (cfc g (T.heat 1)) := cfc_predicate _ _
  have h1 : ⟪x, cfc (fun t => g t * g t) (T.heat 1) x⟫_ℂ = 0 := by
    rw [TraceclassAux.inner_cfc_heat T (f := fun t => g t * g t) (hg.mul hg)]
    rw [integral_congr_ae (h0.mono fun k hk => show g (Real.exp (-k.2.2)) * g (Real.exp (-k.2.2)) = 0 by rw [hk, mul_zero])]
    simp
  rw [cfc_mul g g (T.heat 1) hg.continuousOn hg.continuousOn] at h1
  have h2 : ⟪cfc g (T.heat 1) x, cfc g (T.heat 1) x⟫_ℂ = 0 := by
    rw [← h1]
    exact hsa.isSymmetric x _
  exact inner_self_eq_zero.1 h2

/-- The converse: if the energies are bounded in the sense of the functional calculus, they are bounded in the spectral measure. -/
lemma spec_of_cfc {x : T.H} {y : ℝ} (h : ∀ g : ℝ → ℝ, Continuous g → (∀ E ≤ y, g (Real.exp (-E)) = 0) → cfc g (T.heat 1) x = 0) :
    T.spec x {k | y < k.2.2} = 0 := by
  let g : ℝ → ℝ := fun t => max 0 (Real.exp (-y) - t)
  have hg : Continuous g := by fun_prop
  have h1 := TraceclassAux.inner_cfc_heat T hg x
  rw [h g hg fun E hE => max_eq_left (by have := Real.exp_le_exp.2 (neg_le_neg hE); linarith), inner_zero_right] at h1
  have h2 : ∫ k, g (Real.exp (-k.2.2)) ∂(T.spec x) = 0 := by exact_mod_cast h1.symm
  have h5 := (integral_eq_zero_iff_of_nonneg (f := fun k : Vec3 => g (Real.exp (-k.2.2))) (fun k => le_max_left _ _) (TraceclassAux.integrable_expE T hg x)).1 h2
  refine measure_mono_null (fun k (hk : y < k.2.2) => ?_) h5
  have h3 := Real.exp_lt_exp.2 (neg_lt_neg hk)
  have h4 : 0 < g (Real.exp (-k.2.2)) := lt_max_of_lt_right (by linarith)
  exact h4.ne'

/-- The energies of a vector orthogonal to the vacuum are at least the gap. -/
lemma ae_gap {x : T.H} (h0 : ⟪T.vac, x⟫_ℂ = 0) : ∀ᵐ k ∂(T.spec x), T.m ≤ k.2.2 := by
  have h1 : ∀ᵐ k ∂(T.spec x), ¬ mass k < T.m := measure_eq_zero_iff_ae_notMem.1 (T.gap x h0)
  filter_upwards [h1, TraceclassAux.energy_nonneg T x] with k hk hE
  exact (not_lt.1 hk).trans (LemCommutatorAux.mass_le hE)

/-! ### Coverings and cutoffs on the ultraproduct -/

lemma disc_covered (r : ℝ) : ∃ p : ℕ, Covered p (disc r) := by
  obtain ⟨t, -, hf, ht⟩ := (isCompact_closedBall (0 : Plane) r).finite_cover_balls one_pos
  have := hf.fintype
  refine ⟨Fintype.card t, fun j => ((), ((Fintype.equivFin t).symm j : Plane)), fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (ht (show x.2 ∈ Metric.closedBall (0 : Plane) r from hx))
  exact ⟨Fintype.equivFin t ⟨z, hz⟩, rfl, by simpa only [Equiv.symm_apply_apply] using (Metric.mem_ball.1 hxz).le⟩

lemma nbhd_disc (r s : ℝ) : nbhd s (disc r) ⊆ disc (r + s) := by
  rintro z ⟨y, hy, hz⟩
  have h1 : dist y 0 ≤ r := hy
  exact (dist_triangle _ y _).trans (by linarith)

section heat
variable {ι : Type} [Fintype ι]

lemma opBdd_heat (t : ι → ℝ) : Ultra.OpBdd fun k => S.heatN k fun i => ⌈t i * S.R k⌉₊ := ⟨1, fun _ => RowsAux.heatN_norm _⟩

lemma norm_Kheat_le (t : ι → ℝ) (v : S.KK ω ι) : ‖S.Kheat ω t v‖ ≤ ‖v‖ := by
  have h1 : ‖S.Kheat ω t‖ ≤ 1 := Ultra.norm_map_le _ (opBdd_heat t) 1 (Eventually.of_forall fun _ => RowsAux.heatN_norm _)
  have h2 := ContinuousLinearMap.le_of_opNorm_le _ h1 v
  rwa [one_mul] at h2

lemma Kheat_one : S.Kheat ω (fun _ : ι => (1 : ℝ)) = Ultra.map ω fun k => S.step1 ι k := by
  unfold ScalingSequence.Kheat ScalingSequence.step1
  congr 1
  funext k
  simp

lemma selfAdjoint_Kheat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (t : ι → ℝ) : IsSelfAdjoint (S.Kheat ω t) := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  refine (Ultra.map_nonneg _ (opBdd_heat t) (hω ?_)).isSelfAdjoint
  filter_upwards [eventually_ge_atTop k₀] with k hk using (hk₀ k hk ι).heat_pos _

/-- Functions of the energy pass to the ultraproduct also if the operators are self-adjoint for large scales only. -/
lemma map_cfc_ev {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)] (A : ∀ k, E k →L[ℂ] E k) (hA : ∀ k, ‖A k‖ ≤ 1)
    (hs : ∀ᶠ k in (ω : Filter ℕ), IsSelfAdjoint (A k)) {g : ℝ → ℝ} (hg : Continuous g) : cfc g (Ultra.map ω A) = Ultra.map ω fun k => cfc g (A k) := by
  classical
  let A' : ∀ k, E k →L[ℂ] E k := fun k => if IsSelfAdjoint (A k) then A k else 0
  have hA1 : ∀ k, ‖A' k‖ ≤ 1 := fun k => by
    simp only [A']
    split_ifs
    · exact hA k
    · rw [norm_zero]; exact zero_le_one
  have hAs : ∀ k, IsSelfAdjoint (A' k) := fun k => by
    simp only [A']
    split_ifs with h
    · exact h
    · exact star_zero _
  have hev : ∀ᶠ k in (ω : Filter ℕ), A' k = A k := hs.mono fun k hk => ite_eq_left hk
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le g hg 1
  have h1 : Ultra.map ω A = Ultra.map ω A' := by
    refine Ultra.map_congr _ _ ⟨1, hA⟩ ⟨1, hA1⟩ ?_
    refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
    change (0 : ℝ) = ‖A k - A' k‖
    rw [hk, sub_self, norm_zero]
  have h2 : Ultra.map ω (fun k => cfc g (A k)) = Ultra.map ω fun k => cfc g (A' k) := by
    refine Ultra.map_congr _ _ ⟨D, fun k => hD _ _ (hA k)⟩ ⟨D, fun k => hD _ _ (hA1 k)⟩ ?_
    refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
    change (0 : ℝ) = ‖cfc g (A k) - cfc g (A' k)‖
    rw [hk, sub_self, norm_zero]
  rw [h1, h2]
  exact Ultra.map_cfc A' ⟨1, hA1⟩ hAs 1 hA1 g hg

lemma map_funOf_step1 (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) :
    funOf F (Ultra.map ω fun k => S.step1 ι k) = Ultra.map ω fun k => funOf F (S.step1 ι k) := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  refine map_cfc_ev (fun k => S.step1 ι k) (fun _ => RowsAux.heatN_norm _) (hω ?_) hF
  filter_upwards [eventually_ge_atTop k₀] with k hk using ((hk₀ k hk ι).heat_pos _).isSelfAdjoint

end heat

/-- **A strongly localized vector**: energies between the gap and `y`, and a part outside of the ball of radius `r + s` of at most `C e^{-c √s}`. -/
structure Strong (y : ℝ) (x : T.H) : Prop where
  vac : ⟪T.vac, x⟫_ℂ = 0
  energy : T.spec x {k | y < k.2.2} = 0
  tail : ∃ r C c d₀ : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ s ≥ d₀, ‖Em.emb Unit (up T x) - S.KE ω (disc (r + s)) (Em.emb Unit (up T x))‖ ≤ C * Real.exp (-(c * Real.sqrt s))

/-- **Strongly localized vectors are dense** among the vectors that are orthogonal to the vacuum and have energies at most `y`; the energies of the approximation are at most `2 y`. -/
theorem exists_strong (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop)
    (hQ : ∀ B : Set (Unit × Plane), Bornology.IsBounded (Prod.snd '' B) → ∃ Q : S.KK ω Unit → T.HH Unit, ∀ f, Em.emb Unit (Q f) = S.Kheat ω (fun _ => 1) (S.KE ω B f))
    {x : T.H} {y : ℝ} (h0 : ⟪T.vac, x⟫_ℂ = 0) (hy : T.m ≤ y) (hE : T.spec x {k | y < k.2.2} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' : T.H, Strong Em (2 * y) x' ∧ ‖x - x'‖ ≤ ε := by
  have hm0 := T.m_pos
  obtain ⟨Λ, φ, hΛ, hφ, -, hφ1⟩ := exists_gevrey_cutoff (T.m / 2) T.m y (2 * y) (by linarith) hy (by linarith)
  have hφz : ∀ E, E ∉ Set.Icc (T.m / 2) (2 * y) → φ E = 0 := fun E hE => image_eq_zero_of_notMem_tsupport fun h => hE (hφ.2.1 h)
  -- `ψ(E) = φ(E) e^E`
  let ψ : ℝ → ℝ := fun E => φ E * Real.exp E
  have hψc : Continuous ψ := hφ.1.continuous.mul Real.continuous_exp
  have hψz : ∀ E, E ∉ Set.Icc (T.m / 2) (2 * y) → ψ E = 0 := fun E hE => by simp only [ψ]; rw [hφz E hE, zero_mul]
  have hψs : tsupport ψ ⊆ Set.Icc (T.m / 2) (2 * y) := closure_minimal (fun E hE => by_contra fun h => hE (hψz E h)) isClosed_Icc
  have hφo := continuous_ofEnergy hφ.1.continuous hφz
  have hψo := continuous_ofEnergy hψc hψz
  have hmul : ∀ t, ofEnergy ψ t * t = ofEnergy φ t := fun t => by
    unfold ofEnergy
    split_ifs with h
    · rw [zero_mul]
    · simp only [ψ]
      rw [mul_assoc, Real.exp_neg, Real.exp_log (not_le.1 h), inv_mul_cancel₀ (not_le.1 h).ne', mul_one]
  set Ψ : T.H →L[ℂ] T.H := cfc (ofEnergy ψ) (T.heat 1) with hΨ
  have hheat : IsSelfAdjoint (T.heat 1) := TraceclassAux.heat_selfAdjoint T
  have hΨh : ∀ v, Ψ (T.heat 1 v) = cfc (ofEnergy φ) (T.heat 1) v := fun v => by
    have h1 : cfc (ofEnergy φ) (T.heat 1) = cfc (ofEnergy ψ) (T.heat 1) * T.heat 1 := by
      have h2 := cfc_mul (ofEnergy ψ) (fun t => t) (T.heat 1) hψo.continuousOn continuousOn_id
      rw [cfc_id' ℝ (T.heat 1) hheat] at h2
      rw [← h2]
      exact congrArg (fun f => cfc f (T.heat 1)) (funext fun t => (hmul t).symm)
    rw [h1]; rfl
  -- `x = Ψ (e^{-H} x)`
  have hx : Ψ (T.heat 1 x) = x := by
    have h1 : cfc (fun t => ofEnergy φ t - 1) (T.heat 1) x = 0 := by
      refine cfc_heat_ae (hφo.sub continuous_const) ?_
      have h2 : ∀ᵐ k ∂(T.spec x), ¬ y < k.2.2 := measure_eq_zero_iff_ae_notMem.1 hE
      filter_upwards [h2, ae_gap h0] with k hk1 hk2
      rw [ofEnergy_exp, hφ1 _ ⟨hk2, not_lt.1 hk1⟩, sub_self]
    rw [cfc_sub (ofEnergy φ) (fun _ => (1 : ℝ)) (T.heat 1) hφo.continuousOn continuousOn_const, cfc_const_one ℝ (T.heat 1) hheat] at h1
    rw [hΨh]
    exact sub_eq_zero.1 h1
  -- the choice of the ball
  have hδ : 0 < ε / (‖Ψ‖ + 1) := by positivity
  obtain ⟨r, hr⟩ := near_all Em hIn hω x hδ
  have hr' := hr r le_rfl
  set f := Em.emb Unit (up T x) with hf
  have hbdd : Bornology.IsBounded (Prod.snd '' disc r) := (Metric.isBounded_closedBall (x := (0 : Plane)) (r := r)).subset (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  obtain ⟨Q, hQ'⟩ := hQ (disc r) hbdd
  set w : T.H := (up T).symm (Q f) with hw
  have hwe : Em.emb Unit (up T w) = S.Kheat ω (fun _ => 1) (S.KE ω (disc r) f) := by rw [hw, LinearIsometryEquiv.apply_symm_apply, hQ']
  have hheat1 : T.heatH (fun _ : Unit => (1 : ℝ)) (up T x) = up T (T.heat 1 x) := map_up _ _
  have hxe : Em.emb Unit (up T (T.heat 1 x)) = S.Kheat ω (fun _ => 1) f := by
    rw [← hheat1, Em.emb_heat Unit _ _ fun _ => zero_le_one]
  have hd : ‖T.heat 1 x - w‖ ≤ ε / (‖Ψ‖ + 1) := by
    rw [← (up T).norm_map, ← (Em.emb Unit).norm_map, map_sub, map_sub, hxe, hwe, ← map_sub]
    exact (norm_Kheat_le _ _).trans hr'
  -- the vector
  have hfun : ∀ v : T.H, up T (Ψ v) = funOf ψ (T.stepH Unit) (up T v) := fun v => (cfc_stepH hψo v).symm
  have hemb : Em.emb Unit (up T (Ψ w)) = funOf φ (S.Kheat ω fun _ : Unit => 1) (S.KE ω (disc r) f) := by
    rw [hfun, Em.emb_fun Unit ψ _ hψc (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans hψs)) (hψs.trans fun E hE => lt_of_lt_of_le (half_pos hm0) hE.1), hwe]
    have hK : IsSelfAdjoint (S.Kheat ω fun _ : Unit => (1 : ℝ)) := selfAdjoint_Kheat hIn hω _
    have h1 : cfc (ofEnergy φ) (S.Kheat ω fun _ : Unit => 1) = cfc (ofEnergy ψ) (S.Kheat ω fun _ : Unit => 1) * S.Kheat ω fun _ : Unit => 1 := by
      have h2 := cfc_mul (ofEnergy ψ) (fun t => t) (S.Kheat ω fun _ : Unit => 1) hψo.continuousOn continuousOn_id
      rw [cfc_id' ℝ (S.Kheat ω fun _ : Unit => 1) hK] at h2
      rw [← h2]
      exact congrArg (fun f => cfc f (S.Kheat ω fun _ : Unit => 1)) (funext fun t => (hmul t).symm)
    unfold funOf
    rw [h1]; rfl
  refine ⟨Ψ w, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h1 : Ψ T.vac = 0 := by
      refine cfc_heat_ae hψo ?_
      rw [spec_vac]
      refine (ae_dirac_iff (measurableSet_eq_fun ((hψo.comp (by fun_prop : Continuous fun k : Vec3 => Real.exp (-k.2.2))).measurable) measurable_const)).2 ?_
      change ofEnergy ψ (Real.exp (-(0 : Vec3).2.2)) = 0
      rw [ofEnergy_exp]
      exact hψz _ fun h => absurd h.1 (not_le.2 (half_pos hm0))
    have hsa : IsSelfAdjoint Ψ := cfc_predicate _ _
    have h2 := hsa.isSymmetric T.vac w
    refine h2.symm.trans ?_
    change ⟪Ψ T.vac, w⟫_ℂ = 0
    rw [h1, inner_zero_left]
  · refine spec_of_cfc fun g hg h1 => ?_
    have h2 : cfc g (T.heat 1) * Ψ = 0 := by
      rw [hΨ, ← cfc_mul g (ofEnergy ψ) (T.heat 1) hg.continuousOn hψo.continuousOn]
      have h3 : (fun t => g t * ofEnergy ψ t) = fun _ => (0 : ℝ) := funext fun t => by
        by_cases ht : t ≤ 0
        · unfold ofEnergy; rw [ite_eq_left ht, mul_zero]
        · have ht' := not_le.1 ht
          by_cases hE : -Real.log t ≤ 2 * y
          · have h4 := h1 _ hE
            rw [neg_neg, Real.exp_log ht'] at h4
            rw [h4, zero_mul]
          · unfold ofEnergy; rw [ite_eq_right ht, hψz _ fun h => hE h.2, mul_zero]
      rw [h3, cfc_const_zero ℝ (T.heat 1)]
    exact congrArg (fun L : T.H →L[ℂ] T.H => L w) h2
  · obtain ⟨C, c, d₀, k₀, hC, hc, hql⟩ := lem_ql_fun T hIn (T.m / 2) (2 * y) (half_pos hm0) (by linarith)
    obtain ⟨p, hp⟩ := disc_covered r
    have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
    refine ⟨r, C * p * Λ ^ 3 * ‖f‖, c / Real.sqrt Λ, max d₀ 0, by positivity, by positivity, fun s hs => ?_⟩
    have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
    rw [hemb]
    refine (norm_sub_KE_mono (nbhd_disc r s) _).trans ?_
    have hstep : ∀ k, ‖S.step1 Unit k‖ ≤ 1 := fun _ => RowsAux.heatN_norm _
    have hφB : Ultra.OpBdd fun k => funOf φ (S.step1 Unit k) := by
      obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le (ofEnergy φ) hφo 1
      exact ⟨D, fun k => hD _ _ (hstep k)⟩
    have h1 : funOf φ (S.Kheat ω fun _ : Unit => 1) = Ultra.map ω fun k => funOf φ (S.step1 Unit k) := by
      rw [Kheat_one]
      exact map_funOf_step1 hIn hω hφo
    have hoB := Ultra.opBdd_id.sub (opBdd_EB (S := S) (nbhd s (disc r)))
    have h2 : (ContinuousLinearMap.id ℂ (S.KK ω Unit) - S.KE ω (nbhd s (disc r))).comp ((funOf φ (S.Kheat ω fun _ : Unit => 1)).comp (S.KE ω (disc r))) =
        Ultra.map ω fun k => (ContinuousLinearMap.id ℂ (S.L2 Unit k) - S.EB k (nbhd s (disc r))).comp ((funOf φ (S.step1 Unit k)).comp (S.EB k (disc r))) := by
      rw [h1]
      unfold ScalingSequence.KE
      rw [Ultra.map_comp _ _ hφB (opBdd_EB _), ← Ultra.map_id (E := fun k => S.L2 Unit k), ← Ultra.map_sub _ _ Ultra.opBdd_id (opBdd_EB _), Ultra.map_comp _ _ hoB (hφB.comp (opBdd_EB _))]
    have h3 : ‖(ContinuousLinearMap.id ℂ (S.KK ω Unit) - S.KE ω (nbhd s (disc r))).comp ((funOf φ (S.Kheat ω fun _ : Unit => 1)).comp (S.KE ω (disc r)))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) := by
      rw [h2]
      refine Ultra.norm_map_le _ (hoB.comp (hφB.comp (opBdd_EB _))) _ (hω ?_)
      filter_upwards [eventually_ge_atTop k₀] with k hk
      exact hql k hk Unit p s Λ φ (disc r) ((le_max_left _ _).trans hs) hΛ hφ hp
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ h3 f
    refine h4.trans (le_of_eq ?_)
    rw [Real.sqrt_div hs0]
    have h5 : c * (Real.sqrt s / Real.sqrt Λ) = c / Real.sqrt Λ * Real.sqrt s := by ring
    rw [h5]; ring
  · have h1 : x - Ψ w = Ψ (T.heat 1 x - w) := by rw [map_sub, hx]
    rw [h1]
    refine (Ψ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg Ψ]

end IsingCompleteness.VelMain
