-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalValue

/-!
# Step 2: functions of the total mass do not change along a tower

`cut_total` is the statement for one cut (from `split_value` and `value_total`), `tower_total` the one for a tower over an admissible list, `step_total_proof` the statement `StepTotal`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

/-! ### Regular vectors see only the energies and momenta of clusters -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

theorem formF_agree {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (h₁ h₂ : 𝓢(Fin k → Vec3, ℂ)) {Y : ℝ} (hh : ∀ κ ∈ goods k T.m Y, hat h₁ κ = hat h₂ κ) (e : ι ≃ Fin k) {v : T.HH ι} (hv : Regular Y v) :
    formF e h₁ v = formF e h₂ v := by
  classical
  set L₁ := ∫ a : Fin k → Vec3, ‖a‖ ^ 1 * ‖h₁ a‖ with hL₁
  set L₂ := ∫ a : Fin k → Vec3, ‖a‖ ^ 1 * ‖h₂ a‖ with hL₂
  have hL₁0 : 0 ≤ L₁ := integral_nonneg fun _ => by positivity
  have hL₂0 : 0 ≤ L₂ := integral_nonneg fun _ => by positivity
  let W : ℝ := k * 3 * (L₁ + L₂) * ‖v‖ ^ 2 + 1
  have hW : 0 < W := by positivity
  have key : ∀ δ > 0, ‖formF e h₁ v - formF e h₂ v‖ ≤ δ * W := by
    intro δ hδ
    obtain ⟨n, ℬ, hℬ, hd, hu, hn, hc⟩ := exists_cells T.m Y ∅ hδ
    let x : (ι → Option (Fin n × Bool)) → T.HH ι := fun c => cellN T ℬ c v
    have hzero : ∀ c : ι → Option (Fin n × Bool), (∃ i, ℬ (c i) ⊆ (goodSet T.m Y)ᶜ) → x c = 0 := by
      rintro c ⟨i, hi⟩
      have hG' : MeasurableSet (goodSet T.m Y)ᶜ := (goodSet_closed T.m Y).measurableSet.compl
      have h3 : cellN T ℬ c (atF i (T.E (goodSet T.m Y)ᶜ) v) = x c := by
        rw [← ContinuousLinearMap.comp_apply, cellN_atF, E_comp (hℬ _) hG', Set.inter_eq_left.2 hi, ← cellN_update]
      rw [← h3, hv i, map_zero]
    have hcell : ∀ c, ‖formF e h₁ (x c) - formF e h₂ (x c)‖ ≤ δ * (k * 3 * (L₁ + L₂)) * ‖x c‖ ^ 2 := by
      intro c
      by_cases hbad : ∃ i, ℬ (c i) ⊆ (goodSet T.m Y)ᶜ
      · have h4 : ∀ h : 𝓢(Fin k → Vec3, ℂ), formF e h (0 : T.HH ι) = 0 := fun h => by simp [formF]
        rw [hzero c hbad, h4, h4, sub_self, norm_zero, norm_zero]
        simp
      push Not at hbad
      have hsome : ∀ i, ∃ p, c i = some p := fun i => by
        rcases h3 : c i with _ | p
        · exact absurd (by rw [h3, hn]) (hbad i)
        · exact ⟨p, rfl⟩
      choose p hp using hsome
      have hne : ∀ i, (ℬ (c i)).Nonempty := fun i => by
        by_contra h3
        rw [Set.not_nonempty_iff_eq_empty] at h3
        exact hbad i (by rw [h3]; exact Set.empty_subset _)
      choose b hb using hne
      have hgood : ∀ i, b i ∈ goodSet T.m Y := fun i => by
        have := hb i; rw [hp i] at this; exact (hc (p i).1 (p i).2).1 this
      have hsmall : ∀ i, ∀ κ ∈ ℬ (c i), ‖κ - b i‖ ≤ δ := fun i κ hκ => by
        have h3 := hb i
        rw [hp i] at h3 hκ
        exact (hc (p i).1 (p i).2).2.1 κ hκ (b i) h3
      have e1 := formF_on_cell (T := T) hℬ c b hδ.le hsmall e h₁ v
      have e2 := formF_on_cell (T := T) hℬ c b hδ.le hsmall e h₂ v
      rw [hh (fun j => b (e.symm j)) fun j => hgood _] at e1
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add e1 ((norm_sub_rev _ _).trans_le e2)).trans_eq ?_)
      ring
    rw [formF_cells hℬ hd hu e h₁ v, formF_cells hℬ hd hu e h₂ v, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hcell c).trans ?_)
    rw [← Finset.mul_sum, ← norm_cells hℬ hd hu v]
    simp only [W]
    nlinarith
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have h3 := key (ε / W) (by positivity)
  rwa [div_mul_cancel₀ _ hW.ne', ← zero_add ε] at h3

/-- On regular families `famOp h` depends only on the values of the transforms at energies and momenta of clusters. -/
theorem famOp_agree {J : Idx} {k₀ : ℕ} {Y : ℝ} {h₁ h₂ : ∀ k, 𝓢(Fin k → Vec3, ℂ)} (hh : ∀ k, 1 ≤ k → k ≤ k₀ → ∀ κ ∈ goods k T.m Y, hat (h₁ k) κ = hat (h₂ k) κ) {w : T.Fam J} (hw : RegFam Y k₀ w) :
    qf (famOp T J k₀ h₁) w = qf (famOp T J k₀ h₂) w := by
  refine ((famOp_hasSum J k₀ h₁ w).unique ((famOp_hasSum J k₀ h₂ w).congr_fun fun j => ?_))
  unfold famOpC
  split_ifs with hj
  · rw [qf_multOp, qf_multOp, formF_agree _ _ (hh _ hj.1 hj.2) _ (hw j).1]
  · rfl

/-! ### One factor -/

theorem ee_ph (x : ℝ) : ee x = HR.ph x := rfl

theorem formF_unit {k : ℕ} (e : Unit ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) (v : T.HH Unit) : formF e h v = ∫ κ, hat h (fun _ => κ) ∂(T.spec (HT.unique (ι := Unit) (E := fun _ => T.H) v)) := by
  set ψ : T.H := HT.unique (ι := Unit) (E := fun _ => T.H) v with hψ
  haveI := T.spec_finite ψ
  have h1 : ∀ a : Fin k → Vec3, ⟪v, motN T (fun i => a (e i)) v⟫_ℂ = ∫ κ, ee (∑ j, mink κ (a j)) ∂(T.spec ψ) := fun a => by
    have e1 : ⟪v, motN T (fun i => a (e i)) v⟫_ℂ = ⟪ψ, T.U (a (e ())) ψ⟫_ℂ := by
      rw [hψ, ← unique_map]
      exact ((HT.unique (ι := Unit) (E := fun _ => T.H)).inner_map_map _ _).symm
    have e2 : ∀ κ, ∑ j, mink κ (a j) = mink κ (a (e ())) := fun κ => by
      rw [← e.sum_comp]; exact Fintype.sum_unique _
    rw [e1, HR.spec_ph]
    simp only [e2, ee_ph]
  unfold formF hat
  simp only [h1, ← integral_const_mul]
  refine integral_integral_swap ?_
  refine (h.integrable.norm.mul_prod (integrable_const (1 : ℝ) (μ := T.spec ψ))).mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => ?_)
  · refine (h.continuous.comp continuous_fst).mul (ee_continuous.comp ?_)
    exact continuous_finset_sum _ fun j _ => HR.continuous_mink.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst))
  · change ‖h p.1 * ee (∑ j, mink p.2 (p.1 j))‖ ≤ ‖h p.1‖ * 1
    rw [norm_mul, ee_norm]

/-- For a regular vector with one factor the form of a function of the mass is the mean with the spectral measure. -/
theorem one_value {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {Y : ℝ} {g : ℝ → ℝ} {h : ∀ k, 𝓢(Fin k → Vec3, ℂ)} (hh : ∀ k, ∀ κ ∈ goods k T.m Y, hat (h k) κ = (g (mass (∑ j, κ j)) : ℂ)) {w : T.Fam Idx.one} (hw : ∀ j, Regular Y (w j)) :
    qf (famOp T Idx.one k₀ h) w = ∫ κ, g (mass κ) ∂(T.spec (vec w)) := by
  have hG' : MeasurableSet (goodSet T.m Y)ᶜ := (goodSet_closed T.m Y).measurableSet.compl
  have h1 : T.E (goodSet T.m Y)ᶜ (vec w) = 0 := by
    have h2 : atF (ι := Unit) () (T.E (goodSet T.m Y)ᶜ) = HT.map fun _ : Unit => T.E (goodSet T.m Y)ᶜ := by
      unfold atF; congr 1
    have h3 := hw () ()
    have h4 : HT.map (fun _ : Unit => T.E (goodSet T.m Y)ᶜ) (w ()) = 0 := (congrArg (fun A : T.HH Unit →L[ℂ] T.HH Unit => A (w ())) h2).symm.trans h3
    exact (unique_map (T.E (goodSet T.m Y)ᶜ) (w ())).symm.trans ((congrArg (HT.unique (ι := Unit) (E := fun _ => T.H)) h4).trans (map_zero _))
  have hae : ∀ᵐ κ ∂(T.spec (vec w)), κ ∈ goodSet T.m Y := by
    rw [ae_iff]; exact HR.spec_eq_zero T hG' h1
  have h3 : ∀ (k : ℕ) (e : Unit ≃ Fin k), (formF e (h k) (w ())).re = ∫ κ, g (mass κ) ∂(T.spec (vec w)) := fun k e => by
    rw [show formF e (h k) (w ()) = _ from formF_unit e (h k) (w ())]
    have h4 : ∫ κ, hat (h k) (fun _ => κ) ∂(T.spec (vec w)) = ∫ κ, (g (mass κ) : ℂ) ∂(T.spec (vec w)) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with κ hκ
      rw [hh k _ fun _ => hκ]
      have h5 : ∑ _j : Fin k, κ = κ := by rw [← e.sum_comp]; exact Fintype.sum_unique _
      rw [h5]
    change (∫ κ, hat (h k) (fun _ => κ) ∂(T.spec (vec w))).re = _
    rw [h4]
    exact (congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (f := fun κ => g (mass κ)) (μ := T.spec (vec w)))).trans (Complex.ofReal_re _)
  have hc : ∀ j : Idx.one.W, 1 ≤ Fintype.card (Idx.one.ι j) ∧ Fintype.card (Idx.one.ι j) ≤ k₀ := fun j => ⟨le_of_eq Fintype.card_unit.symm, le_of_eq_of_le Fintype.card_unit hk₀⟩
  have h2 : ∀ j : Idx.one.W, qf (famOpC T Idx.one k₀ h j) (w j) = ∫ κ, g (mass κ) ∂(T.spec (vec w)) := fun j => by
    unfold famOpC
    rw [if_pos (hc j), qf_multOp]
    exact h3 _ (Fintype.equivFin (Idx.one.ι j))
  refine (famOp_hasSum Idx.one k₀ h w).unique ?_
  simp only [h2]
  exact hasSum_unique (β := Unit) fun _ => ∫ κ, g (mass κ) ∂(T.spec (vec w))

end

/-! ### The function `G` -/

/-- A function of the mass as a smooth function of the total energy and momentum, and the Schwartz functions that belong to it. -/
theorem exists_tot {m : ℝ} (Y : ℝ) (hm : 0 < m) (k₀ : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ∃ (G : Vec3 → ℝ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)), ContDiff ℝ (⊤ : ℕ∞) G ∧ G 0 = 0 ∧
    (∀ k, 1 ≤ k → k ≤ k₀ → ∀ κ ∈ goods k m Y, G (∑ j, κ j) = g (mass (∑ j, κ j))) ∧ ∀ k, ∀ κ : Fin k → Vec3, (∀ j, ‖κ j‖ ≤ 4 * Y) → hat (h k) κ = (G (∑ j, κ j) : ℂ) := by
  let Q : Set Vec3 := ⋃ k ∈ Finset.Icc 1 k₀, (fun κ : Fin k → Vec3 => ∑ j, κ j) '' goods k m Y
  have hQ : IsCompact Q := (Finset.Icc 1 k₀).isCompact_biUnion fun k _ => (goods_compact m Y).image (continuous_finset_sum _ fun j _ => continuous_apply j)
  have hQc : Q ⊆ cone := by
    intro x hx
    obtain ⟨k, hk, κ, hκ, rfl⟩ := Set.mem_iUnion₂.1 hx
    exact sum_cone (Finset.mem_Icc.1 hk).1 (goods_cones hm hκ)
  obtain ⟨b, hb, -, hbU, hb1⟩ := exists_bump hQ cone_open hQc
  let G : Vec3 → ℝ := fun K => b K * g (mass K)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    refine contDiff_iff_contDiffAt.2 fun κ => ?_
    by_cases hκ : κ ∈ cone
    · exact hb.contDiffAt.mul (hg.contDiffAt.comp κ (mass_smooth hκ))
    · have h0 : G =ᶠ[nhds κ] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds fun h => hκ (hbU h)] with κ' h
        simp only [G]
        rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hh : ∀ k, ∃ h : 𝓢(Fin k → Vec3, ℂ), ∀ κ : Fin k → Vec3, (∀ j, ‖κ j‖ ≤ 4 * Y) → hat h κ = (G (∑ j, κ j) : ℂ) := fun k => by
    have hc : IsCompact (Set.univ.pi fun _ : Fin k => Metric.closedBall (0 : Vec3) (4 * Y)) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hs : ContDiff ℝ (⊤ : ℕ∞) fun κ : Fin k → Vec3 => G (∑ j, κ j) := hG.comp (by fun_prop)
    obtain ⟨h, h1⟩ := exists_hat_on hc isOpen_univ (Set.subset_univ _) hs.contDiffOn
    exact ⟨h, fun κ hκ => h1 κ fun j _ => mem_closedBall_zero_iff.2 (hκ j)⟩
  choose h hh using hh
  refine ⟨G, h, hG, ?_, fun k h1 h2 κ hκ => ?_, hh⟩
  · have h0 : (0 : Vec3) ∉ tsupport b := fun h => lt_irrefl (0 : ℝ) (hbU h).1
    simp only [G]
    rw [image_eq_zero_of_notMem_tsupport h0, zero_mul]
  · simp only [G]
    rw [hb1 _ (Set.mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, κ, hκ, rfl⟩), one_mul]

/-! ### Forms of operators that are near to each other -/

section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem qf_sub_le (A B : X →L[ℂ] X) (x : X) : |qf A x - qf B x| ≤ ‖x‖ * ‖A x - B x‖ := by
  have h : qf A x - qf B x = (⟪x, A x - B x⟫_ℂ).re := by rw [inner_sub_right, Complex.sub_re]; rfl
  rw [h]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem near_apply (A B : X →L[ℂ] X) (x u : X) : ‖A x - B x‖ ≤ ‖A u - B u‖ + (‖A‖ + ‖B‖) * ‖x - u‖ := by
  have h : A x - B x = (A u - B u) + (A (x - u) - B (x - u)) := by simp only [map_sub]; abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  rw [add_mul]
  exact add_le_add (A.le_opNorm _) (B.le_opNorm _)

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- **One cut keeps functions of the total energy and momentum.** -/
theorem cut_total (𝒞 : Calculus Em P) (hm : P.m = T.m) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : G 0 = 0) {h : ∀ k, 𝓢(Fin k → Vec3, ℂ)}
    (hh : ∀ k, ∀ κ : Fin k → Vec3, (∀ j, ‖κ j‖ ≤ 4 * P.Y) → hat (h k) κ = (G (∑ j, κ j) : ℂ)) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v →
        |qf (famOp T I.split (maxF P) h) (𝒞.op ρ B (Z.splitSym ρ I) v) - qf (famOp T I (maxF P) h) v| ≤ D * ρ ^ (-(P.δ / 4)) * q ^ 2 := by
  obtain ⟨K, hK⟩ := isFun_tot P hG
  obtain ⟨r, hr, hst⟩ := split_state 𝒞 hZ C₃ hC₃ 1 one_pos
  obtain ⟨C₁, L₁, h1⟩ := hst 2
  have hr₁ : 0 < min r 1 := lt_min hr one_pos
  obtain ⟨C₂, L₂, h2⟩ := split_value 𝒞 hZ C₃ hC₃ K (min r 1) hr₁
  obtain ⟨C₅, L₃, hC₅, h31, h3⟩ := value_total 𝒞 hm hG hG0 hh hr₁
  obtain ⟨C₄, L₄, h4⟩ := 𝒞.norm_le K
  obtain ⟨L₅, h5⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₆, h63, h6⟩ := exists_room 1
  set H := hBound (maxF P) h with hH
  have hH0 : 0 ≤ H := hBound_nonneg _ _
  let N : ℝ := |K 0| + |C₄| + H
  have hN : 0 ≤ N := by positivity
  let D : ℝ := |C₂| + 3 * (2 * C₅ + N) + C₅
  let L₇ : ℝ := max (|C₁| + C₁ ^ 2) |C₃|
  refine ⟨D, max L₆ (max (max (max L₁ L₂) (max L₃ L₄)) (max L₅ L₇)), by positivity, h63.trans (le_max_left _ _), fun ρ hρ I B X hB hX v Y' q hY' hY hv => ?_⟩
  have b6 : L₆ ≤ ρ := (le_max_left _ _).trans hρ
  have b := (le_max_right _ _).trans hρ
  have b1 : L₁ ≤ ρ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans b
  have b2 : L₂ ≤ ρ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans b
  have b3 : L₃ ≤ ρ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans b
  have b4 : L₄ ≤ ρ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans b
  have b5 : L₅ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans b
  have b7 : |C₁| + C₁ ^ 2 ≤ ρ := (le_max_left _ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans b)
  have b8 : |C₃| ≤ ρ := (le_max_right _ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans b)
  have hρ3 : 3 ≤ ρ := h63.trans b6
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  obtain ⟨e1, e2, -⟩ := h6 ρ b6
  have hcell : IsCell ρ B := hB.isCell (by linarith [Real.rpow_nonneg hρ0.le (1 / 4)])
  have hcell' : IsCell ρ (splitReg C₃ ρ I) := (inBalls_split C₃ ρ I).isCell (by
    have e3 : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    rw [e3]
    exact mul_le_mul (((le_abs_self _).trans b8).trans e1) e1 hρ0.le (Real.exp_pos _).le)
  have hlog : 0 < Real.log ρ := Real.log_pos (by linarith)
  have hexp : 1 + 1 / Real.log ρ ≤ Real.exp (1 / Real.log ρ) := by linarith [Real.add_one_le_exp (1 / Real.log ρ)]
  have hE : (1 + 1 / Real.log ρ) * Y' ≤ P.Y := (mul_le_mul_of_nonneg_right hexp hY').trans hY
  have hYY : Y' ≤ P.Y := le_trans (le_mul_of_one_le_left hY' (by linarith [one_div_pos.2 hlog])) hE
  -- the powers of the scale
  set x := ρ ^ (-(P.δ / 4)) with hx
  set y := ρ ^ (-(1 : ℝ)) with hy
  set z := ρ ^ (-(1 / 2) : ℝ) with hz
  have hy0 : 0 ≤ y := Real.rpow_nonneg hρ0.le _
  have hz0 : 0 ≤ z := Real.rpow_nonneg hρ0.le _
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have := one_le_pow₀ (n := 4) (by linarith : 1 ≤ 1 + P.Y / P.m)
      linarith
    nlinarith [P.δ_pos]
  have hyx : y ≤ x := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have hzx : z ≤ x := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith [P.δ_pos])
  have hy1 : y ≤ 1 := hyx.trans hx1
  -- the image is near a state
  obtain ⟨⟨u, hu, hu'⟩, -⟩ := h1 ρ b1 I B v Y' q hcell hE hv
  have hsmall : 1 + C₁ * z ≤ 2 := by
    have h8 : |C₁| ≤ ρ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.abs_le_sqrt (by linarith [abs_nonneg C₁])
    have h9 : ρ ^ (1 / 2 : ℝ) * z = 1 := by rw [hz, ← Real.rpow_add hρ0]; norm_num
    have h10 : C₁ * z ≤ ρ ^ (1 / 2 : ℝ) * z := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h8) hz0
    linarith
  have hpow : (min r 1) * ρ ^ (1 / 20 : ℝ) ≤ r * ρ ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hρ0.le _)
  have hpow' : (min r 1) * ρ ^ (1 / 20 : ℝ) ≤ 1 * ρ ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hρ0.le _)
  have hu2 : IsState Em (min r 1) ρ ((1 + 1 / Real.log ρ) * Y') (2 * q) (splitReg C₃ ρ I) u := IsState.relax hu le_rfl (mul_le_mul_of_nonneg_right hsmall hq) hpow
  have hv2 : IsState Em (min r 1) ρ Y' q B v := IsState.relax hv le_rfl le_rfl hpow'
  have hsu : ‖𝒞.op ρ B (Z.splitSym ρ I) v - u‖ ≤ q * y := by
    refine hu'.trans ?_
    have h8 : ρ ^ (-((2 : ℕ) : ℝ)) = y * y := by rw [hy, ← Real.rpow_add hρ0]; norm_num
    have h9 : ρ * y = 1 := by rw [hy, Real.rpow_neg_one, mul_inv_cancel₀ hρ0.ne']
    have h10 : C₁ * y ≤ 1 := by
      calc C₁ * y ≤ ρ * y := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, sq_nonneg C₁]) hy0
        _ = 1 := h9
    rw [h8]
    calc C₁ * q * (y * y) = (C₁ * y) * (q * y) := by ring
      _ ≤ 1 * (q * y) := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = _ := one_mul _
  set Sv := 𝒞.op ρ B (Z.splitSym ρ I) v with hSv
  have hSvn : ‖Sv‖ ≤ 3 * q := by
    have h8 := norm_add_le (Sv - u) u
    rw [sub_add_cancel] at h8
    have h9 : q * y ≤ q := mul_le_of_le_one_right hq hy1
    linarith [hu2.norm]
  -- the three comparisons
  have hsym : ∀ I : Idx, IsSym P K ρ 1 (Sym.diag (I := I) fun _ _ _ l => (G (totV l) : ℂ)) := fun I => (hK P.ε₀ ρ hρ1).isSym le_rfl hρ0 I
  have e40 : ρ ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) := e1.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)))
  have k1 := h2 ρ b2 ρ 1 (fun _ l => (G (totV l) : ℂ)) I B v Y' q le_rfl e40 (hK P.ε₀ ρ hρ1) hcell hcell' hE hv2 ⟨u, hu2, hsu⟩
  have k2 := h3 ρ b3 I B v Y' q hcell hYY hv2
  have k3 := h3 ρ b3 I.split (splitReg C₃ ρ I) u _ _ hcell' hE hu2
  set O := 𝒞.op ρ B (Sym.diag (I := I) fun _ _ _ l => (G (totV l) : ℂ)) with hO
  set O' := 𝒞.op ρ (splitReg C₃ ρ I) (Sym.diag (I := I.split) fun _ _ _ l => (G (totV l) : ℂ)) with hO'
  have n1 : ‖O'‖ ≤ |K 0| + |C₄| := by
    have n2 := h4 ρ b4 I.split I.split _ 1 _ (splitReg C₃ ρ I) (hsym _) hcell' (h5 ρ b5 _ _ _ hcell') (hsym _).supLE
    have n3 : C₄ * 1 * x ≤ |C₄| := by
      calc _ ≤ |C₄| * x := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (hy0.trans hyx)
        _ ≤ |C₄| * 1 := by gcongr
        _ = _ := mul_one _
    rw [mul_one] at n2; linarith
  have t1 : |qf (famOp T I.split (maxF P) h) Sv - qf O' Sv| ≤ 3 * q * ((2 * C₅ + N) * q * y) := by
    refine (qf_sub_le _ _ _).trans (mul_le_mul hSvn ?_ (norm_nonneg _) (by positivity))
    rw [norm_sub_rev]
    refine (near_apply _ _ Sv u).trans ?_
    have n4 : ‖O'‖ + ‖famOp T I.split (maxF P) h‖ ≤ N := add_le_add n1 (norm_famOp_le _ _ _)
    calc _ ≤ C₅ * (2 * q) * y + N * (q * y) := add_le_add k3 (mul_le_mul n4 hsu (norm_nonneg _) hN)
      _ = _ := by ring
  have t2 : |qf O' Sv - qf O v| ≤ |C₂| * z * q ^ 2 := by
    have n5 : qf O' Sv - qf O v = (⟪Sv, O' Sv⟫_ℂ - ⟪v, O v⟫_ℂ).re := by rw [Complex.sub_re]; rfl
    rw [n5]
    refine (Complex.abs_re_le_norm _).trans (k1.trans ?_)
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hz0) (sq_nonneg q)
  have t3 : |qf O v - qf (famOp T I (maxF P) h) v| ≤ q * (C₅ * q * y) := (qf_sub_le _ _ _).trans (mul_le_mul hv.norm k2 (norm_nonneg _) hq)
  have hsum : |qf (famOp T I.split (maxF P) h) Sv - qf (famOp T I (maxF P) h) v| ≤ 3 * q * ((2 * C₅ + N) * q * y) + |C₂| * z * q ^ 2 + q * (C₅ * q * y) := by
    refine le_trans ?_ (add_le_add (add_le_add t1 t2) t3)
    exact (abs_sub_le _ (qf O v) _).trans (add_le_add (abs_sub_le _ (qf O' Sv) _) le_rfl)
  refine hsum.trans ?_
  have s1 : 3 * q * ((2 * C₅ + N) * q * y) ≤ 3 * (2 * C₅ + N) * x * q ^ 2 := by
    calc _ = 3 * (2 * C₅ + N) * y * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have s2 : |C₂| * z * q ^ 2 ≤ |C₂| * x * q ^ 2 := by gcongr
  have s3 : q * (C₅ * q * y) ≤ C₅ * x * q ^ 2 := by
    calc _ = C₅ * y * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ 3 * (2 * C₅ + N) * x * q ^ 2 + |C₂| * x * q ^ 2 + C₅ * x * q ^ 2 := add_le_add (add_le_add s1 s2) s3
    _ = _ := by simp only [D]; ring

/-- The arithmetic of the induction. -/
theorem total_arith {x E H q : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hH : 0 ≤ H) :
    H * (Real.exp E * ((1 + x) * q) + Real.exp E * ((1 + x) * q)) * (Real.exp E * (x * q)) + (1 + 4 * H) * E * Real.exp (3 * E) * ((1 + x) * q) ^ 2 + H * ((1 + x) * q + (1 + x) * q) * (x * q) + x * q ^ 2 ≤
      (1 + 4 * H) * (x + E) * Real.exp (3 * (x + E)) * q ^ 2 := by
  have hA : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hA1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hW1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have e1 : Real.exp (3 * (x + E)) = Real.exp x ^ 3 * Real.exp E ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e2 : Real.exp (3 * E) = Real.exp E ^ 3 := by rw [← Real.exp_nat_mul]; congr 1
  rw [e1, e2]
  set A := Real.exp x
  set W := Real.exp E
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
  have hW3 : 1 ≤ W ^ 3 := one_le_pow₀ hW1
  have hAA : 1 + x ≤ A ^ 3 := hA.trans (le_self_pow₀ hA1 (by norm_num))
  have hA2 : (1 + x) ^ 2 ≤ A ^ 3 := (pow_le_pow_left₀ (by linarith) hA 2).trans (pow_le_pow_right₀ hA1 (by norm_num))
  have hW2 : W * W ≤ W ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ hW1 (by norm_num)
  have hA0 : 0 ≤ A ^ 3 := by linarith
  have hW0 : 0 ≤ W ^ 3 := by linarith
  have t1 : H * (W * ((1 + x) * q) + W * ((1 + x) * q)) * (W * (x * q)) ≤ 2 * H * x * (A ^ 3 * W ^ 3) * q ^ 2 := by
    calc _ = 2 * H * x * ((1 + x) * (W * W)) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t3 : H * ((1 + x) * q + (1 + x) * q) * (x * q) ≤ 2 * H * x * (A ^ 3 * W ^ 3) * q ^ 2 := by
    calc _ = 2 * H * x * ((1 + x) * 1) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t4 : x * q ^ 2 ≤ x * (A ^ 3 * W ^ 3) * q ^ 2 := by
    calc _ = x * (1 * 1) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t2 : (1 + 4 * H) * E * W ^ 3 * ((1 + x) * q) ^ 2 ≤ (1 + 4 * H) * E * (A ^ 3 * W ^ 3) * q ^ 2 := by
    calc _ = (1 + 4 * H) * E * ((1 + x) ^ 2 * W ^ 3) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ = _ := by ring

/-- The scale of the next cut is so small that a state for it is one for the first cut. -/
theorem adm_top {r : ℝ} (hr : 0 < r) : ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ {C₃ M : ℝ}, L₀ ≤ M → ∀ {ρ : ℝ} {rest : List ℝ} {X : ℝ}, Adm C₃ M (ρ :: rest) X → topS M rest ^ (1 / 20 : ℝ) ≤ r * ρ ^ (1 / 20 : ℝ) := by
  obtain ⟨L₂, hL₂, hroom⟩ := exists_room r⁻¹
  refine ⟨L₂, hL₂, fun {C₃ M} hM {ρ rest X} hadm => ?_⟩
  have hM0 : 1 ≤ M := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  have hρM : M ≤ ρ := (le_self_pow₀ hM0 (by norm_num)).trans h1
  have hρ0 : 0 < ρ := by linarith
  have htop0 : 0 ≤ topS M rest := topS_nonneg hM0 h4
  have htop : topS M rest ^ 2 ≤ ρ := by
    rcases rest with _ | ⟨σ, r'⟩
    · exact h1
    · exact h2 σ List.mem_cons_self
  have e1 : topS M rest ^ (1 / 20 : ℝ) = (topS M rest ^ 2) ^ (1 / 40 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htop0]; norm_num
  have e2 : ρ ^ (1 / 20 : ℝ) = ρ ^ (1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hρ0]; norm_num
  have e3 := (hroom ρ (hM.trans hρM)).2.2
  have e4 : 0 ≤ ρ ^ (1 / 40 : ℝ) := Real.rpow_nonneg hρ0.le _
  have e5 : 1 ≤ r * ρ ^ (1 / 40 : ℝ) := by rwa [inv_le_iff_one_le_mul₀' hr] at e3
  rw [e1, e2]
  calc _ ≤ ρ ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) htop (by norm_num)
    _ ≤ r * ρ ^ (1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := le_mul_of_one_le_left e4 e5
    _ = _ := by ring

/-- **Towers over admissible lists keep functions of the total energy and momentum.** -/
theorem tower_total (𝒞 : Calculus Em P) (hm : P.m = T.m) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {G : Vec3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : G 0 = 0) {h : ∀ k, 𝓢(Fin k → Vec3, ℂ)}
    (hh : ∀ k, ∀ κ : Fin k → Vec3, (∀ j, ‖κ j‖ ≤ 4 * P.Y) → hat (h k) κ = (G (∑ j, κ j) : ℂ)) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
      ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS ρs) * Y' ≤ P.Y → IsState Em 1 (topS M ρs) Y' q B v →
        |qf (famOp T (𝒞.tower Z C₃ ρs I B).J (maxF P) h) ((𝒞.tower Z C₃ ρs I B).map v) - qf (famOp T I (maxF P) h) v| ≤ D * M ^ (-(P.δ / 4)) * q ^ 2 := by
  have ha : 0 < P.δ / 4 := by have := P.δ_pos; positivity
  obtain ⟨D₁, r, L₁, hD₁, hr, hL₁, h1⟩ := exists_cutFacts 𝒞 hZ hC₃
  obtain ⟨D₂, L₂, hD₂, hL₂, h2⟩ := tower_facts 𝒞 hZ hC₃
  obtain ⟨D₃, L₃, hD₃, hL₃, h3⟩ := cut_total 𝒞 hm hZ hC₃ hG hG0 hh
  obtain ⟨L₄, hL₄, h4⟩ := adm_top hr
  obtain ⟨L₅, hL₅, h5⟩ := errS_le ha
  obtain ⟨L₆, hL₆, h6⟩ := logS_le
  set H := hBound (maxF P) h with hH
  have hH0 : 0 ≤ H := hBound_nonneg _ _
  let D₀ : ℝ := D₁ + D₂ + D₃
  have hD₀ : 0 ≤ D₀ := by positivity
  let L₀ : ℝ := max (max L₁ L₂) (max (max L₃ L₄) (max L₅ L₆))
  -- the induction
  have key : ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X → ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS ρs) * Y' ≤ P.Y → IsState Em 1 (topS M ρs) Y' q B v →
      |qf (famOp T (𝒞.tower Z C₃ ρs I B).J (maxF P) h) ((𝒞.tower Z C₃ ρs I B).map v) - qf (famOp T I (maxF P) h) v| ≤ (1 + 4 * H) * (D₀ * errS (P.δ / 4) ρs) * Real.exp (3 * (D₀ * errS (P.δ / 4) ρs)) * q ^ 2 := by
    intro M hM ρs
    have b1 : L₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
    have b2 : L₂ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
    have b3 : L₃ ≤ M := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hM
    have b4 : L₄ ≤ M := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hM
    have b6 : L₆ ≤ M := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
    have hM0 : 1 ≤ M := by linarith
    have hMsq : M ≤ M ^ 2 := le_self_pow₀ hM0 (by norm_num)
    induction ρs with
    | nil =>
      intro I B X hB hadm v Y' q _ _ hv
      change |qf (famOp T I (maxF P) h) v - qf (famOp T I (maxF P) h) v| ≤ _
      rw [sub_self, abs_zero]
      have := errS_nonneg (a := P.δ / 4) hM0 hadm
      positivity
    | cons ρ rest ih =>
      intro I B X hB hadm v Y' q hY' hY hv
      have htop := h4 b4 hadm
      obtain ⟨a1, a2, a3, a4⟩ := hadm
      have hρM : M ≤ ρ := hMsq.trans a1
      have hρ0 : 0 < ρ := by linarith
      have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
      have hB' := inBalls_split C₃ ρ I
      have hc := h1 ρ (b1.trans hρM) I B X hB a3
      have hR := h2 M b2 rest I.split (splitReg C₃ ρ I) (C₃ * ρ) hB' a4
      have hΛ := (h6 b6 a4).1
      set R := (𝒞.tower Z C₃ rest I.split (splitReg C₃ ρ I)).map with hRdef
      set w₀ := ρ ^ (-(P.δ / 4)) with hw₀
      have hw0 : 0 ≤ w₀ := Real.rpow_nonneg hρ0.le _
      set E := D₀ * errS (P.δ / 4) rest with hEdef
      have hS0 := errS_nonneg (a := P.δ / 4) hM0 a4
      have hE : 0 ≤ E := mul_nonneg hD₀ hS0
      set x := D₀ * w₀ with hxdef
      have hx : 0 ≤ x := mul_nonneg hD₀ hw0
      have hx1 : D₁ * w₀ ≤ x := mul_le_mul_of_nonneg_right (by simp only [D₀]; linarith) hw0
      have hx3 : D₃ * w₀ ≤ x := mul_le_mul_of_nonneg_right (by simp only [D₀]; linarith) hw0
      have hRn : ‖R‖ ≤ Real.exp E := hR.norm.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp only [D₀]; linarith) hS0))
      have elog : logS (ρ :: rest) = 1 / Real.log ρ + logS rest := by simp only [logS, List.map_cons, List.sum_cons]
      have eerr : D₀ * errS (P.δ / 4) (ρ :: rest) = x + E := by simp only [errS, List.map_cons, List.sum_cons, hxdef, hEdef]; ring
      rw [elog, Real.exp_add, mul_comm (Real.exp _), mul_assoc] at hY
      have hv0 : IsState Em 1 ρ Y' q B v := hv
      have g1 : 0 ≤ Real.exp (1 / Real.log ρ) * Y' := mul_nonneg (Real.exp_pos _).le hY'
      have g2 : Real.exp (1 / Real.log ρ) * Y' ≤ P.Y := (le_mul_of_one_le_left g1 (Real.one_le_exp hΛ)).trans hY
      obtain ⟨⟨u, hu, hu'⟩, -⟩ := hc.state v Y' q hY' g2 hv0
      set Sv := 𝒞.op ρ B (Z.splitSym ρ I) v with hSv
      have hu2 : IsState Em 1 (topS M rest) (Real.exp (1 / Real.log ρ) * Y') ((1 + x) * q) (splitReg C₃ ρ I) u :=
        IsState.relax hu le_rfl (mul_le_mul_of_nonneg_right (by linarith) hq) (by rw [one_mul]; exact htop)
      have hus : ‖Sv - u‖ ≤ x * q := hu'.trans (mul_le_mul_of_nonneg_right hx1 hq)
      have hSn : ‖Sv‖ ≤ (1 + x) * q := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hc.norm.trans (by linarith)) hv.norm (norm_nonneg _) (by linarith))
      have hRm : ∀ (p : T.Fam I.split) (d : ℝ), ‖p‖ ≤ d → ‖R p‖ ≤ Real.exp E * d := fun p d hd => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hRn hd (norm_nonneg _) (Real.exp_pos _).le)
      -- the four comparisons
      have t1 : |qf (famOp T (𝒞.tower Z C₃ rest I.split (splitReg C₃ ρ I)).J (maxF P) h) (R Sv) - qf (famOp T (𝒞.tower Z C₃ rest I.split (splitReg C₃ ρ I)).J (maxF P) h) (R u)| ≤
          H * (Real.exp E * ((1 + x) * q) + Real.exp E * ((1 + x) * q)) * (Real.exp E * (x * q)) := by
        refine (qf_diff _ _ _).trans ?_
        have g3 : ‖R Sv - R u‖ ≤ Real.exp E * (x * q) := by rw [← map_sub]; exact hRm _ _ hus
        exact mul_le_mul (mul_le_mul (norm_famOp_le _ _ _) (add_le_add (hRm _ _ hSn) (hRm _ _ hu2.norm)) (by positivity) hH0) g3 (norm_nonneg _) (by positivity)
      have t2 := ih I.split (splitReg C₃ ρ I) (C₃ * ρ) hB' a4 u _ _ g1 hY hu2
      have t3 : |qf (famOp T I.split (maxF P) h) u - qf (famOp T I.split (maxF P) h) Sv| ≤ H * ((1 + x) * q + (1 + x) * q) * (x * q) := by
        refine (qf_diff _ _ _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul (mul_le_mul (norm_famOp_le _ _ _) (add_le_add hu2.norm hSn) (by positivity) hH0) hus (norm_nonneg _) (by positivity)
      have t4 : |qf (famOp T I.split (maxF P) h) Sv - qf (famOp T I (maxF P) h) v| ≤ x * q ^ 2 := (h3 ρ (b3.trans hρM) I B X hB a3 v Y' q hY' g2 hv0).trans (mul_le_mul_of_nonneg_right hx3 (sq_nonneg q))
      rw [eerr]
      change |qf (famOp T (𝒞.tower Z C₃ rest I.split (splitReg C₃ ρ I)).J (maxF P) h) (R Sv) - _| ≤ _
      refine le_trans ?_ ((add_le_add (add_le_add (add_le_add t1 t2) t3) t4).trans (total_arith hx hE hH0))
      exact (abs_sub_le _ (qf (famOp T I.split (maxF P) h) Sv) _).trans (add_le_add ((abs_sub_le _ (qf (famOp T I.split (maxF P) h) u) _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)) le_rfl)
  -- the bound of the sum of the errors
  refine ⟨(1 + 4 * H) * (2 * D₀) * Real.exp (6 * D₀), L₀, by positivity, hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun M hM ρs I B X hB hadm v Y' q hY' hY hv => (key M hM ρs I B X hB hadm v Y' q hY' hY hv).trans ?_⟩
  have b1 : L₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have b5 : L₅ ≤ M := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM0 : 1 ≤ M := by linarith
  have g1 := h5 b5 hadm
  have g0 := errS_nonneg (a := P.δ / 4) hM0 hadm
  have g2 : M ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM0 (by linarith)
  have g3 : 0 ≤ M ^ (-(P.δ / 4)) := Real.rpow_nonneg (by linarith) _
  have g4 : D₀ * errS (P.δ / 4) ρs ≤ 2 * D₀ * M ^ (-(P.δ / 4)) := by
    calc _ ≤ D₀ * (2 * M ^ (-(P.δ / 4))) := mul_le_mul_of_nonneg_left g1 hD₀
      _ = _ := by ring
  have g5 : Real.exp (3 * (D₀ * errS (P.δ / 4) ρs)) ≤ Real.exp (6 * D₀) := by
    refine Real.exp_le_exp.2 ?_
    have : 2 * D₀ * M ^ (-(P.δ / 4)) ≤ 2 * D₀ * 1 := mul_le_mul_of_nonneg_left g2 (by positivity)
    linarith
  calc _ ≤ (1 + 4 * H) * (2 * D₀ * M ^ (-(P.δ / 4))) * Real.exp (6 * D₀) * q ^ 2 := by gcongr
    _ = _ := by ring

/-! ### The step -/

theorem vec_sub (u v : T.Fam Idx.one) : vec (u - v) = vec u - vec v := map_sub (HT.unique (ι := Unit) (E := fun _ => T.H)) (u ()) (v ())

theorem spec_vec_evolF (s : ℝ) (u : T.Fam Idx.one) : T.spec (vec (T.evolF Idx.one s u)) = T.spec (vec u) := by rw [vec_evolF]; exact HR.spec_U_eq T _ _

theorem one_le_maxF (P : CalcParam) : 1 ≤ maxF P := Nat.one_le_ceil_iff.2 (div_pos (P.m_pos.trans_le P.Y_large) P.m_pos)

/-- The mean of a function with values in `[0, 1]`. -/
theorem spec_mean_le {g : ℝ → ℝ} (h01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (u : T.H) : |∫ κ, g (mass κ) ∂(T.spec u)| ≤ ‖u‖ ^ 2 := by
  haveI := T.spec_finite u
  have h := norm_integral_le_of_norm_le_const (μ := T.spec u) (f := fun κ => g (mass κ)) (C := 1) (Eventually.of_forall fun κ => by rw [Real.norm_of_nonneg (h01 _).1]; exact (h01 _).2)
  rwa [one_mul, HR.spec_univ, Real.norm_eq_abs] at h

/-- **Step 2.** -/
theorem step_total_proof (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hm : P.m = T.m) (hZ : CutFits Z P c C) : ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepTotal 𝒞 Z C₃ L := by
  obtain ⟨C₀, hcurve⟩ := step_curve_proof 𝒞 hm hZ
  refine ⟨max C₀ (C + 3), fun C₃ hC₃ => ?_⟩
  have hC₃' : C + 3 ≤ C₃ := (le_max_right _ _).trans hC₃
  obtain ⟨L₁, hcurve⟩ := hcurve C₃ ((le_max_left _ _).trans hC₃)
  obtain ⟨D₂, L₂, hD₂, hL₂, h2⟩ := tower_curve 𝒞 hZ hC₃'
  obtain ⟨L₃, hL₃, h3⟩ := ev_exp_small (P.δ / 4)
  refine ⟨max L₁ (max L₂ L₃), fun L hL g hGs hg h01 hhG => ?_⟩
  have b1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have b2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL4 : 4 ≤ L := hL₂.trans b2
  obtain ⟨D₁, a₁, hD₁, ha₁, hcurve⟩ := hcurve L b1
  obtain ⟨-, h2⟩ := h2 L b2
  obtain ⟨G, h, hG, hG0, hGg, hh⟩ := exists_tot P.Y T.m_pos (maxF P) hg
  obtain ⟨D₄, L₄, hD₄, hL₄, h4⟩ := tower_total 𝒞 hm hZ hC₃' hG hG0 hh
  have hδ := P.δ_pos
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  set H := hBound (maxF P) h with hH
  set H' := hBound (maxF P) hGs with hH'
  have hH0 : 0 ≤ H := hBound_nonneg _ _
  have hH0' : 0 ≤ H' := hBound_nonneg _ _
  let a := min a₁ (P.δ / 4)
  have ha : 0 < a := lt_min ha₁ (by positivity)
  let Dbig : ℝ := (H' + H) * ((4 + D₁) * D₁) + H * 12 + 4 * D₄ + H * 3 + H * 15 + 15
  let Dsmall : ℝ := (H' * 4 + 1) * L₄ ^ a
  have hL₄0 : 0 < L₄ := by linarith
  have hDsmall : 0 ≤ Dsmall := by positivity
  have hDbig : 0 ≤ Dbig := by positivity
  refine ⟨Dbig + Dsmall, a, by positivity, ha, fun k u hu => ?_⟩
  set M : ℝ := 2 ^ k * L with hMdef
  have hM : L ≤ M := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  set y : ℝ := M ^ (-a) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hM0 _
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hya₁ : M ^ (-a₁) ≤ y := Real.rpow_le_rpow_of_exponent_le hM1 (neg_le_neg (min_le_left _ _))
  have hyδ : M ^ (-(P.δ / 4)) ≤ y := Real.rpow_le_rpow_of_exponent_le hM1 (neg_le_neg (min_le_right _ _))
  have hu1 : ‖u‖ ≤ 1 := hu.1
  have hvu : ‖vec u‖ ≤ 1 := by rw [norm_vec]; exact hu1
  have hint : |∫ κ, g (mass κ) ∂(T.spec (vec u))| ≤ 1 := (spec_mean_le h01 _).trans (pow_le_one₀ (norm_nonneg _) hvu)
  have htop0 : ∀ᶠ t in atTop, 0 ≤ topS M (upper P C₃ L k t) := (h2 k).mono fun t ht => topS_nonneg hM1 ht.1
  have hMt : ∀ᶠ t : ℝ in atTop, M ≤ t ^ (1 / 2 : ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  filter_upwards [hcurve k u hu, h2 k, late_start hu htop0 (topS_upper (by linarith) k (by norm_num)) hy0, late_start hu (Eventually.of_forall fun _ => hM0.le) hMt hy0] with t ⟨hR2, hcs⟩ ⟨hadm, _, _, _, hΛ0, hΛ⟩ hst hst' s hs
  obtain ⟨⟨w', hw1, hw2⟩, -⟩ := hcs s hs
  set x := T.evolF Idx.one s u with hx
  have hxn : ‖x‖ ≤ 1 := by rw [hx, evolF_norm]; exact hu1
  set R := (towerK 𝒞 Z C₃ L k t).map with hR
  have hRm : ∀ (p : T.Fam Idx.one) (d : ℝ), ‖p‖ ≤ d → ‖R p‖ ≤ 2 * d := fun p d hd => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hR2 hd (norm_nonneg _) two_pos.le)
  have hwn : ‖R x‖ ≤ 2 := by have := hRm x 1 hxn; linarith
  change |qf (famOp T _ (maxF P) hGs) (R x) - _| ≤ (Dbig + Dsmall) * y
  by_cases hsmall : M < L₄
  · -- small thresholds: the trivial bound
    have t1 : |qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) hGs) (R x)| ≤ H' * 4 := by
      refine (qf_le _ _).trans (mul_le_mul (norm_famOp_le _ _ _) ?_ (sq_nonneg _) hH0')
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
        _ = 4 := by norm_num
    have t2 : H' * 4 + 1 ≤ Dsmall * y := by
      have e1 : 1 ≤ L₄ ^ a * y := by
        rw [hy, Real.rpow_neg hM0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hM0 _)]
        exact Real.rpow_le_rpow hM0.le hsmall.le ha.le
      calc H' * 4 + 1 = (H' * 4 + 1) * 1 := (mul_one _).symm
        _ ≤ (H' * 4 + 1) * (L₄ ^ a * y) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = _ := by simp only [Dsmall]; ring
    have t3 : 0 ≤ Dbig * y := mul_nonneg hDbig hy0.le
    calc _ ≤ |qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) hGs) (R x)| + |∫ κ, g (mass κ) ∂(T.spec (vec u))| := abs_sub _ _
      _ ≤ H' * 4 + 1 := add_le_add t1 hint
      _ ≤ (Dbig + Dsmall) * y := by linarith
  push Not at hsmall
  have hs' : s ∈ Set.Icc 0 (t + 1) := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨v, hv, hvx⟩ := hst s hs'
  obtain ⟨v₁, hv₁, hvx₁⟩ := hst' s hs'
  have hYΛ : Real.exp (logS (upper P C₃ L k t)) * (P.Y / 4) ≤ P.Y := by
    have e1 : Real.exp (logS (upper P C₃ L k t)) ≤ 2 := by
      calc _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hΛ
        _ ≤ 2 := by have := Real.exp_bound' (x := 1 / 2) (n := 3) (by norm_num) (by norm_num) (by norm_num); norm_num [Finset.sum_range_succ] at this ⊢; linarith
    nlinarith
  -- the comparisons
  have hw1' : ‖R x - w'‖ ≤ D₁ * y := hw1.trans (mul_le_mul_of_nonneg_left hya₁ hD₁)
  have hw'n : ‖w'‖ ≤ 2 + D₁ := by
    have e1 := norm_sub_norm_le w' (R x)
    rw [norm_sub_rev] at e1
    have e2 : D₁ * y ≤ D₁ := mul_le_of_le_one_right hD₁ hy1
    linarith
  have hsum4 : ‖R x‖ + ‖w'‖ ≤ 4 + D₁ := by linarith
  have t1 : |qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) hGs) (R x) - qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) hGs) w'| ≤ H' * (4 + D₁) * (D₁ * y) :=
    (qf_diff _ _ _).trans (mul_le_mul (mul_le_mul (norm_famOp_le _ _ _) hsum4 (by positivity) hH0') hw1' (norm_nonneg _) (by positivity))
  have hagree : ∀ k, 1 ≤ k → k ≤ maxF P → ∀ κ ∈ goods k T.m P.Y, hat (hGs k) κ = hat (h k) κ := fun k k1 k2 κ hκ => by
    rw [hhG k κ hκ, hh k κ fun j => (goodSet_norm (hκ j)).trans (by linarith), hGg k k1 k2 κ hκ]
  have t2 : qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) hGs) w' = qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) h) w' := famOp_agree hagree hw2
  have t3 : |qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) h) w' - qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) h) (R x)| ≤ H * (4 + D₁) * (D₁ * y) := by
    rw [abs_sub_comm]
    exact (qf_diff _ _ _).trans (mul_le_mul (mul_le_mul (norm_famOp_le _ _ _) hsum4 (by positivity) hH0) hw1' (norm_nonneg _) (by positivity))
  have t4 : |qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) h) (R x) - qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) h) (R v)| ≤ H * 6 * (2 * y) := by
    refine (qf_diff _ _ _).trans (mul_le_mul (mul_le_mul (norm_famOp_le _ _ _) ?_ (by positivity) hH0) ?_ (norm_nonneg _) (by positivity))
    · linarith [hRm v 2 hv.norm]
    · rw [← map_sub]; exact hRm _ _ hvx
  have t5 := h4 M hsmall (upper P C₃ L k t) Idx.one (ballReg (4 * t ^ (1 + P.δ))) _ (ballReg_inBalls _) hadm v (P.Y / 4) 2 (by positivity) hYΛ hv
  have t6 : |qf (famOp T Idx.one (maxF P) h) v - qf (famOp T Idx.one (maxF P) h) x| ≤ H * 3 * y := by
    rw [abs_sub_comm]
    exact (qf_diff _ _ _).trans (mul_le_mul (mul_le_mul (norm_famOp_le _ _ _) (by linarith [hv.norm]) (by positivity) hH0) hvx (norm_nonneg _) (by positivity))
  obtain ⟨x', hx1, hx2⟩ := near_regular (v := x) hm hv₁ (by linarith) fun j hj => absurd (hj.symm.trans Fintype.card_unit) (by norm_num)
  have hx3 : ‖x - x'‖ ≤ 3 * y := by linarith [h3 M (b3.trans hM)]
  have hx'n : ‖x'‖ ≤ 4 := by
    have e1 := norm_sub_norm_le x' x
    rw [norm_sub_rev] at e1
    linarith
  have t7 : |qf (famOp T Idx.one (maxF P) h) x - qf (famOp T Idx.one (maxF P) h) x'| ≤ H * 5 * (3 * y) :=
    (qf_diff _ _ _).trans (mul_le_mul (mul_le_mul (norm_famOp_le _ _ _) (by linarith) (by positivity) hH0) hx3 (norm_nonneg _) (by positivity))
  have t8 : qf (famOp T Idx.one (maxF P) h) x' = ∫ κ, g (mass κ) ∂(T.spec (vec x')) := by
    rw [← famOp_agree hagree hx2]
    exact one_value (one_le_maxF P) hhG fun j => (hx2 j).1
  have t9 : |∫ κ, g (mass κ) ∂(T.spec (vec x')) - ∫ κ, g (mass κ) ∂(T.spec (vec x))| ≤ 5 * (3 * y) := by
    refine (spec_mean_diff hg.continuous h01 _ _).trans ?_
    rw [← vec_sub, norm_vec, norm_vec, norm_vec, norm_sub_rev]
    exact mul_le_mul (by linarith) hx3 (norm_nonneg _) (by norm_num)
  have t10 : ∫ κ, g (mass κ) ∂(T.spec (vec x)) = ∫ κ, g (mass κ) ∂(T.spec (vec u)) := by rw [hx, spec_vec_evolF]
  have t5' : |qf (famOp T (towerK 𝒞 Z C₃ L k t).J (maxF P) h) (R v) - qf (famOp T Idx.one (maxF P) h) v| ≤ 4 * D₄ * y := by
    refine t5.trans ?_
    calc _ = 4 * D₄ * M ^ (-(P.δ / 4)) := by ring
      _ ≤ _ := by gcongr
  rw [t2] at t1
  rw [t8] at t7
  rw [t10] at t9
  rw [abs_le] at t1 t3 t4 t5' t6 t7 t9
  have hfin : Dbig * y = H' * (4 + D₁) * (D₁ * y) + H * (4 + D₁) * (D₁ * y) + H * 12 * y + 4 * D₄ * y + H * 3 * y + H * 15 * y + 15 * y := by simp only [Dbig]; ring
  have hfin2 : 0 ≤ Dsmall * y := mul_nonneg hDsmall hy0.le
  have hHy : 0 ≤ H * y := by positivity
  rw [abs_le, add_mul]
  constructor <;> linarith [t1.1, t1.2, t3.1, t3.2, t4.1, t4.2, t5'.1, t5'.2, t6.1, t6.2, t7.1, t7.2, t9.1, t9.2]

end

end IsingCompleteness.Fin6
