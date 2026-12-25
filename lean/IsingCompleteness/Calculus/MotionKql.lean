-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionK

/-!
# Locality, the gap and product maps on the ultraproduct: the estimates
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Functions of the energy -/

theorem gevrey_zero_off {Λ a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) {x : ℝ} (hx : x ∉ Set.Icc a b) : F x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hF.2.1 h)

theorem continuous_ofEnergy {Λ a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) : Continuous (ofEnergy F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x < Real.exp (-b)
  · have h : ofEnergy F =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      unfold ofEnergy
      split_ifs with h0
      · rfl
      · push Not at h0
        refine gevrey_zero_off hF fun h1 => ?_
        have h2 := (Real.log_lt_iff_lt_exp h0).2 hy
        linarith [h1.2]
    exact continuousAt_const.congr h.symm
  · have h0 : 0 < x := (Real.exp_pos _).trans_le (not_lt.1 hx)
    have h : ofEnergy F =ᶠ[nhds x] fun y => F (-Real.log y) := by
      filter_upwards [Ioi_mem_nhds h0] with y hy
      unfold ofEnergy
      rw [if_neg (not_le.2 hy)]
    refine ContinuousAt.congr ?_ h.symm
    exact hF.1.continuous.continuousAt.comp (Real.continuousAt_log h0.ne').neg

theorem norm_cfc_unit_le {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1)
    {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C) : ‖cfc g A‖ ≤ C := by
  refine norm_cfc_le hC fun x hx => ?_
  rw [Real.norm_eq_abs]
  refine hg x ⟨?_, ?_⟩
  · exact spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hA) hx
  · have h := spectrum.norm_le_norm_mul_of_mem hx
    have h2 : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self x).trans (h.trans ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

theorem Kheat_one (ι : Type) [Fintype ι] : (S.Kheat ω fun _ : ι => 1) = Ultra.map ω fun k => S.step1 ι k := by
  unfold ScalingSequence.Kheat ScalingSequence.step1
  refine congrArg (Ultra.map ω) (funext fun k => congrArg (S.heatN k) (funext fun i => ?_))
  rw [one_mul, Nat.ceil_natCast]

theorem opBdd_one_sub {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : Ultra.OpBdd fun k => 1 - S.EB k B := Ultra.OpBdd.sub Ultra.opBdd_id (opBdd_EB B)

theorem opBdd_step1 (ι : Type) [Fintype ι] : Ultra.OpBdd fun k => S.step1 ι k := ⟨1, fun k => norm_heatN_le S k _⟩

/-- Functions of a bounded self-adjoint operator. -/
noncomputable def fc {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (g : ℝ → ℝ) (A : X →L[ℂ] X) : X →L[ℂ] X := cfc g A

/-- Functions of positive contractions pass to the ultraproduct. -/
theorem fc_map {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)] (A : ∀ k, E k →L[ℂ] E k)
    (hA : ∀ k, ‖A k‖ ≤ 1) (k₀ : ℕ) (hpos : ∀ k ≥ k₀, (A k).IsPositive) (hω : (ω : Filter ℕ) ≤ atTop) (g : ℝ → ℝ) (hg : Continuous g) :
    Ultra.OpBdd (fun k => fc g (A k)) ∧ fc g (Ultra.map ω A) = Ultra.map ω fun k => fc g (A k) := by
  classical
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hB : Ultra.OpBdd (fun k => fc g (A k)) := opBdd_of_ge M k₀ fun k hk =>
    norm_cfc_unit_le (hpos k hk) (hA k) hM0 fun x hx => hM x hx
  refine ⟨hB, ?_⟩
  let A' : ∀ k, E k →L[ℂ] E k := fun k => if k₀ ≤ k then A k else 0
  have hA' : ∀ k, ‖A' k‖ ≤ 1 := fun k => by
    simp only [A']
    split_ifs
    · exact hA k
    · simp
  have hA'' : Ultra.OpBdd A' := ⟨1, hA'⟩
  have hs : ∀ k, IsSelfAdjoint (A' k) := fun k => by
    simp only [A']
    split_ifs with h
    · exact (hpos k h).isSelfAdjoint
    · exact IsSelfAdjoint.zero _
  have e1 : Ultra.map ω A = Ultra.map ω A' := by
    refine map_congr_ev ⟨1, hA⟩ hA'' ?_
    filter_upwards [ev_ge hω k₀] with k hk
    simp only [A', if_pos hk]
  have hB' : Ultra.OpBdd (fun k => fc g (A' k)) := by
    refine opBdd_of_ge M k₀ fun k hk => ?_
    simp only [A', if_pos hk]
    exact norm_cfc_unit_le (hpos k hk) (hA k) hM0 fun x hx => hM x hx
  rw [e1]
  refine (Ultra.map_cfc A' hA'' hs 1 hA' g hg).trans ?_
  refine map_congr_ev hB' hB ?_
  filter_upwards [ev_ge hω k₀] with k hk
  simp only [A', if_pos hk]
  rfl

/-- Functions of `e^{-H}` on the ultraproduct are the ultraproducts of the functions of the lattice operators. -/
theorem fc_Kheat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ι : Type) [Fintype ι] (g : ℝ → ℝ) (hg : Continuous g) :
    Ultra.OpBdd (fun k => fc g (S.step1 ι k)) ∧ fc g (S.Kheat ω fun _ : ι => 1) = Ultra.map ω fun k => fc g (S.step1 ι k) := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  rw [Kheat_one]
  exact fc_map (fun k => S.step1 ι k) (fun k => norm_heatN_le S k _) k₀ (fun k hk => (hk₀ k hk ι).heat_pos _) hω g hg

theorem funOf_Kheat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ι : Type) [Fintype ι] {Λ a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) :
    Ultra.OpBdd (fun k => funOf F (S.step1 ι k)) ∧ funOf F (S.Kheat ω fun _ : ι => 1) = Ultra.map ω fun k => funOf F (S.step1 ι k) :=
  fc_Kheat hIn hω ι _ (continuous_ofEnergy hF)

/-- `e^{-sH} e^{-tH} = e^{-(s+t)H}` if `t` is a natural number. -/
theorem Kheat_add (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (n : ℕ) (f : S.KK ω ι) :
    S.Kheat ω s (S.Kheat ω (fun _ => (n : ℝ)) f) = S.Kheat ω (fun i => s i + n) f := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  have h : (S.Kheat ω s).comp (S.Kheat ω (fun _ => (n : ℝ))) = S.Kheat ω (fun i => s i + n) := by
    refine (Ultra.map_comp _ _ (opBdd_heatN _) (opBdd_heatN _)).trans ?_
    refine map_congr_ev ((opBdd_heatN _).comp (opBdd_heatN _)) (opBdd_heatN _) ?_
    filter_upwards [ev_ge hω k₀] with k hk
    rw [(hk₀ k hk ι).heat_add]
    refine congrArg (S.heatN k) (funext fun i => ?_)
    have h1 : (n : ℝ) * (S.R k : ℝ) = ((n * S.R k : ℕ) : ℝ) := by push_cast; ring
    rw [Pi.add_apply, add_mul, h1, Nat.ceil_natCast, Nat.ceil_add_natCast (mul_nonneg (hs i) (Nat.cast_nonneg _))]
  exact congrArg (fun L => L f) h

/-- **The gap** on the ultraproduct. -/
theorem Kgap (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {γ : ℝ} (hγ : 0 < γ) (hγm : γ < T.m) {ι : Type} [Fintype ι] (f : S.KK ω ι)
    (hf : ⟪Kone ω S ι, f⟫_ℂ = 0) : ‖S.Kheat ω (fun _ => 1) f‖ ≤ Real.exp (-γ) * ‖f‖ := by
  obtain ⟨k₀, hk₀⟩ := row_gap T hIn γ hγ hγm
  obtain ⟨k₁, hk₁⟩ := row_facts T hIn
  -- the projection to the complement of the constants
  let Q : ∀ k, S.L2 ι k →L[ℂ] S.L2 ι k := fun k => 1 - S.EB k ∅
  have hQ : Ultra.OpBdd Q := opBdd_one_sub ∅
  have h0 : S.KE ω ∅ f = 0 := by
    refine Ultra.induction_mk (p := fun v : S.KK ω ι => S.KE ω ∅ v = ⟪Kone ω S ι, v⟫_ℂ • Kone ω S ι) ?_ (fun x hx => ?_) f |>.trans (by rw [hf, zero_smul])
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · unfold ScalingSequence.KE Kone
      rw [Ultra.map_mk _ (opBdd_EB _) _ hx, ← Ultra.mk_smul _ _ bdd_oneN]
      refine Ultra.mk_congr _ _ ((opBdd_EB _).apply hx) (bdd_oneN.smul _) ?_
      have h1 := Ultra.inner_mk (ω := ω) (S.oneN ι) x bdd_oneN hx
      refine squeeze_zero (fun _ => norm_nonneg _) (g := fun k => ‖⟪S.oneN ι k, x k⟫_ℂ - ⟪Ultra.mk ω (S.oneN ι), Ultra.mk ω x⟫_ℂ‖) (fun k => ?_) ?_
      · rw [EB_empty, ← sub_smul, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_oneN_le k)
      · have := (h1.sub_const ⟪Ultra.mk ω (S.oneN ι), Ultra.mk ω x⟫_ℂ).norm
        rwa [sub_self, norm_zero] at this
  have h1 : Ultra.map ω Q f = f := by
    have : Ultra.map ω Q = 1 - S.KE ω ∅ := map_one_sub (opBdd_EB _)
    rw [this]
    change f - S.KE ω ∅ f = f
    rw [h0, sub_zero]
  have h2 : S.Kheat ω (fun _ => 1) f = Ultra.map ω (fun k => (S.step1 ι k).comp (Q k)) f := by
    rw [← Ultra.map_comp _ _ (opBdd_step1 ι) hQ, ContinuousLinearMap.comp_apply, h1, Kheat_one]
  rw [h2]
  refine norm_map_apply_le ((opBdd_step1 ι).comp hQ) _ ?_ f
  filter_upwards [ev_ge hω k₀, ev_ge hω k₁] with k hk hk'
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => ?_
  have h3 : ⟪S.oneN ι k, Q k x⟫_ℂ = 0 := by
    have h4 : ⟪S.oneN ι k, S.EB k ∅ x⟫_ℂ = ⟪S.oneN ι k, x⟫_ℂ := by
      have := (EB_isSelfAdjoint S k (∅ : Set (ι × Plane))).isSymmetric (S.oneN ι k) x
      change ⟪S.EB k ∅ (S.oneN ι k), x⟫_ℂ = ⟪S.oneN ι k, S.EB k ∅ x⟫_ℂ at this
      rw [← this, EB_one]
    change ⟪S.oneN ι k, x - S.EB k ∅ x⟫_ℂ = 0
    rw [inner_sub_right, h4, sub_self]
  have h5 := hk₀ k hk ι (fun _ => S.R k) (S.R k) (Q k x) (fun _ => le_rfl) h3
  have hR : (0 : ℝ) < S.R k := Nat.cast_pos.2 (hk₁ k hk' ι).R_pos
  rw [div_self hR.ne', mul_one] at h5
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  -- `Q` is a contraction
  have hsa := (EB_isSelfAdjoint S k (∅ : Set (ι × Plane))).isSymmetric
  have hid : S.EB k ∅ (S.EB k ∅ x) = S.EB k ∅ x := congrArg (fun L => L x) (EB_comp_of_subset S k (∅ : Set (ι × Plane)) ∅ subset_rfl).1
  have h6 : ⟪S.EB k ∅ x, Q k x⟫_ℂ = 0 := by
    change ⟪S.EB k ∅ x, x - S.EB k ∅ x⟫_ℂ = 0
    have := hsa x (x - S.EB k ∅ x)
    change ⟪S.EB k ∅ x, x - S.EB k ∅ x⟫_ℂ = ⟪x, S.EB k ∅ (x - S.EB k ∅ x)⟫_ℂ at this
    rw [this, map_sub, hid, sub_self, inner_zero_right]
  have h7 := @norm_add_sq ℂ _ _ _ _ (S.EB k ∅ x) (Q k x)
  have h8 : S.EB k ∅ x + Q k x = x := add_sub_cancel _ _
  rw [h8, h6, map_zero, mul_zero, add_zero] at h7
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖S.EB k ∅ x‖]) (norm_nonneg _)

/-- **Locality** on the ultraproduct. -/
theorem Kql (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (P s : ℝ) (A : Set (ι × Plane)),
    d₀ ≤ s → Cov P A → ∀ f : S.KK ω ι,
      (∀ t : ι → ℝ, ‖S.Kheat ω t (S.KE ω A f) - S.KE ω (nbhd s A) (S.Kheat ω t (S.KE ω A f))‖ ≤ C * P * Real.exp (-(T.m / 2 * s)) * ‖f‖) ∧
      ∀ X : Set (ι × Plane), ‖S.KE ω X (S.KE ω A f) - S.KE ω (nbhd s A) (S.KE ω X (S.KE ω A f))‖ ≤ C * P * Real.exp (-(T.m / 2 * s)) * ‖f‖ := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd, h⟩ := lem_ql T hIn (T.m / 2) (by linarith) (by linarith)
  refine ⟨C, d₀, hC, hd, fun ι _ P s A hs hA f => ?_⟩
  obtain ⟨_, p, hp, hcov⟩ := hA
  have key : ∀ (O : ∀ k, S.L2 ι k →L[ℂ] S.L2 ι k), Ultra.OpBdd O → (∀ k ≥ k₀, ‖(1 - S.EB k (nbhd s A)).comp ((O k).comp (S.EB k A))‖ ≤ C * p * Real.exp (-(T.m / 2 * s))) →
      ‖Ultra.map ω O (S.KE ω A f) - S.KE ω (nbhd s A) (Ultra.map ω O (S.KE ω A f))‖ ≤ C * P * Real.exp (-(T.m / 2 * s)) * ‖f‖ := by
    intro O hO hb
    have e : Ultra.map ω (fun k => (1 - S.EB k (nbhd s A)).comp ((O k).comp (S.EB k A))) f =
        Ultra.map ω O (S.KE ω A f) - S.KE ω (nbhd s A) (Ultra.map ω O (S.KE ω A f)) := by
      rw [← Ultra.map_comp _ _ (opBdd_one_sub _) (hO.comp (opBdd_EB _)), ← Ultra.map_comp _ _ hO (opBdd_EB _), map_one_sub (opBdd_EB _)]
      rfl
    rw [← e]
    refine (norm_map_apply_le ((opBdd_one_sub _).comp (hO.comp (opBdd_EB _))) (C * p * Real.exp (-(T.m / 2 * s))) ?_ f).trans ?_
    · filter_upwards [ev_ge hω k₀] with k hk using hb k hk
    · gcongr
  exact ⟨fun t => key _ (opBdd_heatN _) fun k hk => (h k hk ι p s A hs hcov).1 _, fun X => key _ (opBdd_EB X) fun k hk => (h k hk ι p s A hs hcov).2 X⟩

/-- **Locality for functions of the energy** on the ultraproduct. -/
theorem Kql_fun (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ι : Type) [Fintype ι] (P s Λ : ℝ) (F : ℝ → ℝ) (A : Set (ι × Plane)), d₀ ≤ s → 1 ≤ Λ → F ∈ Gevrey Λ a b → Cov P A → ∀ f : S.KK ω ι,
      let g := funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A f)
      ‖g - S.KE ω (nbhd s A) g‖ ≤ C * P * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) * ‖f‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := lem_ql_fun T hIn a b ha hab
  refine ⟨C, c, d₀, hC, hc, fun ι _ P s Λ F A hs hΛ hF hA f => ?_⟩
  obtain ⟨_, p, hp, hcov⟩ := hA
  obtain ⟨hO, e0⟩ := funOf_Kheat hIn hω ι hF
  have e : Ultra.map ω (fun k => (1 - S.EB k (nbhd s A)).comp ((funOf F (S.step1 ι k)).comp (S.EB k A))) f =
      funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A f) - S.KE ω (nbhd s A) (funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A f)) := by
    rw [← Ultra.map_comp _ _ (opBdd_one_sub _) (hO.comp (opBdd_EB _)), ← Ultra.map_comp _ _ hO (opBdd_EB _), map_one_sub (opBdd_EB _), e0]
    rfl
  simp only
  rw [← e]
  refine (norm_map_apply_le ((opBdd_one_sub _).comp (hO.comp (opBdd_EB _))) (C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ)))) ?_ f).trans ?_
  · filter_upwards [ev_ge hω k₀] with k hk using h k hk ι p s Λ F A hs hΛ hF hcov
  · gcongr

end

end IsingCompleteness.Mot
