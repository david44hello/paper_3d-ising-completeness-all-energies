-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialOcc
public import IsingCompleteness.Calculus.Op

/-!
# The last step of the operators and the product maps

A function of the energy of a localized vector of the ultraproduct lies in the limit theory. So the last step of an operator, the cutoff of the energy and the projection to occupied vectors, commutes with the product maps up to small errors.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Gevrey functions times the exponential function -/

lemma gevrey_one_le {Λ a b : ℝ} {F : ℝ → ℝ} (h : F ∈ Gevrey Λ a b) : F ∈ Gevrey (max 1 |Λ|) a b := Fib.gevrey_mono (le_max_right _ _) le_rfl le_rfl h

lemma gevrey_exp {Λ a b : ℝ} (hΛ : 1 ≤ Λ) (hb : 0 ≤ b) {θ : ℝ → ℝ} (hθ : θ ∈ Gevrey Λ a b) : ∃ Λ', 1 ≤ Λ' ∧ (fun x => θ x * Real.exp x) ∈ Gevrey Λ' a b := by
  have hE : 1 ≤ Real.exp b := Real.one_le_exp hb
  refine ⟨2 * Λ * Real.exp b, by nlinarith, hθ.1.mul Real.contDiff_exp, fun x hx => hθ.2.1 (tsupport_mul_subset_left hx), fun k x => ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · have h1 : iteratedDeriv k (fun x => θ x * Real.exp x) x = ∑ i ∈ Finset.range (k + 1), k.choose i * iteratedDeriv i θ x * iteratedDeriv (k - i) Real.exp x :=
      iteratedDeriv_mul (f := θ) (g := Real.exp) ((hθ.1.of_le (by exact_mod_cast le_top)).contDiffAt) (Real.contDiff_exp.contDiffAt)
    rw [h1]
    have h2 : ∀ i ∈ Finset.range (k + 1), |k.choose i * iteratedDeriv i θ x * iteratedDeriv (k - i) Real.exp x| ≤ k.choose i * (Λ ^ (k + 1) * (k.factorial : ℝ) ^ 2 * Real.exp b) := by
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.1 hi; omega
      have he : iteratedDeriv (k - i) Real.exp x = Real.exp x := by rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      rw [he, abs_mul, abs_mul, Nat.abs_cast, Real.abs_exp, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ((hθ.2.2 i x).trans (mul_le_mul (pow_le_pow_right₀ hΛ (by omega)) ?_ (by positivity) (by positivity))) (Real.exp_le_exp.2 hx.2) (Real.exp_pos _).le (by positivity)) (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le hik) 2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [← Finset.sum_mul]
    have h3 : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
    rw [h3]
    have h4 : Real.exp b ≤ Real.exp b ^ (k + 1) := le_self_pow₀ hE (by omega)
    have h5 : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ k * (Λ ^ (k + 1) * (k.factorial : ℝ) ^ 2 * Real.exp b) ≤ 2 ^ (k + 1) * (Λ ^ (k + 1) * (k.factorial : ℝ) ^ 2 * Real.exp b ^ (k + 1)) :=
          mul_le_mul h5 (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  · have h0 : (fun x => θ x * Real.exp x) =ᶠ[nhds x] fun _ => 0 := by
      have h1 : x ∉ tsupport θ := fun h => hx (hθ.2.1 h)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
      rw [hz]; simp
    rw [h0.iteratedDeriv_eq k]
    have h2 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
      cases k <;> simp [iteratedDeriv_const]
    rw [h2, abs_zero]; positivity

/-! ### The range of the embedding -/

lemma covered_bounded {ι : Type} {p : ℕ} {B : Set (ι × Plane)} (h : Covered p B) : Bornology.IsBounded (Prod.snd '' B) := by
  obtain ⟨z, hz⟩ := h
  refine (Bornology.isBounded_iUnion.2 fun j : Fin p => Metric.isBounded_closedBall (x := (z j).2) (r := 1)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, -, h⟩ := hz x hx
  exact Set.mem_iUnion.2 ⟨j, h⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

lemma closed_range (ι : Type) [Fintype ι] : IsClosed (Set.range (Em.emb ι)) := (Em.emb ι).isometry.isClosedEmbedding.isClosed_range

/-- Functions of the energy of localized vectors lie in the limit theory. -/
lemma range_fun (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) {ι : Type} [Fintype ι] {p : ℕ}
    {A : Set (ι × Plane)} (hA : Covered p A) (f : S.KK ω ι) : ∃ y : T.HH ι, Em.emb ι y = funOf F (KS S ω ι) (S.KE ω A f) := by
  obtain ⟨Λ₁, hΛ₁, hG⟩ := gevrey_exp (le_max_left _ _) (ha.le.trans hab.le) (gevrey_one_le hF)
  set G := fun x => F x * Real.exp x with hGd
  obtain ⟨D, -, hD⟩ := funOf_KS (ω := ω) hIn.lattice hω (Fib.gevrey_ofEnergy hG)
  have e := (Fib.funOf_exp (hD ι).1 (Fib.gevrey_ofEnergy hG) (F := F) (fun x => mul_comm _ _)).1
  obtain ⟨C, c, d₀, hC, hc, hloc⟩ := K_fun_local (ω := ω) hIn.lattice hω ha hab hΛ₁ hG
  set w := funOf G (KS S ω ι) (S.KE ω A f) with hw
  have e1 : funOf F (KS S ω ι) (S.KE ω A f) = KS S ω ι w := by rw [← e]; rfl
  rw [e1]
  change KS S ω ι w ∈ Set.range (Em.emb ι)
  rw [← (closed_range Em ι).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  -- a large radius
  have hlim : Tendsto (fun n : ℕ => C * p * Real.exp (-(c * Real.sqrt n)) * ‖f‖) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(c * Real.sqrt n))) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc ?_))
      exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using (h1.const_mul (C * p)).mul_const ‖f‖
  obtain ⟨n, hn, hnd⟩ := ((hlim.eventually_lt_const hε).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop d₀)).exists
  obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := ι) 1 one_pos (nbhd n A) (covered_bounded (Clus.Covered.nbhd' hA (r := (n : ℝ)) (m := n) le_rfl))
  refine ⟨_, ⟨Q w, rfl⟩, ?_⟩
  rw [hQ, dist_eq_norm]
  change ‖KS S ω ι w - KS S ω ι (S.KE ω (nbhd n A) w)‖ < ε
  rw [← map_sub]
  refine (LimB.norm_Kheat_apply_le S _ _).trans_lt ((hloc ι p n A hnd hA f).trans_lt hn)

lemma emb_back_of_range {ι : Type} [Fintype ι] {f : S.KK ω ι} (h : ∃ y : T.HH ι, Em.emb ι y = f) : Em.emb ι (Em.back ι f) = f := by
  obtain ⟨y, rfl⟩ := h; rw [back_emb]

lemma funOf_symm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (F : ℝ → ℝ) (A : X →L[ℂ] X) (v w : X) : ⟪funOf F A v, w⟫_ℂ = ⟪v, funOf F A w⟫_ℂ := by
  have h : IsSelfAdjoint (funOf F A) := cfc_predicate _ _
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.1 h]

/-- Functions of the energy commute with the projection to the limit theory. -/
lemma funOf_back {Λ a b : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) {ι : Type} [Fintype ι] (f : S.KK ω ι) :
    funOf F (T.stepH ι) (Em.back ι f) = Em.back ι (funOf F (KS S ω ι) f) := by
  refine ext_inner_right ℂ fun v => ?_
  rw [funOf_symm, back_inner, back_inner, Em.emb_fun ι F v hF.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport F).trans hF.2.1))
    (hF.2.1.trans fun x hx => lt_of_lt_of_le ha hx.1), funOf_symm]
  rfl

lemma emb_funOf_back (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) {ι : Type} [Fintype ι] {p : ℕ}
    {A : Set (ι × Plane)} (hA : Covered p A) {f : S.KK ω ι} (hf : S.KE ω A f = f) : Em.emb ι (funOf F (T.stepH ι) (Em.back ι f)) = funOf F (KS S ω ι) f := by
  rw [funOf_back Em ha hF]
  refine emb_back_of_range Em ?_
  have h := range_fun Em hIn hω ha hab hF hA f
  rwa [hf] at h

/-- Without copies the ultraproduct is one-dimensional. -/
lemma emb_back_empty (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] [IsEmpty ι] (f : S.KK ω ι) : Em.emb ι (Em.back ι f) = f := by
  refine emb_back_of_range Em ?_
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  have hms : ∀ (m : MeasurableSpace (ι → Spins)) (s : Set (ι → Spins)), MeasurableSet[m] s := fun m s => by
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h]; exact @MeasurableSet.empty _ m
    · rw [Subsingleton.eq_univ_of_nonempty h]; exact @MeasurableSet.univ _ m
  have h1 : ∀ k, x k = ⟪S.oneN ι k, x k⟫_ℂ • S.oneN ι k := fun k => by
    rw [← EB_empty S k (x k)]
    exact ((EB_eq_self_iff S k ∅ (x k)).2 ⟨x k, fun s _ => hms _ _, EventuallyEq.rfl⟩).symm
  have hone : ∀ k, ‖S.oneN ι k‖ = 1 := fun k => by
    have h3 : ‖S.oneN ι k‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RowsAux.inner_oneN_oneN]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have hob : Ultra.Bdd fun k => S.oneN ι k := ⟨1, fun k => (hone k).le⟩
  obtain ⟨C, hC⟩ := hx
  have h2 := UltraCore.tendsto_limUnder_of_bdd ω (fun k => ⟪S.oneN ι k, x k⟫_ℂ) ⟨C, fun k => (norm_inner_le_norm _ _).trans (by rw [hone, one_mul]; exact hC k)⟩
  set c := limUnder (ω : Filter ℕ) fun k => ⟪S.oneN ι k, x k⟫_ℂ with hc
  refine ⟨c • T.vacN ι, ?_⟩
  rw [map_smul, Em.emb_vac, ← Ultra.mk_smul _ _ hob]
  refine Ultra.mk_congr _ _ (hob.smul c) ⟨C, hC⟩ ?_
  have h3 : ∀ k, ‖c • S.oneN ι k - x k‖ = ‖c - ⟪S.oneN ι k, x k⟫_ℂ‖ := fun k => by
    conv_lhs => rw [h1 k]
    rw [← sub_smul, norm_smul, hone, mul_one]
  simp only [h3]
  have h4 := ((tendsto_const_nhds (x := c)).sub h2).norm
  rwa [sub_self, norm_zero] at h4

/-! ### Images of product maps -/

lemma EB_img {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {β : ι → κ} {B : Set (ι × Plane)} {J : S.L2 ι k →L[ℂ] S.L2 κ k} (h : S.IsReading k β B J) :
    (S.EB k (Clus.imgReg β B)).comp J = J := by
  refine Clus.eq_of_bdd fun f M hM => ?_
  obtain ⟨g, g1, g2, g3⟩ := Clus.bdd_rep (onRow (S.R k) B) f hM
  have e : J f = J (S.EB k B f) := by conv_lhs => rw [← h.1]
                                      rfl
  have h1 := h.2 g g1.measurable g2 _ g3
  rw [ContinuousLinearMap.comp_apply, e]
  refine (EB_eq_self_iff S k _ _).2 ⟨fun σ => g (Clus.pull β σ), ?_, h1⟩
  rw [← Clus.imgSites_onRow]
  exact g1.measurable.comp (Clus.measurable_pull_sites β _)

lemma KE_img (hω : (ω : Filter ℕ) ≤ atTop) {ι κ : Type} [Fintype ι] [Fintype κ] {β : ι → κ} {B : Set (ι × Plane)}
    (b : Ultra.OpBdd fun k => S.readN k β B) (r : ∀ᶠ k in (ω : Filter ℕ), S.IsReading k β B (S.readN k β B)) (f : S.KK ω ι) :
    S.KE ω (Clus.imgReg β B) (S.Kread ω β B f) = S.Kread ω β B f := by
  have _ := hω
  have h : (S.KE ω (Clus.imgReg β B)).comp (S.Kread ω β B) = S.Kread ω β B := by
    unfold ScalingSequence.KE ScalingSequence.Kread
    rw [Ultra.map_comp _ _ (LimB.opBdd_EB S _) b]
    refine Ultra.map_congr _ _ ((LimB.opBdd_EB S _).comp b) b (tendsto_const_nhds.congr' ?_)
    filter_upwards [r] with k h
    rw [EB_img h, sub_self, norm_zero]
  exact congrArg (fun A => A f) h

/-! ### The cutoff of the energy -/

lemma norm_stepH_le (ι : Type) [Fintype ι] : ‖T.stepH ι‖ ≤ 1 := by
  have h := LimB.norm_DN_le T (ι := ι) (ζ := ((1 : ℝ) : ℂ)) (by simp)
  rw [LimB.DN_ofReal] at h
  exact h

lemma ecut_norm {Λ a b : ℝ} {φ : ℝ → ℝ} (hφ : φ ∈ Gevrey Λ a b) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (ι : Type) [Fintype ι], ‖T.ecut φ ι‖ ≤ D := by
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le (ofEnergy φ) (Fib.gevrey_ofEnergy hφ) 1
  refine ⟨max 1 D, le_max_left _ _, fun ι _ => ?_⟩
  unfold ScalingLimit.ecut
  split_ifs
  · exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  · exact (hD _ _ (norm_stepH_le ι)).trans (le_max_right _ _)

/-- **The cutoff of the energy and the product maps.** -/
theorem ecut_read (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) {φ : ℝ → ℝ} (hφ : φ ∈ Gevrey Λ a b) :
    ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p p' : ℕ) (D : ℝ) (A B' : Set (ι × Plane)) (Y : S.KK ω ι), d₀ ≤ D → Function.Surjective β →
      GoodReg C c β p D A → GoodReg C c β p' D B' → nbhd (D / 3) A ⊆ B' → S.KE ω A Y = Y →
        ‖Em.emb κ (T.ecut φ κ (Em.back κ (S.Kread ω β A Y))) - S.Kread ω β B' (Em.emb ι (T.ecut φ ι (Em.back ι Y)))‖ ≤ C * p * Real.exp (-(c * Real.sqrt D)) * ‖Y‖ := by
  classical
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, h₁⟩ := K_prod (ω := ω) hIn.lattice hω
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, h₂⟩ := K_prod_fun (ω := ω) hIn.lattice hω ha hab (le_max_left 1 |Λ|) (gevrey_one_le hφ)
  obtain ⟨C₃, c₃, d₃, hC₃, hc₃, h₃⟩ := K_fun_local (ω := ω) hIn.lattice hω ha hab (le_max_left 1 |Λ|) (gevrey_one_le hφ)
  set C := max C₁ (C₂ + 2 * C₃) with hC
  set c := min c₁ (min c₂ (c₃ / Real.sqrt 3)) with hc
  have hC0 : 0 < C := by positivity
  have hc0 : 0 < c := by positivity
  refine ⟨C, c, max d₁ (max d₂ (3 * d₃)), hC0, hc0, fun ι κ _ _ β p p' D A B' Y hD hβ hA hB' hAB hY => ?_⟩
  have hD1 : d₁ ≤ D := (le_max_left _ _).trans hD
  have hD2 : d₂ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hD3 : 3 * d₃ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  have hD0 : 0 ≤ D := by linarith
  have mono : ∀ {C' c' x : ℝ} (q : ℕ), C' ≤ C → c ≤ c' → 0 ≤ x → C' * q * Real.exp (-(c' * x)) ≤ C * q * Real.exp (-(c * x)) := fun q hC' hc' hx => by gcongr
  have hC1 : C₁ ≤ C := le_max_left _ _
  have hC2 : C₂ ≤ C := le_trans (by linarith) (le_max_right _ _)
  have hcc1 : c ≤ c₁ := min_le_left _ _
  have hcc2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have g1 : GoodReg C₁ c₁ β p D A := ⟨hA.cov, hA.sep, (mono p hC1 hcc1 hD0).trans hA.small⟩
  have g1' : GoodReg C₁ c₁ β p' D B' := ⟨hB'.cov, hB'.sep, (mono p' hC1 hcc1 hD0).trans hB'.small⟩
  have g2 : GoodReg C₂ c₂ β p D A := ⟨hA.cov, hA.sep, (mono p hC2 hcc2 hD0).trans hA.small⟩
  obtain ⟨b1, b2, r1, n1, -, -⟩ := h₁ ι κ β p D A hD1 g1
  obtain ⟨b1', -, r1', n1', -, -⟩ := h₁ ι κ β p' D B' hD1 g1'
  by_cases hemp : IsEmpty ι
  · -- no factors
    have hκ : IsEmpty κ := ⟨fun j => by obtain ⟨i, -⟩ := hβ j; exact hemp.elim i⟩
    have e1 : T.ecut φ ι = ContinuousLinearMap.id ℂ _ := by unfold ScalingLimit.ecut; rw [if_pos hemp]
    have e2 : T.ecut φ κ = ContinuousLinearMap.id ℂ _ := by unfold ScalingLimit.ecut; rw [if_pos hκ]
    have hA' : A ⊆ B' := (Clus.subset_nbhd (by positivity) A).trans hAB
    rw [e1, e2, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, emb_back_empty Em hω, emb_back_empty Em hω]
    have := Kread_restrict hω hA' b1' r1' b1 Y
    rw [hY] at this
    rw [this, sub_self, norm_zero]
    positivity
  · have hκ : ¬ IsEmpty κ := fun h => hemp ⟨fun i => h.elim (β i)⟩
    have e1 : T.ecut φ ι = funOf φ (T.stepH ι) := by unfold ScalingLimit.ecut; rw [if_neg hemp]
    have e2 : T.ecut φ κ = funOf φ (T.stepH κ) := by unfold ScalingLimit.ecut; rw [if_neg hκ]
    rw [e1, e2, emb_funOf_back Em hIn hω ha hab hφ hA.cov hY, emb_funOf_back Em hIn hω ha hab hφ (Clus.Covered.img hA.cov β) (KE_img hω b1 r1 Y)]
    set g := funOf φ (KS S ω ι) Y with hg
    have a1 := h₂ ι κ β p D A hD2 g2 hβ Y
    rw [hY] at a1
    have a2 := h₃ ι p (D / 3) A (by linarith) hA.cov Y
    rw [hY] at a2
    have a3 := Kread_restrict hω hAB b1' r1' b2 g
    have a4 : ‖S.Kread ω β (nbhd (D / 3) A) g - S.Kread ω β B' g‖ ≤ 2 * (C₃ * p * Real.exp (-(c₃ * Real.sqrt (D / 3))) * ‖Y‖) := by
      rw [← a3, norm_sub_rev, ← map_sub]
      exact ((S.Kread ω β B').le_of_opNorm_le n1' _).trans (mul_le_mul_of_nonneg_left a2 zero_le_two)
    have e3 : c₃ * Real.sqrt (D / 3) = c₃ / Real.sqrt 3 * Real.sqrt D := by rw [Real.sqrt_div' _ (by norm_num)]; ring
    rw [e3] at a4
    have hs := Real.sqrt_nonneg D
    have k1 : Real.exp (-(c₂ * Real.sqrt D)) ≤ Real.exp (-(c * Real.sqrt D)) := by gcongr
    have k2 : Real.exp (-(c₃ / Real.sqrt 3 * Real.sqrt D)) ≤ Real.exp (-(c * Real.sqrt D)) := by
      gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ ‖funOf φ (KS S ω κ) (S.Kread ω β A Y) - S.Kread ω β (nbhd (D / 3) A) g‖ + ‖S.Kread ω β (nbhd (D / 3) A) g - S.Kread ω β B' g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₂ * p * Real.exp (-(c₂ * Real.sqrt D)) * ‖Y‖ + 2 * (C₃ * p * Real.exp (-(c₃ / Real.sqrt 3 * Real.sqrt D)) * ‖Y‖) := add_le_add a1 a4
      _ ≤ C₂ * p * Real.exp (-(c * Real.sqrt D)) * ‖Y‖ + 2 * (C₃ * p * Real.exp (-(c * Real.sqrt D)) * ‖Y‖) := by gcongr
      _ = (C₂ + 2 * C₃) * p * Real.exp (-(c * Real.sqrt D)) * ‖Y‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

variable {P : CalcParam}

/-- **The last step of the operators and the product maps.** A vector `x` of `n` clusters is read in the factors `ι` by `o`, and in the factors `κ` by `β ∘ o`. -/
theorem ends_read (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (𝒟 : OpData P) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ d₀ ∧
    ∀ (ν ι κ : Type) [Fintype ν] [Fintype ι] [Fintype κ] (o : ν → ι) (β : ι → κ) (p p' : ℕ) (D : ℝ) (A : Set (ν × Plane)) (B' : Set (ι × Plane)) (x : T.HH ν), d₀ ≤ D → Function.Surjective o → Function.Surjective β →
      GoodReg C c o p D A → GoodReg C c (β ∘ o) p D A → GoodReg C c β p D (Clus.imgReg o A) → GoodReg C c β p' D B' → nbhd (D / 3) (Clus.imgReg o A) ⊆ B' → T.Occupied x →
        ‖Em.emb κ (𝒟.ends T κ (Em.back κ (S.Kread ω (β ∘ o) A (Em.emb ν x)))) - S.Kread ω β B' (Em.emb ι (𝒟.ends T ι (Em.back ι (S.Kread ω o A (Em.emb ν x)))))‖ ≤
          C * p * (Fintype.card ι + Fintype.card κ + 1) * Real.exp (-(c * Real.sqrt D)) * ‖x‖ := by
  obtain ⟨Λ, hφ⟩ := 𝒟.φ_gevrey
  have hm := P.m_pos
  have hY := P.Y_large
  have hab : P.m / 4 < 21 / 20 * P.Y := by linarith
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, h₁⟩ := K_prod (ω := ω) hIn.lattice hω
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, h₂⟩ := ecut_read Em hIn hω (by linarith) hab hφ
  obtain ⟨M, hM, hMn⟩ := ecut_norm (T := T) hφ
  set C := max C₁ (max (2 * C₂) (2 * M * C₁)) with hC
  set c := min c₁ c₂ with hc
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by positivity
  have hc0 : 0 < c := by positivity
  refine ⟨C, c, max d₁ d₂, hC0, hc0, hd₁.trans (le_max_left _ _), fun ν ι κ _ _ _ o β p p' D A B' x hD ho hβ g1 g2 g3 g4 hsub hx => ?_⟩
  have hD1 : d₁ ≤ D := (le_max_left _ _).trans hD
  have hD2 : d₂ ≤ D := (le_max_right _ _).trans hD
  have hD0 : 1 ≤ D := hd₁.trans hD1
  have hD00 : 0 ≤ D := by linarith
  have hCC1 : C₁ ≤ C := le_max_left _ _
  have hCC2 : 2 * C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCC3 : 2 * M * C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have mono : ∀ {C' c' : ℝ} (q : ℕ), C' ≤ C → c ≤ c' → C' * q * Real.exp (-(c' * D)) ≤ C * q * Real.exp (-(c * D)) := fun q hC' hc' => by gcongr
  have w1 : ∀ {ι κ : Type} {β : ι → κ} {q : ℕ} {B : Set (ι × Plane)}, GoodReg C c β q D B → GoodReg C₁ c₁ β q D B := fun h => ⟨h.cov, h.sep, (mono _ hCC1 (min_le_left _ _)).trans h.small⟩
  have w2 : ∀ {ι κ : Type} {β : ι → κ} {q : ℕ} {B : Set (ι × Plane)}, GoodReg C c β q D B → GoodReg C₂ c₂ β q D B := fun h => ⟨h.cov, h.sep, (mono _ (by linarith) (min_le_right _ _)).trans h.small⟩
  obtain ⟨b1, -, r1, n1, -, k1⟩ := h₁ ν ι o p D A hD1 (w1 g1)
  obtain ⟨b2, -, r2, n2, -, k2⟩ := h₁ ν κ (β ∘ o) p D A hD1 (w1 g2)
  obtain ⟨b3, -, r3, n3, -, -⟩ := h₁ ι κ β p D (Clus.imgReg o A) hD1 (w1 g3)
  obtain ⟨b4, -, r4, n4, -, -⟩ := h₁ ι κ β p' D B' hD1 (w1 g4)
  set Y := S.Kread ω o A (Em.emb ν x) with hYd
  have hYn : ‖Y‖ ≤ 2 * ‖x‖ := by
    have := (S.Kread ω o A).le_of_opNorm_le n1 (Em.emb ν x)
    rwa [LinearIsometry.norm_map] at this
  have hZ : S.Kread ω (β ∘ o) A (Em.emb ν x) = S.Kread ω β (Clus.imgReg o A) Y := (Kread_comp hω (show A ⊆ liftReg o (Clus.imgReg o A) from fun z hz => ⟨z.1, rfl, hz⟩) b1 b3 r1 r3 b2 _).symm
  -- the projections to occupied vectors
  have o1 := occ_read Em hω (p' := 0) (d₀ := 0) ho k1 hx
  have o2 := occ_read Em hω (p' := 0) (d₀ := 0) (hβ.comp ho) k2 hx
  have main := h₂ ι κ β p p' D (Clus.imgReg o A) B' Y hD2 hβ (w2 g3) (w2 g4) hsub (KE_img hω b1 r1 _)
  rw [hZ] at o2 ⊢
  set z := Em.back κ (S.Kread ω β (Clus.imgReg o A) Y) with hz
  set y := Em.back ι Y with hy
  set E := Real.exp (-(c * Real.sqrt D)) with hE
  have hsq : Real.sqrt D ≤ D := by
    rw [Real.sqrt_le_left hD00]; nlinarith
  have e1 : Real.exp (-(c₁ * D)) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact mul_le_mul (min_le_left _ _) hsq (Real.sqrt_nonneg _) hc₁.le
  have e2 : Real.exp (-(c₂ * Real.sqrt D)) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
  have hE0 : 0 < E := Real.exp_pos _
  have p1 : ‖Em.emb κ (𝒟.ends T κ z) - Em.emb κ (T.ecut 𝒟.φ κ z)‖ ≤ M * (Fintype.card κ * (C₁ * p * E * ‖x‖)) := by
    rw [← map_sub, LinearIsometry.norm_map]
    change ‖T.ecut 𝒟.φ κ (T.occ z) - T.ecut 𝒟.φ κ z‖ ≤ _
    rw [norm_sub_rev, ← map_sub]
    refine ((T.ecut 𝒟.φ κ).le_of_opNorm_le (hMn κ) _).trans (mul_le_mul_of_nonneg_left (o2.trans ?_) hM0.le)
    gcongr
  have p2 : ‖S.Kread ω β B' (Em.emb ι (T.ecut 𝒟.φ ι y)) - S.Kread ω β B' (Em.emb ι (𝒟.ends T ι y))‖ ≤ 2 * (M * (Fintype.card ι * (C₁ * p * E * ‖x‖))) := by
    rw [← map_sub, ← map_sub]
    refine ((S.Kread ω β B').le_of_opNorm_le n4 _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [LinearIsometry.norm_map]
    change ‖T.ecut 𝒟.φ ι y - T.ecut 𝒟.φ ι (T.occ y)‖ ≤ _
    rw [← map_sub]
    refine ((T.ecut 𝒟.φ ι).le_of_opNorm_le (hMn ι) _).trans (mul_le_mul_of_nonneg_left (o1.trans ?_) hM0.le)
    gcongr
  have p3 : ‖Em.emb κ (T.ecut 𝒟.φ κ z) - S.Kread ω β B' (Em.emb ι (T.ecut 𝒟.φ ι y))‖ ≤ 2 * C₂ * p * E * ‖x‖ := by
    refine main.trans ?_
    calc C₂ * p * Real.exp (-(c₂ * Real.sqrt D)) * ‖Y‖ ≤ C₂ * p * E * (2 * ‖x‖) := by gcongr
      _ = _ := by ring
  have hx0 := norm_nonneg x
  have hq : 0 ≤ p * E * ‖x‖ := by positivity
  calc ‖Em.emb κ (𝒟.ends T κ z) - S.Kread ω β B' (Em.emb ι (𝒟.ends T ι y))‖
      = ‖(Em.emb κ (𝒟.ends T κ z) - Em.emb κ (T.ecut 𝒟.φ κ z)) + (Em.emb κ (T.ecut 𝒟.φ κ z) - S.Kread ω β B' (Em.emb ι (T.ecut 𝒟.φ ι y))) +
          (S.Kread ω β B' (Em.emb ι (T.ecut 𝒟.φ ι y)) - S.Kread ω β B' (Em.emb ι (𝒟.ends T ι y)))‖ := by congr 1; abel
    _ ≤ M * (Fintype.card κ * (C₁ * p * E * ‖x‖)) + 2 * C₂ * p * E * ‖x‖ + 2 * (M * (Fintype.card ι * (C₁ * p * E * ‖x‖))) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 p3)) p2)
    _ = (M * C₁ * Fintype.card κ + 2 * C₂ + 2 * M * C₁ * Fintype.card ι) * (p * E * ‖x‖) := by ring
    _ ≤ (C * Fintype.card κ + C + C * Fintype.card ι) * (p * E * ‖x‖) := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        have : M * C₁ ≤ C := le_trans (by nlinarith) hCC3
        gcongr
    _ = _ := by ring

end

end IsingCompleteness.Spc
