-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsOcc
public import IsingCompleteness.Velocity.LimitsRow
public import IsingCompleteness.Proofs.LemFilter
public import IsingCompleteness.Proofs.GevreyBump

/-!
# Localization of vectors along the evolution

Functions of the energy, applied to functions on a region, are vectors of the limit theory (`exists_fun`). They stay localized under the evolution (`loc_fun`), and they can be cut to vectors with exponentially small tails (`cut_vec`).
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- `e^{-H}` on the ultraproduct. -/
noncomputable abbrev kk1 (S : ScalingSequence) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι] : S.KK ω ι →L[ℂ] S.KK ω ι := S.Kheat ω fun _ => (1 : ℝ)

theorem kk1_pos (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : (kk1 S ω ι).IsPositive := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn.lattice
  refine Ultra.map_nonneg _ (LimB.opBdd_heat S _) ?_
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk using (hk₀ k hk ι).heat_pos _

theorem kk1_norm : ‖kk1 S ω ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact LimB.norm_Kheat_apply_le S _ v

theorem kk1_spec (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {x : ℝ} (hx : x ∈ spectrum ℝ (kk1 S ω ι)) : 0 ≤ x ∧ x ≤ 1 :=
  ⟨spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 (kk1_pos hIn hω)) hx, (UltraCore.spectrum_mem_Icc _ 1 kk1_norm x hx).2⟩

theorem kk1_pow (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n : ℕ) (v : S.KK ω ι) : S.Kheat ω (fun _ => ((n + 1 : ℕ) : ℝ)) v = (kk1 S ω ι ^ (n + 1)) v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have h1 := LimB.Kheat_apply T hIn hω (ι := ι) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) one_pos v
    have h2 : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h2] at h1
    rw [← h1, ih, pow_succ (kk1 S ω ι) (n + 1)]
    rfl

theorem emb_cfc (Em : T.Embedding ω) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {g : ℝ → ℝ} (hg : Continuous g) (v : T.HH ι) : Em.emb ι (cfc g (T.stepH ι) v) = cfc g (kk1 S ω ι) (Em.emb ι v) :=
  Emb.cfc_intertwine (Em.emb ι).toContinuousLinearMap (T.stepH ι) (kk1 S ω ι) (step_selfAdjoint T) (kk1_pos hIn hω).isSelfAdjoint (fun x => Em.emb_heat ι (fun _ => 1) x fun _ => zero_le_one) g hg v

/-! ### Cutoffs of the energy -/

/-- What we use of a cutoff. -/
structure IsCut (φ : ℝ → ℝ) (Λ a b : ℝ) : Prop where
  one_le : 1 ≤ Λ
  a_pos : 0 < a
  lt : a < b
  mem : φ ∈ Gevrey Λ a b
  range : ∀ E, 0 ≤ φ E ∧ φ E ≤ 1

theorem exists_cut (a c d b : ℝ) (ha : 0 < a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b) : ∃ (φ : ℝ → ℝ) (Λ : ℝ), IsCut φ Λ a b ∧ ∀ E ∈ Icc c d, φ E = 1 := by
  obtain ⟨Λ, φ, h1, h2, h3, h4⟩ := exists_gevrey_cutoff a c d b hac hcd hdb
  exact ⟨φ, Λ, ⟨h1, ha, by linarith, h2, h3⟩, h4⟩

variable {φ ψ : ℝ → ℝ} {Λ a b Λ' a' b' : ℝ}

theorem IsCut.support (h : IsCut φ Λ a b) {E : ℝ} (hE : φ E ≠ 0) : a ≤ E ∧ E ≤ b := h.mem.2.1 (subset_tsupport φ hE)

theorem IsCut.cont (h : IsCut φ Λ a b) : Continuous (ofEnergy φ) :=
  Emb.continuous_ofEnergy h.mem.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun E hE => h.support hE) fun E hE => lt_of_lt_of_le h.a_pos (h.mem.2.1 hE).1

theorem IsCut.bound (h : IsCut φ Λ a b) (x : ℝ) : ‖ofEnergy φ x‖ ≤ 1 := by
  rw [ofEnergy]
  split_ifs
  · simp
  · rw [Real.norm_of_nonneg (h.range _).1]
    exact (h.range _).2

theorem fun_norm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (h : IsCut φ Λ a b) (A : X →L[ℂ] X) (x : X) : ‖funOf φ A x‖ ≤ ‖x‖ :=
  ((funOf φ A).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_cfc_le zero_le_one fun y _ => h.bound y))

theorem fun_fun {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (h : IsCut φ Λ a b) (h' : IsCut ψ Λ' a' b') (h1 : ∀ E ∈ Icc a b, ψ E = 1) (A : X →L[ℂ] X) (x : X) :
    funOf ψ A (funOf φ A x) = funOf φ A x := by
  have h2 : (fun y => ofEnergy ψ y * ofEnergy φ y) = ofEnergy φ := by
    funext y
    by_cases hy : y ≤ 0
    · rw [ofEnergy, ofEnergy, if_pos hy, if_pos hy, mul_zero]
    · rw [ofEnergy, ofEnergy, if_neg hy, if_neg hy]
      by_cases h3 : φ (-Real.log y) = 0
      · rw [h3, mul_zero]
      · rw [h1 _ (h.support h3), one_mul]
  have h3 : funOf φ A = (funOf ψ A) * (funOf φ A) := by
    unfold funOf
    rw [← cfc_mul (ofEnergy ψ) (ofEnergy φ) A h'.cont.continuousOn h.cont.continuousOn, h2]
  conv_rhs => rw [h3]
  rfl

/-! ### The expansion into powers of `e^{-H}` -/

/-- The operator `φ(H)` is close to a sum of powers of `e^{-H}`. -/
theorem fun_expand (h : IsCut φ Λ a b) : ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∃ q : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 (1 + N), |q k| ≤ C ^ (1 + N) ∧
    ∀ (S : ScalingSequence) (T : ScalingLimit S) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι], LimitInputs T → (ω : Filter ℕ) ≤ atTop → ∀ v : S.KK ω ι,
      ‖funOf φ (kk1 S ω ι) v - ∑ k ∈ Finset.Icc 1 (1 + N), (q k : ℂ) • S.Kheat ω (fun _ => (k : ℝ)) v‖ ≤ C * Real.exp (-(c * Real.sqrt N)) * ‖v‖ := by
  obtain ⟨C, c, hC, hc, h1, -⟩ := lem_filter_proof Λ a b h.one_le h.a_pos h.lt
  refine ⟨C, c, hC, hc, fun N hN => ?_⟩
  obtain ⟨q, hq, hq'⟩ := h1 φ h.mem 1 N le_rfl hN
  refine ⟨q, hq', fun S T ω ι _ hIn hω v => ?_⟩
  set K := kk1 S ω ι with hK
  have hKs : IsSelfAdjoint K := (kk1_pos hIn hω).isSelfAdjoint
  let p : Polynomial ℝ := ∑ k ∈ Finset.Icc 1 (1 + N), Polynomial.C (q k) * Polynomial.X ^ k
  have hp : ∀ x, p.eval x = ∑ k ∈ Finset.Icc 1 (1 + N), q k * x ^ k := fun x => by simp [p, Polynomial.eval_finset_sum]
  have h2 : ‖funOf φ K - Polynomial.aeval K p‖ ≤ C * Real.exp (-(c * Real.sqrt N)) := by
    unfold funOf
    rw [← cfc_polynomial p K hKs, ← cfc_sub (ofEnergy φ) p.eval K h.cont.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    obtain ⟨hx0, hx1⟩ := kk1_spec hIn hω hx
    rw [Real.norm_eq_abs, abs_sub_comm, hp]
    rcases hx0.eq_or_lt with hx0 | hx0
    · rw [← hx0, ofEnergy, if_pos le_rfl, sub_zero, Finset.sum_eq_zero fun k hk => ?_]
      · rw [abs_zero]
        positivity
      · rw [zero_pow (by have := (Finset.mem_Icc.1 hk).1; omega), mul_zero]
    · have hE : 0 ≤ -Real.log x := by linarith [Real.log_nonpos hx0.le hx1]
      have h3 := hq (-Real.log x) hE
      rw [neg_neg, Real.exp_log hx0, pow_one, Nat.cast_one, one_mul, neg_neg, Real.exp_log hx0] at h3
      rw [ofEnergy, if_neg (not_le.2 hx0)]
      exact h3.trans (mul_le_of_le_one_right (by positivity) hx1)
  have h4 : ∀ v, Polynomial.aeval K p v = ∑ k ∈ Finset.Icc 1 (1 + N), (q k : ℂ) • S.Kheat ω (fun _ => (k : ℝ)) v := fun v => by
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rw [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
    rw [kk1_pow hIn hω n v, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (Complex.coe_smul (q (n + 1)) ((K ^ (n + 1)) v)).symm
  have h5 : funOf φ K v - ∑ k ∈ Finset.Icc 1 (1 + N), (q k : ℂ) • S.Kheat ω (fun _ => (k : ℝ)) v = (funOf φ K - Polynomial.aeval K p) v := by
    rw [← h4]
    rfl
  rw [h5]
  exact (funOf φ K - Polynomial.aeval K p).le_of_opNorm_le h2 v

variable (Em : T.Embedding ω)

/-- The vectors `x_k` with `e^{-kH} E_B f = x_k`. -/
theorem exists_heat_vec (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {B : Set (ι × Plane)} (hB : Bornology.IsBounded (Prod.snd '' B)) (f : S.KK ω ι) (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : T.HH ι, Em.emb ι x = S.Kheat ω (fun _ => (k : ℝ)) (S.KE ω B f) := by
  obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (k : ℝ) (by exact_mod_cast hk) B hB
  exact ⟨Q f, hQ f⟩

/-- **`φ(H) E_B f` is a vector of the limit theory.** -/
theorem exists_fun (h : IsCut φ Λ a b) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {B : Set (ι × Plane)} (hB : Bornology.IsBounded (Prod.snd '' B)) (f : S.KK ω ι) :
    ∃ x : T.HH ι, Em.emb ι x = funOf φ (kk1 S ω ι) (S.KE ω B f) := by
  obtain ⟨C, c, hC, hc, h1⟩ := fun_expand h
  have hcl : IsClosed (Set.range (Em.emb ι)) := (Em.emb ι).isometry.isClosedEmbedding.isClosed_range
  have hmem : funOf φ (kk1 S ω ι) (S.KE ω B f) ∈ closure (Set.range (Em.emb ι)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => C * Real.exp (-(c * Real.sqrt N)) * ‖S.KE ω B f‖) atTop (nhds 0) := by
      have h2 : Tendsto (fun N : ℕ => c * Real.sqrt N) atTop atTop := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
      have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul C).mul_const ‖S.KE ω B f‖
      rwa [mul_zero, zero_mul] at h3
    obtain ⟨N, hN1, hN⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
    obtain ⟨q, -, hq⟩ := h1 N hN
    choose x hx using fun k : ℕ => fun hk : 1 ≤ k => exists_heat_vec Em hIn hω hB f k hk
    refine ⟨Em.emb ι (∑ k ∈ (Finset.Icc 1 (1 + N)).attach, (q k.1 : ℂ) • x k.1 (Finset.mem_Icc.1 k.2).1), mem_range_self _, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hN1
    have h4 : Em.emb ι (∑ k ∈ (Finset.Icc 1 (1 + N)).attach, (q k.1 : ℂ) • x k.1 (Finset.mem_Icc.1 k.2).1) = ∑ k ∈ Finset.Icc 1 (1 + N), (q k : ℂ) • S.Kheat ω (fun _ => (k : ℝ)) (S.KE ω B f) := by
      rw [map_sum, ← Finset.sum_attach (Finset.Icc 1 (1 + N))]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hx]
    rw [h4]
    exact hq S T ω ι hIn hω _
  rw [hcl.closure_eq] at hmem
  exact hmem

/-- **Localization along the evolution.** -/
theorem loc_fun (h : IsCut φ Λ a b) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C₁ c₁ C₂ c₂ : ℝ, 1 ≤ C₁ ∧ 0 < c₁ ∧ 0 < C₂ ∧ 0 < c₂ ∧
    ∀ (ι : Type) [Fintype ι] (ρ r s : ℝ) (N : ℕ) (f : S.KK ω ι) (x : T.HH ι), 1 ≤ ρ → ρ + C₂ * Real.log ((1 + ρ) * (Fintype.card ι + 1)) + C₂ ≤ r → ρ ≤ r → 1 ≤ N → Em.emb ι x = funOf φ (kk1 S ω ι) (S.KE ω (ball0 ι ρ) f) →
      ‖Em.emb ι (T.evol s x) - S.KE ω (ball0 ι r) (Em.emb ι (T.evol s x))‖ ≤ (C₁ ^ (1 + N) * Real.exp (-(c₂ * (r - ρ) / (1 + |s|))) + C₁ * Real.exp (-(c₁ * Real.sqrt N))) * ‖f‖ := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := fun_expand h
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := lim_loc Em hIn hω
  refine ⟨C₁, c₁, C₂, c₂, hC₁, hc₁, hC₂, hc₂, fun ι _ ρ r s N f x hρ hr hρr hN hx => ?_⟩
  obtain ⟨q, hq, hq'⟩ := h1 N hN
  choose y hy using fun k : ℕ => fun hk : 1 ≤ k => exists_heat_vec Em hIn hω (LimB.bounded_balls (fun _ : ι => (0 : Plane)) fun _ => ρ) f k hk
  -- the tail as a linear map
  let L : T.HH ι →ₗ[ℂ] S.KK ω ι := ((ContinuousLinearMap.id ℂ _ - S.KE ω (ball0 ι r)).toLinearMap.comp (Em.emb ι).toLinearMap).comp (T.evol s).toLinearMap
  have hL : ∀ v, L v = Em.emb ι (T.evol s v) - S.KE ω (ball0 ι r) (Em.emb ι (T.evol s v)) := fun v => rfl
  have hLn : ∀ v, ‖L v‖ ≤ ‖v‖ := fun v => by
    rw [hL]
    refine (LimB.norm_sub_KE_le S _ _).trans (le_of_eq ?_)
    rw [LinearIsometry.norm_map, evol_norm]
  let z : T.HH ι := ∑ k ∈ (Finset.Icc 1 (1 + N)).attach, (q k.1 : ℂ) • y k.1 (Finset.mem_Icc.1 k.2).1
  have hz : Em.emb ι z = ∑ k ∈ Finset.Icc 1 (1 + N), (q k : ℂ) • S.Kheat ω (fun _ => (k : ℝ)) (S.KE ω (ball0 ι ρ) f) := by
    rw [map_sum, ← Finset.sum_attach (Finset.Icc 1 (1 + N))]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hy]
  have h3 : ‖x - z‖ ≤ C₁ * Real.exp (-(c₁ * Real.sqrt N)) * ‖f‖ := by
    rw [← LinearIsometry.norm_map (Em.emb ι), map_sub, hx, hz]
    exact (hq' S T ω ι hIn hω _).trans (mul_le_mul_of_nonneg_left (LimB.norm_KE_apply_le S _ f) (by positivity))
  have h4 : ‖L z‖ ≤ C₁ ^ (1 + N) * Real.exp (-(c₂ * (r - ρ) / (1 + |s|))) * ‖f‖ := by
    simp only [z, map_sum, map_smul]
    refine (norm_sum_le _ _).trans ?_
    have h5 : ∀ k ∈ (Finset.Icc 1 (1 + N)).attach, ‖(q k.1 : ℂ) • L (y k.1 (Finset.mem_Icc.1 k.2).1)‖ ≤ |q k.1| * (Real.exp (-(c₂ * (r - ρ) / (1 + |s|))) * ‖f‖) := fun k _ => by
      have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 k.2).1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h6 := h2 ι (fun _ => 0) (k.1 : ℝ) ρ r s f _ (by linarith) hρ hr (hy k.1 (Finset.mem_Icc.1 k.2).1)
      refine h6.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg f))
      have hs := abs_nonneg s
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have h7 : 0 ≤ c₂ * (r - ρ) := mul_nonneg hc₂.le (by linarith)
      nlinarith [mul_nonneg h7 (mul_nonneg hs (by linarith : (0 : ℝ) ≤ (k.1 : ℝ) - 1))]
    refine (Finset.sum_le_sum h5).trans ?_
    rw [← Finset.sum_mul, Finset.sum_attach (Finset.Icc 1 (1 + N)) fun k => |q k|]
    calc _ ≤ C₁ ^ (1 + N) * (Real.exp (-(c₂ * (r - ρ) / (1 + |s|))) * ‖f‖) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by ring
  rw [← hL]
  have h5 : L x = L z + L (x - z) := by rw [← map_add]; congr 1; abel
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  have h6 := (hLn (x - z)).trans h3
  rw [add_mul]
  linarith

/-! ### Locality of functions of the energy -/

theorem kk1_eq : kk1 S ω ι = Ultra.map ω fun k => S.step1 ι k := by
  refine congrArg (Ultra.map ω) (funext fun k => ?_)
  unfold ScalingSequence.step1
  refine congrArg _ (funext fun i => ?_)
  rw [one_mul, Nat.ceil_natCast]

theorem k_ql_fun (h : IsCut φ Λ a b) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)), d₀ ≤ s → Covered p A → ∀ v : S.KK ω ι,
    ‖funOf φ (kk1 S ω ι) (S.KE ω A v) - S.KE ω (nbhd s A) (funOf φ (kk1 S ω ι) (S.KE ω A v))‖ ≤ C * p * Real.exp (-(c * Real.sqrt s)) * ‖v‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h1⟩ := lem_ql_fun T hIn.lattice a b h.a_pos h.lt
  have hΛ : 0 < Λ := by linarith [h.one_le]
  refine ⟨C * Λ ^ 3, c / Real.sqrt Λ, d₀, by positivity, div_pos hc (Real.sqrt_pos.2 hΛ), fun ι _ p s A hs hA v => ?_⟩
  have hb1 : Ultra.OpBdd fun k => S.step1 ι k := LimB.opBdd_heat S fun k _ => S.R k
  have hsa : ∀ k, IsSelfAdjoint (S.step1 ι k) := fun k => by
    refine ContinuousLinearMap.isSelfAdjoint_iff'.2 (((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm)
    exact RowsAux.heatN_symm _ x y
  have e1 : funOf φ (kk1 S ω ι) = Ultra.map ω fun k => funOf φ (S.step1 ι k) := by
    rw [kk1_eq]
    exact Ultra.map_cfc _ hb1 hsa 1 (fun k => LimB.norm_heatN_le S k _) _ h.cont
  have hb2 : Ultra.OpBdd fun k => funOf φ (S.step1 ι k) := ⟨1, fun k => norm_cfc_le zero_le_one fun y _ => h.bound y⟩
  have hb3 : Ultra.OpBdd fun k => S.EB k A := LimB.opBdd_EB S A
  have hb4 : Ultra.OpBdd fun k => S.EB k (nbhd s A) := LimB.opBdd_EB S _
  have hb5 := hb2.comp hb3
  have hb6 := hb4.comp hb5
  have e2 : funOf φ (kk1 S ω ι) (S.KE ω A v) - S.KE ω (nbhd s A) (funOf φ (kk1 S ω ι) (S.KE ω A v)) =
      Ultra.map ω (fun k => (funOf φ (S.step1 ι k)).comp (S.EB k A) - (S.EB k (nbhd s A)).comp ((funOf φ (S.step1 ι k)).comp (S.EB k A))) v := by
    rw [Ultra.map_sub _ _ hb5 hb6, ← Ultra.map_comp _ _ hb4 hb5, ← Ultra.map_comp _ _ hb2 hb3, e1]
    rfl
  rw [e2]
  refine ContinuousLinearMap.le_of_opNorm_le _ ?_ v
  refine Ultra.norm_map_le _ (hb5.sub hb6) _ ?_
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  have h2 := h1 k hk ι p s Λ φ A hs h.one_le h.mem hA
  have e3 : (1 - S.EB k (nbhd s A)).comp ((funOf φ (S.step1 ι k)).comp (S.EB k A)) = (funOf φ (S.step1 ι k)).comp (S.EB k A) - (S.EB k (nbhd s A)).comp ((funOf φ (S.step1 ι k)).comp (S.EB k A)) := by
    ext1 x
    rfl
  rw [e3] at h2
  refine h2.trans (le_of_eq ?_)
  have e4 : c * Real.sqrt (s / Λ) = c / Real.sqrt Λ * Real.sqrt s := by rw [Real.sqrt_div' _ hΛ.le]; ring
  rw [e4]
  ring

/-! ### The projection to occupied vectors is local -/

theorem heat_zero' (x : T.H) : T.heat 0 x = x := by
  have h1 : ⟪x, T.heat 0 x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [T.spec_heat x 0 le_rfl, ← LimB.spec_univ]
    simp
  have h2 : ‖x - T.heat 0 x‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, h1]
    have h3 := LimB.norm_heat_le T le_rfl x
    have h4 : ‖T.heat 0 x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 : RCLike.re (((‖x‖ ^ 2 : ℝ) : ℂ)) = ‖x‖ ^ 2 := Complex.ofReal_re _
    rw [h5]
    linarith
  have h3 : ‖x - T.heat 0 x‖ = 0 := by nlinarith [norm_nonneg (x - T.heat 0 x)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm

section
variable [DecidableEq ι]

/-- The projection to the vectors that are orthogonal to the vacuum in the factors `J`. -/
noncomputable def occS (T : ScalingLimit S) (J : Finset ι) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => if i ∈ J then vq T else ContinuousLinearMap.id ℂ T.H

theorem occS_empty (v : T.HH ι) : occS T ∅ v = v := by
  have : occS T (∅ : Finset ι) = ContinuousLinearMap.id ℂ _ := by
    refine Eq.trans (congrArg HT.map (funext fun i => ?_)) HT.map_id
    simp
  rw [this]
  rfl

theorem occS_univ : occS T (Finset.univ : Finset ι) = T.occ := congrArg HT.map (funext fun i => by simp; rfl)

theorem occS_norm (J : Finset ι) (v : T.HH ι) : ‖occS T J v‖ ≤ ‖v‖ := by
  have h1 : ‖occS T J‖ ≤ 1 := by
    refine (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    split_ifs
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact vq_norm T x
    · exact ContinuousLinearMap.norm_id_le
  exact ((occS T J).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

/-- One more factor: up to an exponentially small error `v` minus the heat operator in this factor. -/
theorem occS_insert (J : Finset ι) (i : ι) (hi : i ∉ J) {t : ℝ} (ht : 0 ≤ t) (v : T.HH ι) :
    ‖occS T (insert i J) v - (occS T J v - T.heatH (Function.update (fun _ => 0) i t) (occS T J v))‖ ≤ Real.exp (-(T.m * t)) * ‖v‖ := by
  let I₀ : ι → T.H →L[ℂ] T.H := fun _ => ContinuousLinearMap.id ℂ T.H
  have h1 : occS T (insert i J) = (HT.map (Function.update I₀ i (vq T))).comp (occS T J) := by
    refine Eq.trans (congrArg HT.map (funext fun j => ?_)) (HT.map_comp _ _).symm
    by_cases hj : j = i
    · subst hj
      simp [hi, I₀]
    · simp [hj, I₀, Function.update_of_ne hj]
  have h2 : T.heatH (Function.update (fun _ => (0 : ℝ)) i t) = HT.map (Function.update I₀ i (T.heat t)) := by
    refine congrArg HT.map (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [Function.update_of_ne hj, I₀]
      exact ContinuousLinearMap.ext fun x => heat_zero' x
  have h3 : HT.map (Function.update I₀ i (vq T)) + HT.map (Function.update I₀ i (T.heat t)) = ContinuousLinearMap.id ℂ _ + HT.map (Function.update I₀ i (T.heat t - vp T)) := by
    have e1 : HT.map (Function.update I₀ i (ContinuousLinearMap.id ℂ T.H)) = ContinuousLinearMap.id ℂ (T.HH ι) := by
      have : Function.update I₀ i (ContinuousLinearMap.id ℂ T.H) = I₀ := Function.update_eq_self i I₀
      rw [this]
      exact HT.map_id
    rw [← e1, ← HT.map_update_add, ← HT.map_update_add]
    congr 2
    rw [vq]
    abel
  set w := occS T J v with hw
  have h4 : occS T (insert i J) v - (w - T.heatH (Function.update (fun _ => 0) i t) w) = HT.map (Function.update I₀ i (T.heat t - vp T)) w := by
    have := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A w) h3
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply] at this
    rw [h1, h2, ContinuousLinearMap.comp_apply, ← hw, sub_sub_eq_add_sub, this]
    abel
  rw [h4]
  have h5 : ‖HT.map (Function.update I₀ i (T.heat t - vp T))‖ ≤ Real.exp (-(T.m * t)) := by
    refine (HT.norm_map_le _).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have h6 : ∏ j ∈ Finset.univ.erase i, ‖Function.update I₀ i (T.heat t - vp T) j‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact ContinuousLinearMap.norm_id_le
    calc _ ≤ Real.exp (-(T.m * t)) * 1 := mul_le_mul (heat_near_vp T ht) h6 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
      _ = _ := mul_one _
  exact ((HT.map (Function.update I₀ i (T.heat t - vp T))).le_of_opNorm_le h5 w).trans (mul_le_mul_of_nonneg_left (occS_norm J v) (Real.exp_pos _).le)

end

/-- **The projection to occupied vectors keeps vectors localized.** -/
theorem occ_local (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (r s : ℝ) (v : T.HH ι), 1 ≤ r → d₀ ≤ s →
    ‖Em.emb ι (T.occ v) - S.KE ω (ball0 ι (r + Fintype.card ι * s)) (Em.emb ι (T.occ v))‖ ≤ 2 ^ Fintype.card ι * (‖Em.emb ι v - S.KE ω (ball0 ι r) (Em.emb ι v)‖ +
      (C * (Fintype.card ι * (1 + r + Fintype.card ι * s) ^ 2) * Real.exp (-(T.m / 2 * s)) + Real.exp (-(T.m * s))) * ‖v‖) := by
  classical
  obtain ⟨C, d₀, hC, hd, h1⟩ := LimB.K_ql T hIn hω (T.m / 2) (by linarith [T.m_pos]) (by linarith [T.m_pos])
  refine ⟨25 * C, d₀, by positivity, hd, fun ι _ r s v hr hs => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  set n := Fintype.card ι with hn
  set e₀ := ‖Em.emb ι v - S.KE ω (ball0 ι r) (Em.emb ι v)‖ with he₀
  set η := (25 * C * (n * (1 + r + n * s) ^ 2) * Real.exp (-(T.m / 2 * s)) + Real.exp (-(T.m * s))) * ‖v‖ with hη
  have hη0 : 0 ≤ η := by positivity
  have key : ∀ J : Finset ι, ‖Em.emb ι (occS T J v) - S.KE ω (ball0 ι (r + J.card * s)) (Em.emb ι (occS T J v))‖ ≤ 2 ^ J.card * (e₀ + η) - η := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      rw [occS_empty, Finset.card_empty]
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
      linarith
    | insert i J hi ih =>
      set w := occS T J v with hw
      have hJn : (J.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_univ J
      set r₁ := r + J.card * s with hr₁
      have hr₁1 : 1 ≤ r₁ := by have : (0 : ℝ) ≤ J.card * s := by positivity
                               linarith
      have hr₁n : r₁ ≤ r + n * s := by
        have := mul_le_mul_of_nonneg_right hJn hs0
        linarith
      rw [Finset.card_insert_of_notMem hi]
      have hr₂ : r + ((J.card + 1 : ℕ) : ℝ) * s = r₁ + s := by push_cast; ring
      rw [hr₂]
      have hsub : ball0 ι r₁ ⊆ ball0 ι (r₁ + s) := fun x hx => by
        have : dist x.2 0 ≤ r₁ := hx
        change dist x.2 0 ≤ r₁ + s
        linarith
      let τ : ι → ℝ := Function.update (fun _ => 0) i s
      have hτ : ∀ j, 0 ≤ τ j := fun j => by
        by_cases hj : j = i
        · subst hj; simp [τ, hs0]
        · simp [τ, Function.update_of_ne hj]
      -- the tail as a seminorm
      let q : S.KK ω ι → S.KK ω ι := fun x => x - S.KE ω (ball0 ι (r₁ + s)) x
      have hq1 : ∀ x y, q (x + y) = q x + q y := fun x y => by simp only [q, map_add]; abel
      have hq2 : ∀ x, ‖q x‖ ≤ ‖x‖ := fun x => LimB.norm_sub_KE_le S _ x
      have a1 : ‖q (Em.emb ι w)‖ ≤ 2 ^ J.card * (e₀ + η) - η := (LimB.norm_sub_KE_mono S hsub _).trans ih
      have a2 : ‖q (S.Kheat ω τ (Em.emb ι w))‖ ≤ (2 ^ J.card * (e₀ + η) - η) + 25 * C * (n * (1 + r + n * s) ^ 2) * Real.exp (-(T.m / 2 * s)) * ‖v‖ := by
        obtain ⟨p, hp, hp'⟩ := LimB.covered_balls (fun _ : ι => (0 : Plane)) r₁ hr₁1
        have b1 := h1 ι p s (ball0 ι r₁) hs hp τ (Em.emb ι w)
        have b2 : ‖q (S.Kheat ω τ (S.KE ω (ball0 ι r₁) (Em.emb ι w)))‖ ≤ C * p * Real.exp (-(T.m / 2 * s)) * ‖Em.emb ι w‖ :=
          (LimB.norm_sub_KE_mono S (LimB.nbhd_balls (fun _ : ι => (0 : Plane)) r₁ s) _).trans b1
        have b3 : S.Kheat ω τ (Em.emb ι w) = S.Kheat ω τ (Em.emb ι w - S.KE ω (ball0 ι r₁) (Em.emb ι w)) + S.Kheat ω τ (S.KE ω (ball0 ι r₁) (Em.emb ι w)) := by
          rw [← map_add, sub_add_cancel]
        rw [b3, hq1]
        refine (norm_add_le _ _).trans (add_le_add (((hq2 _).trans (LimB.norm_Kheat_apply_le S _ _)).trans ih) (b2.trans ?_))
        have b4 : ‖Em.emb ι w‖ ≤ ‖v‖ := by rw [LinearIsometry.norm_map]; exact occS_norm J v
        have b5 : (p : ℝ) ≤ 25 * (n * (1 + r + n * s) ^ 2) := by
          refine hp'.trans ?_
          have : (1 + r₁) ^ 2 ≤ (1 + r + n * s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          calc 25 * (1 + r₁) ^ 2 * (Fintype.card ι : ℝ) ≤ 25 * (1 + r + n * s) ^ 2 * (Fintype.card ι : ℝ) := by gcongr
            _ = _ := by rw [← hn]; ring
        calc C * p * Real.exp (-(T.m / 2 * s)) * ‖Em.emb ι w‖ ≤ C * (25 * (n * (1 + r + n * s) ^ 2)) * Real.exp (-(T.m / 2 * s)) * ‖v‖ := by gcongr
          _ = _ := by ring
      have a3 := occS_insert (T := T) J i hi hs0 v
      rw [← hw] at a3
      set x := occS T (insert i J) v with hx
      have a4 : Em.emb ι x = Em.emb ι (x - (w - T.heatH τ w)) + (Em.emb ι w + -(S.Kheat ω τ (Em.emb ι w))) := by
        rw [← Em.emb_heat ι τ w hτ, map_sub, map_sub]
        abel
      have a5 : ‖q (Em.emb ι (x - (w - T.heatH τ w)))‖ ≤ Real.exp (-(T.m * s)) * ‖v‖ := by
        refine (hq2 _).trans ?_
        rw [LinearIsometry.norm_map]
        exact a3
      have a6 : ‖q (-(S.Kheat ω τ (Em.emb ι w)))‖ = ‖q (S.Kheat ω τ (Em.emb ι w))‖ := by
        have : q (-(S.Kheat ω τ (Em.emb ι w))) = -q (S.Kheat ω τ (Em.emb ι w)) := by simp only [q, map_neg]; abel
        rw [this, norm_neg]
      change ‖q (Em.emb ι x)‖ ≤ _
      rw [a4, hq1, hq1]
      have n1 := norm_add_le (q (Em.emb ι (x - (w - T.heatH τ w)))) (q (Em.emb ι w) + q (-(S.Kheat ω τ (Em.emb ι w))))
      have n2 := norm_add_le (q (Em.emb ι w)) (q (-(S.Kheat ω τ (Em.emb ι w))))
      rw [a6] at n2
      have h7 : η = 25 * C * (n * (1 + r + n * s) ^ 2) * Real.exp (-(T.m / 2 * s)) * ‖v‖ + Real.exp (-(T.m * s)) * ‖v‖ := by rw [hη]; ring
      rw [pow_succ]
      linarith
  have h2 := key Finset.univ
  rw [occS_univ, Finset.card_univ] at h2
  linarith

end

end IsingCompleteness.Vel
