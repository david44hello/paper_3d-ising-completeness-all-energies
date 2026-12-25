-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainBasics
public import IsingCompleteness.Velocity.MainRows

/-!
# Strongly localized vectors are dense

1. The vector of a local functional is, up to a small error, a function of the row in a large ball. So this holds for every vector of the limit theory.
2. A vector with bounded energies that is orthogonal to the vacuum is close to a vector `φ(H) E_B f`, whose part outside of the ball of radius `r + s` is at most `C e^{-c √s}`.

Nothing here uses the calculus of clusters.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The ball of radius `r` about the origin, for one copy. -/
def disc (r : ℝ) : Set (Unit × Plane) := {x | dist x.2 0 ≤ r}

/-! ### Projections on the ultraproduct -/

section proj
variable {ι : Type} [Fintype ι]

lemma opBdd_EB (B : Set (ι × Plane)) : Ultra.OpBdd fun k => S.EB k B := ⟨1, fun k => norm_EB_le S k B⟩

lemma KE_comp_of_subset {A B : Set (ι × Plane)} (h : A ⊆ B) (v : S.KK ω ι) : S.KE ω B (S.KE ω A v) = S.KE ω A v := by
  have h1 : (S.KE ω B).comp (S.KE ω A) = S.KE ω A := by
    unfold ScalingSequence.KE
    rw [Ultra.map_comp _ _ (opBdd_EB B) (opBdd_EB A)]
    exact congrArg _ (funext fun k => (EB_comp_of_subset S k A B h).2)
  exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L v) h1

lemma norm_one_sub_EB_le (k : ℕ) (B : Set (ι × Plane)) : ‖ContinuousLinearMap.id ℂ (S.L2 ι k) - S.EB k B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  have h1 : ⟪S.EB k B f, f - S.EB k B f⟫_ℂ = 0 := by
    have h2 := EB_isSelfAdjoint S k B
    have h3 : S.EB k B (S.EB k B f) = S.EB k B f := congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L f) (EB_comp_of_subset S k B B subset_rfl).1
    have h4 := h2.isSymmetric f (f - S.EB k B f)
    refine h4.trans ?_
    change ⟪f, S.EB k B (f - S.EB k B f)⟫_ℂ = 0
    rw [map_sub, h3, sub_self, inner_zero_right]
  have h2 : ‖f‖ ^ 2 = ‖S.EB k B f‖ ^ 2 + ‖f - S.EB k B f‖ ^ 2 := by
    have h3 := @norm_add_sq ℂ _ _ _ _ (S.EB k B f) (f - S.EB k B f)
    rw [h1, add_sub_cancel] at h3
    simpa using h3
  rw [one_mul]
  change ‖f - S.EB k B f‖ ≤ ‖f‖
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  nlinarith [sq_nonneg ‖S.EB k B f‖]

lemma norm_sub_KE_le (B : Set (ι × Plane)) (v : S.KK ω ι) : ‖v - S.KE ω B v‖ ≤ ‖v‖ := by
  have h1 : ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω B = Ultra.map ω fun k => ContinuousLinearMap.id ℂ (S.L2 ι k) - S.EB k B := by
    rw [Ultra.map_sub _ _ Ultra.opBdd_id (opBdd_EB B), Ultra.map_id]
    rfl
  have h2 : ‖ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω B‖ ≤ 1 := by
    rw [h1]
    exact Ultra.norm_map_le _ (Ultra.opBdd_id.sub (opBdd_EB B)) 1 (Eventually.of_forall fun k => norm_one_sub_EB_le k B)
  have h3 := ContinuousLinearMap.le_of_opNorm_le _ h2 v
  rwa [one_mul] at h3

/-- The part outside of a region decreases with the region. -/
lemma norm_sub_KE_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (v : S.KK ω ι) : ‖v - S.KE ω B v‖ ≤ ‖v - S.KE ω A v‖ := by
  have h1 : v - S.KE ω B v = (v - S.KE ω A v) - S.KE ω B (v - S.KE ω A v) := by
    rw [map_sub, KE_comp_of_subset h]; abel
  rw [h1]
  exact norm_sub_KE_le B _

end proj

/-! ### The vector of a local functional -/

/-- A functional of one copy. -/
def oneCopy (A : LocalFunctional) : CopyFunctional Unit := ⟨A.d, fun _ => (), A.f, A.F, A.test, A.continuous, A.bounded⟩

lemma emb_vecOf (A : LocalFunctional) : Em.emb Unit (up T (T.vecOf A)) = Ultra.mk ω ((oneCopy A).rowVec S) :=
  Em.emb_product Unit (oneCopy A) _ (fun _ => A) (up_eq _) fun k σ => by simp [CopyFunctional.onLattice, oneCopy]

section row
variable {ι : Type} [Fintype ι]

lemma rowVec_norm_le (A : CopyFunctional ι) {M : ℝ} (hM : ∀ x, ‖A.F x‖ ≤ M) (k : ℕ) : ‖A.rowVec S k‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold CopyFunctional.rowVec
  split_ifs with h
  · refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_EB_le S k Set.univ) _).trans ?_
    rw [one_mul]
    have h1 := Lp.norm_le_of_ae_bound (f := h.toLp _) hM0 (h.coeFn_toLp.mono fun σ hσ => by rw [hσ]; exact hM _)
    simpa [measureUnivNNReal] using h1
  · rw [norm_zero]; exact hM0

lemma measurable_onLattice (A : CopyFunctional ι) (k : ℕ) (hR : 0 < S.R k) : Measurable (A.onLattice S k) := by
  refine A.continuous.measurable.comp (measurable_pi_iff.2 fun l => ?_)
  exact (TraceclassAux.field_bdd S k hR (A.test l).1.2).1.comp (measurable_pi_apply (A.c l))

lemma memLp_onLattice (A : CopyFunctional ι) (k : ℕ) (hR : 0 < S.R k) : MemLp (A.onLattice S k) 2 (S.lawN ι k) := by
  obtain ⟨M, hM⟩ := A.bounded
  exact MemLp.of_bound (measurable_onLattice A k hR).aestronglyMeasurable M (Eventually.of_forall fun σ => hM _)

/-- The tests see the spins in a cube only. -/
lemma onLattice_congr (A : CopyFunctional ι) {m : ℕ} (hm : ∀ l, tsupport (A.f l) ⊆ Metric.closedBall 0 m) (k : ℕ) (hR : 0 < S.R k) (σ τ : ι → Spins)
    (h : ∀ i, ∀ x ∈ cube (m * S.R k), σ i x = τ i x) : A.onLattice S k σ = A.onLattice S k τ := by
  unfold CopyFunctional.onLattice
  congr 1
  funext l
  unfold ScalingSequence.field
  congr 1
  refine finsum_congr fun i => ?_
  by_cases h0 : A.f l ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0
  · rw [h0, zero_mul, zero_mul]
  · have h1 := hm l (subset_tsupport _ h0)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h1
    have hR' : (0 : ℝ) < S.R k := by exact_mod_cast hR
    have h2 : ∀ n : ℤ, ‖(n : ℝ) / S.R k‖ ≤ m → n ∈ Finset.Icc (-((m * S.R k : ℕ) : ℤ)) ((m * S.R k : ℕ) : ℤ) := by
      intro n hn
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hR'.le, div_le_iff₀ hR'] at hn
      have h4 : |n| ≤ ((m * S.R k : ℕ) : ℤ) := by exact_mod_cast hn
      exact Finset.mem_Icc.2 (abs_le.1 h4)
    rw [h (A.c l) i (Finset.mem_product.2 ⟨h2 _ h1.1, Finset.mem_product.2 ⟨h2 _ h1.2.1, h2 _ h1.2.2⟩⟩)]

lemma exists_supp (A : CopyFunctional ι) : ∃ m : ℕ, ∀ l, tsupport (A.f l) ⊆ Metric.closedBall 0 m := by
  choose r hr using fun l => (A.test l).1.2.isCompact.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_ge (∑ l, |r l|)
  refine ⟨m, fun l => (hr l).trans (Metric.closedBall_subset_closedBall ?_)⟩
  exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun l => |r l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))).trans hm

end row

/-- **The vector of a local functional is almost a function of the row in a large ball.** -/
theorem near_local (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (A : LocalFunctional) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, ‖Em.emb Unit (up T (T.vecOf A)) - S.KE ω (disc r) (Em.emb Unit (up T (T.vecOf A)))‖ ≤ ε := by
  classical
  have hm0 := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, hp⟩ := lem_pins_proof T hIn.extremal hIn.exterior (T.m / 2) (half_pos hm0) (half_lt_self hm0)
  obtain ⟨M, hM⟩ := A.bounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨m, hm⟩ := exists_supp (oneCopy A)
  have hlim : Tendsto (fun d : ℝ => (Real.exp ((1 : ℕ) * (C * ((2 * m + 1) ^ 3 : ℕ) * Real.exp (-(T.m / 2 * d)))) - 1) * M) atTop (nhds ((Real.exp ((1 : ℕ) * (C * ((2 * m + 1) ^ 3 : ℕ) * 0)) - 1) * M)) := by
    refine Tendsto.mul_const _ (Tendsto.sub_const ((Real.continuous_exp.tendsto _).comp (Tendsto.const_mul _ (Tendsto.const_mul _ ?_))) _)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hm0))
  rw [mul_zero, mul_zero, Real.exp_zero, sub_self, zero_mul] at hlim
  obtain ⟨d₁, hd₁⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨m + max (max d₀ d₁) 0, fun r hr => ?_⟩
  have hr1 : max (max d₀ d₁) 0 ≤ r - m := by linarith
  have hr2 : d₀ ≤ r - m := ((le_max_left _ _).trans (le_max_left _ _)).trans hr1
  have hr3 : d₁ ≤ r - m := ((le_max_right _ _).trans (le_max_left _ _)).trans hr1
  have hr4 : (m : ℝ) ≤ r := by linarith [(le_max_right (max d₀ d₁) 0).trans hr1]
  have hbd : Ultra.Bdd ((oneCopy A).rowVec S) := ⟨M, fun k => rowVec_norm_le (oneCopy A) hM k⟩
  have hbd' : Ultra.Bdd fun k => S.EB k (disc r) ((oneCopy A).rowVec S k) := (opBdd_EB _).apply hbd
  rw [emb_vecOf, ScalingSequence.KE, Ultra.map_mk _ (opBdd_EB _) _ hbd, ← Ultra.mk_sub _ _ hbd hbd']
  refine le_of_tendsto (Ultra.norm_mk _ (hbd.sub hbd')) (hω ?_)
  filter_upwards [eventually_ge_atTop k₀, TraceclassAux.eventually_R T] with k hk hR
  have hmem := memLp_onLattice (oneCopy A) k hR
  have h1 : (oneCopy A).rowVec S k = S.EB k Set.univ (hmem.toLp _) := by
    unfold CopyFunctional.rowVec
    rw [dite_eq_left hmem]
  have h2 : S.EB k (disc r) (S.EB k Set.univ (hmem.toLp _)) = S.EB k (disc r) (hmem.toLp _) :=
    congrArg (fun L : S.L2 Unit k →L[ℂ] S.L2 Unit k => L (hmem.toLp _)) (EB_comp_of_subset S k (disc r) Set.univ (Set.subset_univ _)).1
  rw [h1, h2]
  obtain ⟨p, hp1, hcov⟩ := cube_covered (S.R k) m hR
  have hR' : (0 : ℝ) < S.R k := by exact_mod_cast hR
  have hin : ∀ x ∈ cube (m * S.R k), |(x.1 : ℝ)| ≤ m * S.R k ∧ |(x.2.1 : ℝ)| ≤ m * S.R k := fun x hx => by
    simp only [cube, Finset.mem_product, Finset.mem_Icc] at hx
    have e : ∀ n : ℤ, -((m * S.R k : ℕ) : ℤ) ≤ n → n ≤ ((m * S.R k : ℕ) : ℤ) → |(n : ℝ)| ≤ m * S.R k := fun n h1 h2 => by
      have h3 : |n| ≤ ((m * S.R k : ℕ) : ℤ) := abs_le.2 ⟨h1, h2⟩
      exact_mod_cast h3
    exact ⟨e _ hx.1.1 hx.1.2, e _ hx.2.1.1 hx.2.1.2⟩
  have hdiv : ∀ n : ℤ, ∀ s : ℝ, |(n : ℝ) / S.R k| ≤ s ↔ |(n : ℝ)| ≤ s * S.R k := fun n s => by
    rw [abs_div, abs_of_pos hR', div_le_iff₀ hR']
  have key := cE_local (S := S) (ι := Unit) (k := k) (C := C) (ν := T.m / 2) (d := r - m) (hp k (r - m) hk hr2).1 p ((Finset.univ : Finset Unit) ×ˢ cube (m * S.R k))
    (onRow (S.R k) Set.univ) (onRow (S.R k) (disc r)) (fun z hz => ⟨hz.1, trivial⟩) (fun z hz hz' => ⟨hz'.1, ?_⟩) (fun i => ?_) (fun i x y hx hy hy' => ?_)
    (G := (oneCopy A).onLattice S k) (M := M) (fun σ => hM _) (fun σ τ h => onLattice_congr (oneCopy A) hm k hR σ τ fun i x hx => h (i, x) (by simpa using hx))
    (hmem.integrable one_le_two) (hmem.toLp _) hmem.coeFn_toLp
  · refine key.trans ?_
    rw [hp1, Fintype.card_unit]
    exact hd₁ _ hr3
  · have h3 := hin z.2 (Finset.mem_product.1 hz).2
    change dist ((z.2.1 : ℝ) / S.R k, (z.2.2.1 : ℝ) / S.R k) (0 : ℝ × ℝ) ≤ r
    rw [dist_zero_right, Prod.norm_def]
    exact max_le (((hdiv _ m).2 h3.1).trans hr4) (((hdiv _ m).2 h3.2).trans hr4)
  · obtain ⟨z, hz⟩ := hcov
    exact ⟨z, fun x hx => hz x (by simpa using hx)⟩
  · have h3 := hin x (by simpa using hx)
    have h4 : ¬ dist ((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) (0 : ℝ × ℝ) ≤ r := fun h => hy' ⟨hy.1, h⟩
    rw [dist_zero_right, Prod.norm_def, max_le_iff, not_and_or, Real.norm_eq_abs, Real.norm_eq_abs, hdiv, hdiv, not_le, not_le] at h4
    have h5 : ∀ a b : ℤ, |(a : ℝ)| ≤ m * S.R k → r * S.R k < |(b : ℝ)| → (r - m) * S.R k ≤ ((|a - b| : ℤ) : ℝ) := fun a b h6 h7 => by
      push_cast
      have := abs_sub_abs_le_abs_sub (b : ℝ) a
      rw [abs_sub_comm (b : ℝ) a] at this
      nlinarith
    unfold siteDist
    rcases h4 with h4 | h4
    · exact (h5 _ _ h3.1 h4).trans (by exact_mod_cast le_max_left _ _)
    · refine (h5 _ _ h3.2 h4).trans ?_
      exact_mod_cast (le_max_left |x.2.1 - y.2.1| |x.2.2 - y.2.2|).trans (le_max_right _ _)

/-- Bounded local functionals give a dense set of vectors. -/
theorem exists_localFunctional (v : T.H) {ε : ℝ} (hε : 0 < ε) : ∃ A : LocalFunctional, ‖v - T.vecOf A‖ ≤ ε := by
  obtain ⟨u, hu⟩ := TraceclassAux.LV.dense T v (half_pos hε)
  obtain ⟨m, hm⟩ := TraceclassAux.exists_lipschitz u.F u.growth
  obtain ⟨K, hK0, hK⟩ := TraceclassAux.norm_sq_le_moment T u.f u.pos m
  have hε0 : 0 < ε / 2 / (K + 1) := by positivity
  obtain ⟨F, hFb, ⟨L, hL⟩, hFc⟩ := hm _ hε0
  refine ⟨⟨u.d, u.f, F, u.pos, hL.continuous, hFb⟩, ?_⟩
  let p : TraceclassAux.LV := ⟨u.d, u.f, F, u.pos, TraceclassAux.growth_bdd hL.continuous hFb⟩
  change ‖v - p.vec T‖ ≤ ε
  have hg : PolyGrowth fun x => u.F x - F x := by
    obtain ⟨h1, C1, N1, b1⟩ := u.growth
    obtain ⟨M, hM⟩ := hFb
    refine ⟨h1.sub hL.continuous, |C1| + |M|, N1, fun x => (norm_sub_le _ _).trans ?_⟩
    rw [add_mul]
    have hx1 : 1 ≤ (1 + ‖x‖) ^ N1 := one_le_pow₀ (by linarith [norm_nonneg x])
    refine add_le_add ((b1 x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) ?_
    exact ((hM x).trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) hx1)
  let r : TraceclassAux.LV := ⟨u.d, u.f, fun x => u.F x - F x, u.pos, hg⟩
  have h1 : r.vec T = u.vec T - p.vec T := by
    have := TraceclassAux.LV.vec_lin T (u := u) (v := p) (w := r) 1 (-1) fun k σ => by
      simp only [TraceclassAux.LV.val, r, p]
      ring
    rw [this, one_smul, neg_one_smul, sub_eq_add_neg]
  have h2 : ‖r.vec T‖ ^ 2 ≤ (ε / 2 / (K + 1)) ^ 2 * K := hK _ _ hg hε0.le hFc
  have h4 : ‖r.vec T‖ ≤ ε / 2 := by
    refine abs_le_of_sq_le_sq' (h2.trans ?_) (half_pos hε).le |>.2
    have h3 : ε / 2 / (K + 1) * (K + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    nth_rewrite 2 [← h3]
    nlinarith [mul_nonneg (sq_nonneg (ε / 2 / (K + 1))) hK0, mul_nonneg (sq_nonneg (ε / 2 / (K + 1))) (sq_nonneg K), sq_nonneg (ε / 2 / (K + 1))]
  calc ‖v - p.vec T‖ = ‖(v - u.vec T) + r.vec T‖ := by rw [h1]; congr 1; abel
    _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add hu.le h4)
    _ = ε := add_halves ε

/-- Every vector of the limit theory is almost a function of the row in a large ball. -/
theorem near_all (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (x : T.H) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, ‖Em.emb Unit (up T x) - S.KE ω (disc r) (Em.emb Unit (up T x))‖ ≤ ε := by
  obtain ⟨A, hA⟩ := exists_localFunctional (T := T) x (half_pos hε)
  obtain ⟨r₀, hr₀⟩ := near_local Em hIn hω A (half_pos hε)
  refine ⟨r₀, fun r hr => ?_⟩
  set a := Em.emb Unit (up T x)
  set b := Em.emb Unit (up T (T.vecOf A))
  have h1 : ‖a - b‖ ≤ ε / 2 := by
    rw [← map_sub, ← map_sub, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]; exact hA
  have h2 : a - S.KE ω (disc r) a = ((a - b) - S.KE ω (disc r) (a - b)) + (b - S.KE ω (disc r) b) := by
    rw [map_sub]; abel
  rw [h2]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_KE_le _ _).trans h1) (hr₀ r hr)).trans (add_halves ε).le)

end IsingCompleteness.VelMain
