-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingCompleteness.Limit.BoostsInst

/-!
# The lattice operators on the ultraproduct

The conditional expectations are commuting projections for nested regions, and `e^{-tH}` is a semigroup.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section general
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- `‖B^n - B^(n+1)‖ ≤ 1 / (n + 1)` for a positive contraction. -/
lemma norm_pow_sub_le (B : X →L[ℂ] X) (hB : B.IsPositive) (h1 : ‖B‖ ≤ 1) (n : ℕ) : ‖B ^ n - B ^ (n + 1)‖ ≤ 1 / ((n : ℝ) + 1) := by
  have hsa : IsSelfAdjoint B := hB.isSelfAdjoint
  have h2 : B ^ n - B ^ (n + 1) = cfc (fun x : ℝ => x ^ n - x ^ (n + 1)) B := by
    rw [cfc_sub (fun x : ℝ => x ^ n) (fun x : ℝ => x ^ (n + 1)) B, cfc_pow_id (R := ℝ) B n, cfc_pow_id (R := ℝ) B (n + 1)]
  rw [h2]
  refine norm_cfc_le (by positivity) fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hB) hx
  have hx1 : x ≤ 1 := by
    have h3 := spectrum.norm_le_norm_mul_of_mem hx
    have h4 : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h5 : ‖B‖ * ‖(1 : X →L[ℂ] X)‖ ≤ 1 := mul_le_one₀ h1 (norm_nonneg _) h4
    exact (le_abs_self x).trans (h3.trans h5)
  have h3 : 0 ≤ x ^ n - x ^ (n + 1) := by rw [pow_succ]; nlinarith [pow_nonneg hx0 n]
  rw [Real.norm_of_nonneg h3, le_div_iff₀ (by positivity)]
  have h4 : ((n : ℝ) + 1) * x ^ n ≤ ∑ j ∈ Finset.range (n + 1), x ^ j := by
    have : ∑ _j ∈ Finset.range (n + 1), x ^ n ≤ ∑ j ∈ Finset.range (n + 1), x ^ j :=
      Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one hx0 hx1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    simpa using this
  have h5 := geom_sum_mul_neg x (n + 1)
  have h6 : (x ^ n - x ^ (n + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * x ^ n * (1 - x) := by ring
  rw [h6]
  refine (mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hx1)).trans ?_
  rw [h5]
  linarith [pow_nonneg hx0 (n + 1)]

/-- The complement of a projection does not increase the norm. -/
lemma norm_sub_proj_le (P : X →L[ℂ] X) (h1 : IsSelfAdjoint P) (h2 : P.comp P = P) (v : X) : ‖v - P v‖ ≤ ‖v‖ := by
  have h3 : ⟪P v, v - P v⟫_ℂ = 0 := by
    have h4 : ContinuousLinearMap.adjoint P = P := ContinuousLinearMap.isSelfAdjoint_iff'.1 h1
    have h5 : P (P v) = P v := congrArg (fun A : X →L[ℂ] X => A v) h2
    rw [← ContinuousLinearMap.adjoint_inner_right, h4, map_sub, h5, sub_self, inner_zero_right]
  have h4 : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
    have h5 := @norm_add_sq ℂ _ _ _ _ (P v) (v - P v)
    rw [h3] at h5
    simpa using h5
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖P v‖]) (norm_nonneg _)

end general

section
variable (S : ScalingSequence) {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

lemma opBdd_EB (B : Set (ι × Plane)) : Ultra.OpBdd fun k => S.EB k B := ⟨1, fun k => norm_EB_le S k B⟩

lemma norm_compL2_le (k : ℕ) (g : (ι → Spins) → ι → Spins) : ‖S.compL2 k g‖ ≤ 1 := by
  unfold ScalingSequence.compL2
  split_ifs with h
  · exact LinearIsometry.norm_toContinuousLinearMap_le _
  · rw [norm_zero]; exact zero_le_one

lemma norm_heatN_le (k : ℕ) (s : ι → ℕ) : ‖S.heatN k s‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_one₀ (norm_EB_le S k _) (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  exact mul_le_one₀ (norm_compL2_le S k _) (norm_nonneg _) (norm_EB_le S k _)

lemma opBdd_heat (s : ℕ → ι → ℕ) : Ultra.OpBdd fun k => S.heatN k (s k) := ⟨1, fun k => norm_heatN_le S k _⟩

lemma norm_KE_le (B : Set (ι × Plane)) : ‖S.KE ω B‖ ≤ 1 :=
  Ultra.norm_map_le _ (opBdd_EB S B) 1 (Eventually.of_forall fun k => norm_EB_le S k B)

lemma norm_KE_apply_le (B : Set (ι × Plane)) (v : S.KK ω ι) : ‖S.KE ω B v‖ ≤ ‖v‖ :=
  ((S.KE ω B).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) (norm_KE_le S B))

lemma norm_Kheat_apply_le (t : ι → ℝ) (v : S.KK ω ι) : ‖S.Kheat ω t v‖ ≤ ‖v‖ :=
  ((S.Kheat ω t).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v)
    (Ultra.norm_map_le _ (opBdd_heat S _) 1 (Eventually.of_forall fun k => norm_heatN_le S k _)))

lemma KE_comp {A B : Set (ι × Plane)} (h : A ⊆ B) : (S.KE ω A).comp (S.KE ω B) = S.KE ω A := by
  unfold ScalingSequence.KE
  rw [Ultra.map_comp _ _ (opBdd_EB S A) (opBdd_EB S B)]
  congr 1
  funext k
  exact (EB_comp_of_subset S k A B h).1

lemma KE_comp' {A B : Set (ι × Plane)} (h : A ⊆ B) : (S.KE ω B).comp (S.KE ω A) = S.KE ω A := by
  unfold ScalingSequence.KE
  rw [Ultra.map_comp _ _ (opBdd_EB S B) (opBdd_EB S A)]
  congr 1
  funext k
  exact (EB_comp_of_subset S k A B h).2

lemma KE_apply {A B : Set (ι × Plane)} (h : A ⊆ B) (v : S.KK ω ι) : S.KE ω A (S.KE ω B v) = S.KE ω A v :=
  congrArg (fun P : S.KK ω ι →L[ℂ] S.KK ω ι => P v) (KE_comp S h)

lemma KE_apply' {A B : Set (ι × Plane)} (h : A ⊆ B) (v : S.KK ω ι) : S.KE ω B (S.KE ω A v) = S.KE ω A v :=
  congrArg (fun P : S.KK ω ι →L[ℂ] S.KK ω ι => P v) (KE_comp' S h)

lemma KE_selfAdjoint (B : Set (ι × Plane)) : IsSelfAdjoint (S.KE ω B) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.2 ?_
  unfold ScalingSequence.KE
  rw [Ultra.adjoint_map _ (opBdd_EB S B)]
  congr 1
  funext k
  exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (EB_isSelfAdjoint S k B)

lemma norm_sub_KE_le (B : Set (ι × Plane)) (v : S.KK ω ι) : ‖v - S.KE ω B v‖ ≤ ‖v‖ :=
  norm_sub_proj_le _ (KE_selfAdjoint S B) (KE_comp S subset_rfl) v

/-- A larger region is a better approximation. -/
lemma norm_sub_KE_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (v : S.KK ω ι) : ‖v - S.KE ω B v‖ ≤ ‖v - S.KE ω A v‖ := by
  have h1 : v - S.KE ω B v = (v - S.KE ω A v) - S.KE ω B (v - S.KE ω A v) := by
    rw [map_sub, KE_apply' S h]; abel
  rw [h1]
  exact norm_sub_KE_le S B _

end

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

lemma heatN_eq_pow {k : ℕ} (h : RowFacts S ι k) (n : ℕ) : S.heatN k (fun _ : ι => n + 1) = (S.heatN k fun _ : ι => 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← ih]; exact (h.heat_add _ _).symm

/-- One lattice step changes little after a long time. -/
lemma norm_heatN_step {k : ℕ} (h : RowFacts S ι k) (n : ℕ) : ‖S.heatN k (fun _ : ι => n + 1) - S.heatN k (fun _ : ι => n + 2)‖ ≤ 1 / ((n : ℝ) + 1) := by
  rw [heatN_eq_pow h n, heatN_eq_pow h (n + 1)]
  refine (norm_pow_sub_le _ (h.heat_pos _) (h.heat_norm _) (n + 1)).trans ?_
  push_cast
  gcongr
  linarith

/-- **The semigroup on the ultraproduct**, with the same time in every copy. -/
theorem Kheat_comp (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (S.Kheat ω fun _ : ι => a).comp (S.Kheat ω fun _ => b) = S.Kheat ω fun _ => a + b := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn.lattice
  unfold ScalingSequence.Kheat
  rw [Ultra.map_comp _ _ (opBdd_heat S _) (opBdd_heat S _)]
  refine Ultra.map_congr _ _ ((opBdd_heat S _).comp (opBdd_heat S _)) (opBdd_heat S _) ?_
  have hR : Tendsto (fun k => (S.R k : ℝ)) ω atTop := (tendsto_natCast_atTop_atTop.comp T.R_tendsto).mono_left hω
  have hlim : Tendsto (fun k => 1 / ((a + b) * (S.R k : ℝ) - 1)) ω (𝓝 0) := by
    simp only [one_div]
    exact ((tendsto_atTop_add_const_right _ (-1) (hR.const_mul_atTop (add_pos ha hb)))).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hlim
  filter_upwards [hω (eventually_ge_atTop k₀), hR.eventually_ge_atTop (2 / (a + b))] with k hk hRk
  have hf := hk₀ k hk ι
  have hab : 0 < a + b := add_pos ha hb
  have h2 : 2 ≤ (a + b) * (S.R k : ℝ) := by rwa [div_le_iff₀ hab, mul_comm] at hRk
  rw [hf.heat_add]
  have hRp : (0 : ℝ) < S.R k := by exact_mod_cast hf.R_pos
  set n₁ := ⌈a * (S.R k : ℝ)⌉₊
  set n₂ := ⌈b * (S.R k : ℝ)⌉₊
  set n₃ := ⌈(a + b) * (S.R k : ℝ)⌉₊ with hn₃
  have e1 : n₃ ≤ n₁ + n₂ := by rw [hn₃, add_mul]; exact Nat.ceil_add_le _ _
  have e2 : n₁ + n₂ ≤ n₃ + 1 := by
    have h3 := Nat.ceil_lt_add_one (mul_pos ha hRp).le
    have h4 := Nat.ceil_lt_add_one (mul_pos hb hRp).le
    have h5 := Nat.le_ceil ((a + b) * (S.R k : ℝ))
    have h6 : ((n₁ + n₂ : ℕ) : ℝ) < ((n₃ + 2 : ℕ) : ℝ) := by push_cast; linarith
    have : n₁ + n₂ < n₃ + 2 := by exact_mod_cast h6
    omega
  have e3 : 2 ≤ (n₃ : ℝ) := h2.trans (Nat.le_ceil _)
  have e4 : 2 ≤ n₃ := by exact_mod_cast e3
  have hpos : 0 < (a + b) * (S.R k : ℝ) - 1 := by linarith
  have h0 : ((fun _ : ι => n₁) + fun _ => n₂) = fun _ => n₁ + n₂ := rfl
  rw [h0]
  rcases Nat.lt_or_ge n₃ (n₁ + n₂) with h | h
  · have h7 : n₁ + n₂ = n₃ + 1 := le_antisymm e2 h
    obtain ⟨n, hn⟩ : ∃ n, n₃ = n + 1 := ⟨n₃ - 1, by omega⟩
    rw [h7, hn, norm_sub_rev]
    refine (norm_heatN_step hf n).trans ?_
    refine one_div_le_one_div_of_le hpos ?_
    have h8 := Nat.le_ceil ((a + b) * (S.R k : ℝ))
    rw [← hn₃, hn] at h8
    push_cast at h8
    linarith
  · have h7 : n₁ + n₂ = n₃ := le_antisymm h e1
    rw [h7, sub_self, norm_zero]
    exact one_div_nonneg.2 hpos.le

lemma Kheat_apply (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : S.KK ω ι) :
    S.Kheat ω (fun _ => a) (S.Kheat ω (fun _ => b) v) = S.Kheat ω (fun _ => a + b) v :=
  congrArg (fun P : S.KK ω ι →L[ℂ] S.KK ω ι => P v) (Kheat_comp T hIn hω ha hb)

/-- **Locality on the ultraproduct.** -/
theorem K_ql (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ), 0 < C ∧ 1 ≤ d₀ ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)), d₀ ≤ s → Covered p A → ∀ (t : ι → ℝ) (f : S.KK ω ι),
      ‖S.Kheat ω t (S.KE ω A f) - S.KE ω (nbhd s A) (S.Kheat ω t (S.KE ω A f))‖ ≤ C * p * Real.exp (-(ν * s)) * ‖f‖ := by
  obtain ⟨C, d₀, k₀, hC, hd, h⟩ := lem_ql T hIn.lattice ν hν hνm
  refine ⟨C, d₀, hC, hd, fun ι _ p s A hs hA t f => ?_⟩
  have h1 : S.Kheat ω t (S.KE ω A f) - S.KE ω (nbhd s A) (S.Kheat ω t (S.KE ω A f)) =
      Ultra.map ω (fun k => (ContinuousLinearMap.id ℂ _ - S.EB k (nbhd s A)).comp ((S.heatN k fun i => ⌈t i * S.R k⌉₊).comp (S.EB k A))) f := by
    rw [← Ultra.map_comp _ _ (Ultra.opBdd_id.sub (opBdd_EB S _)) ((opBdd_heat S _).comp (opBdd_EB S _)), ← Ultra.map_comp _ _ (opBdd_heat S _) (opBdd_EB S _),
      Ultra.map_sub _ _ Ultra.opBdd_id (opBdd_EB S _), Ultra.map_id]
    rfl
  rw [h1]
  refine (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  refine Ultra.norm_map_le _ ((Ultra.opBdd_id.sub (opBdd_EB S _)).comp ((opBdd_heat S _).comp (opBdd_EB S _))) _ ?_
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  exact (h k hk ι p s A hs hA).1 _

/-- Balls are covered by few balls of radius one. -/
lemma covered_balls (z : ι → Plane) (ρ : ℝ) (hρ : 1 ≤ ρ) : ∃ p : ℕ, Covered p (balls z fun _ => ρ) ∧ (p : ℝ) ≤ 25 * (1 + ρ) ^ 2 * Fintype.card ι := by
  classical
  set N : ℕ := ⌈ρ⌉₊
  let J := ι × Fin (2 * N + 1) × Fin (2 * N + 1)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have key : ∀ x : ℝ, |x| ≤ ρ → ∃ j : Fin (2 * N + 1), |x - ((j : ℕ) - (N : ℝ))| ≤ 1 := by
    intro x hx
    have h1 : -(N : ℝ) ≤ x := by linarith [(abs_le.1 hx).1, Nat.le_ceil ρ]
    have h2 : x ≤ N := by linarith [(abs_le.1 hx).2, Nat.le_ceil ρ]
    have h3 : 0 ≤ x + N := by linarith
    have h4 : ⌊x + N⌋₊ < 2 * N + 1 := by
      rw [Nat.floor_lt h3]; push_cast; linarith
    refine ⟨⟨⌊x + N⌋₊, h4⟩, ?_⟩
    have h5 := Nat.floor_le h3
    have h6 := Nat.lt_floor_add_one (x + N)
    rw [abs_le]
    constructor <;> simp only <;> linarith
  refine ⟨Fintype.card J, ⟨fun a => ((e a).1, ((z (e a).1).1 + (((e a).2.1 : ℕ) - (N : ℝ)), (z (e a).1).2 + (((e a).2.2 : ℕ) - (N : ℝ)))), ?_⟩, ?_⟩
  · rintro ⟨i, x⟩ hx
    have hx' : dist x (z i) ≤ ρ := hx
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx'
    obtain ⟨a, ha⟩ := key _ hx'.1
    obtain ⟨b, hb⟩ := key _ hx'.2
    refine ⟨e.symm (i, a, b), by simp, ?_⟩
    simp only [Equiv.apply_symm_apply]
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · rw [← sub_sub]; exact ha
    · rw [← sub_sub]; exact hb
  · have h1 : Fintype.card J = Fintype.card ι * ((2 * N + 1) * (2 * N + 1)) := by simp [J]
    have h2 : (N : ℝ) < ρ + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [h1]
    push_cast
    have h3 : (2 * (N : ℝ) + 1) * (2 * N + 1) ≤ 25 * (1 + ρ) ^ 2 := by
      have : 2 * (N : ℝ) + 1 ≤ 5 * (1 + ρ) := by linarith
      have h0 : 0 ≤ 2 * (N : ℝ) + 1 := by positivity
      nlinarith
    calc (Fintype.card ι : ℝ) * ((2 * (N : ℝ) + 1) * (2 * N + 1)) ≤ Fintype.card ι * (25 * (1 + ρ) ^ 2) := by gcongr
      _ = _ := by ring

omit [Fintype ι] in
lemma nbhd_balls (z : ι → Plane) (ρ s : ℝ) : nbhd s (balls z fun _ => ρ) ⊆ balls z fun _ => ρ + s := by
  rintro ⟨i, x⟩ ⟨y, hy, hxy⟩
  have h1 : dist y (z i) ≤ ρ := hy
  have h2 : dist x y ≤ s := hxy
  change dist x (z i) ≤ ρ + s
  linarith [dist_triangle x y (z i)]

lemma bounded_balls (z : ι → Plane) (r : ι → ℝ) : Bornology.IsBounded (Prod.snd '' balls z r) := by
  refine (Bornology.isBounded_iUnion.2 fun i : ι => Metric.isBounded_closedBall (x := z i) (r := r i)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_iUnion.2 ⟨x.1, hx⟩

end

end IsingCompleteness.LimB
