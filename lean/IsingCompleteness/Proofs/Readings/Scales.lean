-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Bulk
public import IsingCompleteness.Proofs.Readings.Riesz

/-!
# The scales: the pair correlation is monotone away from a point, the scale tends to infinity, and the rescaled kernel has a uniform bound
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

/-! ### Monotonicity -/

theorem corr₂_away {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (y : Site) : AwayMono y (corr₂ μ y) := by
  intro c x
  fin_cases c
  · constructor
    · intro h
      have h' : y.1 ≤ x.1 := h
      have := corr₂_mirror hβ hμ (fun z => (2 * x.1 + 1 - z.1, z.2)) (fun z => z.1 ≤ x.1)
        (fun z => by ext <;> dsimp only <;> omega) (fun a b h => by simp only [Adj, abs_eq_max_neg] at *; omega)
        (fun z => by dsimp only; omega) (fun a b h1 h2 h3 => by
          simp only [Adj, abs_eq_max_neg] at h3; ext <;> dsimp only <;> omega) y x h' le_rfl
      have e : ((2 * x.1 + 1 - x.1, x.2) : Site) = x + unitVec 0 := by ext <;> simp [unitVec] <;> omega
      rw [e] at this
      exact this
    · intro h
      have h' : x.1 ≤ y.1 := h
      have := corr₂_mirror hβ hμ (fun z => (2 * x.1 - 1 - z.1, z.2)) (fun z => x.1 ≤ z.1)
        (fun z => by ext <;> dsimp only <;> omega) (fun a b h => by simp only [Adj, abs_eq_max_neg] at *; omega)
        (fun z => by dsimp only; omega) (fun a b h1 h2 h3 => by
          simp only [Adj, abs_eq_max_neg] at h3; ext <;> dsimp only <;> omega) y x h' le_rfl
      have e : ((2 * x.1 - 1 - x.1, x.2) : Site) = x - unitVec 0 := by ext <;> simp [unitVec] <;> omega
      rw [e] at this
      exact this
  · constructor
    · intro h
      have h' : y.2.1 ≤ x.2.1 := h
      have := corr₂_mirror hβ hμ (fun z => (z.1, 2 * x.2.1 + 1 - z.2.1, z.2.2)) (fun z => z.2.1 ≤ x.2.1)
        (fun z => by ext <;> dsimp only <;> omega) (fun a b h => by simp only [Adj, abs_eq_max_neg] at *; omega)
        (fun z => by dsimp only; omega) (fun a b h1 h2 h3 => by
          simp only [Adj, abs_eq_max_neg] at h3; ext <;> dsimp only <;> omega) y x h' le_rfl
      have e : ((x.1, 2 * x.2.1 + 1 - x.2.1, x.2.2) : Site) = x + unitVec 1 := by ext <;> simp [unitVec] <;> omega
      rw [e] at this
      exact this
    · intro h
      have h' : x.2.1 ≤ y.2.1 := h
      have := corr₂_mirror hβ hμ (fun z => (z.1, 2 * x.2.1 - 1 - z.2.1, z.2.2)) (fun z => x.2.1 ≤ z.2.1)
        (fun z => by ext <;> dsimp only <;> omega) (fun a b h => by simp only [Adj, abs_eq_max_neg] at *; omega)
        (fun z => by dsimp only; omega) (fun a b h1 h2 h3 => by
          simp only [Adj, abs_eq_max_neg] at h3; ext <;> dsimp only <;> omega) y x h' le_rfl
      have e : ((x.1, 2 * x.2.1 - 1 - x.2.1, x.2.2) : Site) = x - unitVec 1 := by ext <;> simp [unitVec] <;> omega
      rw [e] at this
      exact this
  · constructor
    · intro h
      have h' : y.2.2 ≤ x.2.2 := h
      have := corr₂_mirror hβ hμ (fun z => (z.1, z.2.1, 2 * x.2.2 + 1 - z.2.2)) (fun z => z.2.2 ≤ x.2.2)
        (fun z => by ext <;> dsimp only <;> omega) (fun a b h => by simp only [Adj, abs_eq_max_neg] at *; omega)
        (fun z => by dsimp only; omega) (fun a b h1 h2 h3 => by
          simp only [Adj, abs_eq_max_neg] at h3; ext <;> dsimp only <;> omega) y x h' le_rfl
      have e : ((x.1, x.2.1, 2 * x.2.2 + 1 - x.2.2) : Site) = x + unitVec 2 := by ext <;> simp [unitVec] <;> omega
      rw [e] at this
      exact this
    · intro h
      have h' : x.2.2 ≤ y.2.2 := h
      have := corr₂_mirror hβ hμ (fun z => (z.1, z.2.1, 2 * x.2.2 - 1 - z.2.2)) (fun z => x.2.2 ≤ z.2.2)
        (fun z => by ext <;> dsimp only <;> omega) (fun a b h => by simp only [Adj, abs_eq_max_neg] at *; omega)
        (fun z => by dsimp only; omega) (fun a b h1 h2 h3 => by
          simp only [Adj, abs_eq_max_neg] at h3; ext <;> dsimp only <;> omega) y x h' le_rfl
      have e : ((x.1, x.2.1, 2 * x.2.2 - 1 - x.2.2) : Site) = x - unitVec 2 := by ext <;> simp [unitVec] <;> omega
      rw [e] at this
      exact this

theorem corr₂_comm (μ : Measure Spins) (x y : Site) : corr₂ μ x y = corr₂ μ y x := by
  unfold corr₂
  exact congrArg (fun F : Spins → ℝ => ∫ σ, F σ ∂μ) (funext fun σ => mul_comm _ _)

theorem pairCorr_nonneg {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (i : Site) : 0 ≤ pairCorr μ i :=
  corr₂_nonneg hβ hμ 0 i

theorem pairCorr_zero {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) : pairCorr μ 0 = 1 := by
  haveI := hμ.1
  unfold pairCorr
  simp only [spin_mul_spin_self]
  simp

/-! ### Positivity of the scales -/

section
variable {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ)

theorem scaleU_eq {μ : Measure Spins} {r : ℕ} (hr : 1 ≤ r) : scaleU μ r = ∑ i ∈ cube r, pairCorr μ i := by
  unfold scaleU scaleA
  have : (r : ℝ) ≠ 0 := by positivity
  field_simp

include hβ hμ in
theorem one_le_sum_cube (r : ℕ) : 1 ≤ ∑ i ∈ cube r, pairCorr μ i := by
  have h0 : (0 : Site) ∈ cube r := by rw [mem_cube]; simp
  have := Finset.single_le_sum (f := fun i => pairCorr μ i) (fun i _ => pairCorr_nonneg hβ hμ i) h0
  rwa [pairCorr_zero hμ] at this

include hβ hμ in
theorem scaleU_pos {r : ℕ} (hr : 1 ≤ r) : 0 < scaleU μ r := by
  rw [scaleU_eq hr]; exact one_pos.trans_le (one_le_sum_cube hβ hμ r)

include hβ hμ in
theorem scaleA_pos {r : ℕ} (hr : 1 ≤ r) : 0 < scaleA μ r := by
  have := scaleU_pos hβ hμ hr
  unfold scaleU at this
  exact (mul_pos_iff_of_pos_left (by positivity)).1 this

include hβ hμ in
theorem scaleU_mono {r r' : ℕ} (h : r ≤ r') : scaleU μ r ≤ scaleU μ r' := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    unfold scaleU
    rcases Nat.eq_zero_or_pos r' with h1 | h1
    · subst h1; simp
    · have := scaleA_pos hβ hμ h1
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
  · rw [scaleU_eq h0, scaleU_eq (le_trans h0 h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (cube_subset h) fun i _ _ => pairCorr_nonneg hβ hμ i

end

/-! ### The scale tends to infinity -/

variable (S : ScalingSequence) {μc : Measure Spins} (hc : IsBulkLaw S.βc μc)

include hc in
/-- The pair correlation is lower semicontinuous at the critical point. -/
theorem pairCorr_liminf (i : Site) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, pairCorr μc i - δ ≤ pairCorr (S.μ k) i := by
  let F : Spins → ℝ := fun σ => spin (σ 0) * spin (σ i)
  have hF : ∀ σ τ : Spins, AgreeOn {0, i} σ τ → F σ = F τ := fun σ τ h => by
    simp only [F]; rw [h 0 (by simp), h i (by simp)]
  have h1 : ∀ᶠ n in atTop, pairCorr μc i - δ < cubeMean S.βc n F :=
    (bulk_tendsto hc {0, i} F hF).eventually (lt_mem_nhds (by change _ < pairCorr μc i; linarith))
  obtain ⟨n, h1, h2⟩ := (h1.and (PinsAux.eventually_subset_cube {0, i})).exists
  have hcont : Continuous fun b : ℝ => cubeMean b n F := by
    unfold cubeMean meanW
    refine Continuous.div ?_ ?_ fun b => (isingSum_pos _ _).ne'
    · refine continuous_finset_sum _ fun σ _ => Continuous.mul ?_ continuous_const
      simp only [← cubeWeight_eq_box]
      unfold cubeWeight
      fun_prop
    · refine continuous_finset_sum _ fun σ _ => ?_
      simp only [← cubeWeight_eq_box]
      unfold cubeWeight
      fun_prop
  have h3 := ((hcont.tendsto S.βc).comp S.β_tendsto).eventually (lt_mem_nhds h1)
  filter_upwards [h3] with k hk
  have h0m : (0 : Site) ∈ cube n := h2 (by simp)
  have him : i ∈ cube n := h2 (by simp)
  have h4 := cube_corr_le (S.β_mem k).1.le le_rfl (S.bulk k) n (Finset.univ : Finset (Fin 2)) ![⟨0, h0m⟩, ⟨i, him⟩]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h4
  refine hk.le.trans (Eq.trans_le ?_ h4)
  simp only [Function.comp, cubeMean, F, ext_of_mem _ h0m, ext_of_mem _ him]

include hc in
theorem scaleU_tendsto {pm pp : ℝ} (h : CriticalScales μc pm pp) (X : ℝ) : ∃ v : ℕ, 1 ≤ v ∧ X < scaleU μc v := by
  obtain ⟨h1, h2, h3, c, C, hc0, h4, -⟩ := h
  have hA1 := scaleA_pos S.βc_pos.le hc (le_refl 1)
  have hCpos : 0 < C := by
    have := (h4 1 1 le_rfl le_rfl).2
    rw [div_self hA1.ne'] at this
    simp only [Nat.cast_one, div_one, Real.one_rpow, mul_one] at this
    linarith
  have hlow : ∀ v : ℕ, 1 ≤ v → scaleA μc 1 / C * (v : ℝ) ≤ scaleU μc v := by
    intro v hv
    have hv0 : (0 : ℝ) < v := by positivity
    have hAv := scaleA_pos S.βc_pos.le hc hv
    have h5 := (h4 1 v le_rfl hv).2
    rw [Nat.cast_one, div_one, div_le_iff₀ hAv] at h5
    have h6 : (v : ℝ) ^ pp ≤ (v : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv) (by linarith)
    rw [Real.rpow_two] at h6
    have h7 : scaleA μc 1 ≤ C * (v : ℝ) ^ 2 * scaleA μc v := by
      refine h5.trans ?_
      gcongr
    unfold scaleU
    rw [div_mul_eq_mul_div, div_le_iff₀ hCpos]
    nlinarith [mul_le_mul_of_nonneg_right h7 hv0.le]
  obtain ⟨v, hv⟩ := exists_nat_gt (max 1 (X / (scaleA μc 1 / C)))
  have hv1 : 1 ≤ v := by
    have : (1 : ℝ) < v := (le_max_left _ _).trans_lt hv
    exact_mod_cast this.le
  refine ⟨v, hv1, lt_of_lt_of_le ?_ (hlow v hv1)⟩
  have := (le_max_right _ _).trans_lt hv
  rwa [div_lt_iff₀ (div_pos hA1 hCpos), mul_comm] at this

theorem chi_ge (k : ℕ) (F : Finset Site) : ∑ i ∈ F, pairCorr (S.μ k) i ≤ S.chi k :=
  (S.below (S.β k) (S.β_mem k).1 (S.β_mem k).2 (S.μ k) (S.bulk k)).sum_le_tsum F
    fun i _ => pairCorr_nonneg (S.β_mem k).1.le (S.bulk k) i

theorem chi_pos (k : ℕ) : 0 < S.chi k :=
  (one_pos.trans_le (one_le_sum_cube (S.β_mem k).1.le (S.bulk k) 0)).trans_le (chi_ge S k (cube 0))

include hc in
/-- **The scale tends to infinity.** -/
theorem R_tendsto {pm pp : ℝ} (h : CriticalScales μc pm pp) (hm : MassiveScales S μc) (N : ℕ) : ∀ᶠ k in atTop, N ≤ S.R k := by
  obtain ⟨⟨c, C, k₀, hc0, hk⟩, -⟩ := hm
  obtain ⟨v, hv1, hv⟩ := scaleU_tendsto S hc h (|C| * scaleU μc N + 1)
  have h1 : ∀ᶠ k in atTop, ∀ i ∈ cube v, pairCorr μc i - 1 / ((cube v).card : ℝ) ≤ pairCorr (S.μ k) i := by
    rw [Filter.eventually_all_finset]
    intro i _
    refine pairCorr_liminf S hc i _ (one_div_pos.2 ?_)
    rw [card_cube]; positivity
  filter_upwards [h1, eventually_ge_atTop k₀] with k h2 h3
  by_contra hN
  have h4 : scaleU μc (S.R k) ≤ scaleU μc N := scaleU_mono S.βc_pos.le hc (by omega)
  have h5 : 0 ≤ scaleU μc (S.R k) := by
    have := scaleU_mono S.βc_pos.le hc (Nat.zero_le (S.R k))
    refine le_trans (le_of_eq ?_) this
    simp [scaleU]
  have h6 := chi_ge S k (cube v)
  have h7 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self (by rw [card_cube]; positivity),
    ← scaleU_eq hv1] at h7
  have h8 := (hk k h3).2.1
  have h9 : C * scaleU μc (S.R k) ≤ |C| * scaleU μc N :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) h5).trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg C))
  linarith

/-! ### The rescaled kernel -/

theorem fieldScale_sq (k : ℕ) : S.fieldScale k ^ 2 = (S.R k : ℝ) ^ 3 * S.chi k := by
  unfold ScalingSequence.fieldScale
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (chi_pos S k).le)]

theorem fieldScale_pos {k : ℕ} (hR : 1 ≤ S.R k) : 0 < S.fieldScale k := by
  unfold ScalingSequence.fieldScale
  have := chi_pos S k
  exact Real.sqrt_pos.2 (by positivity)

/-- The pair correlation of the step field. -/
noncomputable def kap (k : ℕ) (x y : Site) : ℝ := (S.R k : ℝ) ^ 6 / S.fieldScale k ^ 2 * corr₂ (S.μ k) x y

theorem kap_nonneg (k : ℕ) (x y : Site) : 0 ≤ kap S k x y :=
  mul_nonneg (by positivity) (corr₂_nonneg (S.β_mem k).1.le (S.bulk k) x y)

theorem kap_comm (k : ℕ) (x y : Site) : kap S k x y = kap S k y x := by unfold kap; rw [corr₂_comm]

theorem kap_away (k : ℕ) (y : Site) : AwayMono y (kap S k y) := fun c x =>
  ⟨fun h => mul_le_mul_of_nonneg_left ((corr₂_away (S.β_mem k).1.le (S.bulk k) y c x).1 h) (by positivity),
    fun h => mul_le_mul_of_nonneg_left ((corr₂_away (S.β_mem k).1.le (S.bulk k) y c x).2 h) (by positivity)⟩

include hc in
theorem kap_le {pm pp : ℝ} (h : CriticalScales μc pm pp) (hm : MassiveScales S μc) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    1 ≤ S.R k ∧ ∀ x y, kap S k x y ≤ C₀ * max 1 (((S.R k : ℝ) / ((max 1 (siteNorm (y - x)) : ℕ) : ℝ)) ^ pp) := by
  have hR := R_tendsto S hc h hm 1
  obtain ⟨h1, h2, h3, c, C, hc0, h4, h5⟩ := h
  obtain ⟨⟨c', C', k₀, hc0', hk⟩, -⟩ := hm
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hR
  refine ⟨max 1 (|C| / c' * max |C| (1 / c)), le_max_left _ _, max k₀ k₁, fun k hk' => ?_⟩
  have hR1 := hk₁ k ((le_max_right _ _).trans hk')
  refine ⟨hR1, fun x y => ?_⟩
  set R := S.R k with hRd
  set r := max 1 (siteNorm (y - x)) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  have hAR := scaleA_pos S.βc_pos.le hc hR1
  have hAr := scaleA_pos S.βc_pos.le hc hr1
  have hR0 : (0 : ℝ) < R := by positivity
  have hr0 : (0 : ℝ) < r := by positivity
  have hchi := chi_pos S k
  have e1 : corr₂ (S.μ k) x y ≤ |C| * scaleA μc r := by
    refine (corr₂_mono (S.β_mem k).1.le (S.β_mem k).2.le (S.bulk k) hc x y).trans ?_
    rw [corr₂_eq_pairCorr S.βc_pos.le hc]
    exact (h5 (y - x)).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hAr.le)
  have e2 : (R : ℝ) ^ 6 / S.fieldScale k ^ 2 ≤ 1 / (c' * scaleA μc R) := by
    rw [fieldScale_sq, ← hRd]
    have h6 := (hk k ((le_max_left _ _).trans hk')).1
    unfold scaleU at h6
    rw [← hRd] at h6
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 3)
    nlinarith
  have e3 : scaleA μc r / scaleA μc R ≤ max |C| (1 / c) * max 1 (((R : ℝ) / r) ^ pp) := by
    rcases le_total r R with hle | hle
    · refine (h4 r R hr1 hle).2.trans ?_
      refine mul_le_mul ((le_abs_self C).trans (le_max_left _ _)) (le_max_right _ _) (by positivity) (by positivity)
    · have h6 := (h4 R r hR1 hle).1
      have h7 : 1 ≤ ((r : ℝ) / R) ^ pm := Real.one_le_rpow (by rw [one_le_div hR0]; exact_mod_cast hle) (by linarith)
      have h8 : c ≤ scaleA μc R / scaleA μc r := (le_mul_of_one_le_right hc0.le h7).trans h6
      have h9 : scaleA μc r / scaleA μc R ≤ 1 / c := by
        rw [div_le_div_iff₀ hAR hc0, one_mul]
        rw [le_div_iff₀ hAr] at h8
        linarith
      calc scaleA μc r / scaleA μc R ≤ 1 / c := h9
        _ = 1 / c * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_left _ _) zero_le_one (by positivity)
  unfold kap
  calc (R : ℝ) ^ 6 / S.fieldScale k ^ 2 * corr₂ (S.μ k) x y ≤ 1 / (c' * scaleA μc R) * (|C| * scaleA μc r) :=
        mul_le_mul e2 e1 (corr₂_nonneg (S.β_mem k).1.le (S.bulk k) x y) (by positivity)
    _ = |C| / c' * (scaleA μc r / scaleA μc R) := by field_simp
    _ ≤ |C| / c' * (max |C| (1 / c) * max 1 (((R : ℝ) / r) ^ pp)) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = |C| / c' * max |C| (1 / c) * max 1 (((R : ℝ) / r) ^ pp) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

include hc in
/-- The precision of a cell at the noise level `t`. -/
theorem precision_ge {pm pp : ℝ} (h : CriticalScales μc pm pp) (hm : MassiveScales S μc) : ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ k₀ : ℕ,
    ∀ k ≥ k₀, ∀ l : ℕ, 1 ≤ l → l ≤ S.R k → 1 / scaleU μc l ≤ c₂ * ((S.R k : ℝ) / l) ^ 3 / S.chi k := by
  have hR := R_tendsto S hc h hm 1
  obtain ⟨h1, h2, h3, c, C, hc0, h4, h5⟩ := h
  obtain ⟨⟨c', C', k₀, hc0', hk⟩, -⟩ := hm
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hR
  refine ⟨(|C'| + 1) / c, by positivity, max k₀ k₁, fun k hk' l hl hlR => ?_⟩
  have hR1 := hk₁ k ((le_max_right _ _).trans hk')
  have hAR := scaleA_pos S.βc_pos.le hc hR1
  have hAl := scaleA_pos S.βc_pos.le hc hl
  have hchi := chi_pos S k
  have hl0 : (0 : ℝ) < l := by positivity
  have hR0 : (0 : ℝ) < S.R k := by positivity
  have h6 := (h4 l (S.R k) hl hlR).1
  have h7 : 1 ≤ ((S.R k : ℝ) / l) ^ pm := Real.one_le_rpow (by rw [one_le_div hl0]; exact_mod_cast hlR) (by linarith)
  have h8 : c * scaleA μc (S.R k) ≤ scaleA μc l := by
    rw [← le_div_iff₀ hAR]; exact (le_mul_of_one_le_right hc0.le h7).trans h6
  have h9 := (hk k ((le_max_left _ _).trans hk')).2.1
  unfold scaleU at h9 ⊢
  have h10 : S.chi k ≤ (|C'| + 1) * ((S.R k : ℝ) ^ 3 * scaleA μc (S.R k)) :=
    h9.trans (mul_le_mul_of_nonneg_right ((le_abs_self C').trans (by linarith)) (by positivity))
  rw [div_le_div_iff₀ (by positivity) hchi, one_mul]
  have e : (|C'| + 1) / c * ((S.R k : ℝ) / l) ^ 3 * ((l : ℝ) ^ 3 * scaleA μc l) =
      (|C'| + 1) * ((S.R k : ℝ) ^ 3 * (scaleA μc l / c)) := by field_simp
  rw [e]
  refine h10.trans ?_
  have : scaleA μc (S.R k) ≤ scaleA μc l / c := by rw [le_div_iff₀ hc0]; linarith
  gcongr

end ReadingsAux
end IsingCompleteness
