-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import IsingCompleteness.Limit.EmbeddingVec
public import IsingCompleteness.Proofs.Readings.Prob

/-!
# Integrals of the step field over boxes and smooth tests

The second moment of a linear combination of spins is at most the susceptibility times the sum of the squares of the coefficients. So the integral of the step field over a
box is close in mean square to the field at a smooth test that is close to the indicator of the box.
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators
open MeasureTheory Filter ReadingsAux

section variance
variable {S : ScalingSequence} {k : ℕ}

theorem pairCorr_summable : Summable (pairCorr (S.μ k)) := S.below (S.β k) (S.β_mem k).1 (S.β_mem k).2 (S.μ k) (S.bulk k)

theorem row_sum_le (Λ : Finset Site) (φ : Site → Site) (hφ : Function.Injective φ) : ∑ i ∈ Λ, pairCorr (S.μ k) (φ i) ≤ S.chi k := by
  classical
  rw [← Finset.sum_image (f := fun x => pairCorr (S.μ k) x) (s := Λ) (g := φ) fun x _ y _ h => hφ h]
  exact pairCorr_summable.sum_le_tsum _ fun i _ => Localtrace.pairCorr_nonneg (S.β_mem k).1.le (S.bulk k) i

theorem chi_nonneg' : 0 ≤ S.chi k := tsum_nonneg fun i => Localtrace.pairCorr_nonneg (S.β_mem k).1.le (S.bulk k) i

/-- The second moment of a linear combination of spins. -/
theorem variance_le (Λ : Finset Site) (a : Site → ℝ) : ∫ σ, (∑ i ∈ Λ, a i * spin (σ i)) ^ 2 ∂(S.μ k) ≤ S.chi k * ∑ i ∈ Λ, a i ^ 2 := by
  classical
  have := (S.bulk k).1
  have hint : ∀ i j : Site, Integrable (fun σ : Spins => spin (σ i) * spin (σ j)) (S.μ k) := fun i j =>
    Localtrace.integrable_local (S.μ k) {i, j} _ fun σ τ h => by rw [h i (by simp), h j (by simp)]
  have e : ∀ σ : Spins, (∑ i ∈ Λ, a i * spin (σ i)) ^ 2 = ∑ i ∈ Λ, ∑ j ∈ Λ, a i * a j * (spin (σ i) * spin (σ j)) := fun σ => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hint i j).const_mul _]
  have e2 : ∀ i ∈ Λ, ∫ σ, ∑ j ∈ Λ, a i * a j * (spin (σ i) * spin (σ j)) ∂(S.μ k) ≤
      ∑ j ∈ Λ, (a i ^ 2 / 2 * pairCorr (S.μ k) (j - i) + a j ^ 2 / 2 * pairCorr (S.μ k) (j - i)) := by
    intro i _
    rw [integral_finset_sum _ fun j _ => (hint i j).const_mul _]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_const_mul, Localtrace.bulk_pair (S.β_mem k).1.le (S.bulk k), ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Localtrace.pairCorr_nonneg (S.β_mem k).1.le (S.bulk k) _)
    nlinarith [sq_nonneg (a i - a j)]
  refine (Finset.sum_le_sum e2).trans ?_
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Λ, ∑ j ∈ Λ, a i ^ 2 / 2 * pairCorr (S.μ k) (j - i) ≤ ∑ i ∈ Λ, a i ^ 2 / 2 * S.chi k := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row_sum_le Λ (fun j => j - i) sub_left_injective) (by positivity)
  have h2 : ∑ i ∈ Λ, ∑ j ∈ Λ, a j ^ 2 / 2 * pairCorr (S.μ k) (j - i) ≤ ∑ j ∈ Λ, a j ^ 2 / 2 * S.chi k := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row_sum_le Λ (fun i => j - i) sub_right_injective) (by positivity)
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The same with the normalization of the field: the coefficients have values between zero and one. -/
theorem scaled_variance (hR : 1 ≤ S.R k) (Λ : Finset Site) (a : Site → ℝ) (ha : ∀ i ∈ Λ, 0 ≤ a i ∧ a i ≤ 1) :
    ∫ σ, (∑ i ∈ Λ, (S.fieldScale k)⁻¹ * a i * spin (σ i)) ^ 2 ∂(S.μ k) ≤ ((S.R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ Λ, a i := by
  have hR0 : (0 : ℝ) < (S.R k : ℝ) ^ 3 := by positivity
  refine (variance_le (S := S) (k := k) Λ fun i => (S.fieldScale k)⁻¹ * a i).trans ?_
  have h1 : S.chi k * ((S.fieldScale k)⁻¹) ^ 2 ≤ ((S.R k : ℝ) ^ 3)⁻¹ := by
    have hχ := chi_nonneg' (S := S) (k := k)
    rw [ScalingSequence.fieldScale, inv_pow, Real.sq_sqrt (mul_nonneg hR0.le hχ)]
    rcases hχ.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]
  have h2 : ∑ i ∈ Λ, ((S.fieldScale k)⁻¹ * a i) ^ 2 ≤ ((S.fieldScale k)⁻¹) ^ 2 * ∑ i ∈ Λ, a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [ha i hi]
  calc _ ≤ S.chi k * (((S.fieldScale k)⁻¹) ^ 2 * ∑ i ∈ Λ, a i) := mul_le_mul_of_nonneg_left h2 chi_nonneg'
    _ = S.chi k * ((S.fieldScale k)⁻¹) ^ 2 * ∑ i ∈ Λ, a i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun i hi => (ha i hi).1)

end variance

/-! ### Boxes and cells -/

/-- The box with all sides moved outwards by `e`. -/
def growLo (lo : Vec3) (e : ℝ) : Vec3 := (lo.1 - e, lo.2.1 - e, lo.2.2 - e)
/-- The box with all sides moved outwards by `e`. -/
def growHi (hi : Vec3) (e : ℝ) : Vec3 := (hi.1 + e, hi.2.1 + e, hi.2.2 + e)

theorem ovl_le_cell {R : ℕ} (hR : 1 ≤ R) (a b : ℝ) (n : ℤ) : ovl a b (((n : ℝ) - 1 / 2) / R) (((n : ℝ) + 1 / 2) / R) ≤ 1 / R := by
  have h := cell_len (R := R) n
  unfold ovl
  refine max_le (by positivity) ?_
  linarith [min_le_right b (((n : ℝ) + 1 / 2) / R), le_max_right a (((n : ℝ) - 1 / 2) / R)]

theorem ovl_full {R : ℕ} {a b : ℝ} {n : ℤ} (h1 : a ≤ ((n : ℝ) - 1 / 2) / R) (h2 : ((n : ℝ) + 1 / 2) / R ≤ b) :
    ovl a b (((n : ℝ) - 1 / 2) / R) (((n : ℝ) + 1 / 2) / R) = 1 / R := by
  have h := cell_len (R := R) n
  unfold ovl
  rw [min_eq_right h2, max_eq_right h1, h, max_eq_right (by positivity)]

theorem share_le {R : ℕ} (hR : 1 ≤ R) (i : Site) (lo hi : Vec3) : (R : ℝ) ^ 3 * cellv R i lo hi ≤ 1 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : cellv R i lo hi ≤ 1 / R * (1 / R * (1 / R)) := by
    unfold cellv
    have := ovl_le_cell hR
    gcongr
    · exact mul_nonneg (ovl_nonneg _ _ _ _) (ovl_nonneg _ _ _ _)
    · exact this _ _ _
    · exact ovl_nonneg _ _ _ _
    · exact this _ _ _
    · exact this _ _ _
  calc _ ≤ (R : ℝ) ^ 3 * (1 / R * (1 / R * (1 / R))) := by gcongr
    _ = 1 := by field_simp

/-- One dimensional transition: one on `[a - ρ, b + ρ]`, zero outside of `[a - 2 ρ, b + 2 ρ]`. -/
noncomputable def trans1 (a b ρ t : ℝ) : ℝ := Real.smoothTransition ((t - (a - 2 * ρ)) / ρ) * Real.smoothTransition ((b + 2 * ρ - t) / ρ)

theorem trans1_nonneg (a b ρ t : ℝ) : 0 ≤ trans1 a b ρ t := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem trans1_le_one (a b ρ t : ℝ) : trans1 a b ρ t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem trans1_one {a b ρ t : ℝ} (hρ : 0 < ρ) (h1 : a - ρ ≤ t) (h2 : t ≤ b + ρ) : trans1 a b ρ t = 1 := by
  rw [trans1, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hρ]; linarith), Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hρ]; linarith), one_mul]

theorem trans1_ne {a b ρ t : ℝ} (hρ : 0 < ρ) (h : trans1 a b ρ t ≠ 0) : a - 2 * ρ ≤ t ∧ t ≤ b + 2 * ρ := by
  constructor <;> by_contra h' <;> push Not at h'
  · exact h (by rw [trans1, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), zero_mul])
  · exact h (by rw [trans1, Real.smoothTransition.zero_of_nonpos (x := (b + 2 * ρ - t) / ρ) (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), mul_zero])

theorem trans1_contDiff (a b ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trans1 a b ρ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ρ)).mul (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ρ))

/-- The smooth test for a box. -/
noncomputable def boxTest (lo hi : Vec3) (ρ : ℝ) (x : Vec3) : ℝ := trans1 lo.1 hi.1 ρ x.1 * (trans1 lo.2.1 hi.2.1 ρ x.2.1 * trans1 lo.2.2 hi.2.2 ρ x.2.2)

theorem boxTest_ne {lo hi : Vec3} {ρ : ℝ} (hρ : 0 < ρ) {x : Vec3} (h : boxTest lo hi ρ x ≠ 0) : x ∈ box (growLo lo (2 * ρ)) (growHi hi (2 * ρ)) := by
  have h1 := trans1_ne hρ (left_ne_zero_of_mul h)
  have h2 := trans1_ne hρ (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have h3 := trans1_ne hρ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  exact ⟨⟨h1.1, h2.1, h3.1⟩, h1.2, h2.2, h3.2⟩

theorem boxTest_support {lo hi : Vec3} {ρ : ℝ} (hρ : 0 < ρ) : tsupport (boxTest lo hi ρ) ⊆ box (growLo lo (2 * ρ)) (growHi hi (2 * ρ)) :=
  closure_minimal (fun _ hx => boxTest_ne hρ hx) isClosed_Icc

theorem boxTest_isTest (lo hi : Vec3) {ρ : ℝ} (hρ : 0 < ρ) : IsTest (boxTest lo hi ρ) := by
  refine ⟨?_, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (boxTest_support hρ)⟩
  exact ((trans1_contDiff _ _ _).comp contDiff_fst).mul (((trans1_contDiff _ _ _).comp (contDiff_fst.comp contDiff_snd)).mul
    ((trans1_contDiff _ _ _).comp (contDiff_snd.comp contDiff_snd)))

/-- A box in an open set can be made larger. -/
theorem grow_subset {lo hi : Vec3} {O : Set Vec3} (hO : IsOpen O) (h : box lo hi ⊆ O) (hlh : lo ≤ hi) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ e : ℝ, 0 ≤ e → e ≤ ρ₀ →
    box (growLo lo e) (growHi hi e) ⊆ O := by
  obtain ⟨ρ₀, hρ₀, hsub⟩ := (isCompact_Icc : IsCompact (box lo hi)).exists_cthickening_subset_open hO h
  refine ⟨ρ₀, hρ₀, fun e he hle x hx => hsub ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hx
  simp only [growLo, growHi] at h1 h2 h3 h4 h5 h6
  have key : ∀ a b t : ℝ, a ≤ b → a - e ≤ t → t ≤ b + e → a ≤ clamp a b t ∧ clamp a b t ≤ b ∧ |t - clamp a b t| ≤ e := by
    intro a b t hab h1 h2
    refine ⟨le_max_left _ _, max_le hab (min_le_left _ _), ?_⟩
    unfold clamp
    rcases le_total b t with h | h
    · rw [min_eq_left h, max_eq_right hab, abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h]
      rcases le_total a t with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]; exact he
      · rw [max_eq_left h', abs_of_nonpos (by linarith)]; linarith
  have k1 := key _ _ _ hlh.1 h1 h4
  have k2 := key _ _ _ hlh.2.1 h2 h5
  have k3 := key _ _ _ hlh.2.2 h3 h6
  refine Metric.mem_cthickening_of_dist_le x (clamp lo.1 hi.1 x.1, clamp lo.2.1 hi.2.1 x.2.1, clamp lo.2.2 hi.2.2 x.2.2) ρ₀ _
    ⟨⟨k1.1, k2.1, k3.1⟩, k1.2.1, k2.2.1, k3.2.1⟩ ?_
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_le (k1.2.2.trans hle) (max_le (k2.2.2.trans hle) (k3.2.2.trans hle))

section fields
variable {S : ScalingSequence}

/-- The volume of a box. -/
def vol3 (lo hi : Vec3) : ℝ := (hi.1 - lo.1) * ((hi.2.1 - lo.2.1) * (hi.2.2 - lo.2.2))

theorem sum_cells' {R a : ℕ} (hR : 1 ≤ R) {lo hi : Vec3} (hlh : lo ≤ hi) (h1 : -(a : ℝ) ≤ min lo.1 (min lo.2.1 lo.2.2)) (h2 : max hi.1 (max hi.2.1 hi.2.2) ≤ a) :
    ∑ i ∈ cube (a * R), cellv R i lo hi = vol3 lo hi := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  refine sum_cells hR (a * R) lo hi hlh (le_trans ?_ h1) (h2.trans ?_)
  · rw [div_le_iff₀ hR0]; push_cast; linarith
  · rw [le_div_iff₀ hR0]; push_cast; linarith

theorem stepIntegral_empty (k : ℕ) {lo hi : Vec3} (h : ¬ lo ≤ hi) (σ : Spins) : stepIntegral S k lo hi σ = 0 := by
  have : box lo hi = ∅ := Set.Icc_eq_empty h
  unfold stepIntegral
  rw [this]
  simp

/-- The bounds for a natural number that contains a box. -/
theorem exists_range (lo hi : Vec3) : ∃ a : ℕ, -(a : ℝ) ≤ min lo.1 (min lo.2.1 lo.2.2) ∧ max hi.1 (max hi.2.1 hi.2.2) ≤ a := by
  obtain ⟨a, ha⟩ := exists_nat_ge (max (-(min lo.1 (min lo.2.1 lo.2.2))) (max hi.1 (max hi.2.1 hi.2.2)))
  exact ⟨a, by linarith [(le_max_left _ _).trans ha], (le_max_right _ _).trans ha⟩

theorem range_iff {a : ℕ} {lo hi : Vec3} (h1 : -(a : ℝ) ≤ min lo.1 (min lo.2.1 lo.2.2)) (h2 : max hi.1 (max hi.2.1 hi.2.2) ≤ a) :
    (-(a : ℝ) ≤ lo.1 ∧ hi.1 ≤ a) ∧ (-(a : ℝ) ≤ lo.2.1 ∧ hi.2.1 ≤ a) ∧ -(a : ℝ) ≤ lo.2.2 ∧ hi.2.2 ≤ a := by
  simp only [le_min_iff, max_le_iff] at h1 h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, h1.2.2, h2.2.2⟩

theorem nice_sum (Λ : Finset Site) (a : Site → ℝ) : Nice fun σ => ∑ i ∈ Λ, a i * spin (σ i) := by
  have h : LocalOn Λ fun σ => ∑ i ∈ Λ, a i * spin (σ i) := fun σ τ h => Finset.sum_congr rfl fun i hi => by rw [h i hi]
  obtain ⟨M, -, hM⟩ := local_bdd Λ _ h
  exact ⟨local_measurable Λ _ h, M, hM⟩

theorem step_as_sum {k a : ℕ} (hR : 1 ≤ S.R k) {lo hi : Vec3} (h1 : -(a : ℝ) ≤ min lo.1 (min lo.2.1 lo.2.2)) (h2 : max hi.1 (max hi.2.1 hi.2.2) ≤ a) :
    stepIntegral S k lo hi = fun σ => ∑ i ∈ cube (a * S.R k), (S.fieldScale k)⁻¹ * ((S.R k : ℝ) ^ 3 * cellv (S.R k) i lo hi) * spin (σ i) := by
  funext σ
  rw [stepIntegral_eq S k a hR lo hi (range_iff h1 h2) σ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The second moment of the integral over a box is bounded. -/
theorem step_moment (lo hi : Vec3) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, 1 ≤ S.R k → Nice (stepIntegral S k lo hi) ∧ ∫ σ, stepIntegral S k lo hi σ ^ 2 ∂(S.μ k) ≤ M := by
  by_cases hlh : lo ≤ hi
  · obtain ⟨a, h1, h2⟩ := exists_range lo hi
    refine ⟨|vol3 lo hi|, abs_nonneg _, fun k hR => ?_⟩
    have hR0 : (0 : ℝ) < (S.R k : ℝ) ^ 3 := by positivity
    rw [step_as_sum hR h1 h2]
    refine ⟨nice_sum _ _, (scaled_variance hR _ (fun i => (S.R k : ℝ) ^ 3 * cellv (S.R k) i lo hi) fun i _ => ⟨mul_nonneg hR0.le (cellv_nonneg _ _ _ _), share_le hR _ _ _⟩).trans ?_⟩
    rw [← Finset.mul_sum, sum_cells' hR hlh h1 h2, inv_mul_cancel_left₀ hR0.ne']
    exact le_abs_self _
  · refine ⟨0, le_rfl, fun k _ => ?_⟩
    have : stepIntegral S k lo hi = fun _ => 0 := funext fun σ => stepIntegral_empty k hlh σ
    rw [this]
    exact ⟨⟨measurable_const, 0, fun _ => by simp⟩, by simp⟩

/-- **Smooth tests for boxes**: the integral of the step field over a box is close in mean square to the field at a test with support near the box. -/
theorem step_smooth (hRt : Tendsto S.R atTop atTop) (lo hi : Vec3) {O : Set Vec3} (hO : IsOpen O) (hbO : box lo hi ⊆ O) {η : ℝ} (hη : 0 < η) :
    ∃ f : Vec3 → ℝ, IsTest f ∧ tsupport f ⊆ O ∧ ∀ᶠ k in atTop, ∫ σ, (stepIntegral S k lo hi σ - S.field k f σ) ^ 2 ∂(S.μ k) ≤ η := by
  by_cases hlh : lo ≤ hi
  swap
  · refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, ?_, Eventually.of_forall fun k => ?_⟩
    · have : tsupport (fun _ : Vec3 => (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
      rw [this]; exact Set.empty_subset _
    · have : ∀ σ, stepIntegral S k lo hi σ - S.field k (fun _ => 0) σ = 0 := fun σ => by
        rw [stepIntegral_empty k hlh]; simp [ScalingSequence.field]
      simp only [this]
      simpa using hη.le
  obtain ⟨ρ₀, hρ₀, hgrow⟩ := grow_subset hO hbO hlh
  -- the size of the smoothing
  obtain ⟨ρ, hρ, hρ₀', hvol⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 3 * ρ ≤ ρ₀ ∧ vol3 (growLo lo (3 * ρ)) (growHi hi (3 * ρ)) - vol3 lo hi ≤ η := by
    have hc : Continuous fun ρ : ℝ => vol3 (growLo lo (3 * ρ)) (growHi hi (3 * ρ)) - vol3 lo hi := by unfold vol3 growLo growHi; fun_prop
    have h0 : vol3 (growLo lo (3 * 0)) (growHi hi (3 * 0)) - vol3 lo hi = 0 := by simp [vol3, growLo, growHi]
    have h1 : ∀ᶠ ρ in nhds (0 : ℝ), vol3 (growLo lo (3 * ρ)) (growHi hi (3 * ρ)) - vol3 lo hi < η := hc.continuousAt.eventually_lt_const (by beta_reduce; rw [h0]; exact hη)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (δ / 2) (ρ₀ / 3), by positivity, by linarith [min_le_right (δ / 2) (ρ₀ / 3)], (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith [min_le_left (δ / 2) (ρ₀ / 3)]
  set Lo := growLo lo (3 * ρ) with hLo
  set Hi := growHi hi (3 * ρ) with hHi
  have hLl : Lo ≤ lo := ⟨by simp only [hLo, growLo]; linarith, by simp only [hLo, growLo]; linarith, by simp only [hLo, growLo]; linarith⟩
  have hHh : hi ≤ Hi := ⟨by simp only [hHi, growHi]; linarith, by simp only [hHi, growHi]; linarith, by simp only [hHi, growHi]; linarith⟩
  obtain ⟨a, h1, h2⟩ := exists_range Lo Hi
  have h1' : -(a : ℝ) ≤ min lo.1 (min lo.2.1 lo.2.2) := h1.trans (min_le_min hLl.1 (min_le_min hLl.2.1 hLl.2.2))
  have h2' : max hi.1 (max hi.2.1 hi.2.2) ≤ a := (max_le_max hHh.1 (max_le_max hHh.2.1 hHh.2.2)).trans h2
  refine ⟨boxTest lo hi ρ, boxTest_isTest lo hi hρ, (boxTest_support hρ).trans (hgrow _ (by positivity) (by linarith)), ?_⟩
  have hsmall : Tendsto (fun k => 1 / (S.R k : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hRt)
  filter_upwards [hRt.eventually_ge_atTop 1, hsmall.eventually_le_const hρ] with k hR hRρ
  have hR0 : (0 : ℝ) < S.R k := by exact_mod_cast hR
  have hR3 : (0 : ℝ) < (S.R k : ℝ) ^ 3 := by positivity
  set f := boxTest lo hi ρ with hf
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => ⟨mul_nonneg (trans1_nonneg _ _ _ _) (mul_nonneg (trans1_nonneg _ _ _ _) (trans1_nonneg _ _ _ _)),
    mul_le_one₀ (trans1_le_one _ _ _ _) (mul_nonneg (trans1_nonneg _ _ _ _) (trans1_nonneg _ _ _ _)) (mul_le_one₀ (trans1_le_one _ _ _ _) (trans1_nonneg _ _ _ _) (trans1_le_one _ _ _ _))⟩
  have hhalf : ∀ n : ℤ, ((n : ℝ) - 1 / 2) / S.R k = n / S.R k - 1 / S.R k / 2 ∧ ((n : ℝ) + 1 / 2) / S.R k = n / S.R k + 1 / S.R k / 2 := fun n => by
    constructor <;> field_simp
  -- the test is one on the cells that meet the box
  have hone : ∀ i : Site, cellv (S.R k) i lo hi ≠ 0 → f (pos (S.R k) i) = 1 := by
    intro i hi'
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := cellv_ne hi'
    rw [(hhalf _).2] at a1 a3 a5
    rw [(hhalf _).1] at a2 a4 a6
    change trans1 lo.1 hi.1 ρ ((i.1 : ℝ) / S.R k) * (trans1 lo.2.1 hi.2.1 ρ ((i.2.1 : ℝ) / S.R k) * trans1 lo.2.2 hi.2.2 ρ ((i.2.2 : ℝ) / S.R k)) = 1
    rw [trans1_one hρ (by linarith) (by linarith), trans1_one hρ (by linarith) (by linarith), trans1_one hρ (by linarith) (by linarith)]
    norm_num
  -- the cells at the support of the test lie in the larger box
  have hfull : ∀ i : Site, f (pos (S.R k) i) ≠ 0 → (S.R k : ℝ) ^ 3 * cellv (S.R k) i Lo Hi = 1 := by
    intro i hi'
    obtain ⟨⟨a1, a3, a5⟩, a2, a4, a6⟩ := boxTest_ne hρ hi'
    simp only [growLo, growHi, pos] at a1 a2 a3 a4 a5 a6
    unfold cellv
    rw [ovl_full, ovl_full, ovl_full]
    · field_simp
    all_goals first | rw [(hhalf _).1] | rw [(hhalf _).2]
    all_goals simp only [hLo, hHi, growLo, growHi]; linarith
  have hcube : ∀ i : Site, i ∉ cube (a * S.R k) → f ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0 := by
    intro i hi'
    by_contra hne
    refine hi' ?_
    obtain ⟨⟨a1, a3, a5⟩, a2, a4, a6⟩ := boxTest_ne hρ hne
    simp only [growLo, growHi] at a1 a2 a3 a4 a5 a6
    have hr := range_iff h1 h2
    simp only [hLo, hHi, growLo, growHi] at hr
    have key : ∀ n : ℤ, -(a : ℝ) ≤ (n : ℝ) / S.R k → (n : ℝ) / S.R k ≤ a → -((a * S.R k : ℕ) : ℤ) ≤ n ∧ n ≤ ((a * S.R k : ℕ) : ℤ) := by
      intro n k1 k2
      rw [le_div_iff₀ hR0] at k1
      rw [div_le_iff₀ hR0] at k2
      constructor
      · have : (-((a * S.R k : ℕ) : ℤ) : ℝ) ≤ n := by push_cast; linarith
        exact_mod_cast this
      · have : (n : ℝ) ≤ (((a * S.R k : ℕ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    rw [ReadingsAux.mem_cube]
    exact ⟨key _ (by linarith [hr.1.1]) (by linarith [hr.1.2]), key _ (by linarith [hr.2.1.1]) (by linarith [hr.2.1.2]), key _ (by linarith [hr.2.2.1]) (by linarith [hr.2.2.2])⟩
  have hfield : ∀ σ, S.field k f σ = ∑ i ∈ cube (a * S.R k), (S.fieldScale k)⁻¹ * f (pos (S.R k) i) * spin (σ i) := fun σ => by
    rw [PairTorus.field_eq_sum k f _ hcube σ]
    exact Finset.sum_coe_sort (cube (a * S.R k)) fun i => (S.fieldScale k)⁻¹ * f (pos (S.R k) i) * spin (σ i)
  let c : Site → ℝ := fun i => f (pos (S.R k) i) - (S.R k : ℝ) ^ 3 * cellv (S.R k) i lo hi
  have hdiff : ∀ σ, (stepIntegral S k lo hi σ - S.field k f σ) ^ 2 = (∑ i ∈ cube (a * S.R k), (S.fieldScale k)⁻¹ * c i * spin (σ i)) ^ 2 := fun σ => by
    rw [step_as_sum hR h1' h2', hfield, ← neg_sq, neg_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring
  simp only [hdiff]
  refine (scaled_variance hR _ c fun i _ => ⟨?_, ?_⟩).trans ?_
  · by_cases h : cellv (S.R k) i lo hi = 0
    · simp only [c, h, mul_zero, sub_zero]; exact (hf01 _).1
    · simp only [c, hone i h]; linarith [share_le hR i lo hi]
  · have := mul_nonneg hR3.le (cellv_nonneg (S.R k) i lo hi)
    simp only [c]; linarith [(hf01 (pos (S.R k) i)).2]
  · have h3 : ∑ i ∈ cube (a * S.R k), c i ≤ ∑ i ∈ cube (a * S.R k), ((S.R k : ℝ) ^ 3 * cellv (S.R k) i Lo Hi - (S.R k : ℝ) ^ 3 * cellv (S.R k) i lo hi) := by
      refine Finset.sum_le_sum fun i _ => sub_le_sub_right ?_ _
      by_cases h : f (pos (S.R k) i) = 0
      · rw [h]; exact mul_nonneg hR3.le (cellv_nonneg _ _ _ _)
      · rw [hfull i h]; exact (hf01 _).2
    refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hR3.le)).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_cells' hR hlh h1' h2', sum_cells' hR (hLl.trans (hlh.trans hHh)) h1 h2, ← mul_sub,
      inv_mul_cancel_left₀ hR3.ne']
    exact hvol

end fields

end IsingCompleteness.Emb
