-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.BasicPos
public import IsingCompleteness.Defs.Challenge

/-!
# The rows form a stationary reversible Markov chain with a positive transfer operator
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

section
variable (S : ScalingSequence) {ι : Type} [Fintype ι] (k : ℕ)

theorem EB_isSelfAdjoint (B : Set (ι × Plane)) : IsSelfAdjoint (S.EB k B) := cE_selfAdjoint (copyAlg_le _)

theorem norm_EB_le (B : Set (ι × Plane)) : ‖S.EB k B‖ ≤ 1 := cE_norm (copyAlg_le _)

theorem EB_comp_of_subset (A B : Set (ι × Plane)) (h : A ⊆ B) : (S.EB k A).comp (S.EB k B) = S.EB k A ∧ (S.EB k B).comp (S.EB k A) = S.EB k A := by
  have h1 : copyAlg (onRow (S.R k) A) ≤ copyAlg (onRow (S.R k) B) := copyAlg_mono fun z hz => ⟨hz.1, h hz.2⟩
  exact ⟨ContinuousLinearMap.ext fun f => (cE_comp h1 (copyAlg_le _) f).1, ContinuousLinearMap.ext fun f => (cE_comp h1 (copyAlg_le _) f).2⟩

theorem EB_one (B : Set (ι × Plane)) : S.EB k B (S.oneN ι k) = S.oneN ι k := by
  rw [oneN_eq_pv]
  exact (cE_eq_iff (copyAlg_le _) _).2 (pv_mem _ (by simp) _)

/-- `E_∅` is the projection to the constants. -/
theorem EB_empty (f : S.L2 ι k) : S.EB k (∅ : Set (ι × Plane)) f = ⟪S.oneN ι k, f⟫_ℂ • S.oneN ι k := by
  refine cE_unique (copyAlg_le _) (Submodule.smul_mem _ _ (by rw [oneN_eq_pv]; exact pv_mem _ (by simp) _)) fun w hw => ?_
  refine pats_induction (S.lawN ι k) (p := fun w => ⟪f - ⟪S.oneN ι k, f⟫_ℂ • S.oneN ι k, w⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (inner_zero_right _) (fun u v hu hv => by rw [inner_add_right, hu, hv, add_zero])
    (fun c u hu => by rw [inner_smul_right, hu, mul_zero]) (fun F hF η => ?_) hw
  have hF' : F = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    exact (hF (Finset.mem_coe.2 hz)).2
  subst hF'
  rw [← oneN_eq_pv_eta, inner_sub_left, inner_smul_left, inner_oneN_oneN, mul_one, inner_conj_symm, sub_self]

/-- Vectors of the range of `E_B` are the functions of the spins of `B`. -/
theorem EB_eq_self_iff (B : Set (ι × Plane)) (f : S.L2 ι k) :
    S.EB k B f = f ↔ ∃ g : (ι → Spins) → ℂ, Measurable[copyAlg (onRow (S.R k) B)] g ∧ f =ᵐ[S.lawN ι k] g := by
  refine (cE_eq_iff (copyAlg_le _) f).trans (mem_lpMeas_iff_aestronglyMeasurable.trans ?_)
  exact ⟨fun ⟨g, hg, h⟩ => ⟨g, hg.measurable, h⟩, fun ⟨g, hg, h⟩ => ⟨g, hg.stronglyMeasurable, h⟩⟩

/-- What the chain of rows of the copies `ι` satisfies at the scale `k`. -/
structure RowFacts (ι : Type) [Fintype ι] (k : ℕ) : Prop where
  R_pos : 0 < S.R k
  shift : ∀ s : ι → ℕ, MeasurePreserving (shiftTime s) (S.lawN ι k) (S.lawN ι k)
  move : ∀ b : ι → ℤ × ℤ, MeasurePreserving (shiftSpace b) (S.lawN ι k) (S.lawN ι k)
  heat_zero : S.heatN k (fun _ : ι => 0) = S.EB k Set.univ
  heat_add : ∀ s t : ι → ℕ, (S.heatN k s).comp (S.heatN k t) = S.heatN k (s + t)
  heat_pos : ∀ s : ι → ℕ, (S.heatN k s).IsPositive
  heat_norm : ∀ s : ι → ℕ, ‖S.heatN k s‖ ≤ 1
  heat_one : ∀ s : ι → ℕ, S.heatN k s (S.oneN ι k) = S.oneN ι k
  move_heat : ∀ (b : ι → ℤ × ℤ) (s : ι → ℕ), (S.moveN k b).comp (S.heatN k s) = (S.heatN k s).comp (S.moveN k b)
  move_EB : ∀ (b : ι → ℤ × ℤ) (B : Set (ι × Plane)), (S.moveN k b).comp (S.EB k B) =
    (S.EB k {x | (x.1, x.2 - (((b x.1).1 : ℝ) / S.R k, ((b x.1).2 : ℝ) / S.R k)) ∈ B}).comp (S.moveN k b)
  move_add : ∀ b c : ι → ℤ × ℤ, (S.moveN k b).comp (S.moveN k c) = S.moveN k (b + c)

end

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The rows form a stationary reversible Markov chain with a positive transfer operator, for all large scales. -/
theorem row_facts (hIn : LatticeInputs T) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (ι : Type) [Fintype ι], RowFacts S ι k := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := lem_pins_proof T hIn.extremal hIn.exterior (T.m / 2) (half_pos hm) (half_lt_self hm)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (T.R_tendsto.eventually_ge_atTop 1)
  obtain ⟨k₂, hk₂⟩ := Localtrace.rp_poly hIn.cylinder
  refine ⟨max k₀ (max k₁ k₂), fun k hk ι _ => ?_⟩
  have hR : 0 < S.R k := hk₁ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
  have hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C (T.m / 2) := fun d hd => (h k d ((le_max_left _ _).trans hk) hd).1
  have hrp : ∀ F : Spins → ℂ, Localtrace.Loc F → ∀ n : ℕ, 0 ≤ (Localtrace.os (S.μ k) F (Localtrace.tsh n F)).re := fun F hF n => by
    have h1 := hk₂ k ((le_max_right _ _).trans ((le_max_right _ _).trans hk)) hR F hF (Polynomial.X ^ n)
      fun x hx => by rw [Polynomial.eval_pow, Polynomial.eval_X]; exact pow_nonneg hx.1 n
    rwa [Polynomial.support_X_pow, Finset.sum_singleton, Polynomial.coeff_X_pow_self, one_mul] at h1
  have hadd := heatN_add (S := S) (k := k) (ι := ι) (half_pos hm) hR hB
  exact
    { R_pos := hR
      shift := mp_time S k
      move := mp_space S k
      heat_zero := heatN_zero
      heat_add := hadd
      heat_pos := heatN_pos hrp hadd
      heat_norm := heatN_norm
      heat_one := heatN_one
      move_heat := moveN_heat hR
      move_EB := moveN_EB hR
      move_add := moveN_add }

/-- The gap: on the complement of the constants the operator over the times `s i ≥ t R` is at most `e^{-γ t}`, for every `γ < m`. -/
theorem row_gap (hIn : LatticeInputs T) (γ : ℝ) (hγ : 0 < γ) (hγm : γ < T.m) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (ι : Type) [Fintype ι] (s : ι → ℕ) (n : ℕ)
    (f : S.L2 ι k), (∀ i, n ≤ s i) → ⟪S.oneN ι k, f⟫_ℂ = 0 → ‖S.heatN k s f‖ ≤ Real.exp (-(γ * (n / S.R k))) * ‖f‖ := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := lem_pins_proof T hIn.extremal hIn.exterior γ hγ hγm
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (T.R_tendsto.eventually_ge_atTop 1)
  refine ⟨max k₀ k₁, fun k hk ι _ s n f hs h0 => ?_⟩
  exact gap_all hC hγ (hk₁ k ((le_max_right _ _).trans hk)) hd₀ (fun d hd => (h k d ((le_max_left _ _).trans hk) hd).1) s n f hs h0

/-- **Mixing with pinned spins for independent copies**, in the form for conditional expectations. -/
theorem pinsN (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀,
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (d : ℝ) (U V N : Set (ι × Site)), d₀ ≤ d → U.Finite →
      (∃ z : Fin p → ι × Site, ∀ x ∈ U, ∃ j, (z j).1 = x.1 ∧ siteDist x.2 (z j).2 ≤ S.R k) →
      (∀ x ∈ U, ∀ y ∈ V, x.1 = y.1 → d * S.R k ≤ (siteDist x.2 y.2 : ℝ)) →
      ∀ f g : (ι → Spins) → ℝ, Measurable[copyAlg U] f → Measurable[copyAlg V] g → (∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) → (∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) →
        let δ := C * p * Real.exp (-(ν * d))
        let cond := fun h : (ι → Spins) → ℝ => (S.lawN ι k)[h|copyAlg N]
        (cond fun σ => f σ * g σ) ≤ᵐ[S.lawN ι k] (fun σ => Real.exp δ * (cond f σ * cond g σ)) ∧
        (fun σ => Real.exp (-δ) * (cond f σ * cond g σ)) ≤ᵐ[S.lawN ι k] cond fun σ => f σ * g σ := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := lem_pins_proof T hIn.extremal hIn.exterior ν hν hνm
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (T.R_tendsto.eventually_ge_atTop 1)
  refine ⟨C, d₀, max k₀ k₁, hC, hd₀, fun k hk ι _ p d U V N hd hU hcov hdist f g hf hg hf1 hg1 => ?_⟩
  exact pinsN_core (hk₁ k ((le_max_right _ _).trans hk)) hC (hd₀.trans hd) (h k d ((le_max_left _ _).trans hk) hd).1 ι p U V N hU hcov hdist f g
    hf hg hf1 hg1

end

end IsingCompleteness
