-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import IsingCompleteness.Proofs.PT.Gks

@[expose] public section

namespace IsingCompleteness.PairTorus
open scoped BigOperators InnerProductSpace Matrix SchwartzMap
open MeasureTheory Filter

/-! ### Equicontinuity of local functionals in the bulk -/

section bump

/-- A nonnegative test that is at least one on a box at positive times. -/
lemma exists_test (r t₀ t₁ : ℝ) (hr : 0 ≤ r) (ht : 0 < t₀) : ∃ g : Vec3 → ℝ, IsPosTest g ∧ (∀ y, 0 ≤ g y) ∧
    ∀ y : Vec3, |y.1| ≤ r → |y.2.1| ≤ r → t₀ ≤ y.2.2 → y.2.2 ≤ t₁ → 1 ≤ g y := by
  let β : ContDiffBump (0 : ℝ) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  set L : ℝ := |t₁| + 1 with hL
  have hL0 : 0 < L := by positivity
  let γ : ContDiffBump (t₀ / 2 + L) := ⟨L, L + t₀ / 4, hL0, by linarith⟩
  let g : Vec3 → ℝ := fun y => β y.1 * β y.2.1 * γ y.2.2
  have hsupp : tsupport g ⊆ Metric.closedBall (0 : ℝ) (r + 2) ×ˢ Metric.closedBall (0 : ℝ) (r + 2) ×ˢ Metric.closedBall (t₀ / 2 + L) (L + t₀ / 4) := by
    refine closure_minimal (fun y hy => ?_) (Metric.isClosed_closedBall.prod (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall))
    have hy' : β y.1 * β y.2.1 * γ y.2.2 ≠ 0 := hy
    have h1 : β y.1 ≠ 0 := fun h => hy' (by rw [h]; ring)
    have h2 : β y.2.1 ≠ 0 := fun h => hy' (by rw [h]; ring)
    have h3 : γ y.2.2 ≠ 0 := fun h => hy' (by rw [h]; ring)
    have s1 : y.1 ∈ Function.support β := h1
    have s2 : y.2.1 ∈ Function.support β := h2
    have s3 : y.2.2 ∈ Function.support γ := h3
    rw [β.support_eq] at s1 s2
    rw [γ.support_eq] at s3
    exact ⟨Metric.ball_subset_closedBall s1, Metric.ball_subset_closedBall s2, Metric.ball_subset_closedBall s3⟩
  refine ⟨g, ⟨⟨?_, ?_⟩, ?_⟩, fun y => ?_, fun y h1 h2 h3 h4 => ?_⟩
  · exact ((β.contDiff.comp contDiff_fst).mul (β.contDiff.comp (contDiff_fst.comp contDiff_snd))).mul (γ.contDiff.comp (contDiff_snd.comp contDiff_snd))
  · exact ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    have h := (hsupp hy).2.2
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h
    change 0 < y.2.2
    linarith [h.1]
  · exact mul_nonneg (mul_nonneg β.nonneg β.nonneg) γ.nonneg
  · have e1 : β y.1 = 1 := β.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; change _ ≤ r + 1; linarith)
    have e2 : β y.2.1 = 1 := β.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; change _ ≤ r + 1; linarith)
    have e3 : γ y.2.2 = 1 := γ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; change -L ≤ _ ∧ _ ≤ L
      have := le_abs_self t₁
      constructor <;> linarith)
    simp only [g, e1, e2, e3]; norm_num

end bump

section equi
variable {S : ScalingSequence}

/-- The field as a finite sum. -/
lemma field_eq_sum (k : ℕ) (h : Vec3 → ℝ) (Λ : Finset Site)
    (hΛ : ∀ i : Site, i ∉ Λ → h ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0) (σ : Spins) :
    S.field k h σ = ∑ i : Λ, (S.fieldScale k)⁻¹ * h ((i.1.1 : ℝ) / S.R k, (i.1.2.1 : ℝ) / S.R k, (i.1.2.2 : ℝ) / S.R k) * spin (σ i.1) := by
  unfold ScalingSequence.field
  rw [finsum_eq_sum_of_support_subset (s := Λ)]
  · rw [Finset.mul_sum, ← Finset.sum_coe_sort Λ]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i hi
    by_contra hn
    exact hi (by simp only; rw [hΛ i hn, zero_mul])

/-- The sites next to the support of a test. -/
lemma exists_sites (k : ℕ) (hR : 0 < S.R k) (g : Vec3 → ℝ) (hg : HasCompactSupport g) :
    ∃ Λ : Finset Site, ∀ i : Site, i ∉ Λ → g ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0 := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.exists_norm_le
  have hR' : (0 : ℝ) < S.R k := by exact_mod_cast hR
  refine ⟨cube ⌈|r| * S.R k⌉₊, fun i hi => ?_⟩
  by_contra hne
  refine hi ?_
  have h1 := (hr _ (subset_tsupport _ hne)).trans (le_abs_self r)
  have h2 : ∀ u : ℤ, |(u : ℝ) / S.R k| ≤ |r| → -((⌈|r| * S.R k⌉₊ : ℕ) : ℤ) ≤ u ∧ u ≤ (⌈|r| * S.R k⌉₊ : ℕ) := by
    intro u hu
    rw [abs_div, abs_of_pos hR', div_le_iff₀ hR'] at hu
    have h3 : |(u : ℝ)| ≤ (⌈|r| * S.R k⌉₊ : ℕ) := hu.trans (Nat.le_ceil _)
    have h4 : |u| ≤ ((⌈|r| * S.R k⌉₊ : ℕ) : ℤ) := by exact_mod_cast h3
    exact abs_le.1 h4
  rw [mem_cube]
  refine ⟨h2 _ ?_, h2 _ ?_, h2 _ ?_⟩
  · rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans h1
  · rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans ((norm_snd_le _).trans h1)
  · rw [← Real.norm_eq_abs]; exact (norm_snd_le _).trans ((norm_snd_le _).trans h1)

end equi

end IsingCompleteness.PairTorus
