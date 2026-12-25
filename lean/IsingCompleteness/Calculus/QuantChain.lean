-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import IsingCompleteness.Calculus.QuantDisjoint

/-!
# Smooth approximation of the vectors of a chain

`Chain L δ δ' Γ K W` is the list of the properties of localized states that the calculus uses: `W j q` are the vectors of size `q` on the `j`-th of a chain of growing regions. Averages over small motions and differences stay
in the chain, the size may be replaced by the norm if this is not much smaller, and small motions change the vectors by little.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔾 : LocGroup E V} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The properties of localized states at the scale `L` that the calculus uses. `δ'` is the exponent of the growth in the bound for small motions: `δ' = δ` in a ball of radius `L ^ (1 + δ)`, and `δ' = 0` in a ball
whose radius is a multiple of `L`. -/
structure Chain [MeasureSpace E] (L δ δ' : ℝ) (Γ : LocRep 𝔾 L⁻¹ X) (K : ℕ → ℝ) (W : ℕ → ℝ → Set X) : Prop where
  norm_le : ∀ j q v, v ∈ W j q → ‖v‖ ≤ q
  /-- averages over motions of size at most `L ^ (2 δ)` -/
  avg : ∀ j q v, v ∈ W j q → ∀ (t : ℝ) (g : E → ℝ), 0 ≤ t → t ≤ L ^ (2 * δ) → Integrable g → (∀ ζ, 1 < ‖ζ‖ → g ζ = 0) →
    (∫ ζ, g ζ • Γ.R ((L⁻¹ * t) • ζ) v) ∈ W (j + 1) (K j * (∫ ζ, |g ζ|) * q)
  sub : ∀ j q v w, v ∈ W j q → w ∈ W j q → v - w ∈ W (j + 1) (K j * q)
  /-- the size may be replaced by a bound for the norm -/
  small : ∀ j q q' v, v ∈ W j q → ‖v‖ ≤ q' → L⁻¹ * q ≤ q' → v ∈ W (j + 1) (K j * q')
  move : ∀ j q v, v ∈ W j q → ∀ ξ : E, ‖ξ‖ ≤ 1 → ‖Γ.R (L⁻¹ • ξ) v - v‖ ≤ K j * (‖ξ‖ * L ^ δ' + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ)) * q

/-- Powers of numbers that are at least one. -/
theorem rpow_mono {L a b : ℝ} (hL : 1 ≤ L) (h : a ≤ b) : L ^ a ≤ L ^ b := Real.rpow_le_rpow_of_exponent_le hL h

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]

/-- A smooth probability density on the unit ball. -/
structure IsBump (υ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ υ
  supp : ∀ ζ, 1 ≤ ‖ζ‖ → υ ζ = 0
  nonneg : ∀ ζ, 0 ≤ υ ζ
  one : ∫ ζ, υ ζ = 1

theorem exists_bump (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E] : ∃ υ : E → ℝ, IsBump υ := by
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, fun ζ hζ => ?_, φ.nonneg_normed, φ.integral_normed⟩
  have : ζ ∉ Function.support (φ.normed volume) := by
    rw [φ.support_normed_eq, mem_ball_zero_iff]
    exact not_lt.2 hζ
  exact Function.notMem_support.1 this

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem IsBump.integrable {υ : E → ℝ} (h : IsBump υ) : Integrable υ := by
  by_contra hc
  have := h.one
  rw [integral_undef hc] at this
  exact zero_ne_one this

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem IsBump.abs {υ : E → ℝ} (h : IsBump υ) : ∫ ζ, |υ ζ| = 1 := by
  rw [← h.one]; exact integral_congr_ae (Eventually.of_forall fun ζ => abs_of_nonneg (h.nonneg ζ))

/-- One step of the approximation. -/
theorem Chain.step [CompleteSpace X] {L δ δ' : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hδ' : δ' ≤ δ) {Γ : LocRep 𝔾 L⁻¹ X} {K : ℕ → ℝ} (hK : ∀ j, 1 ≤ K j) {W : ℕ → ℝ → Set X}
    (hW : Chain L δ δ' Γ K W) {υ : E → ℝ} (hυ : IsBump υ) {j : ℕ} {q : ℝ} {v : X} (hv : v ∈ W j q) :
    v - Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) v ∈ W (j + 3) (K (j + 2) * (3 * K j + K (j + 1) * K j) * L ^ (-(5 * δ)) * q) := by
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans (hW.norm_le j q v hv)
  have hLi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hKj : 0 < K j := by linarith [hK j]
  have hKj1 : 0 < K (j + 1) := by linarith [hK (j + 1)]
  set t : ℝ := L ^ (-(6 * δ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hL0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h1 : Γ.avg υ (L⁻¹ * t) v ∈ W (j + 1) (K j * q) := by
    have := hW.avg j q v hv t υ ht0.le (ht1.trans (Real.one_le_rpow hL (by linarith))) hυ.integrable fun ζ hζ => hυ.supp ζ hζ.le
    rwa [hυ.abs, mul_one] at this
  have h2 : v ∈ W (j + 1) (K j * q) := hW.small j q q v hv (hW.norm_le j q v hv) (mul_le_of_le_one_left hq hLi)
  have h3 := hW.sub _ _ _ _ h2 h1
  have h4 : ‖v - Γ.avg υ (L⁻¹ * t) v‖ ≤ 3 * K j * L ^ (-(5 * δ)) * q := by
    have e1 : v - Γ.avg υ (L⁻¹ * t) v = ∫ ζ, υ ζ • (v - Γ.R ((L⁻¹ * t) • ζ) v) := by
      have e2 : ∫ ζ, υ ζ • v = v := by rw [integral_smul_const, hυ.one, one_smul]
      simp only [smul_sub]
      rw [integral_sub (hυ.integrable.smul_const v) (Γ.integrable_avg hυ.smooth.continuous hυ.supp _ v), e2]
      rfl
    rw [e1]
    have e3 : ∫ ζ, υ ζ * (3 * K j * L ^ (-(5 * δ)) * q) = 3 * K j * L ^ (-(5 * δ)) * q := by rw [integral_mul_const, hυ.one, one_mul]
    rw [← e3]
    refine norm_integral_le_of_norm_le (hυ.integrable.mul_const _) (Eventually.of_forall fun ζ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hυ.nonneg ζ)]
    by_cases hζ : 1 ≤ ‖ζ‖
    · rw [hυ.supp ζ hζ]; simp
    refine mul_le_mul_of_nonneg_left ?_ (hυ.nonneg ζ)
    have hζ1 : ‖t • ζ‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_right ht0.le (not_le.1 hζ).le
    have hm := hW.move j q v hv (t • ζ) (hζ1.trans ht1)
    rw [smul_smul] at hm
    rw [norm_sub_rev]
    refine hm.trans ?_
    have a1 : ‖t • ζ‖ * L ^ δ' ≤ L ^ (-(5 * δ)) := by
      calc ‖t • ζ‖ * L ^ δ' ≤ t * L ^ δ := mul_le_mul hζ1 (rpow_mono hL hδ') (by positivity) ht0.le
        _ = L ^ (-(5 * δ)) := by rw [ht, ← Real.rpow_add hL0]; congr 1; ring
    have a2 : ‖t • ζ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) ≤ L ^ (-(5 * δ)) := by
      calc ‖t • ζ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) ≤ t ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) := by gcongr
        _ = L ^ (-(6 * δ) * (1 / 2) + -(1 / 10)) := by rw [ht, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
        _ ≤ L ^ (-(5 * δ)) := rpow_mono hL (by linarith)
    have a3 : L ^ (-2 : ℝ) ≤ L ^ (-(5 * δ)) := rpow_mono hL (by linarith)
    calc K j * (‖t • ζ‖ * L ^ δ' + ‖t • ζ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ)) * q ≤ K j * (L ^ (-(5 * δ)) + L ^ (-(5 * δ)) + L ^ (-(5 * δ))) * q := by gcongr
      _ = _ := by ring
  have h5 : 0 < L ^ (-(5 * δ)) := Real.rpow_pos_of_pos hL0 _
  have h6 : L⁻¹ ≤ L ^ (-(5 * δ)) := by
    rw [← Real.rpow_neg_one]; exact rpow_mono hL (by linarith)
  have h7 := hW.small _ _ ((3 * K j + K (j + 1) * K j) * L ^ (-(5 * δ)) * q) _ h3 (h4.trans (by
    gcongr
    exact le_add_of_nonneg_right (by positivity))) (by
      calc L⁻¹ * (K (j + 1) * (K j * q)) ≤ L ^ (-(5 * δ)) * (K (j + 1) * (K j * q)) := by gcongr
        _ = (0 + K (j + 1) * K j) * L ^ (-(5 * δ)) * q := by ring
        _ ≤ (3 * K j + K (j + 1) * K j) * L ^ (-(5 * δ)) * q := by gcongr; positivity)
  convert h7 using 2
  ring

theorem LocRep.avg_add {h : ℝ} (Γ : LocRep 𝔾 h X) {υ : E → ℝ} (hυ : IsBump υ) (s : ℝ) (v w : X) : Γ.avg υ s (v + w) = Γ.avg υ s v + Γ.avg υ s w := by
  rw [LocRep.avg, LocRep.avg, LocRep.avg, ← integral_add (Γ.integrable_avg hυ.smooth.continuous hυ.supp s v) (Γ.integrable_avg hυ.smooth.continuous hυ.supp s w)]
  simp only [map_add, smul_add]

/-- **Smooth approximation.** A vector of the chain is an average of motions of size `L ^ (-6 δ)`, up to an error of any order. -/
theorem Chain.exists_avg (𝔾 : LocGroup E V) (K : ℕ → ℝ) (hK : ∀ j, 1 ≤ K j) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) {υ : E → ℝ} (hυ : IsBump υ) (N : ℝ) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L δ' : ℝ), 1 ≤ L → δ' ≤ δ → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 L⁻¹ X) (W : ℕ → ℝ → Set X),
      Chain L δ δ' Γ K W → ∀ (q : ℝ) (v : X), v ∈ W j q → ∃ v' : X, ‖v'‖ ≤ C * q ∧ ‖v - Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) v'‖ ≤ C * L ^ (-N) * q ∧
        ∀ ξ : E, ‖ξ‖ ≤ 1 → ‖Γ.R (L⁻¹ • ξ) v' - v'‖ ≤ C * (‖ξ‖ * L ^ δ' + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ)) * q := by
  have key : ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (L δ' : ℝ), 1 ≤ L → δ' ≤ δ → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 L⁻¹ X) (W : ℕ → ℝ → Set X),
      Chain L δ δ' Γ K W → ∀ (q : ℝ) (v : X), v ∈ W j q →
        (fun w => w - Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) w)^[k] v ∈ W (j + 3 * k) (C * L ^ (-(5 * δ * k)) * q) := by
    intro k
    induction k with
    | zero => exact ⟨1, le_rfl, fun L δ' _ _ X _ _ _ Γ W _ q v hv => by simpa using hv⟩
    | succ k ih =>
      obtain ⟨C, hC, h⟩ := ih
      have hD : 1 ≤ K (j + 3 * k + 2) * (3 * K (j + 3 * k) + K (j + 3 * k + 1) * K (j + 3 * k)) := by
        have a1 := hK (j + 3 * k); have a2 := hK (j + 3 * k + 1); have a3 := hK (j + 3 * k + 2)
        have : 1 ≤ 3 * K (j + 3 * k) + K (j + 3 * k + 1) * K (j + 3 * k) := by nlinarith
        nlinarith
      refine ⟨K (j + 3 * k + 2) * (3 * K (j + 3 * k) + K (j + 3 * k + 1) * K (j + 3 * k)) * C, one_le_mul_of_one_le_of_one_le hD hC, fun L δ' hL hδ' X _ _ _ Γ W hW q v hv => ?_⟩
      rw [Function.iterate_succ_apply']
      have h1 := hW.step hL hδ hδ1 hδ' hK hυ (h L δ' hL hδ' X Γ W hW q v hv)
      have hL0 : 0 < L := by linarith
      convert h1 using 2
      rw [show (-(5 * δ * ((k + 1 : ℕ) : ℝ))) = -(5 * δ) + -(5 * δ * k) by push_cast; ring, Real.rpow_add hL0]
      ring
  choose C hC hkey using key
  set n : ℕ := ⌈N / (5 * δ)⌉₊ with hn
  have hK0 : ∀ k, 0 ≤ K k := fun k => by linarith [hK k]
  have hC0 : ∀ k, 0 ≤ C k := fun k => by linarith [hC k]
  refine ⟨C n + ∑ k ∈ Finset.range n, K (j + 3 * k) * C k, le_add_of_le_of_nonneg (hC n) (Finset.sum_nonneg fun k _ => mul_nonneg (hK0 _) (hC0 _)),
    fun L δ' hL hδ' X _ _ _ Γ W hW q v hv => ?_⟩
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans (hW.norm_le j q v hv)
  set T : X → X := fun w => w - Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) w with hT
  have hmem : ∀ k, T^[k] v ∈ W (j + 3 * k) (C k * L ^ (-(5 * δ * k)) * q) := fun k => hkey k L δ' hL hδ' X Γ W hW q v hv
  have hpow : ∀ k : ℕ, L ^ (-(5 * δ * k)) ≤ 1 := fun k => Real.rpow_le_one_of_one_le_of_nonpos hL (by
    have : 0 ≤ 5 * δ * (k : ℝ) := by positivity
    linarith)
  have hsum : ∀ m, v - T^[m] v = Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) (∑ k ∈ Finset.range m, T^[k] v) := fun m => by
    induction m with
    | zero => simp [LocRep.avg]
    | succ m ih =>
      rw [Finset.sum_range_succ, Γ.avg_add hυ, ← ih, Function.iterate_succ_apply']
      change v - (T^[m] v - Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) (T^[m] v)) = _
      abel
  refine ⟨∑ k ∈ Finset.range n, T^[k] v, ?_, ?_, fun ξ hξ => ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range n, ‖T^[k] v‖ ≤ ∑ k ∈ Finset.range n, K (j + 3 * k) * C k * q := by
          refine Finset.sum_le_sum fun k _ => (hW.norm_le _ _ _ (hmem k)).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ hq
          calc C k * L ^ (-(5 * δ * k)) ≤ C k * 1 := mul_le_mul_of_nonneg_left (hpow k) (hC0 k)
            _ ≤ K (j + 3 * k) * C k := by rw [mul_one]; exact le_mul_of_one_le_left (hC0 k) (hK _)
      _ = (∑ k ∈ Finset.range n, K (j + 3 * k) * C k) * q := by rw [Finset.sum_mul]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (hC0 n)
  · rw [← hsum, sub_sub_cancel]
    refine (hW.norm_le _ _ _ (hmem n)).trans ?_
    have e1 : L ^ (-(5 * δ * n)) ≤ L ^ (-N) := rpow_mono hL (by
      have : N / (5 * δ) ≤ n := Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)] at this
      linarith)
    have e2 : C n ≤ C n + ∑ k ∈ Finset.range n, K (j + 3 * k) * C k := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => mul_nonneg (hK0 _) (hC0 _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul e2 e1 (by positivity) ((hC0 n).trans e2)) hq
  · set b := ‖ξ‖ * L ^ δ' + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ) with hb
    have hb0 : 0 ≤ b := by positivity
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range n, ‖Γ.R (L⁻¹ • ξ) (T^[k] v) - T^[k] v‖ ≤ ∑ k ∈ Finset.range n, K (j + 3 * k) * C k * (b * q) := by
          refine Finset.sum_le_sum fun k _ => (hW.move _ _ _ (hmem k) ξ hξ).trans ?_
          calc K (j + 3 * k) * b * (C k * L ^ (-(5 * δ * k)) * q) ≤ K (j + 3 * k) * b * (C k * 1 * q) := by
                have := hK0 (j + 3 * k); have := hC0 k; have := hpow k
                gcongr
            _ = _ := by ring
      _ = (∑ k ∈ Finset.range n, K (j + 3 * k) * C k) * (b * q) := by rw [Finset.sum_mul]
      _ ≤ (C n + ∑ k ∈ Finset.range n, K (j + 3 * k) * C k) * (b * q) := by gcongr; exact le_add_of_nonneg_left (hC0 n)
      _ = _ := by ring

end

end IsingCompleteness.Quant
