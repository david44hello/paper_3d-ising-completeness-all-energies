-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Thickening
public import IsingCompleteness.HaagRuelle.Cov

/-!
# Letters and smeared strings

A letter is a block of fields with an amplitude that depends on the time `t`. `Good a K` says that the amplitude is localized on `t K`,
where `K` is a compact set of space-time velocities: outside of a neighbourhood of `t K` it decreases faster than any power of
`1 + |t| + |x|`. The string `Str T t L w` is the iterated integral of the product of the translated blocks against the amplitudes.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter Topology

instance haarR2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

instance haarV3 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure

/-! ### Amplitudes -/

/-- The point `x` is not in `t K_δ`, where `K_δ` is the `δ`-neighbourhood of `K`. -/
def Far (K : Set Vec3) (δ t : ℝ) (x : Vec3) : Prop := ¬ ∃ w ∈ Metric.cthickening δ K, x = t • w

/-- The amplitude `a` is localized on `t K`. -/
structure Good (a : ℝ → Vec3 → ℂ) (K : Set Vec3) : Prop where
  cpt : IsCompact K
  cont : ∀ t, Continuous (a t)
  growth : ∃ (C : ℝ) (n : ℕ), ∀ t x, ‖a t x‖ ≤ C * (1 + |t|) ^ n
  decay : ∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ t x, Far K δ t x → ‖a t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N

/-- Far from `t K` the amplitude is small. -/
lemma Good.far {a : ℝ → Vec3 → ℂ} {K : Set Vec3} (h : Good a K) {δ : ℝ} (hδ : 0 < δ) (N₁ N₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, Far K δ t x → ‖a t x‖ ≤ C / (1 + |t|) ^ N₁ * ((1 + ‖x‖) ^ N₂)⁻¹ := by
  obtain ⟨C, hC⟩ := h.decay δ (N₁ + N₂) hδ
  refine ⟨|C|, abs_nonneg _, fun t x hx => (hC t x hx).trans ?_⟩
  rw [← div_eq_mul_inv, div_div]
  refine div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity) ?_
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) N₁)
    (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) N₂) (by positivity) (by positivity)

/-! ### Strings -/

/-- The integrable weight. -/
noncomputable def wt (x : Vec3) : ℝ := ((1 + ‖x‖) ^ 4)⁻¹

lemma integrable_wt : Integrable wt := by
  have hfin : ((Module.finrank ℝ Vec3 : ℕ) : ℝ) < 4 := by
    have : Module.finrank ℝ Vec3 = 3 := by simp [Module.finrank_prod]
    rw [this]; norm_num
  refine (integrable_one_add_norm (μ := MeasureTheory.volume) hfin).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  change (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹
  rw [Real.rpow_neg h0]
  norm_cast

section Strings

/-! ### Adjoints -/

lemma integral_inner_left' {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {ρ : Measure X} {f : X → H} (hf : Integrable f ρ) (z : H) :
    ⟪∫ x, f x ∂ρ, z⟫_ℂ = ∫ x, ⟪f x, z⟫_ℂ ∂ρ := by
  rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj]
  simp only [inner_conj_symm]

end Strings

end IsingCompleteness.HR
