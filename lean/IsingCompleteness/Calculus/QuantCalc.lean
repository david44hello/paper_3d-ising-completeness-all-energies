-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantChain

/-!
# Products of quantized functions, disjoint supports, vanishing and covariance

All statements are for a vector of size `q` in a chain, with constants that depend on the constants of the chain and on the bounds for the moments of the symbols only.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

section
variable {E V B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- A smooth map whose derivative vanishes at the origin is quadratic. -/
theorem Germ.quadratic {Φ : B → E} (h : Germ Φ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : B) r, ‖Φ x‖ ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨⟨r, hr, hs⟩, h0, hd⟩ := h
  obtain ⟨C, hC, c, hc, h1⟩ := rescale_quadratic hr hs h0 hd.fderiv 0
  refine ⟨C * 2 ^ 2, by positivity, c / 2, by positivity, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [h0]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hσ : 2 * ‖x‖ ≤ c := by rw [mem_ball_zero_iff] at hx; linarith
  have h2 := (h1 1 (2 * ‖x‖) one_pos (by positivity) hσ).norm_le (x := (2 * ‖x‖)⁻¹ • x) (by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    field_simp
    norm_num)
  rw [smul_inv_smul₀ (by positivity), inv_one, one_smul, div_one] at h2
  exact h2.trans (le_of_eq (by ring))

end

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔾 : LocGroup E V} {h : ℝ}

namespace Dat

theorem opn_sub (Γ : LocRep 𝔾 h X) {n : ℕ} (σ : Fin n → Dat V (Bd X)) (x y : X) : opn Γ σ (x - y) = opn Γ σ x - opn Γ σ y := by
  induction n with
  | zero => rfl
  | succ n ih => change (σ 0).op Γ _ = (σ 0).op Γ _ - (σ 0).op Γ _; rw [ih, map_sub]

theorem norm_opn_le (Γ : LocRep 𝔾 h X) {n : ℕ} (σ : Fin n → Dat V (Bd X)) (x : X) : ‖opn Γ σ x‖ ≤ (∏ i, (σ i).momN 0) * ‖x‖ := by
  induction n with
  | zero => simp [opn]
  | succ n ih =>
    rw [Fin.prod_univ_succ, mul_assoc]
    refine (((σ 0).op Γ).le_opNorm _).trans ?_
    exact mul_le_mul ((σ 0).norm_op_le Γ) (ih _) (norm_nonneg _) (momN_nonneg _ _)

end Dat

end

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The bounds for the moments of the density of a symbol at the scale `L`. -/
def MomLE {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] (H : ℕ → ℝ) (d δ L A : ℝ) (σ : Dat V M) : Prop := ∀ n : ℕ, σ.momN n ≤ H n * A * L ^ (δ * (n + d))

end

end IsingCompleteness.Quant
