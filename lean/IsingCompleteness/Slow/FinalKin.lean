-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinState
public import IsingCompleteness.Slow.FinalKinSlow

/-!
# Step 3 of the last theorem: the kinetic energy in the towers of a slow vector is small
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} {Z : Cut} {c C : ℝ}

/-- **Step 3** (from the virial estimate and the slowness; Lemma 6.14 (iii) of the paper). -/
theorem step_kin_proof (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) {c₀ y : ℝ} (hc₀ : 0 < c₀) (hy : P.Y = 8 * y) :
    ∃ C₀ : ℝ, ∀ C₃ ≥ C₀, ∃ L₀ : ℝ, ∀ L ≥ L₀, StepKin 𝒦 c₀ y (𝒦 P hm) Z C₃ L := by
  obtain ⟨c₅, hc₅, hc₅', hvir⟩ := Kin.virial_all (𝒦 P hm) h
  refine ⟨C + 3, fun C₃ hC₃ => ⟨1, fun L hL hK hhK ε hε => ?_⟩⟩
  obtain ⟨c', C', Lv, hc', hC', hvir⟩ := hvir C₃ hC₃
  obtain ⟨D, Λ, hD, hΛ, hcurve⟩ := Kin.kin_curve (𝒦 P hm) hm h hC₃ (maxF P) hK hhK
  have ha : 0 < P.δ / 4 := by have := P.δ_pos; positivity
  -- the resolution `c₅ ε₀ t`
  obtain ⟨ε₀, hε₀, hε₀1, hε₀2⟩ : ∃ ε₀ > 0, ε₀ < 1 ∧ C' * ε₀ ≤ ε / 8 := by
    refine ⟨min (1 / 2) (ε / (8 * (C' + 1))), lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc _ ≤ C' * (ε / (8 * (C' + 1))) := by gcongr; exact min_le_right _ _
      _ = ε / 8 * (C' / (C' + 1)) := by field_simp
      _ ≤ ε / 8 := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hκ : 0 < c₅ * ε₀ := by positivity
  have hκ1 : c₅ * ε₀ ≤ 1 := mul_le_one₀ (by linarith) hε₀.le hε₀1.le
  obtain ⟨Dη, hDη, hslow⟩ := Kin.slow_mean 𝒦 h𝒦 hm h hc₀ hy.ge hκ hκ1
  -- the threshold
  have hM : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * L) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 ((hM.eventually_ge_atTop Λ).and ((hM.eventually_ge_atTop Lv).and ((small_threshold hL D ha (show 0 < ε / 4 by positivity)).and (small_threshold hL C' hc' (show 0 < ε / 4 by positivity)))))
  refine ⟨k₂, fun k hk => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := hk₂ k hk
  -- the distance of the vectors
  obtain ⟨ζ, hζ, hζ2⟩ : ∃ ζ > 0, C' * ζ ≤ ε / 8 := by
    refine ⟨ε / (8 * (C' + 1)), by positivity, ?_⟩
    calc _ = ε / 8 * (C' / (C' + 1)) := by field_simp
      _ ≤ ε / 8 := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨ζ / (Dη + 1), by positivity, fun u hu hu1 u' hu' hη => ?_⟩
  have hη2 : Dη * (ζ / (Dη + 1)) ≤ ζ := by
    calc _ = ζ * (Dη / (Dη + 1)) := by ring
      _ ≤ ζ := mul_le_of_le_one_right hζ.le ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨-, c'', hc'', t₁, hlate⟩ := id hu'
  obtain ⟨t₀, hv⟩ := hvir ε₀ c'' t₁ u' hε₀ hε₀1 hc'' hlate (2 ^ k * L) k2
  filter_upwards [hcurve L hL k k1 u' hu', hslow u hu u' hu' _ hη ζ hζ, eventually_ge_atTop t₀, eventually_gt_atTop 0] with t a1 a2 a3 a4
  have b1 := hv t a3
  have b2 : (mean t fun s => qf (famOp T _ (maxF P) hK) (curveK (𝒦 P hm) Z C₃ L k t u' s)) ≤
      mean t fun s => Virial.qF (𝒦 P hm) Z C₃ (2 ^ k * L) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) u' s + D * (2 ^ k * L) ^ (-(P.δ / 4)) :=
    mean_mono a4 ((qf_continuous _).comp (curveK_continuous _ Z C₃ L k t u')) ((Virial.qF_continuous _ _ _ _ _ _).add continuous_const) a1
  have b3 := mean_add (t := t) (f := Virial.qF (𝒦 P hm) Z C₃ (2 ^ k * L) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) u') (g := fun _ => D * (2 ^ k * L) ^ (-(P.δ / 4))) (Virial.qF_continuous _ _ _ _ _ _) continuous_const
  rw [mean_const a4] at b3
  rw [b3] at b2
  have b4 : C' * (ε₀ + (2 ^ k * L) ^ (-c') + mean t (Virial.yF (𝒦 P hm) Z (ballReg (4 * t ^ (1 + P.δ))) (c₅ * ε₀ * t) u')) ≤ ε / 8 + ε / 4 + (ε / 8 + ε / 8) := by
    rw [mul_add, mul_add]
    have h1 : C' * mean t (Virial.yF (𝒦 P hm) Z (ballReg (4 * t ^ (1 + P.δ))) (c₅ * ε₀ * t) u') ≤ C' * (ζ + ζ) := mul_le_mul_of_nonneg_left (by linarith) hC'
    linarith
  linarith

end

end IsingCompleteness.Fin6
