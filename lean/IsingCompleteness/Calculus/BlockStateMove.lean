-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockStateNum
public import IsingCompleteness.Calculus.BlockStateGen

/-!
# Small motions of the clusters of a state

The statement `expo_state` at the scale `L / 256`, for the motions at the scale `L`.
-/

@[expose] public section

namespace IsingCompleteness
namespace BlkSt
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem expoN_occ {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ) (a : ν → Vec3 × (ℝ × ℝ)) (y : T.HH ν) : T.occ (T.expoN z L a y) = T.expoN z L a (T.occ y) := by
  have h : ∀ i, (offVac T).comp (T.expo (z i) L (a i)) = (T.expo (z i) L (a i)).comp (offVac T) := fun i => by
    refine ContinuousLinearMap.ext fun ψ => ?_
    have h1 : ⟪T.vac, T.expo (z i) L (a i) ψ⟫_ℂ = ⟪T.vac, ψ⟫_ℂ := by
      conv_lhs => rw [← T.expo_vac (z i) L (a i)]
      exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.expo (z i) L (a i))).1 (T.expo_norm (z i) L (a i)) T.vac ψ
    simp only [ContinuousLinearMap.comp_apply, offVac_apply, map_sub, map_smul, h1, T.expo_vac]
  have e : (T.occ : T.HH ν →L[ℂ] T.HH ν).comp (T.expoN z L a) = (T.expoN z L a).comp T.occ := by
    rw [occ_eq, ScalingLimit.expoN, HT.map_comp, HT.map_comp]; exact congrArg HT.map (funext h)
  exact congrArg (fun A : T.HH ν →L[ℂ] T.HH ν => A y) e

/-- The parameters at another scale. -/
noncomputable def par' {ν : Type} (a : ν → Vec3 × (ℝ × ℝ)) : ν → Vec3 × (ℝ × ℝ) := fun i => ((a i).1, (1 / 256 : ℝ) • (a i).2)

theorem expoN_scale {ν : Type} [Fintype ν] (z : ν → Plane) {L : ℝ} (hL : 0 < L) (a : ν → Vec3 × (ℝ × ℝ)) : T.expoN z L a = HT.map fun i => T.expo (z i) (L / 256) (par' a i) := by
  unfold ScalingLimit.expoN par'
  refine congrArg HT.map (funext fun i => ?_)
  rw [T.expo_scale (z i) (L / 256) L (by positivity) hL, show L / 256 / L = 1 / 256 by field_simp]

theorem par'_norm {ν : Type} [Fintype ν] (a : ν → Vec3 × (ℝ × ℝ)) (i : ν) : ‖par' a i‖ ≤ ‖a‖ := by
  refine le_trans ?_ (norm_le_pi_norm a i)
  unfold par'
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le_max le_rfl ?_
  change ‖(1 / 256 : ℝ) • (a i).2‖ ≤ ‖(a i).2‖
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

/-- **One moved vector.** -/
theorem move_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y ε₀ : ℝ) (n₁ : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ c₂ > 0, ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (z : Fin n → Plane) (A : Set (Fin n × Plane))
    (a : Fin n → Vec3 × (ℝ × ℝ)) (u : T.HH (Fin n)) (Y' al : ℝ), (L / 256) ^ (-(1 / 2) : ℝ) ≤ al → n ≤ n₁ → ‖a‖ ≤ (L / 256) ^ (2 * δ) → A ⊆ {x | dist x.2 (z x.1) ≤ ε₀ * L} → T.Occupied u → Y' ≤ Y → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y') u →
      EnergiesIn (T.stepH (Fin n)) (Set.Iic ((1 + al) * Y')) (T.expoN z L a u) ∧
        tl Em (nbhd (L ^ (1 / 4 : ℝ) / 4) A) (T.expoN z L a u) ≤ Real.exp (L ^ (1 / 25 : ℝ)) * tl Em A u + Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) * ‖u‖ := by
  obtain ⟨c, L₀, hc, h⟩ := expo_state Em hIn hω Y n₁ δ hδ hδ1
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ev_reach ε₀ δ hδ, eventually_ge_atTop (256 * L₀)] with L h1 h2 h3
  intro n z A a u Y' al hal hn ha hA ho hY hE
  have hL : 1 ≤ L := h1
  have hL0 : 0 < L := by linarith
  obtain ⟨-, h5, h6⟩ := h (L / 256) (by linarith) (Fin n) A z (par' a) u (tl Em A u) Y' (by simpa using hn) (fun i => (par'_norm a i).trans ha) (fun x hx => (hA hx).trans h2) ho hY hE le_rfl
  rw [← expoN_scale z hL0 a] at h5 h6
  rw [quarter hL0.le] at h6
  constructor
  · rcases lt_or_ge Y' 0 with hY0 | hY0
    · have h0 : u = 0 := eq_zero_of_energies ho hE (hY0.trans_le (mul_nonneg (Nat.cast_nonneg _) T.m_pos.le))
      rw [h0, map_zero]
      exact fun g _ _ => map_zero _
    · exact energiesIn_mono (Set.Iic_subset_Iic.2 (mul_le_mul_of_nonneg_right (by linarith) hY0)) h5
  · refine le_trans h6 (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (smaller hL0.le (by norm_num))) (tl_nonneg Em _ _)) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)))
    have := mul_le_mul_of_nonneg_left (twentieth hL0.le) hc.le
    linarith

end

end BlkSt
end IsingCompleteness
