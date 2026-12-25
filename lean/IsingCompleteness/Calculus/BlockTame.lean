-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockOrb

/-!
# Localized vectors are tame

The levels of the six elementary groups: `8 Y₀` for the energy and the momenta, `Cb L` for the boosts, and `L^{2 - 3/2000}` for the rotations. The averages at these levels change a localized vector, and its images under few small motions, by a negligible part only.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

/-- The inverse levels. -/
noncomputable def lev (Y₀ Cb L : ℝ) (κ : Fin 6) : ℝ := if κ.1 < 3 then (8 * Y₀)⁻¹ else if κ.1 < 5 then (Cb * L)⁻¹ else L ^ (-(3997 / 2000) : ℝ)

/-- The elementary groups at their levels. -/
noncomputable def VV {S : ScalingSequence} (T : ScalingLimit S) {ν : Type} [Fintype ν] [DecidableEq ν] (Y₀ Cb L : ℝ) (z : ν → Plane) (j : ν × Fin 6) : UGroup (T.HH ν) := spd (elF T z j) (lev Y₀ Cb L j.2)

/-- The size of the small motions in units of the levels. -/
noncomputable def tauL (L : ℝ) : ℝ := L ^ (1 / 20000 : ℝ)

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Conditions on the scale that hold for all large scales. -/
structure Big (Y₀ Cb L : ℝ) : Prop where
  one : 1 ≤ L
  tr : tauL L * (8 * Y₀)⁻¹ ≤ sm L
  bo : tauL L * (Cb * L)⁻¹ * L ≤ sm L
  be : L ^ (-(998 / 1000) : ℝ) / 4 ≤ 1 / 4
  ro : tauL L * L ^ (-(3997 / 2000) : ℝ) ≤ L ^ (-(998 / 1000) : ℝ) / 4 / 4
  ro' : 4 * (tauL L * L ^ (-(3997 / 2000) : ℝ) / (L ^ (-(998 / 1000) : ℝ) / 4)) * L ≤ sm L

theorem big_ev (Y₀ Cb : ℝ) (hY : 0 < Y₀) (hC : 0 < Cb) : ∀ᶠ L in atTop, Big Y₀ Cb L := by
  have key : ∀ (a b C : ℝ), a < b → ∀ᶠ L : ℝ in atTop, C * L ^ a ≤ L ^ b := fun a b C hab => by
    have h1 : Tendsto (fun L : ℝ => L ^ (b - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
    filter_upwards [h1.eventually_ge_atTop C, eventually_gt_atTop 0] with L h2 hL
    calc C * L ^ a ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL.le _)
      _ = L ^ b := by rw [← Real.rpow_add hL, sub_add_cancel]
  filter_upwards [eventually_ge_atTop 1, key (1 / 20000) (2 * (1 / 1000)) (8 * Y₀)⁻¹ (by norm_num), key (1 / 20000) (2 * (1 / 1000)) Cb⁻¹ (by norm_num), key (-(998 / 1000)) 0 1 (by norm_num),
    key (1 / 20000 + -(3997 / 2000)) (-(998 / 1000)) 16 (by norm_num), key (1 / 20000 + -(3997 / 2000) - -(998 / 1000) + 1) (2 * (1 / 1000)) 16 (by norm_num)] with L h1 h2 h3 h4 h5 h6
  have hL : 0 < L := by linarith
  refine ⟨h1, by unfold tauL sm; linarith, ?_, ?_, ?_, ?_⟩
  · have e : tauL L * (Cb * L)⁻¹ * L = Cb⁻¹ * L ^ (1 / 20000 : ℝ) := by unfold tauL; field_simp
    rw [e]; exact h3
  · rw [Real.rpow_zero] at h4; linarith
  · unfold tauL
    rw [← Real.rpow_add hL]; linarith
  · have e : 4 * (tauL L * L ^ (-(3997 / 2000) : ℝ) / (L ^ (-(998 / 1000) : ℝ) / 4)) * L = 16 * L ^ (1 / 20000 + -(3997 / 2000) - -(998 / 1000) + 1 : ℝ) := by
      rw [Real.rpow_add hL, Real.rpow_sub hL, Real.rpow_add hL, Real.rpow_one]
      unfold tauL
      ring
    rw [e]; exact h6

section words
variable {ν : Type} [Fintype ν] [DecidableEq ν] {z : ν → Plane} {L Y₀ Cb : ℝ} {x : T.HH ν}

/-- The set of the motions in the iteration for the rotations. -/
def rotSet (z : ν → Plane) (i : ν) (β θ₁ : ℝ) : Set (T.HH ν →L[ℂ] T.HH ν) := {g | g = (elF T z (i, 3)).op β ∨ ∃ θ : ℝ, |θ| ≤ θ₁ ∧ g = (elF T z (i, 5)).op θ}

theorem orb_tameB (hB : Big Y₀ Cb L) (i : ν) {M e : ℝ} (kmax : ℕ) (hb : ∀ k ≤ kmax, ∀ y, Orb z L (sm L) x k y → ∀ κ : Fin 6, κ = 3 ∨ κ = 4 → ‖y - smo (spd (elF T z (i, κ)) M⁻¹) 0 y‖ ≤ e) (m : ℕ) :
    ∀ (k : ℕ) (y : T.HH ν), k + 4 * m ≤ kmax → Orb z L (sm L) x k y → TameB T z i (rotSet z i (L ^ (-(998 / 1000) : ℝ) / 4) (L ^ (-(3997 / 2000) : ℝ))) M m e y := by
  have hL : 0 < L := by linarith [hB.one]
  have hs0 := sm_nonneg hL.le
  have hβ : 0 < L ^ (-(998 / 1000) : ℝ) / 4 := by have := Real.rpow_pos_of_pos hL (-(998 / 1000) : ℝ); positivity
  have hβL : 4 * (L ^ (-(998 / 1000) : ℝ) / 4) * L ≤ sm L := by
    have e : 4 * (L ^ (-(998 / 1000) : ℝ) / 4) * L = L ^ (-(998 / 1000) : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
    rw [e, ← Real.rpow_add hL, sm]; norm_num
  have hτ1 : 1 ≤ tauL L := Real.one_le_rpow hB.one (by norm_num)
  have hθ0 : 0 ≤ L ^ (-(3997 / 2000) : ℝ) := Real.rpow_nonneg hL.le _
  have hθτ : L ^ (-(3997 / 2000) : ℝ) ≤ tauL L * L ^ (-(3997 / 2000) : ℝ) := le_mul_of_one_le_left hθ0 hτ1
  induction m with
  | zero => intro k y hk hy; exact hb k (by omega) y hy
  | succ m ih =>
    intro k y hk hy
    refine ⟨ih k y (by omega) hy, fun g hg => ih (k + 4) _ (by omega) ?_⟩
    rcases hg with rfl | ⟨θ, hθ, rfl⟩
    · refine (hy.elem hL hs0 i 3 (by decide) _ (fun h => absurd h (by decide)) fun _ => ?_).pad hs0 3
      rw [abs_of_pos hβ]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hL.le) hβL
      linarith
    · refine hy.rot hL hs0 i hβ hB.be ((hθ.trans hθτ).trans hB.ro) hβL (le_trans ?_ hB.ro')
      have := hθ.trans hθτ
      gcongr

end words

/-- An exponential of a small power times a small exponential. -/
theorem exp_exp_bdd (N : ℕ) (k : ℝ) (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, Real.exp (k * L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ C * L ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := pow_exp_bdd N (1 / 20) (c / 2) (by norm_num) (by linarith)
  have ev : ∀ᶠ L : ℝ in atTop, |k| / (c / 2) ≤ L ^ (1 / 100 : ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 ev
  set M' := max M 1 with hM'
  refine ⟨C * Real.exp (|k| * M' ^ (1 / 25 : ℝ)), by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have h1 := h L hL
  have h2 : k * L ^ (1 / 25 : ℝ) ≤ |k| * M' ^ (1 / 25 : ℝ) + c / 2 * L ^ (1 / 20 : ℝ) := by
    have hk : k * L ^ (1 / 25 : ℝ) ≤ |k| * L ^ (1 / 25 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self k) (Real.rpow_nonneg hL0.le _)
    by_cases hLM : L ≤ M'
    · have h3 : L ^ (1 / 25 : ℝ) ≤ M' ^ (1 / 25 : ℝ) := Real.rpow_le_rpow hL0.le hLM (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg k)
      have h5 : 0 ≤ c / 2 * L ^ (1 / 20 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hL0.le _)
      linarith
    · have h3 := hM L ((le_max_left _ _).trans (not_le.1 hLM).le)
      rw [div_le_iff₀ (by linarith)] at h3
      have h4 : L ^ (1 / 20 : ℝ) = L ^ (1 / 100 : ℝ) * L ^ (1 / 25 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
      have h5 : 0 ≤ L ^ (1 / 25 : ℝ) := Real.rpow_nonneg hL0.le _
      have h6 : 0 ≤ |k| * M' ^ (1 / 25 : ℝ) := mul_nonneg (abs_nonneg k) (Real.rpow_nonneg (by positivity) _)
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_right h3 h5]
  have h7 : L ^ (N : ℝ) * L ^ (-(N : ℝ)) = 1 := by rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
  calc Real.exp (k * L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp (|k| * M' ^ (1 / 25 : ℝ)) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (|k| * M' ^ (1 / 25 : ℝ)) * (L ^ (N : ℝ) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) * L ^ (-(N : ℝ)) := by
        calc _ = Real.exp (|k| * M' ^ (1 / 25 : ℝ)) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) * 1 := by ring
          _ = Real.exp (|k| * M' ^ (1 / 25 : ℝ)) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) * (L ^ (N : ℝ) * L ^ (-(N : ℝ))) := by rw [h7]
          _ = _ := by ring
    _ ≤ Real.exp (|k| * M' ^ (1 / 25 : ℝ)) * C * L ^ (-(N : ℝ)) := by gcongr
    _ = _ := by ring

/-- A power against an exponential of a small power. -/
theorem pow_le_exp (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, L ^ D ≤ C * Real.exp (L ^ (1 / 25 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := pow_exp_bdd D (1 / 25) 1 (by norm_num) one_pos
  refine ⟨C, hC, fun L hL => ?_⟩
  have h1 := h L hL
  rw [one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  exact h1

/-- The boosts at the level of the radius, for all vectors of the orbit. -/
theorem orb_centre (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : T.m ≤ Y₀) : ∃ C₁ ≥ 1, ∀ (s₀ : ℝ), 0 < s₀ → ∀ (n₁ N kmax : ℕ), ∃ C B L₀ : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ L ≥ L₀, ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (z : ν → Plane) (ε : ℝ) (x : T.HH ν),
    Fintype.card ν ≤ n₁ → 0 ≤ ε → T.Occupied x → EnergiesIn (T.stepH ν) (Set.Iic Y₀) x → OnReg Em (balls z fun _ => s₀ * L) ε x →
      ∀ k ≤ kmax, ∀ y, Orb z L (sm L) x k y → ∀ (i : ν) (κ : Fin 6), κ = 3 ∨ κ = 4 → ‖y - smo (spd (elF T z (i, κ)) (C₁ * s₀ * L)⁻¹) 0 y‖ ≤ C * (L ^ (-(N : ℝ)) * ‖x‖ + Real.exp (B * L ^ (1 / 25 : ℝ)) * ε) := by
  have hm := T.m_pos
  have hY0 : 0 < Y₀ := by linarith
  obtain ⟨C₁, hC₁, hcen⟩ := centre_tail Em hIn hω (2 * Y₀) (by linarith)
  refine ⟨2 * C₁, by linarith, fun s₀ hs₀ n₁ N kmax => ?_⟩
  obtain ⟨Cc, D, L₁, hCc, hD, hL₁, hcen'⟩ := hcen N n₁
  obtain ⟨c, hc, horb⟩ := orb_loc Em hIn hω Y₀ hY0 n₁
  obtain ⟨L₂, horb'⟩ := horb kmax
  obtain ⟨C₂, hC₂, hexp⟩ := exp_exp_bdd N (kmax + 1) c hc
  obtain ⟨C₃, hC₃, hpow⟩ := pow_le_exp D
  have ev1 : ∀ᶠ L : ℝ in atTop, L ^ (1 / 2 : ℝ) ≤ s₀ * L := by
    have h1 : Tendsto (fun L : ℝ => L ^ (1 / 2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_ge_atTop s₀⁻¹, eventually_gt_atTop 0] with L h2 hL
    have h3 : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL]; norm_num
    have h4 : 1 ≤ s₀ * L ^ (1 / 2 : ℝ) := by rw [inv_le_iff_one_le_mul₀ hs₀] at h2; linarith
    calc L ^ (1 / 2 : ℝ) ≤ (s₀ * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) h4
      _ = s₀ * L := by rw [mul_assoc, h3]
  have ev2 : ∀ᶠ L : ℝ in atTop, 2 * (s₀ * L) ≤ L ^ (1 + 2 * (1 / 1000) : ℝ) := by
    have h1 : Tendsto (fun L : ℝ => L ^ (2 * (1 / 1000) : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_ge_atTop (2 * s₀), eventually_gt_atTop 0] with L h2 hL
    rw [Real.rpow_add hL, Real.rpow_one]
    nlinarith
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨Cc * (1 + C₃ * (kmax * C₂ + 1)), kmax + 1, max (max L₁ L₂) L₃, by positivity, by positivity, fun L hL ν _ _ z ε x hν hε hx hE hreg k hk y hy i κ hκ => ?_⟩
  have hLa : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ L := hL₁.trans hLa
  have hL0 : 0 < L := by linarith
  obtain ⟨hρ, hρ2⟩ := hL₃ L ((le_max_right _ _).trans hL)
  obtain ⟨i1, i2, i3⟩ := horb' L (((le_max_right _ _).trans (le_max_left _ _)).trans hL) ν z (s₀ * L) ε x hν hρ hρ2 hε hx hE hreg k hk y hy
  set ε' := Real.exp (k * L ^ (1 / 25 : ℝ)) * (ε + k * (Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖x‖)) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hsq : 2 * (s₀ * L) ≤ L ^ (2 : ℝ) := hρ2.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have h1 : ∃ j : Fin 2, κ = if j = 0 then 3 else 4 := by
    rcases hκ with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨j, rfl⟩ := h1
  have h2 := hcen' L hLa ν i j z (2 * (s₀ * L)) ε' y hν (by linarith [mul_pos hs₀ hL0]) hsq hε'0 i1 i2 i3
  have e : (C₁ * (2 * (s₀ * L)))⁻¹ = (2 * C₁ * s₀ * L)⁻¹ := by congr 1; ring
  rw [e, hy.norm] at h2
  refine h2.trans ?_
  have hkm : (k : ℝ) ≤ kmax := by exact_mod_cast hk
  set u := L ^ (1 / 25 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have h3 : L ^ D * ε' ≤ C₃ * (Real.exp ((kmax + 1) * u) * ε + kmax * C₂ * (L ^ (-(N : ℝ)) * ‖x‖)) := by
    have h4 := hpow L hL1
    have h5 := hexp L hL1
    have h6 : Real.exp u * Real.exp (k * u) ≤ Real.exp ((kmax + 1) * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc L ^ D * ε' ≤ (C₃ * Real.exp u) * ε' := mul_le_mul_of_nonneg_right h4 hε'0
      _ = C₃ * ((Real.exp u * Real.exp (k * u)) * ε + k * ((Real.exp u * Real.exp (k * u)) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) * ‖x‖) := by rw [hε']; ring
      _ ≤ C₃ * (Real.exp ((kmax + 1) * u) * ε + kmax * (Real.exp ((kmax + 1) * u) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) * ‖x‖) := by gcongr
      _ ≤ C₃ * (Real.exp ((kmax + 1) * u) * ε + kmax * (C₂ * L ^ (-(N : ℝ))) * ‖x‖) := by gcongr
      _ = _ := by ring
  have h7 : 0 ≤ L ^ (-(N : ℝ)) * ‖x‖ := by positivity
  have h8 : 0 ≤ Real.exp ((kmax + 1) * u) * ε := by positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCc
  have h9 : 0 ≤ C₃ * (kmax * C₂) := by positivity
  nlinarith [mul_nonneg h9 h8, mul_nonneg hC₃ h7, mul_nonneg h9 h7, mul_nonneg hC₃ h8]

end

end Blk

end IsingCompleteness
