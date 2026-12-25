-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantCalc

/-!
# Commutators with a motion of bounded parameter

If the derivatives of `F` have bounds without growth and `H = 1` near the support of the gradient of `F`, then the commutator of `Op(F)` with the motion `G(c)` is at most `C / L` times the size of `Op(H) v`, up to a negligible
error. For `c` in the directions of a momentum and of the position in the same direction the motion is `e^{i (K_u / L - P_u)}`.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The trivial representation. -/
noncomputable def LocRep.triv (𝔾 : LocGroup E V) (h : ℝ) : LocRep 𝔾 h ℂ where
  R _ := 1
  G _ := 1
  norm_R _ _ := rfl
  norm_G _ _ := rfl
  cont_R _ := continuous_const
  cont_G _ := continuous_const
  R_zero := rfl
  R_mul _ _ _ _ := (one_mul 1).symm
  G_eq _ _ := rfl
  G_neg _ := one_mul 1

/-- The integral of the kernel does not depend on the motion. -/
theorem integral_ker (𝔾 : LocGroup E V) {υ : E → ℝ} (hυ : IsBump υ) {s : ℝ} (hs : 0 < s) (hs4 : 4 * s ≤ 𝔾.ρ) {ξ : E} (hξ : ξ ∈ ball (0 : E) 1) : ∫ η in ball (0 : E) 4, 𝔾.ker υ s (ξ, η) = 1 := by
  have h1 := (LocRep.triv 𝔾 1).R_avg hυ.smooth hυ.supp hs hs4 (1 : ℂ) hξ
  change (∫ ζ, υ ζ • (1 : ℂ)) = ∫ η in ball (0 : E) 4, 𝔾.ker υ s (ξ, η) • (1 : ℂ) at h1
  rw [integral_smul_const, integral_smul_const, hυ.one] at h1
  simpa using h1.symm

/-- An average changes by at most `C ‖ξ‖ b` under the motion `s ξ`, if the motions of size `4 s` change the vector by at most `b`. -/
theorem LocGroup.lip_avg (𝔾 : LocGroup E V) {υ : E → ℝ} (hυ : IsBump υ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → 4 * s ≤ 𝔾.ρ → ∀ (h : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Γ : LocRep 𝔾 h X) (v : X) (b : ℝ), (∀ η ∈ ball (0 : E) 4, ‖Γ.R (s • η) v - v‖ ≤ b) → ∀ ξ ∈ ball (0 : E) 1, ‖Γ.R (s • ξ) (Γ.avg υ s v) - Γ.avg υ s v‖ ≤ C * ‖ξ‖ * b := by
  have hprop : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C, hC, hK⟩ := 𝔾.ker_CB hυ.smooth 1
  have hfin : volume (ball (0 : E) 4) < ⊤ := measure_ball_lt_top
  have hfm : IsFiniteMeasure ((volume : Measure E).restrict (ball (0 : E) 4)) := isFiniteMeasure_restrict.2 hfin.ne
  refine ⟨C * volume.real (ball (0 : E) 4), by positivity, fun s hs hs4 h X _ _ _ Γ v b hb ξ hξ => ?_⟩
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  have hmem : ∀ {ζ η : E}, ζ ∈ ball (0 : E) 1 → η ∈ ball (0 : E) 4 → (ζ, η) ∈ ball (0 : E × E) 4 := fun hζ hη =>
    LocGroup.pair_mem (ball_subset_ball (by norm_num) hζ) hη
  have hc : ∀ ζ ∈ ball (0 : E) 1, ContinuousOn (fun η => 𝔾.ker υ s (ζ, η)) (ball 0 4) := fun ζ hζ =>
    (hK s hs hs4).1.continuousOn.comp (by fun_prop) fun η hη => hmem hζ hη
  have hRc : Continuous fun η : E => Γ.R (s • η) v := (Γ.cont_R v).comp (continuous_const_smul s)
  have hi : ∀ ζ ∈ ball (0 : E) 1, IntegrableOn (fun η => 𝔾.ker υ s (ζ, η)) (ball 0 4) := fun ζ hζ =>
    Integrable.of_bound ((hc ζ hζ).aestronglyMeasurable measurableSet_ball) C ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun η hη => (hK s hs hs4).norm_le (hmem hζ hη)))
  have hi' : ∀ ζ ∈ ball (0 : E) 1, IntegrableOn (fun η => 𝔾.ker υ s (ζ, η) • Γ.R (s • η) v) (ball 0 4) := fun ζ hζ => by
    refine Integrable.of_bound (((hc ζ hζ).smul hRc.continuousOn).aestronglyMeasurable measurableSet_ball) (C * ‖v‖)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun η hη => ?_))
    rw [norm_smul, Γ.norm_R]
    gcongr
    exact (hK s hs hs4).norm_le (hmem hζ hη)
  have e0 : Γ.avg υ s v = ∫ η in ball (0 : E) 4, 𝔾.ker υ s (0, η) • Γ.R (s • η) v := by
    have := Γ.R_avg hυ.smooth hυ.supp hs hs4 v h0
    rw [smul_zero, Γ.R_zero] at this
    exact this
  have e1 : Γ.R (s • ξ) (Γ.avg υ s v) - Γ.avg υ s v = ∫ η in ball (0 : E) 4, (𝔾.ker υ s (ξ, η) - 𝔾.ker υ s (0, η)) • (Γ.R (s • η) v - v) := by
    rw [Γ.R_avg hυ.smooth hυ.supp hs hs4 v hξ]
    conv_lhs => rw [e0]
    rw [← integral_sub (hi' ξ hξ) (hi' 0 h0)]
    have e2 : ∫ η in ball (0 : E) 4, (𝔾.ker υ s (ξ, η) - 𝔾.ker υ s (0, η)) • v = 0 := by
      rw [integral_smul_const, integral_sub (hi ξ hξ) (hi 0 h0), integral_ker 𝔾 hυ hs hs4 hξ, integral_ker 𝔾 hυ hs hs4 h0, sub_self, zero_smul]
    have e3 : IntegrableOn (fun η => (𝔾.ker υ s (ξ, η) - 𝔾.ker υ s (0, η)) • v) (ball 0 4) := ((hi ξ hξ).sub (hi 0 h0)).smul_const v
    rw [← sub_zero (∫ η in ball (0 : E) 4, _), ← e2,
      ← integral_sub (f := fun η => 𝔾.ker υ s (ξ, η) • Γ.R (s • η) v - 𝔾.ker υ s (0, η) • Γ.R (s • η) v) ((hi' ξ hξ).sub (hi' 0 h0)) e3]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [smul_sub, sub_smul]
  rw [e1]
  refine (norm_setIntegral_le_of_norm_le_const hfin (C := C * ‖ξ‖ * b) fun η hη => ?_).trans (le_of_eq (by ring))
  rw [norm_smul]
  have h1 : ‖𝔾.ker υ s (ξ, η) - 𝔾.ker υ s (0, η)‖ ≤ C * ‖ξ‖ := by
    have hcv : Convex ℝ (ball (0 : E × E) 4) := convex_ball _ _
    have := hcv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := 𝔾.ker υ s) (C := C)
      (fun y hy => ((hK s hs hs4).1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)) (fun y hy => by
        rw [← norm_iteratedFDeriv_one]; exact (hK s hs hs4).2 1 le_rfl y hy) (hmem h0 hη) (hmem hξ hη)
    refine this.trans (le_of_eq ?_)
    simp [Prod.norm_def]
  exact mul_le_mul h1 (hb η hη) (norm_nonneg _) (by positivity)

/-- A motion that is quadratic in the parameters changes a smooth approximation by `C / L`. -/
theorem smooth_dev {𝔾 : LocGroup E V} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {Φ : B → E} (h : Germ Φ 0) {r : ℝ} (hr : 0 < r) {υ : E → ℝ} (hυ : IsBump υ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 L⁻¹ X) (v : X) (q : ℝ), ‖v‖ ≤ q →
      (∀ ξ : E, ‖ξ‖ ≤ 1 → ‖Γ.R (L⁻¹ • ξ) v - v‖ ≤ (‖ξ‖ * L ^ (0 : ℝ) + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ)) * q) →
        ∀ (a : B) (w : X), ‖w‖ ≤ ‖Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) v‖ → (L⁻¹ • a ∈ ball (0 : B) r → w = Γ.R (Φ (L⁻¹ • a)) (Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) v)) →
          ‖w - Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) v‖ ≤ C * L⁻¹ * (1 + ‖a‖) ^ 4 * q := by
  obtain ⟨C₁, hC₁, r₁, hr₁, h1⟩ := h.quadratic
  obtain ⟨C₂, hC₂, h2⟩ := 𝔾.lip_avg hυ
  have hρ := 𝔾.ρ_spec.1
  set r₂ := min r r₁ with hr₂
  have hr₂0 : 0 < r₂ := lt_min hr hr₁
  refine ⟨7 * C₂ * C₁ + 2 * (C₁ + 1) ^ 2 + 2 / r₂, by positivity, max 1 (max (4 / 𝔾.ρ) (4 ^ (1 / (6 * δ)))), le_max_left _ _, fun L hL X _ _ _ Γ v q hv hm a w hw hwe => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hLρ : 4 / 𝔾.ρ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLδ : (4 : ℝ) ^ (1 / (6 * δ)) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hq : 0 ≤ q := (norm_nonneg v).trans hv
  set ℓ : ℝ := L ^ (-(6 * δ)) with hℓ
  have hℓ0 : 0 < ℓ := Real.rpow_pos_of_pos hL0 _
  have hℓ1 : ℓ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hℓ4 : 4 * ℓ ≤ 1 := by
    have h3 : (4 : ℝ) ≤ L ^ (6 * δ) := by
      calc (4 : ℝ) = (4 ^ (1 / (6 * δ))) ^ (6 * δ) := by rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
        _ ≤ L ^ (6 * δ) := by gcongr
    rw [hℓ, Real.rpow_neg hL0.le]
    calc 4 * (L ^ (6 * δ))⁻¹ ≤ L ^ (6 * δ) * (L ^ (6 * δ))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  set s : ℝ := L⁻¹ * ℓ with hs
  have hs0 : 0 < s := by positivity
  have hs4 : 4 * s ≤ 𝔾.ρ := by
    rw [div_le_iff₀ hρ] at hLρ
    calc 4 * s ≤ 4 * (L⁻¹ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ1 (by positivity)) (by norm_num)
      _ = 4 * L⁻¹ := by ring
      _ ≤ L * 𝔾.ρ * L⁻¹ := by gcongr
      _ = 𝔾.ρ := by field_simp
  set y := Γ.avg υ s v with hy
  have hyq : ‖y‖ ≤ q := by
    refine (Γ.norm_avg_le υ s v).trans ?_
    rw [hυ.abs, one_mul]; exact hv
  have h2q : ‖w - y‖ ≤ 2 * q := (norm_sub_le _ _).trans (by linarith)
  set t : ℝ := 1 + ‖a‖ with ht
  have ht1 : 1 ≤ t := by linarith [norm_nonneg a]
  have hat : ‖a‖ ≤ t := by linarith
  have ht24 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
  have ht14 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
  have hfin : ∀ D : ℝ, 0 ≤ D → D ≤ 7 * C₂ * C₁ + 2 * (C₁ + 1) ^ 2 + 2 / r₂ → D * (L⁻¹ * t ^ 4) * q ≤ (7 * C₂ * C₁ + 2 * (C₁ + 1) ^ 2 + 2 / r₂) * L⁻¹ * t ^ 4 * q := fun D hD hD' => by
    calc D * (L⁻¹ * t ^ 4) * q ≤ (7 * C₂ * C₁ + 2 * (C₁ + 1) ^ 2 + 2 / r₂) * (L⁻¹ * t ^ 4) * q := by gcongr
      _ = _ := by ring
  have hr2' : 0 ≤ 2 / r₂ := by positivity
  have hc12 : 0 ≤ 7 * C₂ * C₁ := by positivity
  have hc1' : 0 ≤ 2 * (C₁ + 1) ^ 2 := by positivity
  by_cases hx : L⁻¹ • a ∈ ball (0 : B) r₂
  · rw [hwe (ball_subset_ball (min_le_left _ _) hx)]
    have h3 := h1 _ (ball_subset_ball (min_le_right _ _) hx)
    have h4 : ‖Φ (L⁻¹ • a)‖ ≤ C₁ * L⁻¹ ^ 2 * t ^ 2 := by
      refine h3.trans ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, mul_pow, ← mul_assoc]
      gcongr
    by_cases hsm : ‖Φ (L⁻¹ • a)‖ < s
    · set ξ : E := s⁻¹ • Φ (L⁻¹ • a) with hξ
      have e1 : s • ξ = Φ (L⁻¹ • a) := by rw [hξ, smul_inv_smul₀ hs0.ne']
      have hξn : ‖ξ‖ = s⁻¹ * ‖Φ (L⁻¹ • a)‖ := by rw [hξ, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
      have hξ1 : ξ ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, hξn, inv_mul_lt_iff₀ hs0, mul_one]; exact hsm
      have hb : ∀ η ∈ ball (0 : E) 4, ‖Γ.R (s • η) v - v‖ ≤ 7 * ℓ * q := fun η hη => by
        have hη4 : ‖η‖ ≤ 4 := (mem_ball_zero_iff.1 hη).le
        have hn : ‖ℓ • η‖ ≤ 4 * ℓ := by
          rw [norm_smul, Real.norm_of_nonneg hℓ0.le, mul_comm]; gcongr
        have h5 := hm (ℓ • η) (hn.trans hℓ4)
        rw [smul_smul] at h5
        refine h5.trans ?_
        have b1 : ‖ℓ • η‖ * L ^ (0 : ℝ) ≤ 4 * ℓ := by rw [Real.rpow_zero, mul_one]; exact hn
        have b2 : ‖ℓ • η‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) ≤ 2 * ℓ := by
          have c1 : ‖ℓ • η‖ ^ (1 / 2 : ℝ) ≤ 2 * ℓ ^ (1 / 2 : ℝ) := by
            calc ‖ℓ • η‖ ^ (1 / 2 : ℝ) ≤ (4 * ℓ) ^ (1 / 2 : ℝ) := by gcongr
              _ = 2 * ℓ ^ (1 / 2 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) hℓ0.le]
                congr 1
                rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          have c2 : ℓ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) ≤ ℓ := by
            rw [hℓ, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
            exact rpow_mono hL1 (by linarith)
          calc ‖ℓ • η‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) ≤ (2 * ℓ ^ (1 / 2 : ℝ)) * L ^ (-(1 / 10) : ℝ) := by gcongr
            _ = 2 * (ℓ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ)) := by ring
            _ ≤ _ := by gcongr
        have b3 : L ^ (-2 : ℝ) ≤ ℓ := rpow_mono hL1 (by linarith)
        calc (‖ℓ • η‖ * L ^ (0 : ℝ) + ‖ℓ • η‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ)) * q ≤ (4 * ℓ + 2 * ℓ + ℓ) * q :=
              mul_le_mul_of_nonneg_right (add_le_add (add_le_add b1 b2) b3) hq
          _ = 7 * ℓ * q := by ring
      have h6 := h2 s hs0 hs4 L⁻¹ X Γ v _ hb ξ hξ1
      rw [e1] at h6
      refine h6.trans (le_trans ?_ (hfin (7 * C₂ * C₁) hc12 (by linarith)))
      rw [hξn]
      calc C₂ * (s⁻¹ * ‖Φ (L⁻¹ • a)‖) * (7 * ℓ * q) ≤ C₂ * (s⁻¹ * (C₁ * L⁻¹ ^ 2 * t ^ 2)) * (7 * ℓ * q) := by gcongr
        _ = 7 * C₂ * C₁ * (L⁻¹ * t ^ 2) * q := by rw [hs]; field_simp
        _ ≤ _ := by gcongr
    · have h5 : s ≤ C₁ * L⁻¹ ^ 2 * t ^ 2 := (not_lt.1 hsm).trans h4
      have h6 : L * ℓ ≤ C₁ * t ^ 2 := by
        calc L * ℓ = L ^ 2 * s := by rw [hs]; field_simp
          _ ≤ L ^ 2 * (C₁ * L⁻¹ ^ 2 * t ^ 2) := by gcongr
          _ = _ := by field_simp
      have h7 : L ≤ (C₁ + 1) ^ 2 * t ^ 4 := by
        have e1 : L ^ (1 / 2 : ℝ) ≤ L * ℓ := by
          have e0 : L * ℓ = L ^ (1 + -(6 * δ)) := by rw [Real.rpow_add hL0, Real.rpow_one]
          rw [e0]
          exact rpow_mono hL1 (by linarith)
        have e2 : L = (L ^ (1 / 2 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
        rw [e2]
        calc (L ^ (1 / 2 : ℝ)) ^ 2 ≤ (C₁ * t ^ 2) ^ 2 := by gcongr; exact e1.trans h6
          _ = C₁ ^ 2 * t ^ 4 := by ring
          _ ≤ _ := by gcongr; linarith
      have h8 : ‖Γ.R (Φ (L⁻¹ • a)) y - y‖ ≤ 2 * q := by
        refine (norm_sub_le _ _).trans ?_
        rw [Γ.norm_R]; linarith
      refine h8.trans (le_trans ?_ (hfin (2 * (C₁ + 1) ^ 2) hc1' (by linarith)))
      calc 2 * q = 2 * (L⁻¹ * L) * q := by rw [inv_mul_cancel₀ hL0.ne', mul_one]
        _ ≤ 2 * (L⁻¹ * ((C₁ + 1) ^ 2 * t ^ 4)) * q := by gcongr
        _ = _ := by ring
  · refine h2q.trans (le_trans ?_ (hfin (2 / r₂) hr2' (by linarith)))
    rw [mem_ball_zero_iff, not_lt, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le] at hx
    calc 2 * q = 2 / r₂ * r₂ * q := by rw [div_mul_cancel₀ _ hr₂0.ne']
      _ ≤ 2 / r₂ * (L⁻¹ * t ^ 4) * q := by
        gcongr
        exact hx.trans (by gcongr; exact hat.trans ht14)

end

/-! ### More on data -/

namespace Dat

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {𝔾 : LocGroup E V} {h : ℝ}

/-- The symbol `1 - H`. -/
noncomputable def oneSub (η : Dat V (Bd X)) : Dat V (Bd X) := (pt 0 1).add (smul (-1) η)

theorem symL_oneSub (η : Dat V (Bd X)) (l : V →L[ℝ] ℝ) : (oneSub η).symL l = 1 - η.symL l := by
  rw [oneSub, symL_add, symL_pt, symL_smul]; simp [sub_eq_add_neg]

omit [NormedSpace ℝ V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace X] in
theorem momN_oneSub (η : Dat V (Bd X)) (n : ℕ) : (oneSub η).momN n ≤ 1 + η.momN n := by
  rw [oneSub, momN_add, momN_pt, momN_smul]
  have : ‖(1 : Bd X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  simpa using this

omit [CompleteSpace X] in
theorem Comm.oneSub {η : Dat V (Bd X)} {Γ : LocRep 𝔾 h X} (hη : η.Comm Γ) : (oneSub η).Comm Γ := by
  intro p a x
  rcases p with p | p
  · rfl
  · change (-1 : ℂ) • (η.f p) (Γ.G a x) = Γ.G a ((-1 : ℂ) • (η.f p) x)
    rw [map_smul]
    exact congrArg (fun y : X => (-1 : ℂ) • y) (hη p a x)

theorem op_oneSub (Γ : LocRep 𝔾 h X) (hG : Γ.G 0 = 1) (η : Dat V (Bd X)) (x : X) : (oneSub η).op Γ x = x - η.op Γ x := by
  have h1 : Integrable (fun p : (pt (0 : V) (1 : Bd X)).P => (1 : Bd X) (Γ.G 0 x)) (pt (0 : V) (1 : Bd X)).μ :=
    show Integrable (fun _ : Unit => (1 : Bd X) (Γ.G 0 x)) (Measure.dirac ()) from integrable_const _
  have h2 : Integrable (fun p => ((-1 : ℂ) • η.f p) (Γ.G (η.j p) x)) η.μ := by
    have := (η.int_app (Γ.cont_G x) (C := ‖x‖) (n := 0) fun a => by simp [Γ.norm_G]).smul (-1 : ℂ)
    exact this
  have h3 := integral_add_data (pt (0 : V) (1 : Bd X)) (smul (-1) η) (φ := fun p => ((pt (0 : V) (1 : Bd X)).add (smul (-1) η)).f p (Γ.G (((pt (0 : V) (1 : Bd X)).add (smul (-1) η)).j p) x)) h1 h2
  refine h3.trans ?_
  have h4 : ∫ p : Unit, (1 : Bd X) (Γ.G 0 x) ∂(Measure.dirac ()) = x := by simp [hG]
  have h5 : ∫ p, ((-1 : ℂ) • η.f p) (Γ.G (η.j p) x) ∂η.μ = -(η.op Γ x) := by
    rw [op_apply, app, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp
  rw [sub_eq_add_neg]
  exact congrArg₂ _ h4 h5

omit [NormedSpace ℝ V] [CompleteSpace X] in
/-- An operator that commutes with the values of the density commutes with the integral. -/
theorem app_clm {B : Type} [NormedAddCommGroup B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [CompleteSpace X] (σ : Dat B (Bd X)) (A : Bd X) (hA : ∀ p x, σ.f p (A x) = A (σ.f p x)) {ψ : B → X}
    (hψ : Continuous ψ) {C : ℝ} (hC : ∀ a, ‖ψ a‖ ≤ C) : (σ.app fun a => A (ψ a)) = A (σ.app ψ) := by
  rw [app, app, ← ContinuousLinearMap.integral_comp_comm _ (σ.int_app hψ (C := C) (n := 0) fun a => by simpa using hC a)]
  simp only [hA]

/-- The integral against the product data of three symbols. -/
theorem app_tup3 (σ₀ σ₁ σ₂ : Dat V (Bd X)) {ψ : (Fin 3 → V) → X} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ a, ‖ψ a‖ ≤ C) :
    (tup ![σ₀, σ₁, σ₂]).app ψ = σ₀.app fun a => σ₁.app fun b => σ₂.app fun c => ψ ![a, b, c] := by
  have h1 : (tup ![σ₀, σ₁, σ₂]).app ψ = (σ₀.prod (tup ![σ₁, σ₂])).app fun q => ψ (consL V 2 q) := rfl
  rw [h1, app_prod (ψ := fun q => ψ (consL V 2 q)) _ _ (hψ.comp (consL V 2).continuous) (C := C) (n := 0) fun a => by simpa using hC _]
  congr 1
  funext a
  have h2 : ((tup ![σ₁, σ₂]).app fun b => ψ (consL V 2 (a, b))) = (σ₁.prod (tup ![σ₂])).app fun q => ψ (consL V 2 (a, consL V 1 q)) := rfl
  rw [h2, app_prod (ψ := fun q => ψ (consL V 2 (a, consL V 1 q))) _ _ (hψ.comp ((consL V 2).continuous.comp (continuous_const.prodMk (consL V 1).continuous))) (C := C) (n := 0) fun a => by simpa using hC _]
  congr 1
  funext b
  have h3 : ((tup ![σ₂]).app fun c => ψ (consL V 2 (a, consL V 1 (b, c)))) = (σ₂.prod (tup (![] : Fin 0 → Dat V (Bd X)))).app fun q => ψ (consL V 2 (a, consL V 1 (b, consL V 0 q))) := rfl
  rw [h3, app_prod (ψ := fun q => ψ (consL V 2 (a, consL V 1 (b, consL V 0 q)))) _ _ (hψ.comp ((consL V 2).continuous.comp (continuous_const.prodMk ((consL V 1).continuous.comp (continuous_const.prodMk (consL V 0).continuous))))) (C := C) (n := 0)
    fun a => by simpa using hC _]
  congr 1
  funext c
  change ∫ _p : Unit, (1 : Bd X) (ψ (consL V 2 (a, consL V 1 (b, consL V 0 (c, 0))))) ∂(Measure.dirac ()) = _
  simp only [integral_const, probReal_univ, one_smul]
  change ψ _ = ψ _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The sum of two multipliers. -/
theorem symL_mulFn_add {B M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup M] [NormedSpace ℂ M] (σ : Dat B M) {g₁ g₂ g : B → ℝ} (h₁ : Poly g₁) (h₂ : Poly g₂)
    (hg : Poly g) (he : ∀ x, g x = g₁ x + g₂ x) (l : B →L[ℝ] ℝ) : (σ.mulFn g hg).symL l = (σ.mulFn g₁ h₁).symL l + (σ.mulFn g₂ h₂).symL l := by
  rw [symL, symL, symL]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) (integral_add ((σ.mulFn g₁ h₁).int_exp l) ((σ.mulFn g₂ h₂).int_exp l))
  have key : ∀ (e c₁ c₂ : ℂ) (m : M), e • (c₁ + c₂) • m = e • c₁ • m + e • c₂ • m := fun e c₁ c₂ m => by module
  change Complex.exp _ • ((g (σ.j p) : ℝ) : ℂ) • σ.f p = Complex.exp _ • ((g₁ (σ.j p) : ℝ) : ℂ) • σ.f p + Complex.exp _ • ((g₂ (σ.j p) : ℝ) : ℂ) • σ.f p
  rw [he]
  push_cast
  exact key _ _ _ _

/-- The map that sets the first entry to zero. -/
noncomputable def zer (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) : (Fin (n + 1) → V) →L[ℝ] (Fin (n + 1) → V) :=
  ContinuousLinearMap.pi (Fin.cons 0 fun i => ContinuousLinearMap.proj i.succ)

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem zer_zero (n : ℕ) (x : Fin (n + 1) → V) : zer V n x 0 = 0 := rfl

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem zer_succ (n : ℕ) (x : Fin (n + 1) → V) (i : Fin n) : zer V n x i.succ = x i.succ := rfl

/-- **Monomials that contain the first variable.** If at `l₀` the first symbol is locally constant or one of the others vanishes in a neighborhood, a monomial minus its value with the first variable set to zero gives a symbol
that vanishes in a neighborhood. -/
theorem symL_first {n : ℕ} (σ : Fin (n + 1) → Dat V (Bd X)) (l₀ : (Fin (n + 1) → V) →L[ℝ] ℝ)
    (h : (∃ m, ∀ᶠ l in 𝓝 (l₀.comp (ContinuousLinearMap.single ℝ (fun _ => V) 0)), (σ 0).symL l = m) ∨
      ∃ i : Fin n, ∀ᶠ l in 𝓝 (l₀.comp (ContinuousLinearMap.single ℝ (fun _ => V) i.succ)), (σ i.succ).symL l = 0) {m : ℕ} (l₁ : Fin m → (Fin (n + 1) → V) →L[ℝ] ℝ) :
    ∀ᶠ l in 𝓝 l₀, ((tup σ).mulFn (fun x => (∏ i, l₁ i x) - ∏ i, l₁ i (zer V n x)) ((Poly.prod l₁).sub (Poly.prod fun i => (l₁ i).comp (zer V n)))).symL l = 0 := by
  -- one factor that depends on the first variable only
  have key : ∀ k : (Fin (n + 1) → V) →L[ℝ] ℝ, (∀ x, k x = k (Pi.single 0 (x 0))) → ∀ᶠ l in 𝓝 l₀, ((tup σ).mulFn (fun x => k x * 1) ((Poly.linear k).mul Poly.one)).symL l = 0 := fun k hk => by
    rcases h with ⟨m₀, h⟩ | ⟨i, h⟩
    · let k₀ : V →L[ℝ] ℝ := k.comp (ContinuousLinearMap.single ℝ (fun _ => V) 0)
      have h1 : ∀ᶠ l in 𝓝 (l₀.comp (ContinuousLinearMap.single ℝ (fun _ => V) 0)), ((σ 0).mulFn (fun _ => 1) Poly.one).symL l = m₀ := by
        filter_upwards [h] with l hl
        rw [← hl, symL_mulFn, symL]; simp
      have h2 := (σ 0).symL_mul_linear' _ Poly.one k₀ h1
      let σ' : Fin (n + 1) → Dat V (Bd X) := Fin.cons ((σ 0).mulFn (fun x => k₀ x * 1) ((Poly.linear k₀).mul Poly.one)) fun i => σ i.succ
      have h3 := symL_tup σ' l₀ 0 h2
      filter_upwards [h3] with l hl
      rw [← hl]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change Complex.exp _ • ((k ((tup σ).j p) * 1 : ℝ) : ℂ) • ((σ 0).f p.1 * (tup fun i => σ i.succ).f p.2) =
        Complex.exp _ • ((((k₀ ((σ 0).j p.1) * 1 : ℝ) : ℂ) • (σ 0).f p.1) * (tup fun i => σ i.succ).f p.2)
      rw [smul_mul_assoc, hk]
      rfl
    · have h1 : ∀ᶠ l in 𝓝 l₀, ((tup σ).mulFn (fun _ => 1) Poly.one).symL l = 0 := by
        filter_upwards [symL_tup σ l₀ i.succ h] with l hl
        rw [← hl, symL_mulFn, symL]; simp
      exact (tup σ).symL_mul_linear _ Poly.one k h1
  induction m with
  | zero =>
    refine Eventually.of_forall fun l => ?_
    rw [symL_mulFn]; simp
  | succ m ih =>
    have h1 := (tup σ).symL_mul_linear _ _ (l₁ 0) (ih fun i => l₁ i.succ)
    let k : (Fin (n + 1) → V) →L[ℝ] ℝ := l₁ 0 - (l₁ 0).comp (zer V n)
    have hk : ∀ x, k x = k (Pi.single 0 (x 0)) := fun x => by
      have e1 : ∀ x : Fin (n + 1) → V, k x = l₁ 0 (Pi.single 0 (x 0)) := fun x => by
        change l₁ 0 x - l₁ 0 (zer V n x) = _
        rw [← map_sub]
        congr 1
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [zer_zero]
        · simp [zer_succ]
      rw [e1, e1]; simp
    have h2 := (tup σ).symL_mul_prod _ _ (key k hk) fun i : Fin m => (l₁ i.succ).comp (zer V n)
    filter_upwards [h1, h2] with l hl1 hl2
    refine (symL_mulFn_add (tup σ) _ _ _ (fun x => ?_) l).trans ((congrArg₂ (fun a b : Bd X => a + b) hl1 hl2).trans (add_zero 0))
    change (∏ i, l₁ i x) - ∏ i, l₁ i (zer V n x) = l₁ 0 x * ((∏ i : Fin m, l₁ i.succ x) - ∏ i : Fin m, l₁ i.succ (zer V n x)) + (∏ i : Fin m, l₁ i.succ (zer V n x)) * ((l₁ 0 x - l₁ 0 (zer V n x)) * 1)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    ring

end

end Dat

end IsingCompleteness.Quant
