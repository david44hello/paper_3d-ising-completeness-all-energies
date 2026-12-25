-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeState

/-!
# Smooth approximation of localized vectors

A localized vector is, up to a negligible error, an average over motions of the size `L ^ (-2 + 1/1000)` of all six generators.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant LimB Steps

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The errors of the first differences are negligible. -/
theorem ev_err (K N₁ m : ℕ) (s₀ c c' : ℝ) (hs : 0 < s₀) (hc : 0 < c) (hc' : 0 < c') : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
    2 ^ m * (Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) + ((s₀ + 1) * L) ^ 2 * Real.exp (-(c * Real.sqrt ((s₀ + 1) * L)))) ≤ L ^ (-(N₁ : ℝ)) := by
  filter_upwards [ev_negl (2 * K) c' (1 / 20) (1 / 25) (N₁ + 1) hc' (by norm_num) (by norm_num), ev_negl 0 c (1 / 2) 0 (N₁ + 4) hc le_rfl (by norm_num), ev_rpow (2 ^ (m + 1) * (s₀ + 1) ^ 2) 1 one_pos] with L h1 h2 h3
  obtain ⟨hL, h1⟩ := h1
  have h2 := h2.2
  have h3 := h3.2
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at h3
  refine ⟨hL, ?_⟩
  have hs1 : 1 ≤ (s₀ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h2m : (2 : ℝ) ^ (m + 1) ≤ L := le_trans (le_mul_of_one_le_right (by positivity) hs1) h3
  have e1 : L ^ (-((N₁ : ℝ) + 1)) = L ^ (-(N₁ : ℝ)) / L := by rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub_one hL0.ne']
  have h4 : Real.exp (-(c * Real.sqrt ((s₀ + 1) * L))) ≤ Real.exp (-(c * L ^ (1 / 2 : ℝ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [zero_mul, Real.exp_zero, one_mul] at h2
  have e2 : L ^ (-((N₁ : ℝ) + 4)) = L ^ (-(N₁ : ℝ)) / L ^ 4 := by
    rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub hL0]
    congr 1
    exact_mod_cast Real.rpow_natCast L 4
  have hp : 0 < L ^ (-(N₁ : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have h2p : (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have b1 : 2 ^ m * (Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) ≤ L ^ (-(N₁ : ℝ)) / 2 := by
    calc _ ≤ 2 ^ m * (L ^ (-(N₁ : ℝ)) / L) := by gcongr; exact h1.trans (le_of_eq e1)
      _ = 2 ^ (m + 1) / L * (L ^ (-(N₁ : ℝ)) / 2) := by rw [h2p]; field_simp
      _ ≤ 1 * (L ^ (-(N₁ : ℝ)) / 2) := by gcongr; exact (div_le_one hL0).2 h2m
      _ = _ := one_mul _
  have b2 : 2 ^ m * (((s₀ + 1) * L) ^ 2 * Real.exp (-(c * Real.sqrt ((s₀ + 1) * L)))) ≤ L ^ (-(N₁ : ℝ)) / 2 := by
    calc _ ≤ 2 ^ m * (((s₀ + 1) * L) ^ 2 * (L ^ (-(N₁ : ℝ)) / L ^ 4)) := by gcongr; exact h4.trans (h2.trans (le_of_eq e2))
      _ = 2 ^ (m + 1) * (s₀ + 1) ^ 2 / L ^ 2 * (L ^ (-(N₁ : ℝ)) / 2) := by rw [h2p]; field_simp
      _ ≤ 1 * (L ^ (-(N₁ : ℝ)) / 2) := by
        gcongr
        exact (div_le_one (by positivity)).2 (h3.trans (by nlinarith))
      _ = _ := one_mul _
  rw [mul_add]
  linarith

variable {Em} in
/-- The average of a localized vector. -/
theorem avg_levK {L Y₀ s₀ E N : ℝ} {n k : ℕ} {y : Fin n → Plane} (hL : L ≠ 0) {υ : (Fin n → E₁) → ℝ} (hυ : IsBump υ) {u : T.HH (Fin n)}
    (h : ∀ ζ : Fin n → E₁, ‖ζ‖ ≤ 1 → LevK Em y L Y₀ s₀ E N k ((Gam T y L hL).R ((L⁻¹ * sig L) • ζ) u)) : LevK Em y L Y₀ s₀ E N k ((Gam T y L hL).avg υ (L⁻¹ * sig L) u) :=
  Lev.average hυ.nonneg hυ.one hυ.integrable ((Gam T y L hL).integrable_avg hυ.smooth.continuous hυ.supp _ u) fun ζ hζ => h ζ (by
    by_contra hc
    exact hζ (hυ.supp ζ (not_le.1 hc).le))

theorem avg_diff {L e : ℝ} {n : ℕ} {y : Fin n → Plane} (hL : L ≠ 0) {υ : (Fin n → E₁) → ℝ} (hυ : IsBump υ) {u : T.HH (Fin n)}
    (h : ∀ ζ : Fin n → E₁, ‖ζ‖ ≤ 1 → ‖(Gam T y L hL).R ((L⁻¹ * sig L) • ζ) u - u‖ ≤ e) : ‖u - (Gam T y L hL).avg υ (L⁻¹ * sig L) u‖ ≤ e := by
  set Γ := Gam T y L hL
  have e1 : u - Γ.avg υ (L⁻¹ * sig L) u = ∫ ζ, υ ζ • (u - Γ.R ((L⁻¹ * sig L) • ζ) u) := by
    have e2 : ∫ ζ, υ ζ • u = u := by rw [integral_smul_const, hυ.one, one_smul]
    simp only [smul_sub]
    rw [integral_sub (hυ.integrable.smul_const u) (Γ.integrable_avg hυ.smooth.continuous hυ.supp _ u), e2]
    rfl
  have e3 : ∫ ζ, υ ζ * e = e := by rw [integral_mul_const, hυ.one, one_mul]
  rw [e1, ← e3]
  refine norm_integral_le_of_norm_le (hυ.integrable.mul_const _) (Eventually.of_forall fun ζ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hυ.nonneg ζ)]
  by_cases hζ : 1 ≤ ‖ζ‖
  · rw [hυ.supp ζ hζ, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (hυ.nonneg ζ)
    rw [norm_sub_rev]; exact h ζ (not_le.1 hζ).le

set_option maxHeartbeats 800000 in
/-- **Smooth approximation.** -/
theorem smooth_approx (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ s₀ c₀ : ℝ) (hY : 0 < Y₀) (hs : 0 < s₀) (hc₀ : 0 < c₀) (n N₁ : ℕ) {υ : (Fin n → E₁) → ℝ} (hυ : IsBump υ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ (hL : L ≠ 0) (y : Fin n → Plane) (N : ℝ) (u : T.HH (Fin n)), Lev Em y Y₀ (s₀ * L) (Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * N) N u →
      ∃ v' : T.HH (Fin n), ‖v'‖ ≤ C * N ∧ ‖u - (Gam T y L hL).avg υ (L⁻¹ * sig L) v'‖ ≤ C * L ^ (-(N₁ : ℝ)) * N := by
  set m : ℕ := 2000 * N₁ with hm
  set K : ℕ := 7 * m with hK
  obtain ⟨C, c, hC, hc, hR⟩ := R_step Em hIn hω Y₀ s₀ hY hs K n
  set c' := min c₀ c with hc'd
  have hc' : 0 < c' := lt_min hc₀ hc
  refine ⟨2 * (2 * (C + 1)) ^ m + m * 2 ^ m, by positivity, ?_⟩
  filter_upwards [hR, ev_err K N₁ m s₀ c c' hs hc hc'] with L hR herr hL y N u hu
  obtain ⟨hL1, herr⟩ := herr
  have hL0 : 0 < L := by linarith
  have hN := Lev.N_nonneg hu
  set Γ := Gam T y L hL with hΓ
  set s := L⁻¹ * sig L with hsd
  set E₀ := Real.exp (-(c' * L ^ (1 / 20 : ℝ))) * N with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  have h20 : 0 ≤ L ^ (1 / 20 : ℝ) := Real.rpow_nonneg hL0.le _
  have hE1 : ∀ c₁, c' ≤ c₁ → Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) * N ≤ E₀ := fun c₁ h1 =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h1 h20))) hN
  set D : T.HH (Fin n) → T.HH (Fin n) := fun x => x - Γ.avg υ s x with hD
  set q := L ^ (-(1 / 2000) : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hL0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  set p := L ^ (-(N₁ : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hL0 _
  have key : ∀ j ≤ m, LevK Em y L Y₀ s₀ (2 ^ j * E₀) (2 ^ j * N) (7 * j) (D^[j] u) ∧ ‖D^[j] u‖ ≤ (2 * (C + 1)) ^ j * (q ^ j + p) * N := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Lev.mono hu (by simp) (by simp) ?_ (by simp), ?_⟩
      · simpa using hE1 c₀ (min_le_left _ _)
      · simp only [pow_zero, one_mul, Function.iterate_zero, id]
        have := hu.nm
        nlinarith
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      set w := D^[j] u with hw
      have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 := fun (ζ : Fin n → E₁) (hζ : ‖ζ‖ ≤ 1) => hR hL y (2 ^ j * E₀) (2 ^ j * N) (7 * j) w ζ (by omega) hζ (by
        have := mul_le_mul_of_nonneg_left (hE1 c (min_le_right _ _)) (show (0 : ℝ) ≤ 2 ^ j by positivity)
        linarith) h1
      have hwn : ‖w‖ ≤ 2 ^ j * N := h1.nm
      rw [Function.iterate_succ_apply']
      constructor
      · have h4 := avg_levK (Em := Em) hL hυ fun ζ hζ => (h3 ζ hζ).1
        have h5 : LevK Em y L Y₀ s₀ (2 ^ j * E₀) (2 ^ j * N) (7 * j + 7) w := h1.mono hL1 hY.le (by positivity) (by omega)
        have h6 := h5.sub h4
        have e1 : (2 : ℝ) ^ (j + 1) * E₀ = 2 ^ j * E₀ + 2 ^ j * E₀ := by rw [pow_succ]; ring
        have e2 : (2 : ℝ) ^ (j + 1) * N = 2 ^ j * N + 2 ^ j * N := by rw [pow_succ]; ring
        rw [e1, e2, show 7 * (j + 1) = 7 * j + 7 by ring]
        exact h6
      · have h4 := avg_diff hL hυ fun ζ hζ => (h3 ζ hζ).2
        refine h4.trans ?_
        have h5 : Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * (2 ^ j * E₀) + ((s₀ + 1) * L) ^ 2 * Real.exp (-(c * Real.sqrt ((s₀ + 1) * L))) * ‖w‖ ≤ p * N := by
          calc _ ≤ Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * (2 ^ m * E₀) + ((s₀ + 1) * L) ^ 2 * Real.exp (-(c * Real.sqrt ((s₀ + 1) * L))) * (2 ^ m * N) := by
                gcongr
                exact hwn.trans (mul_le_mul_of_nonneg_right h2j hN)
            _ = (2 ^ m * (Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) + ((s₀ + 1) * L) ^ 2 * Real.exp (-(c * Real.sqrt ((s₀ + 1) * L))))) * N := by rw [hE₀]; ring
            _ ≤ p * N := mul_le_mul_of_nonneg_right herr hN
        have hA : 1 ≤ (2 * (C + 1)) ^ j := one_le_pow₀ (by linarith)
        calc C * (q * ‖w‖ + _) ≤ C * (q * ((2 * (C + 1)) ^ j * (q ^ j + p) * N) + p * N) := by gcongr
          _ = (C * (2 * (C + 1)) ^ j * q ^ (j + 1) + (C * (2 * (C + 1)) ^ j * (q * p) + C * p)) * N := by rw [pow_succ q]; ring
          _ ≤ ((2 * (C + 1)) ^ (j + 1) * q ^ (j + 1) + (2 * (C + 1)) ^ (j + 1) * p) * N := by
            set A := (2 * (C + 1)) ^ j with hAd
            have a0 : (2 * (C + 1)) ^ (j + 1) = 2 * (C + 1) * A := by rw [pow_succ]; ring
            rw [a0]
            have hqj : 0 < q ^ (j + 1) := by positivity
            have a1 : C * A * q ^ (j + 1) ≤ 2 * (C + 1) * A * q ^ (j + 1) := by gcongr; linarith
            have a3 : C * A * (q * p) ≤ C * A * p := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp0.le hq1) (by positivity)
            have a4 : C * p ≤ C * A * p := by gcongr; exact le_mul_of_one_le_right hC hA
            have a5 : 0 ≤ A * p := by positivity
            refine mul_le_mul_of_nonneg_right ?_ hN
            nlinarith
          _ = _ := by ring
  have hsum : ∀ M, u - D^[M] u = Γ.avg υ s (∑ k ∈ Finset.range M, D^[k] u) := fun M => by
    induction M with
    | zero => simp [LocRep.avg]
    | succ M ih =>
      rw [Finset.sum_range_succ, Γ.avg_add hυ, ← ih, Function.iterate_succ_apply']
      change u - (D^[M] u - Γ.avg υ s (D^[M] u)) = _
      abel
  refine ⟨∑ k ∈ Finset.range m, D^[k] u, ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range m, ‖D^[k] u‖ ≤ ∑ _k ∈ Finset.range m, 2 ^ m * N := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ m := (Finset.mem_range.1 hk).le
          exact (key k hk').1.nm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk') hN)
      _ = m * 2 ^ m * N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hN
        have : 0 ≤ 2 * (2 * (C + 1)) ^ m := by positivity
        linarith
  · rw [← hsum, sub_sub_cancel]
    refine (key m le_rfl).2.trans ?_
    have hqm : q ^ m = p := by
      rw [hq, hp, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, hm]
      congr 1
      push_cast; ring
    rw [hqm]
    have h1 : 0 ≤ (m : ℝ) * 2 ^ m * (p * N) := by positivity
    calc (2 * (C + 1)) ^ m * (p + p) * N ≤ (2 * (C + 1)) ^ m * (p + p) * N + m * 2 ^ m * (p * N) := by linarith
      _ = _ := by ring

end

end IsingCompleteness.Merge
