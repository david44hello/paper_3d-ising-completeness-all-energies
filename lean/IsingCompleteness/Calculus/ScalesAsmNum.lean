-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesAsmDec

/-!
# The locality estimates at a large scale

For the scale `L` the step is `L^{1/5}`, the error `e^{-L^{1/12}}`, the regions lie in balls of radius `e^{4 L^{1/100}}`, and the cutoffs have Gevrey constants up to `L^{1/100}`.
-/

@[expose] public section

namespace IsingCompleteness.ScA
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Powers of a large number -/

theorem ev_pow (A : ℝ) {B α β : ℝ} (hB : 0 < B) (h : α < β) : ∀ᶠ L : ℝ in atTop, A * L ^ α ≤ B * L ^ β := by
  filter_upwards [Real.tendsto_log_atTop.eventually (Clus.ev_lin A hB h), eventually_gt_atTop 0] with L h1 h2
  rwa [Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h2, mul_comm (Real.log L) α, mul_comm (Real.log L) β]

theorem ev_const (A : ℝ) {B β : ℝ} (hB : 0 < B) (h : 0 < β) : ∀ᶠ L : ℝ in atTop, A ≤ B * L ^ β := by
  filter_upwards [ev_pow A hB h] with L h1
  rwa [Real.rpow_zero, mul_one] at h1

/-- Logarithms are smaller than every power. -/
theorem ev_log (A : ℝ) {B β : ℝ} (hB : 0 < B) (h : 0 < β) : ∀ᶠ L : ℝ in atTop, A * Real.log L ≤ B * L ^ β := by
  filter_upwards [ev_pow (|A| * (2 / β)) hB (show β / 2 < β by linarith), eventually_ge_atTop 1] with L h1 h2
  have h3 : Real.log L ≤ L ^ (β / 2) / (β / 2) := Real.log_le_rpow_div (by linarith) (by linarith)
  have h4 : 0 ≤ Real.log L := Real.log_nonneg h2
  calc A * Real.log L ≤ |A| * Real.log L := mul_le_mul_of_nonneg_right (le_abs_self A) h4
    _ ≤ |A| * (L ^ (β / 2) / (β / 2)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg A)
    _ = |A| * (2 / β) * L ^ (β / 2) := by field_simp
    _ ≤ _ := h1

/-- The cutoffs with a Gevrey constant at most `Λ₀`. -/
def cuts (m Y Λ₀ : ℝ) : Set (ℝ → ℝ) := {ψ | ∃ Λ d e, Λ ≤ Λ₀ ∧ IsCut m Y Λ d e ψ}

section ql
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

theorem covered_inBalls {ι : Type} [Fintype ι] {R : ℝ} {A : Set (ι × Plane)} (hA : InBalls R A) : Covered (Fintype.card ι * (2 * ⌈R⌉₊ + 1) ^ 2) A := by
  obtain ⟨z, hz⟩ := hA
  have h1 : Covered (Fintype.card ι) (Set.range fun i : ι => (i, z i)) := Clus.covered_of_fintype (fun i => (i, z i)) (by
    rintro _ ⟨i, rfl⟩; exact ⟨i, rfl, by simp⟩)
  obtain ⟨w, hw⟩ := Clus.Covered.nbhd' h1 (r := R) (m := ⌈R⌉₊) (Nat.le_ceil R)
  exact ⟨w, fun x hx => hw x ⟨z x.1, ⟨x.1, rfl⟩, hz hx⟩⟩

theorem cover_bound (n₁ : ℕ) (n : ℕ) (hn : n ≤ n₁) {R : ℝ} (hR : 1 ≤ R) : ((n * (2 * ⌈R⌉₊ + 1) ^ 2 : ℕ) : ℝ) ≤ 25 * n₁ * R ^ 2 := by
  have h1 : (⌈R⌉₊ : ℝ) ≤ 2 * R := by have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R)).le; linarith
  have h2 : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
  push_cast
  have h3 : (2 * (⌈R⌉₊ : ℝ) + 1) ^ 2 ≤ (5 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc (n : ℝ) * (2 * ⌈R⌉₊ + 1) ^ 2 ≤ n₁ * (5 * R) ^ 2 := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by ring

/-- **The locality estimates hold at every large scale.** -/
theorem ql_at (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (m Y : ℝ) (hm : 0 < m) (hY : m ≤ Y) (n₁ : ℕ) :
    ∀ᶠ L : ℝ in atTop, QlAt S ω n₁ (Real.exp (-(L ^ (1 / 12 : ℝ)))) (L ^ (1 / 5 : ℝ)) (Real.exp (4 * L ^ (1 / 100 : ℝ))) (cuts m Y (L ^ (1 / 100 : ℝ))) := by
  obtain ⟨C₁, d₁, hC₁, hd₁, h₁⟩ := ql_KK T hIn hω
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, h₂⟩ := ql_fun_KK T hIn hω (m / 4) (21 / 20 * Y) (by linarith) (by linarith)
  have hTm := T.m_pos
  set A₁ := Real.log (C₁ * (25 * n₁) + 1) with hA₁
  set A₂ := Real.log (C₂ * (25 * n₁) + 1) with hA₂
  filter_upwards [eventually_ge_atTop 1, ev_const d₁ one_pos (show (0 : ℝ) < 1 / 5 by norm_num), ev_const d₂ one_pos (show (0 : ℝ) < 1 / 5 by norm_num),
    ev_const A₁ (show 0 < T.m / 8 by linarith) (show (0 : ℝ) < 1 / 5 by norm_num), ev_pow 8 (show 0 < T.m / 8 by linarith) (show (1 / 100 : ℝ) < 1 / 5 by norm_num),
    ev_pow 1 (show 0 < T.m / 8 by linarith) (show (1 / 12 : ℝ) < 1 / 5 by norm_num), ev_const A₂ (show 0 < c₂ / 4 by linarith) (show (0 : ℝ) < 19 / 200 by norm_num),
    ev_pow 9 (show 0 < c₂ / 4 by linarith) (show (1 / 100 : ℝ) < 19 / 200 by norm_num), ev_pow 1 (show 0 < c₂ / 4 by linarith) (show (1 / 12 : ℝ) < 19 / 200 by norm_num),
    ev_log (3 / 100) one_pos (show (0 : ℝ) < 1 / 100 by norm_num)] with L hL e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hL0 : 0 < L := by linarith
  set R := Real.exp (4 * L ^ (1 / 100 : ℝ)) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hR2 : R ^ 2 = Real.exp (8 * L ^ (1 / 100 : ℝ)) := by rw [hR, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [one_mul] at e1 e2 e9
  have p1 : 0 ≤ T.m * L ^ (1 / 5 : ℝ) := by positivity
  have p2 : 0 ≤ c₂ * L ^ (19 / 200 : ℝ) := by positivity
  refine ⟨by positivity, (Real.exp_pos _).le, fun ι _ A X X' hι hA hX hd f => ?_, fun ι _ A hι hA ψ hψ f => ?_⟩
  · have h3 := h₁ ι _ (L ^ (1 / 5 : ℝ)) A X X' e1 (covered_inBalls hA) hX hd
    have h4 := (((S.KE ω X - S.KE ω X').comp (S.KE ω A)).le_of_opNorm_le h3 f)
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    have h5 := cover_bound n₁ _ hι hR1
    have h6 : C₁ * (25 * n₁) + 1 = Real.exp A₁ := (Real.exp_log (by positivity)).symm
    calc C₁ * ((Fintype.card ι * (2 * ⌈R⌉₊ + 1) ^ 2 : ℕ) : ℝ) * Real.exp (-(T.m / 2 * L ^ (1 / 5 : ℝ)))
        ≤ C₁ * (25 * n₁ * R ^ 2) * Real.exp (-(T.m / 2 * L ^ (1 / 5 : ℝ))) := by gcongr
      _ ≤ (C₁ * (25 * n₁) + 1) * R ^ 2 * Real.exp (-(T.m / 2 * L ^ (1 / 5 : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          nlinarith [sq_nonneg R]
      _ = Real.exp (A₁ + 8 * L ^ (1 / 100 : ℝ) + -(T.m / 2 * L ^ (1 / 5 : ℝ))) := by rw [h6, hR2, Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · obtain ⟨Λ, d, e, hΛ, hψ⟩ := hψ
    rcases isEmpty_or_nonempty ι with hem | hne
    · unfold out; simp only [KE_of_empty, sub_self, norm_zero]; positivity
    have h3 := h₂ ι _ (L ^ (1 / 5 : ℝ)) Λ ψ A e2 hψ.one_le hψ.gevrey (covered_inBalls hA)
    have h4 := (((1 - S.KE ω (nbhd (L ^ (1 / 5 : ℝ)) A)).comp ((PhiK S ω ψ ι).comp (S.KE ω A))).le_of_opNorm_le h3 f)
    rw [cutK_of_nonempty]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    have h5 := cover_bound n₁ _ hι hR1
    have h6 : C₂ * (25 * n₁) + 1 = Real.exp A₂ := (Real.exp_log (by positivity)).symm
    have hΛ0 : 0 < Λ := by linarith [hψ.one_le]
    have h7 : Λ ^ 3 ≤ Real.exp (L ^ (1 / 100 : ℝ)) := by
      calc Λ ^ 3 ≤ (L ^ (1 / 100 : ℝ)) ^ 3 := pow_le_pow_left₀ hΛ0.le hΛ 3
        _ = Real.exp (3 / 100 * Real.log L) := by
            rw [Real.rpow_def_of_pos hL0, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := Real.exp_le_exp.2 e9
    have h8 : L ^ (19 / 200 : ℝ) ≤ Real.sqrt (L ^ (1 / 5 : ℝ) / Λ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hΛ0]
      calc (L ^ (19 / 200 : ℝ)) ^ 2 * Λ ≤ (L ^ (19 / 200 : ℝ)) ^ 2 * L ^ (1 / 100 : ℝ) := by gcongr
        _ = L ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]; norm_num
    calc C₂ * ((Fintype.card ι * (2 * ⌈R⌉₊ + 1) ^ 2 : ℕ) : ℝ) * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (L ^ (1 / 5 : ℝ) / Λ)))
        ≤ C₂ * (25 * n₁ * R ^ 2) * Real.exp (L ^ (1 / 100 : ℝ)) * Real.exp (-(c₂ * L ^ (19 / 200 : ℝ))) := by
          gcongr
      _ ≤ (C₂ * (25 * n₁) + 1) * R ^ 2 * Real.exp (L ^ (1 / 100 : ℝ)) * Real.exp (-(c₂ * L ^ (19 / 200 : ℝ))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (Real.exp_pos _).le
          nlinarith [sq_nonneg R]
      _ = Real.exp (A₂ + 8 * L ^ (1 / 100 : ℝ) + L ^ (1 / 100 : ℝ) + -(c₂ * L ^ (19 / 200 : ℝ))) := by rw [h6, hR2, Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **The empty collars at every large scale**, for good sets `G` whose complements are thin at the distance `L^{1/4}`. -/
theorem col_at (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (m Y : ℝ) (hm : 0 < m) (hmT : m = T.m) (hY : m ≤ Y) (n₀ n₁ q : ℕ) (hn : 2 * Y / m ≤ n₀) (hq : 2 * n₀ < q) :
    ∃ C₀ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ G : ℕ → Set Plane, (∀ z : Plane, {j : Fin q | ∃ x, x ∉ G j ∧ dist x z ≤ L ^ (1 / 4 : ℝ)}.ncard ≤ 2) →
      ColAt S ω n₁ q C₀ (Real.exp (-(L ^ (1 / 12 : ℝ)))) (Real.exp (4 * L ^ (1 / 100 : ℝ))) G (cuts m Y (L ^ (1 / 100 : ℝ))) := by
  obtain ⟨C, ρ₀, hC, h⟩ := collars_KK (ω := ω) T hIn hω m Y hm hmT hY n₀ n₁ q hn hq
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ev_const ρ₀ one_pos (show (0 : ℝ) < 1 / 2 by norm_num), ev_pow 4 one_pos (show (1 / 100 : ℝ) < 1 / 8 by norm_num),
    ev_pow 1 one_pos (show (1 / 12 : ℝ) < 1 / 8 by norm_num)] with L hL e1 e2 e3 G hG
  have hL0 : 0 < L := by linarith
  rw [one_mul] at e1 e2 e3
  rw [one_mul] at e3
  have hρ : (L ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) = L ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul hL0.le]; norm_num
  have hsq : Real.sqrt (L ^ (1 / 2 : ℝ)) = L ^ (1 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]; norm_num
  have main : ∀ G : ℕ → Set Plane, (∀ z : Plane, {j : Fin q | ∃ x, x ∉ G j ∧ dist x z ≤ L ^ (1 / 4 : ℝ)}.ncard ≤ 2) → ∀ (ι : Type) [Fintype ι] (B : Set (ι × Plane)), Fintype.card ι ≤ n₁ →
      InBalls (Real.exp (4 * L ^ (1 / 100 : ℝ))) B → ∀ ψ ∈ cuts m Y (L ^ (1 / 100 : ℝ)), ∀ g : S.KK ω ι,
        ‖wK S ω ι G q (cutK S ω ψ ι g)‖ ≤ C * out B (cutK S ω ψ ι g) + Real.exp (-(L ^ (1 / 12 : ℝ))) * ‖g‖ := by
    intro G hG ι _ B hι hB ψ hψ g
    obtain ⟨Λ, d, e, -, hψ⟩ := hψ
    obtain ⟨w, hw⟩ := hB
    have h1 := h ι (L ^ (1 / 2 : ℝ)) (Real.exp (4 * L ^ (1 / 100 : ℝ))) G w Λ d e ψ g hι e1 (by rw [hρ]; exact Real.exp_le_exp.2 e2) (by rw [hsq]; exact hG) hψ
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (out_mono hw _) hC.le) ?_)
    rw [hρ]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (cutK_norm_le hψ g) (norm_nonneg _) (Real.exp_pos _).le
  exact ⟨hC.le, (Real.exp_pos _).le, main G hG⟩

end ql

end IsingCompleteness.ScA
