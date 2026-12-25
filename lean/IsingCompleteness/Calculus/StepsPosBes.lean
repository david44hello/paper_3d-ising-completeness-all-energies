-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps

/-!
# The square norms of the parts of a state: the sharp constant

For a state `v` on the cells `∑_n ‖ana_n v‖² / n!` is at most `‖v‖²` up to a small error. The reason: `v` is the sum of its parts (`parts_sum`), and `⟨v, ∑_n syn_n (ana_n v)⟩ = ∑_n ‖ana_n v‖² / n!` exactly.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsPos
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

/-! ### Numbers -/

theorem half_rpow {x a : ℝ} (hx : 0 ≤ x) (ha1 : a ≤ 1) : x ^ a / 2 ≤ (x / 2) ^ a := by
  rw [Real.div_rpow hx (by norm_num)]
  have h1 : (2 : ℝ) ^ a ≤ 2 := by
    calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
      _ = 2 := Real.rpow_one 2
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

/-- The numbers of `parts_sum` for distances between `L^{1/3} / 2` and `L^{1/3}`. -/
theorem ev_num (ε d₀ C c₁ c : ℝ) (hc₁ : 0 < c₁) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 3 ≤ Real.exp (c * L ^ (1 / 20 : ℝ)) ∧ ∀ d : ℝ, L ^ (1 / 3 : ℝ) / 2 ≤ d → d ≤ L ^ (1 / 3 : ℝ) →
    d₀ ≤ d ∧ ε * L ≤ Real.exp (d ^ (1 / 10 : ℝ)) ∧ Real.exp (L ^ (1 / 40 : ℝ)) ≤ Real.exp (d ^ (1 / 10 : ℝ)) ∧ C * Real.exp (d ^ (1 / 9 : ℝ)) ≤ Real.exp (c * L ^ (1 / 20 : ℝ)) ∧
      Real.exp (-(c₁ * d ^ (1 / 3 : ℝ))) ≤ Real.exp (-(3 * c * L ^ (1 / 20 : ℝ))) := by
  filter_upwards [ev_dom (2 * |d₀|) (1 / 3) 0 le_rfl (by norm_num), ev_dom (2 * (|ε| + 1)) (1 / 30) (1 / 40) (by norm_num) (by norm_num), ev_dom ((|C| + 3) / c) (1 / 20) (1 / 27) (by norm_num) (by norm_num),
    ev_dom (2 * (3 * c) / c₁) (1 / 9) (1 / 20) (by norm_num) (by norm_num)] with L h1 h2 h3 h4
  have hL : 1 ≤ L := h1.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have h3' : (|C| + 3) * (1 + Real.log L + L ^ (1 / 27 : ℝ)) ≤ c * L ^ (1 / 20 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left h3.2 hc.le
    have e : c * ((|C| + 3) / c * (1 + Real.log L + L ^ (1 / 27 : ℝ))) = (|C| + 3) * (1 + Real.log L + L ^ (1 / 27 : ℝ)) := by field_simp
    rwa [e] at h
  have hX27 : 0 ≤ L ^ (1 / 27 : ℝ) := by positivity
  have hC0 := abs_nonneg C
  have h5 : |C| + 3 + L ^ (1 / 27 : ℝ) ≤ c * L ^ (1 / 20 : ℝ) := by
    refine le_trans ?_ h3'
    nlinarith [mul_nonneg hC0 hlog, mul_nonneg hC0 hX27]
  refine ⟨hL, ?_, fun d hd hd' => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have := Real.add_one_le_exp (c * L ^ (1 / 20 : ℝ)); linarith
  · have h := h1.2
    rw [Real.rpow_zero] at h
    have h0 := mul_nonneg (abs_nonneg d₀) hlog
    have e : 2 * |d₀| * (1 + Real.log L + 1) = 4 * |d₀| + 2 * (|d₀| * Real.log L) := by ring
    rw [e] at h
    generalize L ^ (1 / 3 : ℝ) = x at h hd
    have h6 := le_abs_self d₀
    have h7 := abs_nonneg d₀
    have h8 : x ≤ 2 * d := by linarith
    linarith
  all_goals have hx : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
  all_goals have hd0 : 0 ≤ d := le_trans (by positivity) hd
  · have h6 : L ^ (1 / 30 : ℝ) / 2 ≤ d ^ (1 / 10 : ℝ) := by
      have e : L ^ (1 / 30 : ℝ) = (L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul hL0.le]; norm_num
      rw [e]; exact (half_rpow hx (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hd (by norm_num))
    have h7 : |ε| + Real.log L ≤ L ^ (1 / 30 : ℝ) / 2 := by
      have h8 : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
      nlinarith [h2.2, abs_nonneg ε, mul_nonneg (abs_nonneg ε) hlog, mul_nonneg (abs_nonneg ε) h8]
    calc ε * L ≤ Real.exp |ε| * L := mul_le_mul_of_nonneg_right (le_exp_abs ε) hL0.le
      _ = Real.exp (|ε| + Real.log L) := by rw [Real.exp_add, Real.exp_log hL0]
      _ ≤ _ := Real.exp_le_exp.2 (h7.trans h6)
  · have h6 : L ^ (1 / 30 : ℝ) / 2 ≤ d ^ (1 / 10 : ℝ) := by
      have e : L ^ (1 / 30 : ℝ) = (L ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul hL0.le]; norm_num
      rw [e]; exact (half_rpow hx (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hd (by norm_num))
    refine Real.exp_le_exp.2 (le_trans ?_ h6)
    have h8 : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
    nlinarith [h2.2, abs_nonneg ε, mul_nonneg (abs_nonneg ε) hlog, mul_nonneg (abs_nonneg ε) h8]
  · have h6 : d ^ (1 / 9 : ℝ) ≤ L ^ (1 / 27 : ℝ) := by
      have e : L ^ (1 / 27 : ℝ) = (L ^ (1 / 3 : ℝ)) ^ (1 / 9 : ℝ) := by rw [← Real.rpow_mul hL0.le]; norm_num
      rw [e]; exact Real.rpow_le_rpow hd0 hd' (by norm_num)
    calc C * Real.exp (d ^ (1 / 9 : ℝ)) ≤ Real.exp |C| * Real.exp (d ^ (1 / 9 : ℝ)) := mul_le_mul_of_nonneg_right (le_exp_abs C) (Real.exp_pos _).le
      _ = Real.exp (|C| + d ^ (1 / 9 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · have h6 : L ^ (1 / 9 : ℝ) / 2 ≤ d ^ (1 / 3 : ℝ) := by
      have e : L ^ (1 / 9 : ℝ) = (L ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hL0.le]; norm_num
      rw [e]; exact (half_rpow hx (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hd (by norm_num))
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h7 := mul_le_mul_of_nonneg_left h4.2 hc₁.le
    have e : c₁ * (2 * (3 * c) / c₁ * (1 + Real.log L + L ^ (1 / 20 : ℝ))) = 2 * (3 * c) * (1 + Real.log L + L ^ (1 / 20 : ℝ)) := by field_simp
    rw [e] at h7
    have h8 := mul_le_mul_of_nonneg_left h6 hc₁.le
    nlinarith [mul_nonneg hc.le hlog]

/-- Exponentially small numbers are smaller than `L^{-2}`. -/
theorem ev_inv (K c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ K * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ (L⁻¹) ^ 2 := by
  filter_upwards [ev_dom ((|K| + 2) / c) (1 / 20) 0 le_rfl (by norm_num)] with L h
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have h1 := mul_le_mul_of_nonneg_left h.2 hc.le
  have e : c * ((|K| + 2) / c * (1 + Real.log L + L ^ (0 : ℝ))) = (|K| + 2) * (1 + Real.log L + 1) := by rw [Real.rpow_zero]; field_simp
  rw [e] at h1
  have e2 : (L⁻¹) ^ 2 = Real.exp (-(2 * Real.log L)) := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hL0, ← sq, inv_pow]
  rw [e2]
  refine ⟨hL, ?_⟩
  calc K * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp |K| * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_right (le_exp_abs K) (Real.exp_pos _).le
    _ = Real.exp (|K| + -(c * L ^ (1 / 20 : ℝ))) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (abs_nonneg K) hlog, abs_nonneg K])

/-- The margin of the cells that a state and its image keep. -/
noncomputable def mrg (L : ℝ) : ℝ := L ^ (1 / 3 : ℝ) / 8 - 3 * L ^ (1 / 4 : ℝ)

section bessel
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The parts of a vector, tested with the vector. -/
theorem parts_inner {𝒯 : Cutting} {ι : Type} [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (N₀ : ℕ) (x : T.HH ι) :
    (⟪x, ∑ n : Fin (N₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (Em.part p.fac p.cell x)⟫_ℂ).re =
      ∑ n : Fin (N₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖Em.part p.fac p.cell x‖ ^ 2 := by
  have h1 : ∀ (n : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n), ⟪x, Em.readH p.fac p.cell (Em.part p.fac p.cell x)⟫_ℂ = ((‖Em.part p.fac p.cell x‖ ^ 2 : ℝ) : ℂ) := fun n p => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← part_occupied Em p.fac p.cell x, ← occ_inner]
    have e : T.occ (ContinuousLinearMap.adjoint (Em.readH p.fac p.cell) x) = Em.part p.fac p.cell x := rfl
    rw [e, part_occupied, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_smul_right, inner_sum, Finset.sum_congr rfl fun p _ => h1 n p, ← Complex.ofReal_sum]
  have e : (((n : ℕ).factorial : ℂ)⁻¹) = ((((n : ℕ).factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **One component.** -/
theorem comp_bessel (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)) (Y' : ℝ) (u : T.HH ι),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → Y' ≤ 21 / 20 * P.Y → T.Occupied u → EnergiesIn (T.stepH ι) (Set.Iic Y') u →
      ∑ n : Fin (P.n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖Em.part p.fac p.cell (𝒟.ends T ι u)‖ ^ 2 ≤
        ‖u‖ ^ 2 + ‖u‖ * (Real.exp (c * L ^ (1 / 20 : ℝ)) * tl Em (inner 𝒯 𝒩 (mrg L) Set.univ) u + Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖u‖) := by
  have hm0 := P.m_pos
  have hY0 := Y_pos P
  have hn : 21 / 20 * P.Y < ((P.n₀ : ℝ) + 1) * T.m := by
    have h1 : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _
    rw [div_le_iff₀ hm0] at h1
    rw [← hm]; nlinarith
  obtain ⟨c₁, d₀, C₁, hc₁, hsum⟩ := parts_sum Em hIn hω (21 / 20 * P.Y) P.n₀ P.n₀ hn
  filter_upwards [ends_local Em 𝒟 hIn hω hm, ev_num 𝒟.ε₁ d₀ (|C₁| * 2 ^ P.n₀) c₁ c hc₁ hc, ev_margin, ev_state 0 0 (3 * c) (by positivity)] with L hends hnum hmar hst
  intro 𝒯 ι _ _ 𝒩 Y' u hfit hcard hY hu hE
  obtain ⟨hL1, h3, hnum⟩ := hnum
  obtain ⟨-, -, hs0, hs, hs3⟩ := hmar
  obtain ⟨-, herr, -⟩ := hst
  have hre := err_pos L
  set E := Real.exp (c * L ^ (1 / 20 : ℝ)) with hEd
  set Ei := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hEi
  have hE0 : 0 < E := Real.exp_pos _
  have hEi0 : 0 < Ei := Real.exp_pos _
  have hEE : E * Ei = 1 := by rw [hEd, hEi, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hEi3 : Real.exp (-(3 * c * L ^ (1 / 20 : ℝ))) = Ei ^ 3 := by rw [hEi, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hEi3] at herr
  have ht := tl_nonneg Em (inner 𝒯 𝒩 (mrg L) Set.univ) u
  by_cases hι : Fintype.card ι ≤ P.n₀
  swap
  · rw [ends_zero 𝒟 ι hm (not_le.1 hι)]
    rw [Finset.sum_eq_zero fun n _ => by simp]
    positivity
  set x := 𝒟.ends T ι u with hx
  have hxn : ‖x‖ ≤ ‖u‖ := ends_norm_le 𝒟 ι u
  set t := tl Em (inner 𝒯 𝒩 (mrg L) Set.univ) u with htd
  have hmr : 2 * stp L ≤ mrg L := by unfold mrg; rw [hs]; linarith
  set d := 8 * (mrg L - 2 * stp L) with hd
  have hd1 : L ^ (1 / 3 : ℝ) / 2 ≤ d := by rw [hd]; unfold mrg; rw [hs]; linarith
  have hd2 : d ≤ L ^ (1 / 3 : ℝ) := by rw [hd]; unfold mrg; rw [hs]; linarith
  obtain ⟨n1, n2, n3, n4, n5⟩ := hnum d hd1 hd2
  rw [hEi3] at n5
  -- the tails of the vector after the last step
  have hloc : OnReg Em {y : ι × Plane | ∃ c, (y.1, c) ∈ 𝒩 ∧ ∀ y', dist y.2 y' ≤ d / 8 → y' ∈ 𝒯.D c} (2 ^ P.n₀ * (2 * err L * ‖u‖ + t)) x := by
    have h1 := hends 𝒯 ι 𝒩 (mrg L) Set.univ u hfit hcard hmr
    refine le_trans (tl_mono Em (fun y hy => ?_) x) h1
    have e : d / 8 = mrg L - 2 * stp L := by rw [hd]; ring
    rw [e]; exact hy.1
  have hfit' : 𝒯.Fits (𝒟.ε₁ * L) d := ⟨hfit.small, fun a b hab y hy y' hy' => hd2.trans (hfit.apart a b hab y hy y' hy')⟩
  have hxE : EnergiesIn (T.stepH ι) (Set.Iic (21 / 20 * P.Y)) x := energiesIn_mono (Set.Iic_subset_Iic.2 hY) (ends_energies 𝒟 hE)
  have h1 := hsum 𝒯 (𝒟.ε₁ * L) d _ ι 𝒩 x n1 n2 hfit' (hcard.trans n3) hι (ends_occupied 𝒟 ι u) hxE hloc
  set Sx := ∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (Em.part p.fac p.cell x) with hSx
  have h2 : ‖x - Sx‖ ≤ E * t + Ei * ‖u‖ := by
    refine h1.trans ?_
    have hu0 := norm_nonneg u
    have k1 : C₁ * Real.exp (d ^ (1 / 9 : ℝ)) * (2 ^ P.n₀ * (2 * err L * ‖u‖ + t)) ≤ E * (2 * err L * ‖u‖ + t) := by
      calc _ ≤ |C₁| * Real.exp (d ^ (1 / 9 : ℝ)) * (2 ^ P.n₀ * (2 * err L * ‖u‖ + t)) := by gcongr; exact le_abs_self C₁
        _ = |C₁| * 2 ^ P.n₀ * Real.exp (d ^ (1 / 9 : ℝ)) * (2 * err L * ‖u‖ + t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right n4 (by positivity)
    have k2 : Real.exp (-(c₁ * d ^ (1 / 3 : ℝ))) * ‖x‖ ≤ Ei ^ 3 * ‖u‖ := mul_le_mul n5 hxn (norm_nonneg _) (by positivity)
    have k3 : E * (2 * err L * ‖u‖) ≤ 2 * Ei ^ 2 * ‖u‖ := by
      calc E * (2 * err L * ‖u‖) ≤ E * (2 * Ei ^ 3 * ‖u‖) := by gcongr
        _ = (E * Ei) * (2 * Ei ^ 2 * ‖u‖) := by ring
        _ = _ := by rw [hEE, one_mul]
    have k4 : 3 * Ei ≤ 1 := by rw [← hEE]; exact mul_le_mul_of_nonneg_right h3 hEi0.le
    have k5 : 2 * Ei ^ 2 + Ei ^ 3 ≤ Ei := by nlinarith [sq_nonneg Ei]
    have k6 := mul_le_mul_of_nonneg_right k5 hu0
    calc _ ≤ E * (2 * err L * ‖u‖ + t) + Ei ^ 3 * ‖u‖ := add_le_add k1 k2
      _ = E * (2 * err L * ‖u‖) + Ei ^ 3 * ‖u‖ + E * t := by ring
      _ ≤ _ := by linarith
  rw [← parts_inner Em 𝒩 P.n₀ x]
  have h3 : (⟪x, Sx⟫_ℂ).re = ‖x‖ ^ 2 - (⟪x, x - Sx⟫_ℂ).re := by
    have h4 : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [inner_sub_right, Complex.sub_re, h4, Complex.ofReal_re]; ring
  rw [h3]
  have h4 : -(⟪x, x - Sx⟫_ℂ).re ≤ ‖x‖ * ‖x - Sx‖ := by
    have h5 := (abs_le.1 (Complex.abs_re_le_norm ⟪x, x - Sx⟫_ℂ)).1
    have h6 := norm_inner_le_norm (𝕜 := ℂ) x (x - Sx)
    linarith
  have h5 : ‖x‖ * ‖x - Sx‖ ≤ ‖u‖ * (E * t + Ei * ‖u‖) := mul_le_mul hxn h2 (norm_nonneg _) (norm_nonneg _)
  have h6 : ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
  linarith

/-- **The square norms of the parts of a state** add up to the square norm of the state, up to a small error. -/
theorem bessel (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (Y' q : ℝ) (v : T.Fam I),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → Y' ≤ 21 / 20 * P.Y → IsState Em c L Y' q (fun w => inner 𝒯 (𝒩 w) (mrg L) Set.univ) v →
      ∑ n : Fin (P.n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ‖anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v‖ ^ 2 ≤ ‖v‖ ^ 2 + (q * L⁻¹) ^ 2 := by
  set f₀ : ℝ := 2 * P.n₀.factorial with hf₀
  have hf0 : 0 ≤ f₀ := by positivity
  filter_upwards [comp_bessel Em 𝒟 hIn hω hm (c / 4) (by positivity), ev_inv (11 + 5 * (P.n₀ + 1) * f₀) (c / 4) (by positivity)] with L hcomp hnum
  intro 𝒯 I 𝒩 hb Y' q v hfit hcard hY hv
  obtain ⟨hL1, hnum⟩ := hnum
  have hq := state_nonneg Em hv
  obtain ⟨u, hu, hvu⟩ := state_low Em hv
  set E := Real.exp (c / 4 * L ^ (1 / 20 : ℝ)) with hEd
  set Ei := Real.exp (-(c / 4 * L ^ (1 / 20 : ℝ))) with hEi
  have hE0 : 0 < E := Real.exp_pos _
  have hEi0 : 0 < Ei := Real.exp_pos _
  have hEi1 : Ei ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hEE : E * Ei = 1 := by rw [hEd, hEi, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he : Real.exp (-(c * L ^ (1 / 20 : ℝ))) = Ei ^ 4 := by rw [hEi, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he] at hvu
  have hE4 : Ei ^ 4 ≤ Ei := pow_le_of_le_one hEi0.le hEi1 (by norm_num)
  have hvq := hv.norm
  have hvu' : ‖v - u‖ ≤ q * Ei := hvu.trans (mul_le_mul_of_nonneg_left hE4 hq)
  have hun : ‖u‖ ≤ ‖v‖ + q * Ei := by
    have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    linarith
  have hun2 : ‖u‖ ≤ 2 * q := by nlinarith
  -- the tails of the approximant
  let tw : I.W → ℝ := fun w => tl Em (inner 𝒯 (𝒩 w) (mrg L) Set.univ) (u w)
  have hut : ∀ s : Finset I.W, ∑ w ∈ s, tw w ^ 2 ≤ 4 * (q * Ei ^ 4) ^ 2 := fun s => by
    have h1 : ∀ w ∈ s, tw w ^ 2 ≤ 2 * tl Em (inner 𝒯 (𝒩 w) (mrg L) Set.univ) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have h2 := tl_le Em (inner 𝒯 (𝒩 w) (mrg L) Set.univ) (u w) (v w)
      rw [norm_sub_rev, show ‖v w - u w‖ = ‖(v - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := state_tail Em hv s
    rw [he] at h4
    have h5 := (fam_sum_sq_le (v - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    linarith
  -- the approximant
  have hU : ∑ n : Fin (P.n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ‖anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) u‖ ^ 2 ≤ ‖u‖ ^ 2 + 8 * q ^ 2 * Ei := by
    have h1 : ∀ n : Fin (P.n₀ + 1), HasSum (fun w => ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (𝒩 w) n, ‖Em.part p.fac p.cell (𝒟.ends T (I.ι w) (u w))‖ ^ 2)
        (((n : ℕ).factorial : ℝ)⁻¹ * ‖anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) u‖ ^ 2) := fun n =>
      ((fam_hasSum_sq (anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) u)).sigma fun w => hasSum_fintype _).mul_left _
    refine hasSum_le_of_sum_le (hasSum_sum fun n _ => h1 n) fun s => ?_
    have h2 : ∀ w ∈ s, ∑ n : Fin (P.n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (𝒩 w) n, ‖Em.part p.fac p.cell (𝒟.ends T (I.ι w) (u w))‖ ^ 2 ≤
        ‖u w‖ ^ 2 + (3 / 2 * Ei * ‖u w‖ ^ 2 + 1 / 2 * E ^ 3 * tw w ^ 2) := fun w _ => by
      refine (hcomp 𝒯 (I.ι w) (𝒩 w) Y' (u w) hfit (hcard w) hY (hu w).1 (hu w).2).trans (add_le_add_right ?_ _)
      change ‖u w‖ * (E * tw w + Ei * ‖u w‖) ≤ _
      have h3 := mul_nonneg hEi0.le (sq_nonneg (‖u w‖ - E ^ 2 * tw w))
      have e : Ei * (‖u w‖ - E ^ 2 * tw w) ^ 2 = Ei * ‖u w‖ ^ 2 - 2 * (E * Ei) * (E * ‖u w‖ * tw w) + (E * Ei) * (E ^ 3 * tw w ^ 2) := by ring
      rw [e, hEE] at h3
      linarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := fam_sum_sq_le u s
    have h4 : ‖u‖ ^ 2 ≤ 4 * q ^ 2 := by
      calc ‖u‖ ^ 2 ≤ (2 * q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hun2 2
        _ = _ := by ring
    have h5 : 3 / 2 * Ei * ∑ w ∈ s, ‖u w‖ ^ 2 ≤ 3 / 2 * Ei * (4 * q ^ 2) := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    have h6 : 1 / 2 * E ^ 3 * ∑ w ∈ s, tw w ^ 2 ≤ 2 * q ^ 2 * Ei := by
      calc _ ≤ 1 / 2 * E ^ 3 * (4 * (q * Ei ^ 4) ^ 2) := mul_le_mul_of_nonneg_left (hut s) (by positivity)
        _ = 2 * q ^ 2 * ((E * Ei) ^ 3 * Ei ^ 5) := by ring
        _ = 2 * q ^ 2 * Ei ^ 5 := by rw [hEE, one_pow, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hEi0.le hEi1 (by norm_num)) (by positivity)
    linarith
  -- the difference
  have hD : ∀ n : Fin (P.n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ * ‖anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v‖ ^ 2 ≤ ((n : ℕ).factorial : ℝ)⁻¹ * ‖anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) u‖ ^ 2 + 5 * f₀ * (q ^ 2 * Ei) := fun n => by
    have hn := Nat.lt_succ_iff.1 n.2
    have hfac : (1 : ℝ) ≤ (n : ℕ).factorial := by exact_mod_cast (n : ℕ).factorial_pos
    have hi1 : ((n : ℕ).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac
    have hi0 : 0 ≤ ((n : ℕ).factorial : ℝ)⁻¹ := by positivity
    have hana : ∀ y : T.Fam I, ‖anaP Em 𝒟 hm hb hn y‖ ≤ Real.sqrt f₀ * ‖y‖ := fun y => by
      refine (anaP_norm Em 𝒟 hm hb hn y).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
      rw [hf₀]
      have : ((n : ℕ).factorial : ℝ) ≤ P.n₀.factorial := by exact_mod_cast Nat.factorial_le hn
      linarith
    set g := Real.sqrt f₀ with hg
    have hg0 : 0 ≤ g := Real.sqrt_nonneg _
    have hg2 : g ^ 2 = f₀ := Real.sq_sqrt hf0
    set a := ‖anaP Em 𝒟 hm hb hn u‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have ha1 : a ≤ g * (2 * q) := (hana u).trans (mul_le_mul_of_nonneg_left hun2 hg0)
    have h1 : ‖anaP Em 𝒟 hm hb hn v‖ ≤ a + g * (q * Ei) := by
      have e : anaP Em 𝒟 hm hb hn v = anaP Em 𝒟 hm hb hn u + anaP Em 𝒟 hm hb hn (v - u) := by rw [map_sub]; abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add_right ((hana _).trans (mul_le_mul_of_nonneg_left hvu' hg0)) _)
    have h2 : ‖anaP Em 𝒟 hm hb hn v‖ ^ 2 ≤ a ^ 2 + 5 * f₀ * (q ^ 2 * Ei) := by
      have hb0 : 0 ≤ g * (q * Ei) := by positivity
      have k1 : a * (g * (q * Ei)) ≤ g * (2 * q) * (g * (q * Ei)) := mul_le_mul_of_nonneg_right ha1 hb0
      have k2 : (g * (q * Ei)) ^ 2 ≤ g ^ 2 * (q ^ 2 * Ei) := by
        calc (g * (q * Ei)) ^ 2 = g ^ 2 * (q ^ 2 * Ei ^ 2) := by ring
          _ ≤ _ := by gcongr; exact pow_le_of_le_one hEi0.le hEi1 two_ne_zero
      calc _ ≤ (a + g * (q * Ei)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = a ^ 2 + 2 * (a * (g * (q * Ei))) + (g * (q * Ei)) ^ 2 := by ring
        _ ≤ a ^ 2 + 2 * (g * (2 * q) * (g * (q * Ei))) + g ^ 2 * (q ^ 2 * Ei) := by linarith
        _ = a ^ 2 + 5 * g ^ 2 * (q ^ 2 * Ei) := by ring
        _ = _ := by rw [hg2]
    calc _ ≤ ((n : ℕ).factorial : ℝ)⁻¹ * (a ^ 2 + 5 * f₀ * (q ^ 2 * Ei)) := mul_le_mul_of_nonneg_left h2 hi0
      _ = ((n : ℕ).factorial : ℝ)⁻¹ * a ^ 2 + ((n : ℕ).factorial : ℝ)⁻¹ * (5 * f₀ * (q ^ 2 * Ei)) := by ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (by positivity) hi1) _
  refine (Finset.sum_le_sum fun n _ => hD n).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 + 3 * (q ^ 2 * Ei) := by
    have k1 : ‖v‖ * (q * Ei) ≤ q * (q * Ei) := mul_le_mul_of_nonneg_right hvq (by positivity)
    have k2 : (q * Ei) ^ 2 ≤ q ^ 2 * Ei := by
      calc (q * Ei) ^ 2 = q ^ 2 * Ei ^ 2 := by ring
        _ ≤ _ := by gcongr; exact pow_le_of_le_one hEi0.le hEi1 two_ne_zero
    calc ‖u‖ ^ 2 ≤ (‖v‖ + q * Ei) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hun 2
      _ = ‖v‖ ^ 2 + 2 * (‖v‖ * (q * Ei)) + (q * Ei) ^ 2 := by ring
      _ ≤ ‖v‖ ^ 2 + 2 * (q * (q * Ei)) + q ^ 2 * Ei := by linarith
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_left hnum (sq_nonneg q)
  push_cast
  calc _ ≤ ‖v‖ ^ 2 + 3 * (q ^ 2 * Ei) + 8 * q ^ 2 * Ei + ((P.n₀ : ℝ) + 1) * (5 * f₀ * (q ^ 2 * Ei)) := by linarith
    _ = ‖v‖ ^ 2 + q ^ 2 * ((11 + 5 * (P.n₀ + 1) * f₀) * Ei) := by ring
    _ ≤ ‖v‖ ^ 2 + q ^ 2 * (L⁻¹) ^ 2 := by linarith
    _ = _ := by ring

end bessel

end StepsPos
end IsingCompleteness
