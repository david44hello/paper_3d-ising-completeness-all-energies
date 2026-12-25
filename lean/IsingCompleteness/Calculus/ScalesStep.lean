-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesPart
public import IsingCompleteness.Calculus.ScalesState
public import IsingCompleteness.Calculus.ScalesTgt

/-!
# One step in the scale

The operators of the grids at the scales `M` and `R`, `M ≤ R ≤ 2 M`, on a state near the regions at the scale `M`. The state is split into parts that are good for one grid of the scale `M` each. On a part both operators are operators of this one cutting, at the scales `R` and `M`, and these
agree by `opCut_eq`. The rest is exponentially small, so it is a state on all regions, and the same comparison applies to it.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Scales

/-- The cells of the grids of the scale `M` fit to all scales `s ≥ M` with errors at the scale `d ≤ 2 M`. -/
theorem grid_fine {P : CalcParam} (𝒟 : OpData P) {M s d : ℝ} (hM : 1 ≤ M) (hs : M ≤ s) (hd0 : 0 ≤ d) (hd : d ≤ 2 * M) (j : ℕ) : CutFine (𝒟.grid M j) 𝒟.ε₁ s d := by
  have hε := 𝒟.ε₁_pos
  have hM0 : 0 < M := by linarith
  have h := gridCut_fits (𝒟.ε₁ * M) (1 * M ^ (7 / 20 : ℝ)) (𝒟.ε₁ * M * j / P.grids, 𝒟.ε₁ * M * j / P.grids) (by positivity) (by positivity)
  have h1 : d ^ (1 / 3 : ℝ) ≤ 2 * (1 * M ^ (7 / 20 : ℝ)) := by
    calc d ^ (1 / 3 : ℝ) ≤ (2 * M) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hd0 hd (by norm_num)
      _ = 2 ^ (1 / 3 : ℝ) * M ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hM0.le
      _ ≤ 2 ^ (1 : ℝ) * M ^ (7 / 20 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (Real.rpow_le_rpow_of_exponent_le hM (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_one, one_mul]
  exact ⟨fun c x hx => (h.small c hx).trans (mul_le_mul_of_nonneg_left hs hε.le), fun c c' hc x hx y hy => h1.trans (h.apart c c' hc x hx y hy)⟩

theorem isCell_mono {I : Idx} {B : Reg I} {L M : ℝ} (hL : 0 ≤ L) (hM : L ≤ M) (h : IsCell L B) : IsCell M B := fun w => by
  obtain ⟨z, hz⟩ := h w
  refine ⟨z, fun x hx => (hz hx).trans (Real.exp_le_exp.2 ?_)⟩
  have := Real.rpow_le_rpow hL hM (show (0 : ℝ) ≤ 1 / 100 by norm_num)
  linarith

theorem short_mono {𝒯 : Cutting} {I : Idx} {𝒩 : Lists 𝒯 I} {L M : ℝ} (hL : 0 ≤ L) (hM : L ≤ M) (h : Short L 𝒩) : Short M 𝒩 := fun w =>
  (h w).trans (Real.exp_le_exp.2 (Real.rpow_le_rpow hL hM (by norm_num)))

theorem cellReg_mono (𝒯 : Cutting) {I : Idx} (𝒩 : Lists 𝒯 I) {r r' : ℝ} (h : r' ≤ r) (w : I.W) : cellReg 𝒯 𝒩 r w ⊆ cellReg 𝒯 𝒩 r' w := by
  rintro x ⟨c, hc, hy⟩
  exact ⟨c, hc, fun y hxy => hy y (hxy.trans h)⟩

theorem nbhd_mono' {I : Idx} (B : Reg I) {s t : ℝ} (h : s ≤ t) (w : I.W) : Reg.nbhd s B w ⊆ Reg.nbhd t B w := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, hy, hxy.trans h⟩

/-- Rates at two scales of bounded ratio. -/
theorem rate_le {c M R : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hR0 : 0 ≤ R) (hR : R ≤ 2 * M) : c / 2 * R ^ (1 / 20 : ℝ) ≤ c * M ^ (1 / 20 : ℝ) := by
  have h1 : R ^ (1 / 20 : ℝ) ≤ 2 * M ^ (1 / 20 : ℝ) := by
    calc R ^ (1 / 20 : ℝ) ≤ (2 * M) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow hR0 hR (by norm_num)
      _ = 2 ^ (1 / 20 : ℝ) * M ^ (1 / 20 : ℝ) := Real.mul_rpow (by norm_num) hM
      _ ≤ 2 ^ (1 : ℝ) * M ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  calc c / 2 * R ^ (1 / 20 : ℝ) ≤ c / 2 * (2 * M ^ (1 / 20 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **One step for a state that is good for one grid.** -/
theorem step_part (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M ≥ L₀, ∀ (R : ℝ) (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (x : T.Fam I)
    (q E : ℝ) (j : ℕ), M ≤ R → R ≤ 2 * M → IsSym P K M A Ψ → IsSym P K R A Ψ → IsCell M B → Tame P 𝒟.reach M B Ψ → Tame P 𝒟.reach R B Ψ → j < P.grids → E ≤ 41 / 40 * P.Y → IsState Em c M E q (Reg.nbhd (2 * M ^ (1 / 4 : ℝ)) B) x →
      IsState Em c M E q (cellReg (𝒟.grid M j) (nearL 𝒟 M j B) (M ^ (1 / 3 : ℝ))) x → ‖opSum Em 𝒟 R B Ψ x - opSum Em 𝒟 M B Ψ x‖ ≤ C * A * q * M ^ (-(N : ℝ)) := by
  obtain ⟨C₂, hC₂, h₂⟩ := opSum_eq_part Em (P := P) hIn hω hm
  obtain ⟨C₃, hC₃, h₃⟩ := opCut_eq Em hIn hω
  refine ⟨max C₂ (C₃ P), hC₂.trans (le_max_left _ _), fun 𝒟 h𝒟 K c hc N => ?_⟩
  have hε := 𝒟.ε₁_pos
  have h𝒟₂ : C₂ * 𝒟.ε₁ ≤ 𝒟.κ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le).trans h𝒟
  have h𝒟₃ : C₃ P * 𝒟.ε₁ ≤ 𝒟.κ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le).trans h𝒟
  obtain ⟨Ca, La, ha⟩ := h₂ 𝒟 h𝒟₂ K (c / 2) (by positivity) N
  obtain ⟨Cb, Lb, hb⟩ := h₃ P P hm hm 𝒟 𝒟 h𝒟₃ h𝒟₃ K (c / 2) (by positivity) N
  obtain ⟨Lg, hg⟩ := grid_ok 𝒟
  obtain ⟨Lt, ht⟩ := exists_tgt 𝒟
  refine ⟨2 * |Ca| + |Cb|, max 1 (max (max La Lb) (max Lg Lt)), by positivity, fun M hM R I J Ψ A B x q E j hMR hRM hΨ hΨ' hB hT hT' hj hE hx hx' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hM
  obtain ⟨hM1, ⟨hMa, hMb⟩, hMg, hMt⟩ := hM
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := by linarith
  have hA := hΨ.amp
  have hq : 0 ≤ q := (norm_nonneg x).trans hx.norm
  set 𝒯 := 𝒟.grid M j with h𝒯
  set 𝒩 : Lists 𝒯 I := nearL 𝒟 M j B with h𝒩
  have hs𝒩 : Short M 𝒩 := (hg M hMg I B (fun w => by
    obtain ⟨z, hz⟩ := hB w
    refine ⟨z, fun y hy => (hz hy).trans (Real.exp_le_exp.2 ?_)⟩
    have : 0 ≤ M ^ (1 / 100 : ℝ) := by positivity
    linarith) j hj).2
  obtain ⟨ℳ, hsℳ, hrℳ⟩ := ht M hMt M I J B Ψ j le_rfl (by linarith) hΨ.occupied hT
  obtain ⟨ℳ', hsℳ', hrℳ'⟩ := ht M hMt R I J B Ψ j hMR hRM hΨ.occupied hT'
  have k3 : 0 ≤ M ^ (1 / 3 : ℝ) := by positivity
  have k3' : R ^ (1 / 3 : ℝ) ≤ 2 * M ^ (1 / 3 : ℝ) := by
    calc R ^ (1 / 3 : ℝ) ≤ (2 * M) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hR0.le hRM (by norm_num)
      _ = 2 ^ (1 / 3 : ℝ) * M ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hM0.le
      _ ≤ 2 ^ (1 : ℝ) * M ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  have k4 : 0 ≤ M ^ (1 / 4 : ℝ) := by positivity
  have k4' : M ^ (1 / 4 : ℝ) ≤ R ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hM0.le hMR (by norm_num)
  have hrM : c / 2 * M ^ (1 / 20 : ℝ) ≤ c * M ^ (1 / 20 : ℝ) := rate_le hc.le hM0.le hM0.le (by linarith)
  have hrR : c / 2 * R ^ (1 / 20 : ℝ) ≤ c * M ^ (1 / 20 : ℝ) := rate_le hc.le hM0.le hR0.le hRM
  -- the operator at the scale `M`
  have e1 := ha M hMa 𝒯 I J B 𝒩 ℳ Ψ A q E x (grid_fine 𝒟 hM1 le_rfl hM0.le (by linarith) j) hs𝒩 hsℳ hΨ hB hT hrℳ hE
    (state_mono hx hrM le_rfl le_rfl (nbhd_mono' B (by linarith))) (state_mono hx' hrM le_rfl le_rfl (cellReg_mono 𝒯 𝒩 (by linarith)))
  -- the operator at the scale `R`
  have e2 := ha R (hMa.trans hMR) 𝒯 I J B 𝒩 ℳ' Ψ A q E x (grid_fine 𝒟 hM1 hMR hR0.le hRM j) (short_mono hM0.le hMR hs𝒩) (short_mono hM0.le hMR hsℳ') hΨ' (isCell_mono hM0.le hMR hB) hT' hrℳ' hE
    (state_mono hx hrR le_rfl le_rfl (nbhd_mono' B (by linarith))) (state_mono hx' hrR le_rfl le_rfl (cellReg_mono 𝒯 𝒩 (by linarith)))
  -- one cutting at two scales
  have hx8 : IsState Em (c / 2) M E q (cellReg 𝒯 𝒩 (M ^ (1 / 3 : ℝ) / 8)) x := state_mono hx' hrM le_rfl le_rfl (cellReg_mono 𝒯 𝒩 (by linarith))
  have e3 := hb M hMb R 𝒯 𝒯 I J 𝒩 𝒩 ℳ' ℳ Ψ A q E x hMR hRM (grid_fine 𝒟 hM1 hMR hM0.le (by linarith) j) (grid_fine 𝒟 hM1 le_rfl hM0.le (by linarith) j) hs𝒩 hsℳ' hs𝒩 hsℳ hΨ hΨ' hΨ hrℳ' hrℳ
    (Or.inl (by rwa [min_self])) hx8 hx8
  have hMN : 0 < M ^ (-(N : ℝ)) := by positivity
  have hRN : R ^ (-(N : ℝ)) ≤ M ^ (-(N : ℝ)) := Real.rpow_le_rpow_of_nonpos hM0 hMR (by simp)
  have hRN0 : 0 < R ^ (-(N : ℝ)) := by positivity
  have f1 : Ca * A * q * M ^ (-(N : ℝ)) ≤ |Ca| * A * q * M ^ (-(N : ℝ)) := by gcongr; exact le_abs_self _
  have f2 : Ca * A * q * R ^ (-(N : ℝ)) ≤ |Ca| * A * q * M ^ (-(N : ℝ)) := by
    refine mul_le_mul ?_ hRN hRN0.le (by positivity)
    gcongr; exact le_abs_self _
  have f3 : Cb * A * q * M ^ (-(N : ℝ)) ≤ |Cb| * A * q * M ^ (-(N : ℝ)) := by gcongr; exact le_abs_self _
  have e : opSum Em 𝒟 R B Ψ x - opSum Em 𝒟 M B Ψ x = (opSum Em 𝒟 R B Ψ x - opCut Em 𝒟 𝒯 R 𝒩 ℳ' Ψ x) + (opCut Em 𝒟 𝒯 R 𝒩 ℳ' Ψ x - opCut Em 𝒟 𝒯 M 𝒩 ℳ Ψ x) - (opSum Em 𝒟 M B Ψ x - opCut Em 𝒟 𝒯 M 𝒩 ℳ Ψ x) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (e2.trans f2) (e3.trans f3))) (e1.trans f1)).trans_eq ?_)
  ring

/-- **One step for a state near the regions.** -/
theorem one_step (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ M ≥ L₀, ∀ (R : ℝ) (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (y : T.Fam I)
    (q : ℝ), M ≤ R → R ≤ 2 * M → IsSym P K M A Ψ → IsSym P K R A Ψ → IsCell M B → Tame P 𝒟.reach M B Ψ → Tame P 𝒟.reach R B Ψ → IsState Em c M (81 / 80 * P.Y) q (Reg.nbhd (M ^ (1 / 4 : ℝ)) B) y →
      ‖opSum Em 𝒟 R B Ψ y - opSum Em 𝒟 M B Ψ y‖ ≤ C * A * q * M ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := step_part Em (P := P) hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 K c hc N => ?_⟩
  obtain ⟨c', hc', L₂, h₂⟩ := grids_split Em 𝒟 hIn hω hm c hc
  obtain ⟨C, L₃, hC, h₃⟩ := h₁ 𝒟 h𝒟 K c' hc' N
  obtain ⟨L₄, h₄⟩ := eventually_atTop.1 (Real.tendsto_log_atTop.eventually_ge_atTop (11 : ℝ))
  refine ⟨(2 * P.grids + 1) * C, max 1 (max L₂ (max L₃ L₄)), by positivity, fun M hM R I J Ψ A B y q hMR hRM hΨ hΨ' hB hT hT' hy => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hM
  obtain ⟨hM1, hM2, hM3, hM4⟩ := hM
  have hM0 : 0 < M := by linarith
  have hA := hΨ.amp
  have hq : 0 ≤ q := (norm_nonneg y).trans hy.norm
  have hY := Y_pos P
  have hlog := h₄ M hM4
  have hE : (1 + 1 / (8 * Real.log M)) * (81 / 80 * P.Y) ≤ 41 / 40 * P.Y := by
    have h5 : 1 / (8 * Real.log M) ≤ 1 / 88 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  obtain ⟨u, hu, hu'⟩ := h₂ M hM2 I B y (81 / 80 * P.Y) q hB le_rfl hy
  have hstep : ∀ j ∈ Finset.range P.grids, ‖opSum Em 𝒟 R B Ψ (u j) - opSum Em 𝒟 M B Ψ (u j)‖ ≤ C * A * (2 * q) * M ^ (-(N : ℝ)) := fun j hj => by
    obtain ⟨k1, k2, -⟩ := hu' j (Finset.mem_range.1 hj)
    exact h₃ M hM3 R I J Ψ A B (u j) (2 * q) _ j hMR hRM hΨ hΨ' hB hT hT' (Finset.mem_range.1 hj) hE k2 k1
  set r : T.Fam I := y - ∑ j ∈ Finset.range P.grids, u j with hr
  have hocc : ∀ w, T.Occupied (r w) := fun w => by
    have e1 : r w = y w - ∑ j ∈ Finset.range P.grids, u j w := by
      rw [hr, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
    change T.occ (r w) = r w
    rw [e1, map_sub, map_sum, show T.occ (y w) = y w from hy.occupied w]
    congr 1
    exact Finset.sum_congr rfl fun j hj => (hu' j (Finset.mem_range.1 hj)).1.occupied w
  have hrs : ∀ (Y' : ℝ) (B' : Reg I), IsState Em c' M Y' q B' r := fun Y' B' => state_small hq (by positivity) B' hocc hu
  have hr' := h₃ M hM3 R I J Ψ A B r q (81 / 80 * P.Y) 0 hMR hRM hΨ hΨ' hB hT hT' (by unfold CalcParam.grids; omega) (by linarith) (hrs _ _) (hrs _ _)
  have e : opSum Em 𝒟 R B Ψ y - opSum Em 𝒟 M B Ψ y = ∑ j ∈ Finset.range P.grids, (opSum Em 𝒟 R B Ψ (u j) - opSum Em 𝒟 M B Ψ (u j)) + (opSum Em 𝒟 R B Ψ r - opSum Em 𝒟 M B Ψ r) := by
    rw [hr, Finset.sum_sub_distrib, map_sub, map_sub, map_sum, map_sum]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hstep)) hr').trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end

/-- **The sum over the steps.** -/
theorem telescope {X : Type} [NormedAddCommGroup X] (f : ℝ → X) {a L L' : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (h : ∀ M R, L ≤ M → M ≤ R → R ≤ 2 * M → R ≤ L' → ‖f R - f M‖ ≤ a / M) (hLL : L ≤ L') : ‖f L' - f L‖ ≤ 3 * a / L := by
  have key : ∀ n : ℕ, ∀ M, L ≤ M → M ≤ L' → M ≤ 2 ^ n * L → ‖f M - f L‖ ≤ a * (3 / L - 2 / M) := by
    intro n
    induction n with
    | zero =>
      intro M h1 _ h3
      have hM : M = L := le_antisymm (by simpa using h3) h1
      rw [hM, sub_self, norm_zero]
      refine mul_nonneg ha ?_
      rw [← sub_div]; positivity
    | succ n ih =>
      intro M h1 h2 h3
      have hM0 : 0 < M := hL.trans_le h1
      rcases le_total M (2 * L) with h4 | h4
      · refine (h L M le_rfl h1 h4 h2).trans ?_
        have h5 : 2 / M ≤ 2 / L := div_le_div_of_nonneg_left (by norm_num) hL h1
        have h6 : 1 / L ≤ 3 / L - 2 / M := by
          have : 3 / L = 1 / L + 2 / L := by rw [← add_div]; norm_num
          linarith
        calc a / L = a * (1 / L) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 ha
      · have h5 := ih (M / 2) (by linarith) (by linarith) (by rw [pow_succ] at h3; linarith)
        have h6 := h (M / 2) M (by linarith) (by linarith) (by linarith) h2
        have e : f M - f L = (f M - f (M / 2)) + (f (M / 2) - f L) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ((add_le_add h6 h5).trans_eq ?_)
        field_simp
        ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L' / L) (one_lt_two : (1 : ℝ) < 2)
  refine (key n L' hLL le_rfl ((div_le_iff₀ hL).1 hn.le)).trans ?_
  have h1 : 0 ≤ 2 / L' := div_nonneg (by norm_num) (hL.le.trans hLL)
  calc a * (3 / L - 2 / L') ≤ a * (3 / L) := mul_le_mul_of_nonneg_left (by linarith) ha
    _ = _ := by ring

end Scales

end IsingCompleteness
