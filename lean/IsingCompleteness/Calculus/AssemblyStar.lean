-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyProd

/-!
# Adjoints, the evolution in time, and functions on single components
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-! ### Regions -/

/-- Neighborhoods of cells lie in the balls of the estimates. -/
theorem cell_nbhd : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I), IsCell L B → ∀ w, InBalls (Real.exp (3 * L ^ (1 / 100 : ℝ))) (B.nbhd (2 * L ^ (1 / 4 : ℝ)) w) := by
  filter_upwards [ev_log (1 / 4) (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), ev_const (Real.log 3) one_pos (show (0 : ℝ) < 1 / 100 by norm_num), eventually_gt_atTop 0] with L h1 h2 h3 I B hB w
  have hu : 0 < L ^ (1 / 100 : ℝ) := by positivity
  have h4 : L ^ (1 / 4 : ℝ) ≤ Real.exp (1 / 4 * L ^ (1 / 100 : ℝ)) := by rw [Real.rpow_def_of_pos h3 (1 / 4 : ℝ)]; exact Real.exp_le_exp.2 (by linarith)
  rw [one_mul] at h2
  have h5 : (3 : ℝ) ≤ Real.exp (L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp (by norm_num)).1 h2
  have h6 : Real.exp (3 * L ^ (1 / 100 : ℝ)) = Real.exp (2 * L ^ (1 / 100 : ℝ)) * Real.exp (L ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have h7 : Real.exp (1 / 4 * L ^ (1 / 100 : ℝ)) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have h8 := Real.exp_pos (2 * L ^ (1 / 100 : ℝ))
  exact InBalls.mono (InBalls.nbhd (s := 2 * L ^ (1 / 4 : ℝ)) (show InBalls (Real.exp (2 * L ^ (1 / 100 : ℝ))) (B w) from hB w)) subset_rfl (by rw [h6]; nlinarith)

/-- The cells near a cell lie in the balls of the estimates. -/
theorem cell_near : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I), IsCell L B → ∀ (j : ℕ) (r : ℝ), 0 ≤ r → ∀ w, InBalls (Real.exp (3 * L ^ (1 / 100 : ℝ))) (cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) r w) := by
  obtain ⟨L₀, h⟩ := exists_scale_cell (2 * 𝒟.ε₁)
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop 0] with L hL hL0 I B hB j r hr w
  obtain ⟨z, hz⟩ := hB w
  refine ⟨z, ?_⟩
  rintro x ⟨p, hp, hx⟩
  obtain ⟨-, x', hx', y, hy, hxy⟩ := mem_near 𝒟 hp
  have h0 : 0 ≤ L ^ (7 / 20 : ℝ) := by positivity
  have h1 : dist x.2 ((𝒟.grid L j).z p) ≤ 𝒟.ε₁ * L / 2 - 1 * L ^ (7 / 20 : ℝ) := hx x.2 (by rw [dist_self]; exact hr)
  have h2 : dist x' ((𝒟.grid L j).z p) ≤ 𝒟.ε₁ * L / 2 - 1 * L ^ (7 / 20 : ℝ) := hx'
  have h3 : dist y (z x.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := hz hy
  have h4 := dist_triangle_right x.2 x' ((𝒟.grid L j).z p)
  have h5 := dist_triangle4 x.2 x' y (z x.1)
  have h6 := h L hL
  change dist x.2 (z x.1) ≤ _
  simp only at hxy
  linarith

/-- Larger regions have more cells. -/
theorem near_sub {L : ℝ} {j : ℕ} {ι : Type} [Fintype ι] {B B' : Set (ι × Plane)} (hB : B ⊆ B') (hf : Fintype.card ι ≤ P.n₀ → {p : ι × (𝒟.grid L j).Z | ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) B'}.Finite) :
    𝒟.near L j B ⊆ 𝒟.near L j B' := fun p hp => by
  obtain ⟨h1, x, hx, hxB⟩ := mem_near 𝒟 hp
  exact mem_near_of 𝒟 (hf h1) h1 ⟨x, hx, nbhd_mono le_rfl hB hxB⟩

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-! ### Adjoints -/

/-- **Adjoints**, tested with an arbitrary family. -/
theorem grid_adj (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (B' : Reg J) (v : T.Fam I) (b : T.Fam J) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → IsCell L B' → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (𝒟.reach * L) (B w)) o l → ∀ i, nbhd (𝒟.reach * L) {(t i, toPlane (l i).2.2)} ⊆ B' z) → Tame P 𝒟.reach L B' Ψ.adj →
      ‖⟪b, opGrid Em 𝒟 L B Ψ v⟫_ℂ - ⟪opGrid Em 𝒟 L B' Ψ.adj b, v⟫_ℂ‖ ≤ C * A * q * ‖b‖ * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  obtain ⟨c', hc', h₁⟩ := split_image Em 𝒟 hIn hω hmT hEq K hc
  obtain ⟨C, hC, h₁⟩ := h₁ N
  obtain ⟨C₂, hC₂, h₂⟩ := grid_sum Em 𝒟 hIn hω hmT K hc N
  have hc₃ : 0 < min c (1 / 2) := lt_min hc (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := sum_adj Em 𝒟 hIn hω hmT hEq K hc₃ N
  obtain ⟨C₀, hC₀, h₀⟩ := grid_norm₀ Em 𝒟 hIn hω hmT K
  set M : ℝ := ((P.grids : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨L₀, hall⟩ := eventually_atTop.1 ((((h₁.and h₂).and (h₃.and h₀)).and (((tgt_ok 𝒟).and (tgt_balls 𝒟)).and ((first_at Em 𝒟 hIn hω hmT).and (first_inner Em 𝒟 hmT hc')))).and
    (((step_le.and (Real.tendsto_log_atTop.eventually_ge_atTop 200)).and (rb_at.and (good_φ₁ 𝒟))).and ((exp_neg_pow N (cc_pos hc') 0).and (exp_neg_pow N hc (1 / 50)))))
  refine ⟨2 * C + M * C + C₂ + C₃ + 2 * C₀, L₀, fun L hL I J Ψ A B B' v b Y' q hΨ hB hB' hYP hv hsupp hTadj => ?_⟩
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃, h₀⟩, ⟨htgt, hballs⟩, hfirst, hinner⟩, ⟨⟨⟨hL1, hs4, h43, h37, hs0⟩, hlog⟩, hRb, hφ₁⟩, hexp, hexp'⟩ := hall L hL
  obtain ⟨Λ₁, -, hψ₁, -⟩ := hφ₁
  have hL0 : 0 < L := by linarith
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hr0 : 0 ≤ 𝒟.reach * L := (mul_pos (reach_pos 𝒟) hL0).le
  have hB1 : ∀ w, InBalls (Rb L) (B w) := hB.balls hL0.le
  have hB1' : ∀ w, InBalls (Rb L) (B' w) := hB'.balls hL0.le
  have hT₂ := tame_image hL1 hB' (inReg_of_nbhd hr0 hsupp)
  have hT₂' := hTadj.two (le_refl _) hL1
  have hΨ' := isSym_adj hΨ
  have hT := htgt L le_rfl I J B Ψ hΨ.occupied hT₂
  have hT' := htgt L le_rfl J I B' Ψ.adj hΨ'.occupied hT₂'
  set η := L ^ (-(N : ℝ)) with hη
  have hη0 : 0 < η := by positivity
  set l := L ^ (1 / 50 : ℝ) with hl
  have hl0 : 0 < l := by positivity
  have hb := norm_nonneg b
  set O := opGrid Em 𝒟 L B Ψ with hO
  have hD : 0 ≤ A * q * ‖b‖ * η := by positivity
  rcases lt_or_ge Y' 0 with hneg | hpos
  · have k1 := neg_small Em hneg hv
    have k2 : ‖v‖ * l ≤ q * η := by
      calc ‖v‖ * l ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) * l := mul_le_mul_of_nonneg_right k1 hl0.le
        _ = q * (l * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp' hq
    have k3 : ‖⟪b, O v⟫_ℂ‖ ≤ C₀ * (A * q * ‖b‖ * η) := by
      calc ‖⟪b, O v⟫_ℂ‖ ≤ ‖b‖ * (C₀ * A * l * ‖v‖) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h₀ I J B Ψ A hΨ hB1 hT v) hb)
        _ = C₀ * (A * ‖b‖ * (‖v‖ * l)) := by ring
        _ ≤ C₀ * (A * ‖b‖ * (q * η)) := by gcongr
        _ = _ := by ring
    have k4 : ‖⟪opGrid Em 𝒟 L B' Ψ.adj b, v⟫_ℂ‖ ≤ C₀ * (A * q * ‖b‖ * η) := by
      calc ‖⟪opGrid Em 𝒟 L B' Ψ.adj b, v⟫_ℂ‖ ≤ C₀ * A * l * ‖b‖ * ‖v‖ := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h₀ J I B' Ψ.adj A hΨ' hB1' hT' b) (norm_nonneg _))
        _ = C₀ * (A * ‖b‖ * (‖v‖ * l)) := by ring
        _ ≤ C₀ * (A * ‖b‖ * (q * η)) := by gcongr
        _ = _ := by ring
    have h5 : 0 ≤ (2 * C + M * C + C₂ + C₃) * (A * q * ‖b‖ * η) := by positivity
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ (2 * C + M * C + C₂ + C₃) * (A * q * ‖b‖ * η) + 2 * C₀ * (A * q * ‖b‖ * η) := by linarith
      _ = _ := by ring
  obtain ⟨u, r, hu, hr, hj⟩ := h₁ I J B Ψ A q Y' v hΨ hB1 hT hpos hYP hv
  have hen : (1 + 1 / Real.log L) * Y' ≤ 201 / 200 * P.Y := by
    have h1 : 1 / Real.log L ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hlog
    calc (1 + 1 / Real.log L) * Y' ≤ 201 / 200 * Y' := mul_le_mul_of_nonneg_right (by linarith) hpos
      _ ≤ _ := by linarith
  set b₁ := famMap T (fun w => 𝒟.first Em (B' w)) b with hb₁
  have nb₁ : ‖b₁‖ ≤ ‖b‖ := first_norm_le Em 𝒟 hψ₁ B' b
  have sb₁ := hfirst J B' b fun w => (hB1' w).mono subset_rfl (by linarith)
  have hr' : ∀ j ∈ Finset.range P.grids, ‖⟪b, r j⟫_ℂ - ⟪b₁, r j⟫_ℂ‖ ≤ C * (A * q * ‖b‖ * η) := by
    intro j hjg
    have hjg := Finset.mem_range.1 hjg
    have r3 : IsState Em c' L ((1 + 1 / Real.log L) * Y') (C * A * q) B' (r j) := (hj j hjg).2.2.1.mono hL0.le le_rfl le_rfl le_rfl (by
      rintro z x ⟨p, hp, hx⟩
      exact tl_reg 𝒟 hL0 hsupp hp x.2 (hx x.2 (by rw [dist_self]; positivity)))
    refine (hinner J B' b (r j) _ _ hen r3).trans ?_
    rw [Real.rpow_zero, one_mul] at hexp
    calc ‖b‖ * (C * A * q) * Real.exp (-(cc c' * L ^ (1 / 20 : ℝ))) ≤ ‖b‖ * (C * A * q) * η := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have t1 : ‖⟪b - b₁, O v - ∑ j ∈ Finset.range P.grids, r j⟫_ℂ‖ ≤ 2 * C * (A * q * ‖b‖ * η) := by
    calc _ ≤ (2 * ‖b‖) * (C * A * q * η) := (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (by linarith)) hr (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have t2 : ‖∑ j ∈ Finset.range P.grids, (⟪b, r j⟫_ℂ - ⟪b₁, r j⟫_ℂ)‖ ≤ M * (C * (A * q * ‖b‖ * η)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hr').trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have t3 : ‖⟪b₁, O v - opSum Em 𝒟 L B Ψ v⟫_ℂ‖ ≤ C₂ * (A * q * ‖b‖ * η) := by
    calc _ ≤ ‖b‖ * (C₂ * A * q * η) := (norm_inner_le_norm _ _).trans (mul_le_mul nb₁ (h₂ I J B Ψ A q Y' v hΨ hB1 hT (by linarith) hv) (norm_nonneg _) hb)
      _ = _ := by ring
  have t4 : ‖⟪b₁, opSum Em 𝒟 L B Ψ v⟫_ℂ - ⟪opSum Em 𝒟 L B' Ψ.adj b₁, v⟫_ℂ‖ ≤ C₃ * (A * q * ‖b‖ * η) := by
    refine (h₃ I J B B' Ψ A q ‖b‖ v b₁ hΨ ⟨hB1, hB1', hT, hT', hballs I J B Ψ hT₂, hballs J I B' Ψ.adj hT₂'⟩ (hv.mono hL0.le (min_le_left _ _) (by linarith) le_rfl fun w => Clus.subset_nbhd hs0.le _)
      (sb₁.mono hL0.le (min_le_right _ _) (by linarith) le_rfl fun _ => subset_rfl)).trans_eq ?_
    ring
  have e : ⟪b, O v⟫_ℂ - ⟪opGrid Em 𝒟 L B' Ψ.adj b, v⟫_ℂ = ⟪b - b₁, O v - ∑ j ∈ Finset.range P.grids, r j⟫_ℂ + ∑ j ∈ Finset.range P.grids, (⟪b, r j⟫_ℂ - ⟪b₁, r j⟫_ℂ) + ⟪b₁, O v - opSum Em 𝒟 L B Ψ v⟫_ℂ +
      (⟪b₁, opSum Em 𝒟 L B Ψ v⟫_ℂ - ⟪opSum Em 𝒟 L B' Ψ.adj b₁, v⟫_ℂ) := by
    have e1 : opGrid Em 𝒟 L B' Ψ.adj b = opSum Em 𝒟 L B' Ψ.adj b₁ := rfl
    rw [e1, Finset.sum_sub_distrib, ← inner_sum, ← inner_sum]
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t3)) t4).trans ?_)
  have h5 : 0 ≤ 2 * C₀ * (A * q * ‖b‖ * η) := by positivity
  calc _ ≤ 2 * C * (A * q * ‖b‖ * η) + M * (C * (A * q * ‖b‖ * η)) + C₂ * (A * q * ‖b‖ * η) + C₃ * (A * q * ‖b‖ * η) + 2 * C₀ * (A * q * ‖b‖ * η) := le_add_of_nonneg_right h5
    _ = _ := by ring

/-! ### The evolution in time -/

omit hIn hω hmT in
theorem evolF_norm_le {I : Idx} (τ : ℝ) (v : T.Fam I) : ‖T.evolF I τ v‖ ≤ ‖v‖ := by
  have h := famMap_norm_le (T := T) (I := I) (fun w => T.evol τ) zero_le_one (fun w x => by
    rw [one_mul]; exact (HT.norm_map_of_isometry _ (fun _ => T.U_norm _) x).le) v
  rwa [one_mul] at h

/-- **The evolution in time.** -/
theorem grid_flow (hEq : CutEq Em 𝒟 𝒟) {C₁ : ℝ} (hC₁κ : C₁ * 𝒟.ε₁ ≤ 𝒟.κ) (hflow : ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J)
      (A τ q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ → IsSym P K L A (Ψ.flow τ) → |τ| ≤ 1 → Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ → Reach 𝒟 𝒯 L 𝒩 𝒩' (Ψ.flow τ) → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) v →
      ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ (T.evolF I τ v) - T.evolF J τ (opCut Em 𝒟 𝒯 L 𝒩 𝒩' (Ψ.flow τ) v)‖ ≤ C * A * q * L ^ (-(N : ℝ)))
    (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A τ : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsSym P K L A (Ψ.flow τ) → |τ| ≤ 1 → IsCell L B → Tame P 𝒟.reach L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ → Tame P 𝒟.reach L B (Ψ.flow τ) → Y' ≤ P.Y → IsState Em c L Y' q B v →
      ‖opGrid Em 𝒟 L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.evolF I τ v) - T.evolF J τ (opGrid Em 𝒟 L B (Ψ.flow τ) v)‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  obtain ⟨c₃, hc₃, L₃, hm₃⟩ := state_motion Em hIn hω P.Y c hc
  obtain ⟨c₄, hc₄, L₄, hm₄⟩ := state_motion Em hIn hω (81 / 80 * P.Y) _ hc₂
  obtain ⟨C₂, hC₂, h₂⟩ := grid_sum Em 𝒟 hIn hω hmT K hc₃ N
  obtain ⟨C₃, hC₃, h₃⟩ := grid_sum Em 𝒟 hIn hω hmT K hc N
  obtain ⟨C₄, hC₄, h₄⟩ := sum_eq Em 𝒟 hIn hω hmT hEq K hc₄ N
  obtain ⟨C₅, L₅, h₅⟩ := hflow 𝒟 hC₁κ K _ hc₂ N
  obtain ⟨C₆, hC₆, h₆⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc₂ N
  obtain ⟨C₀, hC₀, h₀⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  set M : ℝ := ((P.grids : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨L₀, hall⟩ := eventually_atTop.1 ((((h₂.and h₃).and (h₄.and h₆)).and ((h₀.and (split_at Em 𝒟 hIn hω hmT hc)).and ((tgt_ok 𝒟).and ((near_short Em 𝒟 hIn hω hmT).and (near_fin_at 𝒟))))).and
    ((((eventually_ge_atTop L₃).and (eventually_ge_atTop L₄)).and ((eventually_ge_atTop L₅).and (step_le.and log_large))).and ((cell_nbhd.and (cell_near 𝒟)).and (self_exp.and (exp_neg_pow N hc₂ (1 / 50))))))
  refine ⟨C₂ + C₃ + 2 * C₀ + M * (2 * C₄ + 2 * |C₅| + 2 * C₆), L₀, fun L hL I J Ψ A τ B v Y' q hΨ hΨ' hτ hB hTΨ hTΨ' hYP hv => ?_⟩
  obtain ⟨⟨⟨⟨h₂, h₃⟩, h₄, h₆⟩, ⟨h₀, hsp⟩, htgt, hn, -, hfin⟩, ⟨⟨hL₃, hL₄⟩, hL₅, ⟨hL1, hs4, h43, h37, hs0⟩, hlog⟩, ⟨hcn, hcg⟩, hself, hexp⟩ := hall L hL
  have hL0 : 0 < L := by linarith
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hB1 : ∀ w, InBalls (Rb L) (B w) := hB.balls hL0.le
  set B₂ : Reg I := Reg.nbhd (L ^ (1 / 4 : ℝ)) B with hB₂
  have hu0 : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  have hB12 : ∀ w, InBalls (Rb L) (B₂ w) := fun w => (hcn I B hB w).mono (nbhd_mono (by linarith) subset_rfl) (Real.exp_le_exp.2 (by linarith))
  have hT := htgt L le_rfl I J B₂ Ψ hΨ.occupied (hTΨ.two le_rfl hL1)
  have hT' := htgt L le_rfl I J B (Ψ.flow τ) hΨ'.occupied (hTΨ'.two le_rfl hL1)
  set η := L ^ (-(N : ℝ)) with hη
  have hη0 : 0 < η := by positivity
  set U := T.evolF I τ with hU
  set U' := T.evolF J τ with hU'
  have hvs : IsState Em c L Y' q (B.nbhd (L ^ (1 / 4 : ℝ))) v := hv.mono hL0.le le_rfl le_rfl le_rfl fun w => Clus.subset_nbhd hs0.le _
  have hUv := hm₃ L hL₃ I B v Y' q τ (fun w => (hcn I B hB w).mono (Clus.subset_nbhd (by positivity) _) le_rfl) hYP hτ hv
  have t1 := h₂ I J B₂ Ψ A q Y' (U v) hΨ hB12 hT (by linarith) hUv
  have t2 : ‖U' (opGrid Em 𝒟 L B (Ψ.flow τ) v) - U' (opSum Em 𝒟 L B (Ψ.flow τ) v)‖ ≤ C₃ * A * q * η := by
    rw [← map_sub]
    exact (evolF_norm_le τ _).trans (h₃ I J B (Ψ.flow τ) A q Y' v hΨ' hB1 hT' (by linarith) hv)
  obtain ⟨u, hu, hu'⟩ := hsp I B v Y' q hB1 (by linarith) hvs
  have he : (1 + 1 / (8 * Real.log L)) * Y' ≤ 81 / 80 * P.Y := (gain_le hY.le hYP hlog).trans (by linarith)
  have hterm : ∀ j < P.grids, ‖((opSum Em 𝒟 L B₂ Ψ).comp U) (u j) - (U'.comp (opSum Em 𝒟 L B (Ψ.flow τ))) (u j)‖ ≤ (2 * C₄ + 2 * |C₅| + 2 * C₆) * (A * q * η) := by
    intro j hj
    obtain ⟨u1, u2, -⟩ := hu' j hj
    obtain ⟨n1, n2⟩ := hn I B hB1 j
    have hsub : ∀ w, 𝒟.near L j (B w) ⊆ 𝒟.near L j (B₂ w) := fun w => near_sub 𝒟 (Clus.subset_nbhd hs0.le _) fun hι => hfin (I.ι w) (B₂ w) j (hB12 w) hι
    set ℳ : Lists (𝒟.grid L j) J := fun z => tl 𝒟 L j B₂ Ψ z ∪ tl 𝒟 L j B (Ψ.flow τ) z with hℳ
    have m1 : Short L ℳ := Half.union (hT j hj).2 (hT' j hj).2
    have r1 : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) ℳ Ψ := Reach.mono (hT j hj).1 hsub fun _ => Finset.subset_union_left
    have r2 : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) ℳ (Ψ.flow τ) := Reach.mono (hT' j hj).1 (fun _ => subset_rfl) fun _ => Finset.subset_union_right
    have g1 := hm₄ L hL₄ I _ (u j) _ (2 * q) τ (hcg I B hB j (L ^ (1 / 3 : ℝ)) (by positivity)) he hτ u1
    have g2 := hm₄ L hL₄ I _ (u j) _ (2 * q) τ (hcn I B hB) he hτ u2
    have a1 := h₄ L (𝒟.grid L j) I J B₂ (fun w => 𝒟.near L j (B w)) ℳ Ψ A (2 * q) _ (U (u j)) le_rfl (by linarith) n1 n2.short m1 hΨ hΨ hB12 hT r1 (he.trans (by linarith))
      (g2.mono hL0.le le_rfl le_rfl le_rfl fun w => (nbhd_nbhd _ _ _).trans (nbhd_mono (by linarith) (Clus.subset_nbhd hs0.le _)))
      (g1.mono hL0.le le_rfl le_rfl le_rfl (cellReg_nbhd (𝒯 := 𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (by linarith)))
    have shr : ∀ {r : ℝ}, r ≤ L ^ (1 / 3 : ℝ) → ∀ w, cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (L ^ (1 / 3 : ℝ)) w ⊆ cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) r w := fun hr w =>
      (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (by linarith) w)
    have a2 := h₅ L hL₅ (𝒟.grid L j) I J (fun w => 𝒟.near L j (B w)) ℳ Ψ A τ (2 * q) (u j) n1 n2.short m1 hΨ hΨ' hτ r1 r2 (u1.mono hL0.le le_rfl (he.trans (by linarith)) le_rfl (shr (by linarith)))
    have a3 := h₆ I J B (Ψ.flow τ) A (2 * q) _ (u j) j hj hΨ' hB1 hT' (he.trans (by linarith)) (u2.mono hL0.le le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl) (u1.mono hL0.le le_rfl le_rfl le_rfl (shr (by linarith)))
    rw [opCut_enlarge Em 𝒟 (hT' j hj).1 r2, norm_sub_rev] at a3
    have a3' := (evolF_norm_le (T := T) (I := J) τ _).trans a3
    rw [map_sub] at a3'
    have a2' : C₅ * A * (2 * q) * η ≤ |C₅| * A * (2 * q) * η := by gcongr; exact le_abs_self C₅
    have e : ((opSum Em 𝒟 L B₂ Ψ).comp U) (u j) - (U'.comp (opSum Em 𝒟 L B (Ψ.flow τ))) (u j) = (opSum Em 𝒟 L B₂ Ψ (U (u j)) - opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) ℳ Ψ (U (u j))) +
        (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) ℳ Ψ (U (u j)) - U' (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) ℳ (Ψ.flow τ) (u j))) +
        (U' (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) ℳ (Ψ.flow τ) (u j)) - U' (opSum Em 𝒟 L B (Ψ.flow τ) (u j))) := by
      simp only [ContinuousLinearMap.comp_apply]; abel
    rw [e]
    refine (norm_add₃_le.trans (add_le_add (add_le_add a1 (a2.trans a2')) a3')).trans_eq ?_
    ring
  have t3 := sum_err ((opSum Em 𝒟 L B₂ Ψ).comp U) (U'.comp (opSum Em 𝒟 L B (Ψ.flow τ))) P.grids v u (a := C₀ * A * L ^ (1 / 50 : ℝ)) (b := C₀ * A * L ^ (1 / 50 : ℝ))
    (fun x => (h₀ L I J B₂ Ψ A le_rfl hself hΨ hB12 hT (U x)).trans (mul_le_mul_of_nonneg_left (evolF_norm_le τ x) (by positivity)))
    (fun x => (evolF_norm_le τ _).trans (h₀ L I J B (Ψ.flow τ) A le_rfl hself hΨ' hB1 hT' x)) (by positivity) hu hterm
  have t4 : (C₀ * A * L ^ (1 / 50 : ℝ) + C₀ * A * L ^ (1 / 50 : ℝ)) * (q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) ≤ 2 * C₀ * (A * q * η) := by
    calc _ = 2 * C₀ * (A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
  have e : opGrid Em 𝒟 L B₂ Ψ (U v) - U' (opGrid Em 𝒟 L B (Ψ.flow τ) v) = (opGrid Em 𝒟 L B₂ Ψ (U v) - opSum Em 𝒟 L B₂ Ψ (U v)) + (((opSum Em 𝒟 L B₂ Ψ).comp U) v - (U'.comp (opSum Em 𝒟 L B (Ψ.flow τ))) v) -
      (U' (opGrid Em 𝒟 L B (Ψ.flow τ) v) - U' (opSum Em 𝒟 L B (Ψ.flow τ) v)) := by
    simp only [ContinuousLinearMap.comp_apply]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 (t3.trans (add_le_add t4 le_rfl)))) t2).trans_eq ?_)
  ring

/-! ### Functions on single components -/

/-- **Operators that are functions of the generators in every component**: if the operators of all cuttings agree with the operators `D`, the operators of the grids agree with them. -/
theorem grid_diag (hEq : CutEq Em 𝒟 𝒟) (R : ∀ I : Idx, (∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) → (T.Fam I →L[ℂ] T.Fam I) → Prop) (K : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hR : ∀ᶠ L : ℝ in atTop, ∀ I f D, R I f D → IsSym P K L 1 (Sym.diag f)) (hRD : ∀ I f D, R I f D → ∀ x, ‖D x‖ ≤ b * ‖x‖)
    (hcut : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (D : T.Fam I →L[ℂ] T.Fam I) (q : ℝ) (v : T.Fam I), R I f D → CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 →
      IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v → ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag f) v - D v‖ ≤ C * q * L ^ (-(N : ℝ)))
    {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (D : T.Fam I →L[ℂ] T.Fam I) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), R I f D → IsCell L B → Y' ≤ P.Y →
      IsState Em c L Y' q B v → ‖opGrid Em 𝒟 L B (Sym.diag f) v - D v‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  obtain ⟨C₂, hC₂, h₂⟩ := grid_sum Em 𝒟 hIn hω hmT K hc N
  obtain ⟨C₃, hC₃, h₃⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc₂ N
  obtain ⟨C₄, L₄, h₄⟩ := hcut _ hc₂ N
  obtain ⟨C₀, hC₀, h₀⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  obtain ⟨L₅, hdiag⟩ := Tame.diag P 𝒟.reach (reach_pos 𝒟).le
  set M : ℝ := ((P.grids : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨L₀, hall⟩ := eventually_atTop.1 ((((h₂.and h₃).and (h₀.and hR)).and (((eventually_ge_atTop L₄).and (eventually_ge_atTop L₅)).and ((split_at Em 𝒟 hIn hω hmT hc).and (tgt_ok 𝒟)))).and
    (((near_short Em 𝒟 hIn hω hmT).and (step_le.and log_large)).and (self_exp.and ((exp_neg_pow N hc₂ (1 / 50)).and (exp_neg_pow N hc₂ 0)))))
  refine ⟨C₂ + (C₀ + b) + M * (2 * C₃ + 2 * |C₄|), L₀, fun L hL I f D B v Y' q hf hB hYP hv => ?_⟩
  obtain ⟨⟨⟨⟨h₂, h₃⟩, h₀, hR⟩, ⟨hL₄, hL₅⟩, hsp, htgt⟩, ⟨hn, ⟨hL1, hs4, h43, h37, hs0⟩, hlog⟩, hself, hexp, hexp'⟩ := hall L hL
  have hL0 : 0 < L := by linarith
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hB1 : ∀ w, InBalls (Rb L) (B w) := hB.balls hL0.le
  have hΨ := hR I f D hf
  have hT := htgt L le_rfl I I B (Sym.diag f) hΨ.occupied ((hdiag L hL₅ I B f hB).two le_rfl hL1)
  set η := L ^ (-(N : ℝ)) with hη
  have hη0 : 0 < η := by positivity
  have hvs : IsState Em c L Y' q (B.nbhd (L ^ (1 / 4 : ℝ))) v := hv.mono hL0.le le_rfl le_rfl le_rfl fun w => Clus.subset_nbhd hs0.le _
  have t1 := h₂ I I B (Sym.diag f) 1 q Y' v hΨ hB1 hT (by linarith) hv
  obtain ⟨u, hu, hu'⟩ := hsp I B v Y' q hB1 (by linarith) hvs
  have he : (1 + 1 / (8 * Real.log L)) * Y' ≤ 41 / 40 * P.Y := (gain_le hY.le hYP hlog).trans (by linarith)
  have hterm : ∀ j < P.grids, ‖opSum Em 𝒟 L B (Sym.diag f) (u j) - D (u j)‖ ≤ (2 * C₃ + 2 * |C₄|) * (q * η) := by
    intro j hj
    obtain ⟨u1, u2, -⟩ := hu' j hj
    obtain ⟨n1, n2⟩ := hn I B hB1 j
    have shr : ∀ {r : ℝ}, r ≤ L ^ (1 / 3 : ℝ) → ∀ w, cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (L ^ (1 / 3 : ℝ)) w ⊆ cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) r w := fun hr w =>
      (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (by linarith) w)
    have a1 := h₃ I I B (Sym.diag f) 1 (2 * q) _ (u j) j hj hΨ hB1 hT he (u2.mono hL0.le le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl) (u1.mono hL0.le le_rfl le_rfl le_rfl (shr (by linarith)))
    have a2 := h₄ L hL₄ (𝒟.grid L j) I (fun w => 𝒟.near L j (B w)) f D (2 * q) (u j) hf n1 n2.short (u1.mono hL0.le le_rfl he le_rfl (shr (by linarith)))
    have r1 : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (fun w => 𝒟.near L j (B w)) (Sym.diag f) := by
      intro w z n o k t l ho hl i
      unfold OpData.blk at hl
      have b1 := right_ne_zero_of_mul hl
      unfold Sym.diag at b1
      by_cases hwz : w = z
      · subst hwz
        have b2 : o = t := by
          by_contra hne
          exact b1 (by simp [hne])
        rw [← b2]; exact ho i
      · exact absurd (by simp [hwz]) b1
    rw [opCut_enlarge Em 𝒟 (hT j hj).1 r1] at a1
    have a2' : C₄ * (2 * q) * η ≤ |C₄| * (2 * q) * η := by gcongr; exact le_abs_self C₄
    refine (norm_sub_le_norm_sub_add_norm_sub _ (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (fun w => 𝒟.near L j (B w)) (Sym.diag f) (u j)) _).trans ((add_le_add a1 (a2.trans a2')).trans_eq ?_)
    ring
  have t3 := sum_err (opSum Em 𝒟 L B (Sym.diag f)) D P.grids v u (a := C₀ * 1 * L ^ (1 / 50 : ℝ)) (b := b) (fun x => h₀ L I I B (Sym.diag f) 1 le_rfl hself hΨ hB1 hT x) (hRD I f D hf) (by positivity) hu hterm
  have t4 : (C₀ * 1 * L ^ (1 / 50 : ℝ) + b) * (q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) ≤ (C₀ + b) * (q * η) := by
    rw [Real.rpow_zero, one_mul] at hexp'
    calc _ = C₀ * (q * (L ^ (1 / 50 : ℝ) * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ))))) + b * (q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ C₀ * (q * η) + b * (q * η) := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hq) hC₀) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp' hq) hb)
      _ = _ := by ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (opSum Em 𝒟 L B (Sym.diag f) v) _).trans ((add_le_add t1 (t3.trans (add_le_add t4 le_rfl))).trans_eq ?_)
  ring

end IsingCompleteness.Asm
