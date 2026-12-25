-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsFlow
public import IsingCompleteness.Calculus.Special
public import IsingCompleteness.Calculus.Norms
public import IsingCompleteness.Calculus.Scales

/-!
# The calculus exists

The operators of the grids `opGrid` have all the properties that the structure `Calculus` asks for, and the calculi for different parameters agree where both are defined.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The calculus for one set of parameters, with the operators of the grids. -/
theorem exists_calculus_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P : CalcParam} (hm : P.m = T.m) (C₀ : ℝ) (h₀ : ∀ 𝒟 : OpData P, C₀ * 𝒟.ε₁ ≤ 𝒟.κ → Asm.CutEq Em 𝒟 𝒟) :
    ∃ 𝒟 : OpData P, C₀ * 𝒟.ε₁ ≤ 𝒟.κ ∧ ∃ 𝒦 : Calculus Em P, ∀ (I J : Idx) (L : ℝ) (B : Reg I) (Ψ : Sym I J), 𝒦.op L B Ψ = opGrid Em 𝒟 L B Ψ := by
  obtain ⟨C₁, k₁, h₁⟩ := opCut_comp Em hIn hω hm
  obtain ⟨C₂, k₂, h₂⟩ := opCut_one Em hIn hω hm
  obtain ⟨C₃, k₃, h₃⟩ := opCut_flow Em hIn hω hm
  obtain ⟨C₄, k₄, h₄⟩ := opGrid_norm Em hIn hω hm
  obtain ⟨C₅, k₅, h₅⟩ := opGrid_nonneg Em hIn hω hm
  obtain ⟨C₆, k₆, h₆⟩ := opGrid_scale Em hIn hω hm
  obtain ⟨C₇, k₇, h₇⟩ := opGrid_relabel Em hIn hω hm
  obtain ⟨C₈, k₈, h₈⟩ := opGrid_one_point Em hIn hω hm
  obtain ⟨C₉, k₉, h₉⟩ := opGrid_boost_comm Em hIn hω hm
  have k₀ := abs_nonneg C₀
  obtain ⟨𝒟, h𝒟⟩ := Asm.exists_data P (|C₀| + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉) (by linarith)
  have g₀ : C₀ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith [le_abs_self C₀])
  have g₁ : C₁ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₂ : C₂ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₃ : C₃ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₄ : C₄ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₅ : C₅ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₆ : C₆ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₇ : C₇ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₈ : C₈ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have g₉ : C₉ * 𝒟.ε₁ ≤ 𝒟.κ := h𝒟 _ (by linarith)
  have hEq := h₀ 𝒟 g₀
  refine ⟨𝒟, g₀, {
    op := fun L B Ψ => opGrid Em 𝒟 L B Ψ
    r₀ := 𝒟.reach
    r₀_pos := Asm.reach_pos 𝒟
    r₀_small := Asm.reach_le 𝒟
    add := fun K => ?_
    smul := fun K => ?_
    component := fun K => ?_
    motion := fun c hc => ?_
    localize := fun K c hc => Asm.grid_localize Em 𝒟 hIn hω hm hEq K hc
    far := fun K c hc => ?_
    region := fun K c hc N => ?_
    comp := fun K c hc => ?_
    comp_disjoint := fun K c hc N => ?_
    adj := fun K c hc => ?_
    norm_le := h₄ 𝒟 g₄
    nonneg := h₅ 𝒟 g₅
    flow := fun K c hc => ?_
    unit := fun c hc N => Asm.grid_unit Em 𝒟 hIn hω hm hEq (fun c hc N => (h₂ 𝒟 g₂ c hc N).1) hc N
    totals := fun k h c hc N => Asm.grid_totals Em 𝒟 hIn hω hm hEq h (fun c hc N => (h₂ 𝒟 g₂ c hc N).2 k h) hc N
    scale := fun K c hc N => by
      obtain ⟨C, L₀, h⟩ := h₆ 𝒟 g₆ K c hc N
      exact ⟨C, L₀, fun L hL L' I J Ψ A B v Y' q a1 a2 a3 a4 a5 a6 => h L hL L' I J Ψ A B v Y' q a1 a2 a3 a4 a5 (a6 L le_rfl a1) (a6 L' a1 le_rfl) a6⟩
    relabel := h₇ 𝒟 g₇
    one_point := h₈ 𝒟 g₈
    boost_comm := h₉ 𝒟 g₉ }, fun _ _ _ _ _ => rfl⟩
  · obtain ⟨L₀, h⟩ := eventually_atTop.1 ((Asm.grid_add Em 𝒟 hIn hω hm K).and (Asm.prep 𝒟))
    refine ⟨L₀, fun L hL I J B Ψ Φ A A' hΨ hΦ hB hT hT' => ?_⟩
    obtain ⟨h1, -, h2⟩ := h L hL
    exact h1 I J B Ψ Φ A A' hΨ hΦ (h2 I J B Ψ K A _ le_rfl hΨ hB hT).1 (h2 I J B Ψ K A _ le_rfl hΨ hB hT).2 (h2 I J B Φ K A' _ le_rfl hΦ hB hT').2
  · obtain ⟨L₀, h⟩ := eventually_atTop.1 ((Asm.grid_smul Em 𝒟 hIn hω hm K).and (Asm.prep 𝒟))
    refine ⟨L₀, fun L hL I J B a Ψ A hΨ hB hT => ?_⟩
    obtain ⟨h1, -, h2⟩ := h L hL
    exact h1 I J B a Ψ A hΨ (h2 I J B Ψ K A _ le_rfl hΨ hB hT).1 (h2 I J B Ψ K A _ le_rfl hΨ hB hT).2
  · obtain ⟨L₀, h⟩ := eventually_atTop.1 ((Asm.grid_component Em 𝒟 hIn hω hm K).and (Asm.prep 𝒟))
    refine ⟨L₀, fun L hL I J B Ψ A w z x hΨ hB hT => ?_⟩
    obtain ⟨h1, -, h2⟩ := h L hL
    exact h1 I J B Ψ A w z x hΨ (h2 I J B Ψ K A _ le_rfl hΨ hB hT).1 (h2 I J B Ψ K A _ le_rfl hΨ hB hT).2
  · obtain ⟨c', hc', L₀, h⟩ := state_motion Em hIn hω P.Y c hc
    refine ⟨c', hc', max L₀ 0, fun L hL I B v Y' q τ hB hY hτ hv => h L ((le_max_left _ _).trans hL) I B v Y' q τ (fun w => ?_) hY hτ hv⟩
    have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
    have h1 : 0 ≤ L ^ (1 / 100 : ℝ) := Real.rpow_nonneg hL0 _
    exact Asm.InBalls.mono (A := B w) (hB w) subset_rfl (Real.exp_le_exp.2 (by linarith))
  · refine ⟨1, one_pos, 1, 1, fun L hL I J Ψ A B v Y' q hΨ hB hT hY hv hfar => ?_⟩
    have hq := (norm_nonneg v).trans hv.norm
    have hA := hΨ.amp
    change ‖opGrid Em 𝒟 L B Ψ v‖ ≤ _
    rw [Asm.grid_far Em 𝒟 (by linarith) fun w z n o t l h1 h2 => hfar w z n o t l h1 h2, ContinuousLinearMap.zero_apply, norm_zero]
    positivity
  · obtain ⟨C, L₀, h⟩ := Asm.grid_two Em 𝒟 hIn hω hm 𝒟 hm hEq hEq hEq K hc N
    exact ⟨C, L₀, fun L hL I J Ψ A B B' v Y' q hΨ hB hB' hT hT' hY hv hv' => h L hL I J Ψ A B B' v Y' q _ _ le_rfl le_rfl hΨ hΨ hB hB' hT hT' hY hY hv hv'⟩
  · obtain ⟨C, L₀, h⟩ := Asm.grid_comp Em 𝒟 hIn hω hm hEq g₁ h₁ K hc 0
    exact ⟨C, L₀, fun L hL I J J' Ψ Φ A A' B B' v Y' q hΨ hΦ hB hB' hY hv hs hT => (h L hL I J J' Ψ Φ A A' B B' v Y' q hΨ hΦ hB hB' hY hv hs hT).1⟩
  · obtain ⟨C, L₀, h⟩ := Asm.grid_comp Em 𝒟 hIn hω hm hEq g₁ h₁ K hc N
    exact ⟨C, L₀, fun L hL I J J' Ψ Φ A A' B B' v Y' q hΨ hΦ hB hB' hY hv hs hT hd => (h L hL I J J' Ψ Φ A A' B B' v Y' q hΨ hΦ hB hB' hY hv hs hT).2 hd⟩
  · obtain ⟨C, L₀, h⟩ := Asm.grid_adj Em 𝒟 hIn hω hm hEq K hc 1
    refine ⟨|C|, max L₀ 1, fun L hL I J Ψ A B B' v b Y' q hΨ hB hB' hY hv hs hT => ?_⟩
    have h1 := h L ((le_max_left _ _).trans hL) I J Ψ A B B' v b Y' q hΨ hB hB' hY hv hs hT
    have hq := (norm_nonneg v).trans hv.norm
    have ha : 0 ≤ A * q * ‖b‖ := mul_nonneg (mul_nonneg hΨ.amp hq) (norm_nonneg _)
    have h2 := Asm.le_weak (C := C) (a := A * q * ‖b‖) (s := 1 / 2) (t := ((1 : ℕ) : ℝ)) ((le_max_right _ _).trans hL) ha (by norm_num) (h1.trans_eq (by ring))
    refine h2.trans_eq ?_
    ring
  · obtain ⟨C, L₀, h⟩ := Asm.grid_flow Em 𝒟 hIn hω hm hEq g₃ h₃ K hc 2
    refine ⟨|C|, max L₀ 1, fun L hL I J Ψ A τ B v Y' q hΨ hΨ' hτ hB hT hT' hY hv => ?_⟩
    have h1 := h L ((le_max_left _ _).trans hL) I J Ψ A τ B v Y' q hΨ hΨ' hτ hB hT hT' hY hv
    have hq := (norm_nonneg v).trans hv.norm
    have h2 := Asm.le_weak (C := C) (a := A * q) (s := 3 / 2) (t := ((2 : ℕ) : ℝ)) ((le_max_right _ _).trans hL) (mul_nonneg hΨ.amp hq) (by norm_num) (h1.trans_eq (by ring))
    refine h2.trans_eq ?_
    ring

/-- **The construction of the calculus** (Sections 5.1 to 5.6 and 6.2 to 6.3 of the paper), for all parameters at once. -/
theorem exists_calculus_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ 𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P, Compatible Em 𝒦 := by
  obtain ⟨C₀, -, hEq⟩ := opCut_eq Em hIn hω
  choose 𝒟 h𝒟 𝒦 h𝒦 using fun (P : CalcParam) (hm : P.m = T.m) => exists_calculus_one Em hIn hω hm (C₀ P) fun 𝒟 h => hEq P P hm hm 𝒟 𝒟 h h
  refine ⟨𝒦, fun P P' h h' K c hc N => ?_⟩
  obtain ⟨C, L₀, h1⟩ := Asm.grid_two Em (𝒟 P h) hIn hω h (𝒟 P' h') h' (hEq P P h h _ _ (h𝒟 P h) (h𝒟 P h)) (hEq P P' h h' _ _ (h𝒟 P h) (h𝒟 P' h')) (hEq P' P' h' h' _ _ (h𝒟 P' h') (h𝒟 P' h')) K hc N
  refine ⟨C, L₀, fun L hL I J Ψ A B v Y' q hΨ hΨ' hB hT hT' hY hY' hv => ?_⟩
  rw [h𝒦, h𝒦]
  exact h1 L hL I J Ψ A B B v Y' q _ _ (Asm.reach_le _) (Asm.reach_le _) hΨ hΨ' hB hB hT hT' hY hY' hv hv

end

end IsingCompleteness
