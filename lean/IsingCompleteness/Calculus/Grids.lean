-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyEq
public import IsingCompleteness.Calculus.StepsTwo

/-!
# The operators of the calculus as sums over grids

`opGrid = opSum ∘ first`: the first step makes a state near the regions from every vector, and `opSum` writes a state as a sum of states that are good for one of finitely many grids each.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### The sum over the grids -/

/-- The list of the grid `j` for the regions `B`. -/
noncomputable def nearL (𝒟 : OpData P) (L : ℝ) (j : ℕ) {I : Idx} (B : Reg I) : Lists (𝒟.grid L j) I := fun w => 𝒟.near L j (B w)

/-- The grids fit to the scale, and the lists are short. -/
theorem grid_ok (𝒟 : OpData P) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I), (∀ w, ∃ z : I.ι w → Plane, B w ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ))}) → ∀ j < P.grids, CutFine (𝒟.grid L j) 𝒟.ε₁ L L ∧ Short L (nearL 𝒟 L j B) := by
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (Asm.num_at (2 * P.n₀ + 2) 𝒟.ε₁_pos P.n₀)
  refine ⟨L₀, fun L hL I B hB j _ => ?_⟩
  obtain ⟨hL1, -, -, -, -, -, n6, n7⟩ := h L hL
  have hL0 : 0 < L := by linarith
  have h6 := n6 L le_rfl
  refine ⟨Asm.fine_grid 𝒟 hL1 le_rfl h6 j, fun w => ?_⟩
  have hu : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  have h2 : Real.exp (3 * L ^ (1 / 100 : ℝ)) ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (3 * L ^ (1 / 100 : ℝ)) + 𝒟.ε₁ * L ≤ (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) * (𝒟.ε₁ * L) := by nlinarith [Real.exp_pos (4 * L ^ (1 / 100 : ℝ))]
  have h1 : ((𝒟.near L j (B w)).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) := Asm.near_card 𝒟 (by positivity) fun hι =>
    Asm.short_near 𝒟 hL0 h6 (by positivity) h3 n7 j (Asm.InBalls.nbhd (hB w)) hι
  exact h1.trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith)

/-- **The first step** turns every vector into a state near the regions, and it changes states with energies at most `P.Y` by an exponentially small part only. -/
theorem first_state (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ c₀ > 0, ∃ L₀ : ℝ, (∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I), IsCell L B →
    IsState Em c₀ L (81 / 80 * P.Y) ‖v‖ (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (famMap T (fun w => 𝒟.first Em (B w)) v)) ∧
      ∀ c > 0, ∃ c' > 0, ∃ L₁ : ℝ, ∀ L ≥ L₁, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (q : ℝ), IsCell L B → IsState Em c L P.Y q B v → ‖famMap T (fun w => 𝒟.first Em (B w)) v - v‖ ≤ q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := by
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (((Asm.first_at Em 𝒟 hIn hω hm).and Asm.rb_at).and (eventually_ge_atTop 1))
  refine ⟨1 / 2, by norm_num, L₀, fun L hL I B v hB => ?_, fun c hc => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h L hL
    have h4 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
    exact (h1 I B v fun w => (hB.balls (by linarith) w).mono subset_rfl (by linarith)).mono (by linarith) le_rfl (by linarith [Asm.P_Y_pos P]) le_rfl fun _ => subset_rfl
  · obtain ⟨L₁, h⟩ := eventually_atTop.1 (Asm.first_sub Em 𝒟 hm hc)
    exact ⟨Asm.cc c, Asm.cc_pos hc, L₁, fun L hL I B v q _ hv => h L hL I B v P.Y q (by linarith [Asm.P_Y_pos P]) hv⟩

/-- The first step changes states with energies a little above `P.Y` by an exponentially small part only. -/
theorem first_state_room (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∀ c > 0, ∃ c' > 0, ∃ L₁ : ℝ, ∀ L ≥ L₁, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (q : ℝ), IsCell L B →
    IsState Em c L (201 / 200 * P.Y) q B v → ‖famMap T (fun w => 𝒟.first Em (B w)) v - v‖ ≤ q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := by
  intro c hc
  obtain ⟨L₁, h⟩ := eventually_atTop.1 (Asm.first_sub Em 𝒟 hm hc)
  exact ⟨Asm.cc c, Asm.cc_pos hc, L₁, fun L hL I B v q _ hv => h L hL I B v _ q le_rfl hv⟩

/-- **Every state is a sum of states that are good for one grid each**, with the energy of the state, and the parts stay good for every other cutting for which the state is good. -/
theorem grids_split (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∀ c > 0, ∃ c' > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ 81 / 80 * P.Y → IsState Em c L Y' q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) v →
    ∃ u : ℕ → T.Fam I, ‖v - ∑ j ∈ Finset.range P.grids, u j‖ ≤ q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ∧ ∀ j < P.grids, IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (cellReg (𝒟.grid L j) (nearL 𝒟 L j B) (L ^ (1 / 3 : ℝ))) (u j) ∧
      IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (Reg.nbhd (2 * L ^ (1 / 4 : ℝ)) B) (u j) ∧
        ∀ (𝒯 : Cutting) (𝒩 : Lists 𝒯 I) (r : ℝ), 𝒯.Fits (Real.exp (L ^ (1 / 30 : ℝ))) (L ^ (1 / 3 : ℝ)) → Short L 𝒩 → 0 ≤ r → IsState Em c L Y' q (cellReg 𝒯 𝒩 (r + L ^ (1 / 4 : ℝ))) v → IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (cellReg 𝒯 𝒩 r) (u j) := by
  intro c hc
  obtain ⟨L₀, h⟩ := eventually_atTop.1 ((Asm.split_at Em 𝒟 hIn hω hm hc).and (eventually_ge_atTop 1))
  refine ⟨Asm.cc (Asm.cc c), Asm.cc_pos (Asm.cc_pos hc), L₀, fun L hL I B v Y' q hB hY hv => ?_⟩
  obtain ⟨h1, h2⟩ := h L hL
  obtain ⟨u, hu, hu'⟩ := h1 I B v Y' q (fun w => hB.balls (by linarith) w) hY hv
  refine ⟨u, hu, fun j hj => ⟨(hu' j hj).1, (hu' j hj).2.1, fun 𝒯 𝒩 r _ _ _ hv' => ?_⟩⟩
  exact ((hu' j hj).2.2 _ hv').mono (by linarith) le_rfl le_rfl le_rfl (Asm.cellReg_nbhd 𝒩 le_rfl)

/-- **The operator of the grids is the operator of every cutting** for which the state is good. -/
theorem opSum_eq (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C₁ : CalcParam → ℝ, (∀ P, 1 ≤ C₁ P) ∧ ∀ (P P' : CalcParam) (_ : P.m = T.m) (_ : P'.m = T.m) (𝒟 : OpData P) (𝒟' : OpData P'), C₁ P * 𝒟.ε₁ ≤ 𝒟.κ → C₁ P' * 𝒟'.ε₁ ≤ 𝒟'.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀,
    ∀ (𝒯 : Cutting) (I J : Idx) (B : Reg I) (𝒩 : Lists 𝒯 I) (ℳ : Lists 𝒯 J) (Ψ : Sym I J) (A q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟'.ε₁ L L → Short L 𝒩 → Short L ℳ → IsSym P K L A Ψ → IsSym P' K L A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ → Reach 𝒟' 𝒯 L 𝒩 ℳ Ψ →
      IsState Em c L (81 / 80 * min P.Y P'.Y) q (Reg.nbhd (2 * L ^ (1 / 4 : ℝ)) B) v → IsState Em c L (81 / 80 * min P.Y P'.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) v →
        ‖opSum Em 𝒟 L B Ψ v - opCut Em 𝒟' 𝒯 L 𝒩 ℳ Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := opCut_eq Em hIn hω
  refine ⟨C₁, hC₁, fun P P' hm hm' 𝒟 𝒟' h1 h2 K c hc N => ?_⟩
  obtain ⟨C, -, h3⟩ := Asm.sum_cut Em 𝒟 hIn hω hm 𝒟' hm' (h P P hm hm 𝒟 𝒟 h1 h1) (h P P' hm hm' 𝒟 𝒟' h1 h2) K hc N
  obtain ⟨L₀, h4⟩ := eventually_atTop.1 ((h3.and (Asm.tgt_ok 𝒟)).and (eventually_ge_atTop 1))
  refine ⟨C, L₀, fun L hL 𝒯 I J B 𝒩 ℳ Ψ A q v h𝒯 h𝒩 hℳ hΨ hΨ' hB hT hR hv hv' => ?_⟩
  obtain ⟨⟨k1, k2⟩, hL1⟩ := h4 L hL
  exact k1 𝒯 I J B 𝒩 ℳ Ψ A q v h𝒯 h𝒩 hℳ hΨ hΨ' (fun w => hB.balls (by linarith) w) (k2 L le_rfl I J B Ψ hΨ.occupied (hT.two le_rfl hL1)) hR hv hv'

end

end IsingCompleteness
