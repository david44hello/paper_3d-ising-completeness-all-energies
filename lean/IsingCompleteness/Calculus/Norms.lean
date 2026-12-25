-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsPos
public import IsingCompleteness.Calculus.NormsOne

/-!
# Norms and positivity of the operators of the calculus

The first step makes a state `v₁` from every vector `v`. By `Nrm.one_cut` it is up to `C ‖v‖ L^{-1/10}` a state `u` on the cells of one cutting, and `opSum` has a norm of at most `C A L^{1/50}`. So both theorems follow from `opCut_pos` for this cutting.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **Norms**, on all vectors. -/
theorem opGrid_norm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ K : ℕ → ℝ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A s : ℝ) (B : Reg I),
    IsSym P K L A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ → Ψ.SupLE P s → ‖opGrid Em 𝒟 L B Ψ‖ ≤ s + C * A * L ^ (-(P.δ / 4)) := by
  obtain ⟨C₁, hC₁, hEq⟩ := opCut_eq Em hIn hω
  refine ⟨C₁ P, hC₁ P, fun 𝒟 h𝒟 K => ?_⟩
  have hE : Nrm.CutEq Em 𝒟 𝒟 := fun K c hc N => hEq P P hm hm 𝒟 𝒟 h𝒟 h𝒟 K c hc N
  obtain ⟨C₂, hC₂, hbd⟩ := Nrm.opSum_bd Em 𝒟 hIn hω hm K
  obtain ⟨c, hc, C₃, hC₃, hcut⟩ := Nrm.one_cut Em 𝒟 hIn hω hm hE K
  obtain ⟨C₄, L₄, hpos⟩ := opCut_pos Em 𝒟 hIn hω hm K c hc
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hbd.and (hcut.and ((eventually_ge_atTop L₄).and (eventually_ge_atTop 1))))
  refine ⟨C₂ * C₃ + C₃ + |C₄|, L₀, fun L hL I J Ψ A s B hΨ hB hT hs => ?_⟩
  obtain ⟨hbd, hcut, hL4, hL1⟩ := hL₀ L hL
  have hL0 : 0 < L := by linarith
  have hA := hΨ.amp
  have hs0 := hs.1
  obtain ⟨p1, p2, p3⟩ := Nrm.pow_err P hL1
  have p1 := p1.trans p3
  have p2 := p2.trans p3
  set D := L ^ (-(P.δ / 4)) with hD
  have hD0 : 0 < D := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨𝒯, 𝒩, ℳ, u, h⟩ := hcut I J B Ψ A v hΨ hB hT
  set v₁ := famMap T (fun w => 𝒟.first Em (B w)) v with hv₁
  have hℳ : Short L ℳ := fun z => (h.tgt z).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith)
  have k1 := (hpos L hL4 𝒯 I J 𝒩 ℳ A ‖v‖ u h.fine h.src hℳ h.state).2 Ψ s hΨ hs
  have k2 := hbd I J B Ψ A hΨ hB hT (v₁ - u)
  have k3 := h.close
  have k4 := h.op
  have e1 : opGrid Em 𝒟 L B Ψ v = opSum Em 𝒟 L B Ψ (v₁ - u) + (opSum Em 𝒟 L B Ψ u - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u) + opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u := by
    have : opGrid Em 𝒟 L B Ψ v = opSum Em 𝒟 L B Ψ v₁ := rfl
    rw [this, map_sub]; abel
  have k5 : ‖opSum Em 𝒟 L B Ψ (v₁ - u)‖ ≤ C₂ * C₃ * A * ‖v‖ * D := by
    refine k2.trans ?_
    calc C₂ * A * L ^ (1 / 50 : ℝ) * ‖v₁ - u‖ ≤ C₂ * A * L ^ (1 / 50 : ℝ) * (C₃ * ‖v‖ * L ^ (-(1 / 10) : ℝ)) := by gcongr
      _ = C₂ * C₃ * A * ‖v‖ * (L ^ (1 / 50 : ℝ) * L ^ (-(1 / 10) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have k6 : ‖opSum Em 𝒟 L B Ψ u - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u‖ ≤ C₃ * A * ‖v‖ * D := k4.trans (by gcongr)
  have k7 : ‖opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u‖ ≤ (s + |C₄| * A * D) * ‖v‖ := k1.trans (by gcongr; exact le_abs_self C₄)
  rw [e1]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add k5 k6) k7).trans_eq ?_)
  ring

/-- **Positivity.** -/
theorem opGrid_nonneg (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ K : ℕ → ℝ, ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (Ψ : Sym I I) (A : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ → Y' ≤ P.Y → IsState Em c L Y' q B v → Ψ.Nonneg P → -(C * A * q ^ 2 * L ^ (-(P.δ / 2))) ≤ (⟪v, opGrid Em 𝒟 L B Ψ v⟫_ℂ).re := by
  obtain ⟨C₁, hC₁, hEq⟩ := opCut_eq Em hIn hω
  refine ⟨C₁ P, hC₁ P, fun 𝒟 h𝒟 K c₀ hc₀ => ?_⟩
  have hE : Nrm.CutEq Em 𝒟 𝒟 := fun K c hc N => hEq P P hm hm 𝒟 𝒟 h𝒟 h𝒟 K c hc N
  obtain ⟨C₂, hC₂, hbd⟩ := Nrm.opSum_bd Em 𝒟 hIn hω hm K
  obtain ⟨c, hc, C₃, hC₃, hcut⟩ := Nrm.one_cut Em 𝒟 hIn hω hm hE K
  obtain ⟨C₄, L₄, hpos⟩ := opCut_pos Em 𝒟 hIn hω hm K c hc
  obtain ⟨C₅, L₅, hsrc⟩ := opCut_src Em 𝒟 hIn hω hm K c hc 1
  obtain ⟨L₆, hadj⟩ := opCut_adj Em 𝒟 hIn hω hm K
  obtain ⟨-, -, -, -, hfirst⟩ := first_state Em 𝒟 hIn hω hm
  obtain ⟨c₇, hc₇, L₇, hfirst⟩ := hfirst c₀ hc₀
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hbd.and (hcut.and ((eventually_ge_atTop L₄).and ((eventually_ge_atTop L₅).and ((eventually_ge_atTop L₆).and ((eventually_ge_atTop L₇).and
    ((Nrm.exp_neg_pow 1 hc₇ (1 / 50)).and (eventually_ge_atTop 1))))))))
  refine ⟨C₂ + 2 * (C₂ * C₃) + C₃ + |C₅| + |C₄|, L₀, fun L hL I Ψ A B v Y' q hΨ hB hT hY hv hΨ0 => ?_⟩
  obtain ⟨hbd, hcut, hL4, hL5, hL6, hL7, hexp, hL1⟩ := hL₀ L hL
  have hL0 : 0 < L := by linarith
  have hA := hΨ.amp
  obtain ⟨p1, p2, -⟩ := Nrm.pow_err P hL1
  rw [Nat.cast_one] at hexp
  have hexp := hexp.trans p2
  set D := L ^ (-(P.δ / 2)) with hD
  have hD0 : 0 < D := by positivity
  have hvq := hv.norm
  have hq : 0 ≤ q := (norm_nonneg v).trans hvq
  obtain ⟨𝒯, 𝒩, ℳ, u, h⟩ := hcut I I B Ψ A v hΨ hB hT
  have hv1 := hfirst L hL7 I B v q hB (hv.nrm_mono hL0.le le_rfl hY le_rfl fun w => subset_rfl)
  set v₁ := famMap T (fun w => 𝒟.first Em (B w)) v with hv₁
  set F := opSum Em 𝒟 L B Ψ with hF
  have hbd : ∀ x, ‖F x‖ ≤ C₂ * A * L ^ (1 / 50 : ℝ) * ‖x‖ := hbd I I B Ψ A hΨ hB hT
  have hu : ‖u‖ ≤ q := h.state.norm.trans hvq
  have hv₁q : ‖v₁‖ ≤ q := h.first_le.trans hvq
  have hcl : ‖v₁ - u‖ ≤ C₃ * q * L ^ (-(1 / 10) : ℝ) := h.close.trans (by gcongr)
  -- the list of the new cells contains the old cells
  classical
  let ℳ₂ : Lists 𝒯 I := fun w => ℳ w ∪ 𝒩 w
  have hℳ₂ : Short L ℳ₂ := fun w => by
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · have h1 : ((ℳ w ∪ 𝒩 w).card : ℝ) ≤ (ℳ w).card + (𝒩 w).card := by exact_mod_cast Finset.card_union_le _ _
      have h2 := h.tgt w
      have h3 := h.src_half w hw
      change ((ℳ w ∪ 𝒩 w).card : ℝ) ≤ _
      linarith
    · change ((ℳ w ∪ 𝒩 w).card : ℝ) ≤ _
      rw [h.tgt_empty w hw, Finset.empty_union]
      exact h.src w
  have hR₂ : Reach 𝒟 𝒯 L 𝒩 ℳ₂ Ψ := Nrm.Reach.mono h.reach (fun _ => subset_rfl) fun _ => Finset.subset_union_left
  have hG : opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ = opCut Em 𝒟 𝒯 L 𝒩 ℳ₂ Ψ := Nrm.opCut_enlarge Em 𝒟 h.reach hR₂
  have hmove : ‖⟪u, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u⟫_ℂ - ⟪u, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ u⟫_ℂ‖ ≤ |C₅| * A * q ^ 2 * D := by
    have e1 : ⟪u, opCut Em 𝒟 𝒯 L 𝒩 ℳ₂ Ψ u⟫_ℂ = ⟪opCut Em 𝒟 𝒯 L ℳ₂ 𝒩 Ψ.adj u, u⟫_ℂ := by
      rw [← hadj L hL6 𝒯 I I 𝒩 ℳ₂ Ψ A h.fine h.src hℳ₂ hΨ, ContinuousLinearMap.adjoint_inner_left]
    have e2 : ⟪u, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ u⟫_ℂ = ⟪opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ.adj u, u⟫_ℂ := by
      rw [← hadj L hL6 𝒯 I I 𝒩 𝒩 Ψ A h.fine h.src h.src hΨ, ContinuousLinearMap.adjoint_inner_left]
    have k1 := hsrc L hL5 𝒯 I I 𝒩 ℳ₂ 𝒩 Ψ.adj A ‖v‖ u h.fine h.src hℳ₂ h.src (fun _ => Finset.subset_union_right) (Nrm.isSym_adj hΨ) h.state
    rw [Nat.cast_one] at k1
    rw [hG, e1, e2, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖opCut Em 𝒟 𝒯 L ℳ₂ 𝒩 Ψ.adj u - opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ.adj u‖ * ‖u‖ ≤ (|C₅| * A * q * D) * q := by
          refine mul_le_mul (k1.trans ?_) hu (norm_nonneg _) (by positivity)
          gcongr
          exact le_abs_self C₅
      _ = _ := by ring
  have hlast := (hpos L hL4 𝒯 I I 𝒩 𝒩 A ‖v‖ u h.fine h.src h.src h.state).1 Ψ hΨ hΨ0
  have hlast' : -(|C₄| * A * q ^ 2 * D) ≤ (⟪u, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ u⟫_ℂ).re := by
    refine le_trans (neg_le_neg ?_) hlast
    gcongr
    exact le_abs_self C₄
  -- the errors
  have t1 : ‖⟪v - v₁, F v₁⟫_ℂ‖ ≤ C₂ * A * q ^ 2 * D := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev]
    calc ‖v₁ - v‖ * ‖F v₁‖ ≤ (q * Real.exp (-(c₇ * L ^ (1 / 20 : ℝ)))) * (C₂ * A * L ^ (1 / 50 : ℝ) * q) :=
          mul_le_mul hv1 ((hbd v₁).trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = C₂ * A * q ^ 2 * (L ^ (1 / 50 : ℝ) * Real.exp (-(c₇ * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := by gcongr
  have t2 : ‖⟪v₁ - u, F v₁⟫_ℂ‖ ≤ C₂ * C₃ * A * q ^ 2 * D := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖v₁ - u‖ * ‖F v₁‖ ≤ (C₃ * q * L ^ (-(1 / 10) : ℝ)) * (C₂ * A * L ^ (1 / 50 : ℝ) * q) :=
          mul_le_mul hcl ((hbd v₁).trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = C₂ * C₃ * A * q ^ 2 * (L ^ (1 / 50 : ℝ) * L ^ (-(1 / 10) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have t3 : ‖⟪u, F (v₁ - u)⟫_ℂ‖ ≤ C₂ * C₃ * A * q ^ 2 * D := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖u‖ * ‖F (v₁ - u)‖ ≤ q * (C₂ * A * L ^ (1 / 50 : ℝ) * (C₃ * q * L ^ (-(1 / 10) : ℝ))) :=
          mul_le_mul hu ((hbd _).trans (by gcongr)) (norm_nonneg _) hq
      _ = C₂ * C₃ * A * q ^ 2 * (L ^ (1 / 50 : ℝ) * L ^ (-(1 / 10) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have t4 : ‖⟪u, F u - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u⟫_ℂ‖ ≤ C₃ * A * q ^ 2 * D := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖u‖ * ‖F u - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u‖ ≤ q * (C₃ * A * q * D) := mul_le_mul hu (h.op.trans (by gcongr)) (norm_nonneg _) hq
      _ = _ := by ring
  have e : ⟪v, opGrid Em 𝒟 L B Ψ v⟫_ℂ = ⟪v - v₁, F v₁⟫_ℂ + ⟪v₁ - u, F v₁⟫_ℂ + ⟪u, F (v₁ - u)⟫_ℂ + ⟪u, F u - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u⟫_ℂ +
      (⟪u, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u⟫_ℂ - ⟪u, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ u⟫_ℂ) + ⟪u, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ u⟫_ℂ := by
    have : opGrid Em 𝒟 L B Ψ v = F v₁ := rfl
    rw [this, map_sub, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hre : ∀ x : ℂ, -‖x‖ ≤ x.re := fun x => (abs_le.1 (Complex.abs_re_le_norm x)).1
  rw [e]
  simp only [Complex.add_re]
  have r1 := hre ⟪v - v₁, F v₁⟫_ℂ
  have r2 := hre ⟪v₁ - u, F v₁⟫_ℂ
  have r3 := hre ⟪u, F (v₁ - u)⟫_ℂ
  have r4 := hre ⟪u, F u - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u⟫_ℂ
  have r5 := hre (⟪u, opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ u⟫_ℂ - ⟪u, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ u⟫_ℂ)
  have e2 : (C₂ + 2 * (C₂ * C₃) + C₃ + |C₅| + |C₄|) * A * q ^ 2 * D =
      C₂ * A * q ^ 2 * D + C₂ * C₃ * A * q ^ 2 * D + C₂ * C₃ * A * q ^ 2 * D + C₃ * A * q ^ 2 * D + |C₅| * A * q ^ 2 * D + |C₄| * A * q ^ 2 * D := by ring
  rw [e2]
  linarith

end

end IsingCompleteness
