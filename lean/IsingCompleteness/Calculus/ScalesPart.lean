-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Grids
public import IsingCompleteness.Calculus.ScalesAsmSum

/-!
# The operator of the grids on the parts of a state

`opSum_eq` with a little more room, for one set of data: the parts that `grids_split` gives live on `Reg.nbhd (2 * L ^ (1 / 4)) B` and have energies a little above `81 / 80 P.Y`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Scales

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **The operator of the grids is the operator of every cutting** for which the state is good, with room for the parts of `grids_split`. -/
theorem opSum_eq_part (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀,
    ∀ (𝒯 : Cutting) (I J : Idx) (B : Reg I) (𝒩 : Lists 𝒯 I) (ℳ : Lists 𝒯 J) (Ψ : Sym I J) (A q E : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L ℳ → IsSym P K L A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ → Reach 𝒟 𝒯 L 𝒩 ℳ Ψ → E ≤ 41 / 40 * P.Y →
      IsState Em c L E q (Reg.nbhd (3 * L ^ (1 / 4 : ℝ)) B) v → IsState Em c L E q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 7)) v →
        ‖opSum Em 𝒟 L B Ψ v - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₃, hC₃, h₃⟩ := opCut_eq Em hIn hω
  refine ⟨C₃ P, hC₃ P, fun 𝒟 h𝒟 K c hc N => ?_⟩
  have hEq : ScA.CutEq Em 𝒟 𝒟 := h₃ P P hm hm 𝒟 𝒟 h𝒟 h𝒟
  obtain ⟨C, -, h⟩ := ScA.sum_eq Em 𝒟 hIn hω hm hEq K hc N
  obtain ⟨L₀, h₀⟩ := eventually_atTop.1 (h.and ((ScA.tgt_ok 𝒟).and (eventually_ge_atTop (1 : ℝ))))
  refine ⟨C, L₀, fun L hL 𝒯 I J B 𝒩 ℳ Ψ A q E v h𝒯 h𝒩 hℳ hΨ hB hT hR hE hv hv' => ?_⟩
  obtain ⟨h1, h2, hL1⟩ := h₀ L hL
  have hpow : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  refine h1 L 𝒯 I J B 𝒩 ℳ Ψ A q E v le_rfl (by linarith) h𝒯 h𝒩 hℳ hΨ hΨ (fun w => ?_) (h2 L le_rfl I J B Ψ hΨ.occupied (hT.scl_two le_rfl hL1)) hR hE hv hv'
  obtain ⟨z, hz⟩ := hB w
  refine ⟨z, fun x hx => (hz hx).trans (Real.exp_le_exp.2 ?_)⟩
  linarith

end

end Scales

end IsingCompleteness
