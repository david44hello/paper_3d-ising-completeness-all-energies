-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesSym
public import IsingCompleteness.Calculus.ScalesStep

/-!
# Change of the scale of the operators of the calculus

The scale changes in steps of a factor of at most two. The first step `𝒟.first` of the operators does not depend on the scale, and it turns every vector into a state near the regions at every scale. So the comparison of two scales `M ≤ R ≤ 2 M` (`Scales.one_step`) applies to the same vector at all scales.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- A symbol at the scales `L` and `L'` is a symbol at all scales in between, with the constants `2 ^ N * K N`. -/
theorem IsSym.between {K : ℕ → ℝ} {L M L' A : ℝ} {I J : Idx} {Ψ : Sym I J} (h : IsSym P K L A Ψ) (h' : IsSym P K L' A Ψ) (hL : 1 ≤ L) (hM : L ≤ M) (hM' : M ≤ L') : IsSym P (fun N => 2 ^ N * K N) M A Ψ := by
  have hL0 : 0 < L := by linarith
  refine ⟨hL0.trans_le hM, h.amp, h.perm, h.smooth, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, ?_, h.occupied, ?_⟩
  · have h1 := h.row N w n o l hl s
    have h2 := h'.row N w n o l hl s
    rw [Finset.sum_sigma'] at h1 h2 ⊢
    refine (Scales.sum_between _ hL0 hM hM' N (fun i : (z : J.W) × (Fin n → J.ι z) => Ψ w i.1 n o i.2) l h1 h2).trans_eq ?_
    ring
  · have h1 := h.col N z n t l hl s
    have h2 := h'.col N z n t l hl s
    rw [Finset.sum_sigma'] at h1 h2 ⊢
    refine (Scales.sum_between _ hL0 hM hM' N (fun i : (w : I.W) × (Fin n → I.ι w) => Ψ i.1 z n i.2 t) l h1 h2).trans_eq ?_
    ring
  · intro w z n n' π o t l l' hπ hl hr hd
    exact h'.merge w z n n' π o t l l' hπ hl hr fun c c' hc => (hd c c' hc).trans (mul_le_mul_of_nonneg_left hM' P.ε₀_pos.le)
  · intro w z n o t l hr h0 c c' hc
    have hε : 0 ≤ P.ε₂ := by linarith [P.ε₀_pos, P.ε₀_small]
    exact (mul_le_mul_of_nonneg_left hM' hε).trans (h'.sep w z n o t l hr h0 c c' hc)

/-- **Change of the scale.** The symbol is tame at all scales from `L` to `L'`. -/
theorem opGrid_scale (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ K : ℕ → ℝ, ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (L' : ℝ) (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) → IsSym P K L A Ψ → IsSym P K L' A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ → Tame P 𝒟.reach L' B Ψ → (∀ M, L ≤ M → M ≤ L' → Tame P 𝒟.reach M B Ψ) → Y' ≤ P.Y → IsState Em c L Y' q B v →
      ‖opGrid Em 𝒟 L' B Ψ v - opGrid Em 𝒟 L B Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := Scales.one_step Em (P := P) hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 K c _ N => ?_⟩
  obtain ⟨c₀, hc₀, L₂, h₂, -⟩ := first_state Em 𝒟 hIn hω hm
  obtain ⟨C, L₃, hC, h₃⟩ := h₁ 𝒟 h𝒟 (fun N => 2 ^ N * K N) c₀ hc₀ (N + 1)
  refine ⟨3 * C, max 1 (max L₂ L₃), fun L hL L' I J Ψ A B v Y' q hLL _ hΨ hΨ' hB _ _ hT _ hv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3⟩ := hL
  have hL0 : 0 < L := by linarith
  have hA := hΨ.amp
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  set y : T.Fam I := famMap T (fun w => 𝒟.first Em (B w)) v with hy
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have key := Scales.telescope (fun M => opSum Em 𝒟 M B Ψ y) (a := C * A * q * L ^ (-(N : ℝ))) hL0 (by positivity) (fun M R hM hMR hR hRL => by
    have hM0 : 0 < M := hL0.trans_le hM
    have hBM := Scales.isCell_mono hL0.le hM hB
    have h4 := h₃ M (hL3.trans hM) R I J Ψ A B y q hMR hR (hΨ.between hΨ' hL1 hM (hMR.trans hRL)) (hΨ.between hΨ' hL1 (hM.trans hMR) hRL) hBM (hT M hM (hMR.trans hRL)) (hT R (hM.trans hMR) hRL)
      (Scales.state_mono (h₂ M (hL2.trans hM) I B v hBM) le_rfl le_rfl hv.norm fun w => subset_rfl)
    refine h4.trans ?_
    have h5 : M ^ (-((N + 1 : ℕ) : ℝ)) = M ^ (-(N : ℝ)) / M := by
      push_cast
      rw [neg_add, Real.rpow_add hM0, Real.rpow_neg_one, div_eq_mul_inv]
    have h6 : M ^ (-(N : ℝ)) ≤ L ^ (-(N : ℝ)) := Real.rpow_le_rpow_of_nonpos hL0 hM (by simp)
    rw [h5, ← mul_div_assoc]
    gcongr) hLL
  refine le_trans (le_of_eq rfl) (key.trans ?_)
  rw [div_le_iff₀ hL0]
  have h7 : 0 ≤ 3 * C * A * q * L ^ (-(N : ℝ)) := by positivity
  calc 3 * (C * A * q * L ^ (-(N : ℝ))) = 3 * C * A * q * L ^ (-(N : ℝ)) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL1 h7

end

end IsingCompleteness
