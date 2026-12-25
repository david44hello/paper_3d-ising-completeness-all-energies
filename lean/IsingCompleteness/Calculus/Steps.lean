-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockVanish
public import IsingCompleteness.Calculus.StepsSrc

/-!
# From blocks to the calculus

The operators `opCut` for one cutting of the plane, on states that live on its cells with a margin: norms, adjoints, the image, the cells that may be left out, the evolution in time of a state. Products stand in `StepsComp.lean`, the identity, the flow and positivity in `StepsOne.lean`,  two cuttings in `StepsTwo.lean`,
the sum over the grids in `Grids.lean`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

/-- The finite lists of factors and cells, one for every component. -/
abbrev Lists (𝒯 : Cutting) (I : Idx) : Type := ∀ w : I.W, Finset (I.ι w × 𝒯.Z)

/-- The points of the cells of the list at distance at least `r` from the complement of their cell. -/
def cellReg (𝒯 : Cutting) {I : Idx} (𝒩 : Lists 𝒯 I) (r : ℝ) : Reg I := fun w => {x | ∃ c, (x.1, c) ∈ 𝒩 w ∧ ∀ y, dist x.2 y ≤ r → y ∈ 𝒯.D c}

/-- The cutting fits to the scale: cells of radius at most `ε L`, at distance at least `L₁^{1/3}` from each other. `L₁ ≤ L` is the scale of the errors. -/
def CutFine (𝒯 : Cutting) (ε L L₁ : ℝ) : Prop := 𝒯.Fits (ε * L) (L₁ ^ (1 / 3 : ℝ))

/-- The lists have at most `e^{L₁^{1/40}}` members. -/
def Short {𝒯 : Cutting} (L₁ : ℝ) {I : Idx} (𝒩 : Lists 𝒯 I) : Prop := ∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L₁ ^ (1 / 40 : ℝ))

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The new points that can be reached from the old cells `𝒩` lie in the new cells `𝒩'`. -/
def Reach (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx} (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J) : Prop :=
  ∀ w z n (o : Fin n → I.ι w) (c : Fin n → 𝒯.Z) (t : Fin n → J.ι z) l, (∀ i, (o i, c i) ∈ 𝒩 w) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0 → ∀ i, (t i, c i) ∈ 𝒩' z

/-- The points of the regions over the set `X` of the plane. -/
def Reg.over {I : Idx} (B : Reg I) (X : Set Plane) : Reg I := fun w => B w ∩ {x | x.2 ∈ X}

/-- If there are more factors than clusters can have, the first and the last step give zero. -/
theorem ends_eq_zero (𝒟 : OpData P) (hm : P.m = T.m) (ι : Type) [Fintype ι] (h : P.n₀ < Fintype.card ι) : 𝒟.ends T ι = 0 ∧ ∀ B : Set (ι × Plane), 𝒟.first Em B = 0 :=
  ⟨Steps.ends_zero 𝒟 ι hm h, fun B => Steps.first_zero 𝒟 ι Em hm h B⟩

/-! ### One cutting -/

/-- The operator of a cutting is given by the sums, and it has a norm that grows at most slowly. -/
theorem opCut_apply (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∃ C L₀ : ℝ, ∀ L₁ ≥ L₀, ∀ (L : ℝ) (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J) (A : ℝ),
    L₁ ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) → CutFine 𝒯 𝒟.ε₁ L L₁ → Short L₁ 𝒩 → Short L₁ 𝒩' → IsSym P K L A Ψ → ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ‖ ≤ C * A * L ^ (1 / 50 : ℝ) ∧
      ∀ (v : T.Fam I) (z : J.W), (Summable fun w => (𝒟.ends T (J.ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T (I.ι w) (v w)))) ∧
        opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v z = ∑' w, (𝒟.ends T (J.ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T (I.ι w) (v w))) := by
  obtain ⟨C, L₀, -, -, h⟩ := Steps.opCut_bound Em 𝒟 hIn hω hm K
  refine ⟨C, L₀, fun L₁ hL₁ L 𝒯 I J 𝒩 𝒩' Ψ A hL hLe hfit h𝒩 h𝒩' hΨ => ?_⟩
  obtain ⟨h1, h2⟩ := h L₁ hL₁ L 𝒯 I J 𝒩 𝒩' Ψ A hL hLe hfit h𝒩 h𝒩' hΨ
  exact ⟨h1, fun v z => ⟨(h2 v z).summable, (h2 v z).tsum_eq.symm⟩⟩

/-- **For one cutting the adjoint is exact.** -/
theorem opCut_adj (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J) (A : ℝ),
    CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ → ContinuousLinearMap.adjoint (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ) = opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj := by
  obtain ⟨L₀, hL₀, h⟩ := Steps.exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  refine ⟨L₀, fun L hL 𝒯 I J 𝒩 𝒩' Ψ A hfit h𝒩 h𝒩' hΨ => ?_⟩
  exact Steps.opCut_adjoint Em 𝒟 hm ((h L hL).2 𝒯 I 𝒩 hfit h𝒩) ((h L hL).2 𝒯 J 𝒩' hfit h𝒩') (hL₀.trans hL) hΨ

/-- **The image** of a state on the cells is, up to a negligible vector, a state on the new cells with a smaller margin, and it stays over the set `X` of the plane up to `L^{1/4}`. -/
theorem opCut_state (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∀ c > 0, ∃ c' > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J) (A r q Y' : ℝ)
    (v : T.Fam I) (X : Set Plane), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ → L ^ (1 / 3 : ℝ) / 8 ≤ r → Y' ≤ 41 / 40 * P.Y → IsState Em c L Y' q ((cellReg 𝒯 𝒩 r).over X) v →
      ∃ y : T.Fam J, IsState Em c' L ((1 + 1 / (2 * Real.log L)) * Y') (C * A * q) ((cellReg 𝒯 𝒩' (r - 2 * L ^ (1 / 4 : ℝ))).over (Metric.cthickening (L ^ (1 / 4 : ℝ)) X)) y ∧ ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v - y‖ ≤ C * A * q * L ^ (-(N : ℝ)) :=
  Steps.image_state Em 𝒟 hIn hω hm K

/-- Old cells on which the state does not live may be left out. -/
theorem opCut_src (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 𝒩₂ : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J) (A q : ℝ) (v : T.Fam I),
    CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩₂ → Short L 𝒩' → (∀ w, 𝒩 w ⊆ 𝒩₂ w) → IsSym P K L A Ψ → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      ‖opCut Em 𝒟 𝒯 L 𝒩₂ 𝒩' Ψ v - opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  intro c hc N
  obtain ⟨C, L₀, h⟩ := Steps.src_small Em 𝒟 hIn hω hm K c hc N
  refine ⟨C, L₀, fun L hL 𝒯 I J 𝒩 𝒩₂ 𝒩' Ψ A q v hfit h𝒩 h𝒩₂ h𝒩' hsub hΨ hv => h L hL 𝒯 I J 𝒩 𝒩₂ 𝒩' Ψ A q v hfit h𝒩 h𝒩₂ h𝒩' hsub hΨ ?_⟩
  have h1 : (fun w => Steps.inner 𝒯 (𝒩 w) (L ^ (1 / 3 : ℝ) / 8) Set.univ) = cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8) := funext fun w => Set.inter_eq_left.2 fun _ _ => Set.mem_univ _
  rw [h1]
  exact hv

/-- Small times keep states localized, on arbitrary cells. -/
theorem state_motion (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∀ c > 0, ∃ c' > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ), (∀ w, ∃ z : I.ι w → Plane, B w ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ))}) → Y' ≤ Y → |τ| ≤ 1 →
    IsState Em c L Y' q B v → IsState Em c' L Y' q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (T.evolF I τ v) := Steps.motion_state Em hIn hω Y

end

end IsingCompleteness
