-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalStep

/-!
# The components of the image of a tower

`CutLike A orig par`: the component `j` of `A v` depends on the component `orig j` of `v` only, and it vanishes unless the map `par j` from the new factors to the old ones is onto. A splitting map is of this kind, and so is every tower (`tower_cutLike`).
So a cut can only increase the number of the factors, and the number stays the same only if no factor is split.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### Operators of symbols that vanish between two components -/

theorem isSym_zero (P : CalcParam) (K : ℕ → ℝ) {L : ℝ} (hL : 0 < L) (I J : Idx) : IsSym P K L 0 (fun (_ : I.W) (_ : J.W) _ _ _ _ => 0) := by
  have h0 : ∀ (N n : ℕ) (l : Fin n → Pt), symDeriv L N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := fun N n l => symDeriv_eq_zero L N (Eventually.of_forall fun _ => rfl)
  exact ⟨hL, le_rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => contDiffOn_const, fun N w n o l _ s => by simp [h0], fun N z n t l _ s => by simp [h0],
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ h => absurd rfl h⟩

theorem op_zero (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (B : Reg I), IsCell L B → 𝒞.op L B (fun (_ : I.W) (_ : J.W) _ _ _ _ => 0) = 0 := by
  obtain ⟨L₀, h⟩ := 𝒞.smul K
  refine ⟨max L₀ 1, fun L hL I J B hB => ?_⟩
  have h1 := h L ((le_max_left _ _).trans hL) (I := I) (J := J) B 0 (fun _ _ _ _ _ _ => 0) 0 (isSym_zero P K (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hL)) I J) hB ⟨fun _ _ => 0, fun _ _ _ _ _ _ _ h => absurd rfl h⟩
  have h2 : ∀ A : T.Fam I →L[ℂ] T.Fam J, (0 : ℂ) • A = 0 := fun A => ContinuousLinearMap.ext fun x => zero_smul ℂ (A x)
  have h3 := h1.trans (h2 _)
  simpa only [mul_zero] using h3

/-- The evaluation at a component. -/
noncomputable def evalF (J : Idx) (z : J.W) : T.Fam J →L[ℂ] T.HH (J.ι z) :=
  LinearMap.mkContinuous { toFun := fun v => v z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1 fun v => by
    rw [one_mul]; exact lp.norm_apply_le_norm (E := fun w : J.W => T.HH (J.ι w)) (by norm_num) v z

theorem famSingle_hasSum {I : Idx} (v : T.Fam I) : HasSum (fun w => T.famSingle I w (v w)) v := by
  classical
  exact lp.hasSum_single (E := fun w : I.W => T.HH (I.ι w)) (p := 2) (by norm_num) v

/-- The component `z` of the image depends only on the components `w` between which the symbol does not vanish. -/
theorem op_local (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → IsCell L B → Tame P 𝒞.r₀ L B Ψ →
    ∀ (z : J.W) (v v' : T.Fam I), (∀ w, v w = v' w ∨ ∀ n o t l, Ψ w z n o t l = 0) → 𝒞.op L B Ψ v z = 𝒞.op L B Ψ v' z := by
  obtain ⟨L₁, h1⟩ := 𝒞.component K
  obtain ⟨L₂, h2⟩ := op_zero 𝒞 K
  refine ⟨max L₁ L₂, fun L hL I J B Ψ A hΨ hB ht z v v' h => ?_⟩
  have hz : ∀ w, evalF J z (𝒞.op L B Ψ (T.famSingle I w ((v - v') w))) = 0 := fun w => by
    rcases h w with h3 | h3
    · have : (v - v') w = 0 := by change v w - v' w = 0; rw [h3, sub_self]
      rw [this, map_zero, map_zero, map_zero]
    · change 𝒞.op L B Ψ (T.famSingle I w ((v - v') w)) z = 0
      rw [h1 L ((le_max_left _ _).trans hL) B Ψ A w z _ hΨ hB ht]
      have h4 : Ψ.component w z = fun _ _ _ _ _ _ => 0 := by
        funext _ _ n o t l; exact h3 n o t l
      have h5 : IsCell (I := Idx.single (I.ι w)) L (fun _ => B w) := fun _ => hB w
      rw [h4, h2 L ((le_max_right _ _).trans hL) (Idx.single (I.ι w)) (Idx.single (J.ι z)) (fun _ => B w) h5]
      rfl
  have h3 := ((famSingle_hasSum (v - v')).mapL (𝒞.op L B Ψ)).mapL (evalF J z)
  simp only [hz] at h3
  have h4 := h3.unique hasSum_zero
  rw [map_sub, map_sub, sub_eq_zero] at h4
  exact h4

/-! ### Maps of cut type -/

/-- Maps that send components to components and factors to factors. -/
structure CutLike {I J : Idx} (A : T.Fam I →L[ℂ] T.Fam J) (orig : J.W → I.W) (par : ∀ j, J.ι j → I.ι (orig j)) : Prop where
  loc : ∀ (v v' : T.Fam I) (j : J.W), v (orig j) = v' (orig j) → A v j = A v' j
  surj : ∀ (v : T.Fam I) (j : J.W), A v j ≠ 0 → Function.Surjective (par j)

theorem CutLike.id (I : Idx) : CutLike (T := T) (ContinuousLinearMap.id ℂ (T.Fam I)) (fun j => j) (fun _ i => i) := ⟨fun _ _ _ h => h, fun _ _ _ i => ⟨i, rfl⟩⟩

theorem CutLike.zero {I J : Idx} {A : T.Fam I →L[ℂ] T.Fam J} {orig : J.W → I.W} {par : ∀ j, J.ι j → I.ι (orig j)} (h : CutLike A orig par) (v : T.Fam I) (j : J.W) (h0 : v (orig j) = 0) : A v j = 0 := by
  have := h.loc v 0 j h0
  rw [this, map_zero]; rfl

theorem CutLike.comp {I J J' : Idx} {A : T.Fam I →L[ℂ] T.Fam J} {A' : T.Fam J →L[ℂ] T.Fam J'} {orig : J.W → I.W} {par : ∀ j, J.ι j → I.ι (orig j)} {orig' : J'.W → J.W}
    {par' : ∀ j, J'.ι j → J.ι (orig' j)} (h' : CutLike A' orig' par') (h : CutLike A orig par) : CutLike (A'.comp A) (fun j => orig (orig' j)) (fun j i => par (orig' j) (par' j i)) where
  loc v v' j e := h'.loc _ _ j (h.loc v v' _ e)
  surj v j hne := by
    have h1 := h'.surj _ j hne
    have h2 : A v (orig' j) ≠ 0 := fun h0 => hne (h'.zero _ j h0)
    exact (h.surj v _ h2).comp h1

/-- **The splitting map is of cut type.** -/
theorem split_cutLike (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) : ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
    CutLike (𝒞.op ρ B (Z.splitSym ρ I)) (fun x => x.1) (fun _ f => f.1) := by
  obtain ⟨K, hK⟩ := splitSym_isSym h
  obtain ⟨L₁, h1⟩ := op_local 𝒞 K
  obtain ⟨L₆, h6⟩ := splitSym_tame h 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₇, h73, h7⟩ := exists_room 1
  refine ⟨max L₇ (max L₁ L₆), h73.trans (le_max_left _ _), fun ρ hρ I B X hB hX => ?_⟩
  have b7 : L₇ ≤ ρ := (le_max_left _ _).trans hρ
  have b1 : L₁ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have b6 : L₆ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ1 : 1 ≤ ρ := by linarith
  obtain ⟨e1, e2, -⟩ := h7 ρ b7
  have hcell : IsCell ρ B := hB.isCell (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ρ) (1 / 4)])
  have hsym := (hK ρ ρ I hρ1 le_rfl).1
  have key := h1 ρ b1 B (Z.splitSym ρ I) 1 hsym hcell (h6 ρ b6 ρ I B le_rfl e1 hcell).1
  refine ⟨fun v v' x e => key x v v' fun w => ?_, fun v x hne => ?_⟩
  · by_cases hw : w = x.1
    · left; rw [hw]; exact e
    · right; intro n o t l
      by_contra h0
      obtain ⟨h', -⟩ := lab_of_ne h0
      exact hw h'
  · by_contra hs
    refine hne ?_
    have h3 := key x v 0 fun w => Or.inr fun n o t l => ?_
    · rw [h3, map_zero]; rfl
    · by_contra h0
      obtain ⟨rfl, h4, -, h5⟩ := lab_of_ne h0
      refine hs fun i => ?_
      obtain ⟨c, hc⟩ := h5 i
      exact ⟨t c, (h4 c).trans hc⟩

/-- **Towers are of cut type.** -/
theorem tower_cutLike (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) (C₃ : ℝ) : ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
    ∃ (orig : (𝒞.tower Z C₃ ρs I B).J.W → I.W) (par : ∀ j, (𝒞.tower Z C₃ ρs I B).J.ι j → I.ι (orig j)), CutLike (𝒞.tower Z C₃ ρs I B).map orig par := by
  obtain ⟨L₀, h3, hcut⟩ := split_cutLike 𝒞 h
  refine ⟨L₀, h3, fun M hM ρs => ?_⟩
  induction ρs with
  | nil => exact fun I B X _ _ => ⟨fun j => j, fun _ i => i, CutLike.id I⟩
  | cons ρ rest ih =>
    intro I B X hB hadm
    obtain ⟨h1, -, h4, h5⟩ := hadm
    obtain ⟨orig, par, h6⟩ := ih I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I) h5
    have hρ : L₀ ≤ ρ := by nlinarith
    exact ⟨fun j => (orig j).1, fun j i => (par j i).1, h6.comp (hcut ρ hρ I B X hB h4)⟩

end

end IsingCompleteness.Fin6
