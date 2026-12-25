-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyEq

/-!
# Algebra of the operators of the grids

Linearity in the symbol, the operators between single components, and symbols that vanish near the state.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-! ### Tame symbols -/

/-- The images lie in cells. -/
theorem tame_image {r L : ℝ} (hL : 1 ≤ L) {I J : Idx} {B : Reg I} {B' : Reg J} {Ψ : Sym I J} (hB' : IsCell L B')
    (h : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r * L) (B w)) o l → InReg (B' z) t l) : Tame₂ P r L L B Ψ := by
  choose ζ hζ using hB'
  refine ⟨ζ, fun w z n o t l h1 h2 h3 i => ?_⟩
  have h4 : dist (toPlane (l i).2.2) (ζ z (t i)) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := hζ z (h w z n o t l h1 h2 h3 i)
  have h5 : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  have h6 : Real.exp (2 * L ^ (1 / 100 : ℝ)) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by linarith)
  exact (h4.trans h6).trans (le_mul_of_one_le_left (Real.exp_pos _).le hL)

/-- A point is in its neighborhood. -/
theorem inReg_of_nbhd {r L : ℝ} (hr : 0 ≤ r * L) {I J : Idx} {B : Reg I} {B' : Reg J} {Ψ : Sym I J}
    (h : ∀ w z n (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r * L) (B w)) o l → ∀ i, nbhd (r * L) {(t i, toPlane (l i).2.2)} ⊆ B' z) :
    ∀ w z n (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r * L) (B w)) o l → InReg (B' z) t l :=
  fun w z n o t l h1 h2 h3 i => h w z n o t l h1 h2 h3 i (Clus.subset_nbhd hr _ rfl)

/-! ### Symbols that vanish near the state -/

/-- If the symbol vanishes near the regions, the operator is zero. -/
theorem grid_far {L : ℝ} (hL : 0 < L) {I J : Idx} {B : Reg I} {Ψ : Sym I J} (h : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) (B w)) o l → Ψ w z n o t l = 0) : opGrid Em 𝒟 L B Ψ = 0 := by
  have h1 : opSum Em 𝒟 L B Ψ = 0 := by
    unfold opSum
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [opCut_eq_zero Em 𝒟 fun w z n o c t ho => ?_, ContinuousLinearMap.zero_comp]
    funext l
    by_contra hl
    obtain ⟨l', h3, h4, h5, -⟩ := blk_near hL ho hl
    exact h4 (h w z n o t l' h3 h5)
  unfold opGrid
  rw [h1, ContinuousLinearMap.zero_comp]

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-! ### Linearity -/

include Em in
theorem near_short : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I), (∀ w, InBalls (Rb L) (B w)) → ∀ j, CutFine (𝒟.grid L j) 𝒟.ε₁ L L ∧ Half L (fun w => 𝒟.near L j (B w)) := by
  filter_upwards [parts_at Em 𝒟 hIn hω hmT one_pos, rb_at, step_le] with L hP hRb hst I B hB j
  exact ⟨(hP L le_rfl).fine j, fun w => (hP L le_rfl).short _ _ j ((hB w).mono subset_rfl (by linarith [hst.2.2.2.2]))⟩

theorem grid_add (K : ℕ → ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ Φ : Sym I J) (A A' : ℝ), IsSym P K L A Ψ → IsSym P K L A' Φ → (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ → TgtOK 𝒟 L L B Φ →
    opGrid Em 𝒟 L B (fun w z n o t l => Ψ w z n o t l + Φ w z n o t l) = opGrid Em 𝒟 L B Ψ + opGrid Em 𝒟 L B Φ := by
  obtain ⟨L₀, h⟩ := opCut_add Em 𝒟 hIn hω hmT K
  filter_upwards [eventually_ge_atTop L₀, near_short Em 𝒟 hIn hω hmT] with L hL hn I J B Ψ Φ A A' hΨ hΦ hB hT hT'
  unfold opGrid
  rw [← ContinuousLinearMap.add_comp]
  congr 1
  unfold opSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [← ContinuousLinearMap.add_comp]
  congr 1
  obtain ⟨n1, n2⟩ := hn I B hB j
  have r1 : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (fun z => tl 𝒟 L j B Ψ z ∪ tl 𝒟 L j B Φ z) Ψ := Reach.mono (hT j hj).1 (fun _ => subset_rfl) fun _ => Finset.subset_union_left
  have r2 : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (fun z => tl 𝒟 L j B Ψ z ∪ tl 𝒟 L j B Φ z) Φ := Reach.mono (hT' j hj).1 (fun _ => subset_rfl) fun _ => Finset.subset_union_right
  have r3 : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (fun z => tl 𝒟 L j B Ψ z ∪ tl 𝒟 L j B Φ z) (fun w z n o t l => Ψ w z n o t l + Φ w z n o t l) := fun w z n o c t l ho hl i => by
    by_cases h1 : 𝒟.blk L (fun i => (𝒟.grid L j).z (c i)) (Ψ w z n o t) l = 0
    · refine r2 w z n o c t l ho (fun h2 => hl ?_) i
      have h3 := congrFun (blk_add 𝒟 L (fun i => (𝒟.grid L j).z (c i)) (Ψ w z n o t) (Φ w z n o t)) l
      exact h3.trans (by simp only [h1, h2, add_zero])
    · exact r1 w z n o c t l ho h1 i
  rw [opCut_enlarge Em 𝒟 (reach_tgt r3) r3, h L hL (𝒟.grid L j) I J _ _ Ψ Φ A A' n1 n2.short (Half.union (hT j hj).2 (hT' j hj).2) hΨ hΦ, opCut_enlarge Em 𝒟 r1 (hT j hj).1, opCut_enlarge Em 𝒟 r2 (hT' j hj).1]

theorem grid_smul (K : ℕ → ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (a : ℂ) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ →
    opGrid Em 𝒟 L B (fun w z n o t l => a * Ψ w z n o t l) = a • opGrid Em 𝒟 L B Ψ := by
  obtain ⟨L₀, h⟩ := opCut_smul Em 𝒟 hIn hω hmT K
  filter_upwards [eventually_ge_atTop L₀, near_short Em 𝒟 hIn hω hmT] with L hL hn I J B a Ψ A hΨ hB hT
  unfold opGrid
  rw [← ContinuousLinearMap.smul_comp]
  congr 1
  unfold opSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [← ContinuousLinearMap.smul_comp]
  congr 1
  obtain ⟨n1, n2⟩ := hn I B hB j
  have r3 : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) (fun w z n o t l => a * Ψ w z n o t l) := fun w z n o c t l ho hl i => by
    refine (hT j hj).1 w z n o c t l ho (fun h2 => hl ?_) i
    have h3 := congrFun (blk_smul 𝒟 L (fun i => (𝒟.grid L j).z (c i)) a (Ψ w z n o t)) l
    exact h3.trans (by simp only [h2, mul_zero])
  rw [opCut_enlarge Em 𝒟 (reach_tgt r3) r3, h L hL (𝒟.grid L j) I J _ _ a Ψ A n1 n2.short (Half.short (hT j hj).2) hΨ]

/-! ### Single components -/

omit hIn hω hmT in
theorem isSym_component {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (h : IsSym P K L A Ψ) (w : I.W) (z : J.W) : IsSym P K L A (Ψ.component w z) where
  scale_pos := h.scale_pos
  amp := h.amp
  perm _ _ := h.perm w z
  smooth _ _ := h.smooth w z
  row N _ n o l hl s := by
    have h1 := h.row N w n o l hl
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa using h1 ∅
    · have hs : s = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨by cases x; exact hx, fun y _ => rfl⟩
      have h3 : ∀ f : (Idx.single (J.ι z)).W → ℝ, ∑ y ∈ s, f y = f () := fun f => by rw [hs]; exact Finset.sum_singleton f ()
      refine (h3 _).trans_le ?_
      have h2 := h1 {z}
      rw [Finset.sum_singleton] at h2
      exact h2
  col N _ n t l hl s := by
    have h1 := h.col N z n t l hl
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa using h1 ∅
    · have hs : s = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨by cases x; exact hx, fun y _ => rfl⟩
      have h3 : ∀ f : (Idx.single (I.ι w)).W → ℝ, ∑ y ∈ s, f y = f () := fun f => by rw [hs]; exact Finset.sum_singleton f ()
      refine (h3 _).trans_le ?_
      have h2 := h1 {w}
      rw [Finset.sum_singleton] at h2
      exact h2
  merge _ _ := h.merge w z
  occupied _ _ := h.occupied w z
  sep _ _ := h.sep w z

omit hIn hω hmT in
theorem famSingle_self (I : Idx) (w : I.W) (x : T.HH (I.ι w)) : T.famSingle I w x w = x := by
  classical
  exact lp.single_apply_self (E := fun w : I.W => T.HH (I.ι w)) 2 w x

omit hIn hω hmT in
theorem famSingle_ne (I : Idx) {w w' : I.W} (h : w' ≠ w) (x : T.HH (I.ι w)) : T.famSingle I w x w' = 0 := by
  classical
  exact lp.single_apply_ne (E := fun w : I.W => T.HH (I.ι w)) 2 w x h

omit hIn hω hmT in
theorem famMap_single {I : Idx} (F : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) (h : ∀ w x, ‖F w x‖ ≤ 1 * ‖x‖) (w : I.W) (x : T.HH (I.ι w)) : famMap T F (T.famSingle I w x) = T.famSingle I w (F w x) := by
  refine lp.ext (funext fun w' => ?_)
  rw [famMap_ap _ zero_le_one h]
  by_cases hw : w' = w
  · subst hw; rw [famSingle_self, famSingle_self]
  · rw [famSingle_ne I hw, famSingle_ne I hw, map_zero]

/-- The operator of one cutting between two components. -/
theorem opCut_single (K : ℕ → ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (Ψ : Sym I J) (A : ℝ) (w : I.W) (z : J.W) (x : T.HH (I.ι w)), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ →
    opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ (T.famSingle I w x) z = 𝒟.ends T (J.ι z) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T (I.ι w) x)) := by
  obtain ⟨C, L₀, h⟩ := opCut_apply Em 𝒟 hIn hω hmT K
  filter_upwards [eventually_ge_atTop L₀, self_exp] with L hL hself 𝒯 I J 𝒩 𝒩' Ψ A w z x h𝒯 h𝒩 h𝒩' hΨ
  rw [((h L hL L 𝒯 I J 𝒩 𝒩' Ψ A le_rfl hself h𝒯 h𝒩 h𝒩' hΨ).2 (T.famSingle I w x) z).2, tsum_eq_single w fun w' hw => ?_, famSingle_self]
  rw [famSingle_ne I hw, map_zero, map_zero, map_zero]

/-- **The operator of the grids between two components** is the operator of the symbol between them. -/
theorem grid_component (K : ℕ → ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A : ℝ) (w : I.W) (z : J.W) (x : T.HH (I.ι w)), IsSym P K L A Ψ → (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ →
    opGrid Em 𝒟 L B Ψ (T.famSingle I w x) z = opGrid Em 𝒟 L (I := Idx.single (I.ι w)) (J := Idx.single (J.ι z)) (fun _ => B w) (Ψ.component w z) (T.famSingle (Idx.single (I.ι w)) () x) () := by
  filter_upwards [opCut_single Em 𝒟 hIn hω hmT K, near_short Em 𝒟 hIn hω hmT, good_φ 𝒟, good_φ₁ 𝒟] with L h hn hφ hφ₁ I J B Ψ A w z x hΨ hB hT
  obtain ⟨Λ, -, hψ, -⟩ := hφ
  obtain ⟨Λ₁, -, hψ₁, -⟩ := hφ₁
  change opSum Em 𝒟 L B Ψ (famMap T (fun w => 𝒟.first Em (B w)) (T.famSingle I w x)) z =
    opSum Em 𝒟 L (I := Idx.single (I.ι w)) (J := Idx.single (J.ι z)) (fun _ => B w) (Ψ.component w z) (famMap T (I := Idx.single (I.ι w)) (fun _ => 𝒟.first Em (B w)) (T.famSingle (Idx.single (I.ι w)) () x)) ()
  have e1 : famMap T (I := Idx.single (I.ι w)) (fun _ => 𝒟.first Em (B w)) (T.famSingle (Idx.single (I.ι w)) () x) = T.famSingle (Idx.single (I.ι w)) () (𝒟.first Em (B w) x) :=
    famMap_single (I := Idx.single (I.ι w)) (fun _ => 𝒟.first Em (B w)) (first_bd Em 𝒟 hψ₁ (I := Idx.single (I.ι w)) fun _ => B w) () x
  refine Eq.trans ?_ (congrArg (fun y : T.Fam (Idx.single (I.ι w)) => opSum Em 𝒟 L (I := Idx.single (I.ι w)) (J := Idx.single (J.ι z)) (fun _ => B w) (Ψ.component w z) y ()) e1).symm
  rw [famMap_single _ (first_bd Em 𝒟 hψ₁ B)]
  set y := 𝒟.first Em (B w) x
  have e2 : ∀ j, gpF Em 𝒟.φ (G₂ 𝒟 L) (G₂ 𝒟 L j) j (T.famSingle I w y) = T.famSingle I w (((cutH T 𝒟.φ (I.ι w)).comp ((Em.back _).comp ((S.KE ω (ov (I.ι w) (G₂ 𝒟 L j))).comp ((wK S ω (I.ι w) (G₂ 𝒟 L) j).comp (Em.emb _).toContinuousLinearMap)))) y) :=
    fun j => famMap_single _ (gpF_bd Em hψ (G₂ 𝒟 L) (G₂ 𝒟 L j) j) w y
  have e3 : ∀ j, gpF Em 𝒟.φ (G₂ 𝒟 L) (G₂ 𝒟 L j) j (T.famSingle (Idx.single (I.ι w)) () y) = T.famSingle (Idx.single (I.ι w)) () (((cutH T 𝒟.φ (I.ι w)).comp ((Em.back _).comp ((S.KE ω (ov (I.ι w) (G₂ 𝒟 L j))).comp ((wK S ω (I.ι w) (G₂ 𝒟 L) j).comp (Em.emb _).toContinuousLinearMap)))) y) :=
    fun j => famMap_single (I := Idx.single (I.ι w)) _ (gpF_bd Em hψ (I := Idx.single (I.ι w)) (G₂ 𝒟 L) (G₂ 𝒟 L j) j) () y
  have s2 : ∀ (n : ℕ) (u : ℕ → T.Fam (Idx.single (J.ι z))), (∑ j ∈ Finset.range n, u j : T.Fam (Idx.single (J.ι z))) () = ∑ j ∈ Finset.range n, u j () := fun n u => sum_ap (I := Idx.single (J.ι z)) n u ()
  refine ((congrArg (fun v : T.Fam J => v z) (opSum_ap Em 𝒟 L B Ψ _)).trans (sum_ap _ _ z)).trans (Eq.trans ?_
    ((congrArg (fun v : T.Fam (Idx.single (J.ι z)) => v ()) (opSum_ap Em 𝒟 L (I := Idx.single (I.ι w)) (J := Idx.single (J.ι z)) (fun _ => B w) (Ψ.component w z) _)).trans (s2 _ _)).symm)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  obtain ⟨n1, n2⟩ := hn I B hB j
  have r1 : Reach 𝒟 (𝒟.grid L j) L (I := Idx.single (I.ι w)) (J := Idx.single (J.ι z)) (fun _ => 𝒟.near L j (B w)) (fun _ => tl 𝒟 L j B Ψ z) (Ψ.component w z) := fun _ _ n o c t l ho hl i => (hT j hj).1 w z n o c t l ho hl i
  have k1 := h (𝒟.grid L j) I J _ _ Ψ A w z (((cutH T 𝒟.φ (I.ι w)).comp ((Em.back _).comp ((S.KE ω (ov (I.ι w) (G₂ 𝒟 L j))).comp ((wK S ω (I.ι w) (G₂ 𝒟 L) j).comp (Em.emb _).toContinuousLinearMap)))) y) n1 n2.short (Half.short (hT j hj).2) hΨ
  have k2 := h (𝒟.grid L j) (Idx.single (I.ι w)) (Idx.single (J.ι z)) (fun _ => 𝒟.near L j (B w)) (fun _ => tl 𝒟 L j B Ψ z) (Ψ.component w z) A () ()
    (((cutH T 𝒟.φ (I.ι w)).comp ((Em.back _).comp ((S.KE ω (ov (I.ι w) (G₂ 𝒟 L j))).comp ((wK S ω (I.ι w) (G₂ 𝒟 L) j).comp (Em.emb _).toContinuousLinearMap)))) y) n1 (fun _ => n2.short w) (fun _ => Half.short (hT j hj).2 z) (isSym_component hΨ w z)
  rw [← e2] at k1
  rw [← e3, ← opCut_enlarge Em 𝒟 (reach_tgt r1) r1] at k2
  exact k1.trans k2.symm

end IsingCompleteness.Asm
