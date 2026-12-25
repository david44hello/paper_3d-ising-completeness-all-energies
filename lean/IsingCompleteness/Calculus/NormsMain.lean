-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.NormsParts

/-!
# The main facts about the parts at a large scale

Every part is a state on the cells of its grid with a margin. It lives near every region on which the state lives. The sum of the parts is the state.
-/

@[expose] public section

namespace IsingCompleteness.Nrm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- A state, from bounds for the components. -/
theorem isState_mk {I : Idx} {c L e q : ℝ} {B : Reg I} {x : T.Fam I} (h1 : ∀ w, T.Occupied (x w)) (h2 : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic e) (x w)) (h3 : SqLe (fun w => ‖x w‖) q)
    (h4 : SqLe (fun w => out (B w) (Em.emb _ (x w))) (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) : IsState Em c L e q B x :=
  (isState_iff Em).2 ⟨h1, ⟨x, h2, (SqLe.zero (mul_nonneg h3.1 (Real.exp_pos _).le)).mono (fun w => ⟨norm_nonneg _, by rw [sub_self, norm_zero]⟩) le_rfl⟩, h3, h4⟩

/-- The regions of components in which the state vanishes do not matter. -/
theorem _root_.IsingCompleteness.IsState.nrm_mono_few {Em : T.Embedding ω} {I : Idx} {n₀ : ℕ} {c c' L Y₁ Y₂ q q' : ℝ} {B B' : Reg I} {v : T.Fam I} (h : IsState Em c L Y₁ q B v) (hz : ∀ w, ¬Fintype.card (I.ι w) ≤ n₀ → v w = 0) (hL : 0 ≤ L)
    (hc : c' ≤ c) (hY : Y₁ ≤ Y₂) (hq : q ≤ q') (hB : ∀ w, Fintype.card (I.ι w) ≤ n₀ → B w ⊆ B' w) : IsState Em c' L Y₂ q' B' v := by
  have h' := h.nrm_mono hL hc hY hq fun w => subset_rfl
  rw [isState_iff] at h' ⊢
  refine ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.mono (fun w => ⟨out_nonneg _ _, ?_⟩) le_rfl⟩
  by_cases hw : Fintype.card (I.ι w) ≤ n₀
  · exact out_mono (hB w hw) _
  · rw [hz w hw, map_zero]; unfold out; simp only [map_zero, sub_zero, norm_zero]; exact le_rfl

/-- The radius of the regions: a little more than the radius of the images of tame symbols. -/
noncomputable def R₃ (L : ℝ) : ℝ := Real.exp (7 / 2 * L ^ (1 / 100 : ℝ))

/-- What is left of a family after `j` parts. -/
noncomputable def gwF {I : Idx} (ψ : ℝ → ℝ) (G : ℕ → Set Plane) (j : ℕ) : T.Fam I →L[ℂ] T.Fam I :=
  famMap T fun w => (cutH T ψ (I.ι w)).comp ((Em.back _).comp ((wK S ω (I.ι w) G j).comp (Em.emb _).toContinuousLinearMap))

theorem cutH_many {m Y Λ d e : ℝ} {ψ : ℝ → ℝ} (hm : 0 < m) (hmT : m = T.m) (h : IsCut m Y Λ d e ψ) {ι : Type} [Fintype ι] (hc : e < m * Fintype.card ι) (he : 0 ≤ e) (x : T.HH ι) : cutH T ψ ι x = 0 := by
  have hne : Nonempty ι := by
    by_contra hc'
    rw [not_nonempty_iff] at hc'
    rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero] at hc
    linarith
  exact ecut_many hm hmT h hc hne x

section ap
variable {I : Idx} {m Y Λ d e : ℝ} {ψ : ℝ → ℝ}

theorem gpF_bd (h : IsCut m Y Λ d e ψ) (G : ℕ → Set Plane) (X : Set Plane) (j : ℕ) (w : I.W) (x : T.HH (I.ι w)) :
    ‖((cutH T ψ (I.ι w)).comp ((Em.back _).comp ((S.KE ω (ov (I.ι w) X)).comp ((wK S ω (I.ι w) G j).comp (Em.emb _).toContinuousLinearMap)))) x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine (cutH_norm_le h _).trans ((back_norm_le Em _).trans ((KE_apply_le _ _).trans ((wK_norm_le _ _ _).trans ?_)))
  exact ((Em.emb _).norm_map x).le

theorem gpF_ap (h : IsCut m Y Λ d e ψ) (G : ℕ → Set Plane) (X : Set Plane) (j : ℕ) (v : T.Fam I) (w : I.W) :
    gpF Em ψ G X j v w = cutH T ψ (I.ι w) (Em.back _ (S.KE ω (ov (I.ι w) X) (wK S ω (I.ι w) G j (Em.emb _ (v w))))) := famMap_ap _ zero_le_one (gpF_bd Em h G X j) v w

theorem gpF_norm_le (h : IsCut m Y Λ d e ψ) (G : ℕ → Set Plane) (X : Set Plane) (j : ℕ) (v : T.Fam I) : ‖gpF Em ψ G X j v‖ ≤ ‖v‖ := by
  have := famMap_norm_le (T := T) (I := I) _ zero_le_one (gpF_bd Em h G X j) v
  rwa [one_mul] at this

theorem gwF_bd (h : IsCut m Y Λ d e ψ) (G : ℕ → Set Plane) (j : ℕ) (w : I.W) (x : T.HH (I.ι w)) :
    ‖((cutH T ψ (I.ι w)).comp ((Em.back _).comp ((wK S ω (I.ι w) G j).comp (Em.emb _).toContinuousLinearMap))) x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine (cutH_norm_le h _).trans ((back_norm_le Em _).trans ((wK_norm_le _ _ _).trans ?_))
  exact ((Em.emb _).norm_map x).le

theorem gwF_ap (h : IsCut m Y Λ d e ψ) (G : ℕ → Set Plane) (j : ℕ) (v : T.Fam I) (w : I.W) :
    gwF Em ψ G j v w = cutH T ψ (I.ι w) (Em.back _ (wK S ω (I.ι w) G j (Em.emb _ (v w)))) := famMap_ap _ zero_le_one (gwF_bd Em h G j) v w

theorem sum_ap (n : ℕ) (u : ℕ → T.Fam I) (w : I.W) : (∑ j ∈ Finset.range n, u j) w = ∑ j ∈ Finset.range n, u j w := by
  rw [lp.coeFn_sum, Finset.sum_apply]

end ap

/-- What the parts satisfy at the error scale `L` for the grids of the scale `L'`. -/
structure PartsAt (c L L' : ℝ) : Prop where
  one_le : 1 ≤ L
  /-- the grids fit -/
  fine : ∀ j, CutFine (𝒟.grid L' j) 𝒟.ε₁ L' L
  /-- the lists are short, with room for the union of two of them -/
  short : ∀ (ι : Type) [Fintype ι] (B : Set (ι × Plane)) (j : ℕ), InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) B → ((𝒟.near L' j B).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ))
  /-- points near a good set and near the region are in the cells near the region, with a margin -/
  cells : ∀ (ι : Type) [Fintype ι] (B X : Set (ι × Plane)) (a : ℝ) (j : ℕ), Fintype.card ι ≤ P.n₀ → 6 / 5 ≤ a → InBalls (R₃ L) B → X ⊆ nbhd (4 * L ^ (1 / 4 : ℝ)) B →
    nbhd (L ^ (1 / 5 : ℝ)) (ov ι (gset 𝒟 a L' j) ∩ X) ⊆ {x | ∃ c, (x.1, c) ∈ 𝒟.near L' j B ∧ ∀ y, dist x.2 y ≤ L ^ (1 / 3 : ℝ) → y ∈ (𝒟.grid L' j).D c}
  steps : ((P.grids : ℝ) + 2) * L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ)
  many : ∀ (I : Idx) (ψ : ℝ → ℝ) (d e : ℝ) (G : ℕ → Set Plane) (X : Set Plane) (j : ℕ) (x : T.Fam I) (w : I.W), GoodCut P L ψ d e → ¬Fintype.card (I.ι w) ≤ P.n₀ → gpF Em ψ G X j x w = 0 ∧ gwF Em ψ G j x w = 0
  /-- a state on two regions is a state on the intersection -/
  inter : ∀ (I : Idx) (X A : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (x : T.Fam I) (Y' q : ℝ), GoodCut P L ψ d e → Y' ≤ d → (∀ w, InBalls (R₃ L) (A w)) → IsState Em c L Y' q X x → IsState Em c L Y' q A x →
    IsState Em (cc c) L Y' q (fun w => X w ∩ nbhd (L ^ (1 / 5 : ℝ)) (A w)) x
  loc : ∀ (I : Idx) (A : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (G : ℕ → Set Plane) (X : Set Plane) (x : T.Fam I) (j : ℕ) (Y' q : ℝ), j ≤ P.grids → GoodCut P L ψ d e → (∀ w, InBalls (R₃ L) (A w)) → IsState Em c L Y' q A x →
    IsState Em (cc c) L e q (fun w => nbhd (L ^ (1 / 5 : ℝ)) (ov _ X ∩ nbhd ((j + 1) * L ^ (1 / 5 : ℝ)) (A w))) (gpF Em ψ G X j x)
  left : ∀ (I : Idx) (A : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (G : ℕ → Set Plane) (x : T.Fam I) (j : ℕ) (Y' q : ℝ), j ≤ P.grids → GoodCut P L ψ d e → (∀ w, InBalls (R₃ L) (A w)) → IsState Em c L Y' q A x →
    IsState Em (cc c) L e q (A.nbhd ((j + 1) * L ^ (1 / 5 : ℝ))) (gwF Em ψ G j x)
  sum : ∀ (I : Idx) (A : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (G : ℕ → Set Plane) (x : T.Fam I) (Y' q : ℝ), GridSets 𝒟 L' G → GoodCut P L ψ d e → (∀ w, InBalls (R₃ L) (A w)) → Y' ≤ d → IsState Em c L Y' q A x →
    ‖x - ∑ j ∈ Finset.range P.grids, gpF Em ψ G (G j) j x‖ ≤ q * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))
  rem : ∀ (I : Idx) (A : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (G : ℕ → Set Plane) (x : T.Fam I) (Y' q : ℝ), GridSets 𝒟 L' G → GoodCut P L ψ d e → (∀ w, InBalls (R₃ L) (A w)) → Y' ≤ d → IsState Em c L Y' q A x →
    ‖gwF Em ψ G P.grids x‖ ≤ q * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

set_option maxHeartbeats 2000000 in
-- one long proof with many constants
/-- **The parts at every large scale.** -/
theorem parts_at {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ L', L ≤ L' → PartsAt Em 𝒟 c L L' := by
  have hm := P.m_pos
  have hYm := P.Y_large
  have hYp := P_Y_pos P
  obtain ⟨C₀, hcol⟩ := col_at (ω := ω) T hIn.lattice hω P.m P.Y hm hmT hYm P.n₀ P.n₀ P.grids (n₀_ge P) (by unfold CalcParam.grids; omega)
  set K₀ : ℝ := 3 ^ (P.grids + 1) + 2 * (2 * |C₀| + 4) + 1 with hK₀
  have hK3 : (0 : ℝ) < 3 ^ (P.grids + 1) := by positivity
  filter_upwards [ql_at (ω := ω) T hIn.lattice hω P.m P.Y hm hYm P.n₀, hcol, num_at (2 * P.n₀ + 2) 𝒟.ε₁_pos P.n₀, exp_abs K₀ hc] with L hQ hcolL hnum habs L' hLL
  obtain ⟨hL1, n1, n2, n3, n4, n5, n6, n7⟩ := hnum
  have hL0 : 0 < L := by linarith
  have hL'1 : 1 ≤ L' := hL1.trans hLL
  have hL'0 : 0 < L' := by linarith
  set s := L ^ (1 / 5 : ℝ) with hs
  have hs0 : 0 ≤ s := hQ.s_nonneg
  set ε := Real.exp (-(L ^ (1 / 12 : ℝ))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set E := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set E' := Real.exp (-(cc c * L ^ (1 / 20 : ℝ))) with hE'
  have hE'0 : 0 < E' := Real.exp_pos _
  have hgr : ((P.grids : ℕ) : ℝ) = 2 * P.n₀ + 3 := by unfold CalcParam.grids; push_cast; ring
  have hn0 : (0 : ℝ) ≤ P.n₀ := Nat.cast_nonneg _
  have hstep : ((P.grids : ℝ) + 2) * s ≤ L ^ (1 / 4 : ℝ) := by
    push_cast at n1; rw [hgr]; nlinarith
  have hjs : ∀ j ≤ P.grids, ((j : ℝ) + 1) * s ≤ ((P.grids : ℝ) + 1) * s := fun j hj => by
    have h1 : (j : ℝ) ≤ P.grids := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_right (by linarith) hs0
  have hq4 : L ^ (1 / 4 : ℝ) ≤ L' ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hL0.le hLL (by norm_num)
  have hq40 : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have hq7 : L ^ (7 / 20 : ℝ) ≤ L' ^ (7 / 20 : ℝ) := Real.rpow_le_rpow hL0.le hLL (by norm_num)
  have hR3 : 0 < R₃ L := Real.exp_pos _
  have hR3R : R₃ L ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := by
    have : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
    exact Real.exp_le_exp.2 (by linarith)
  have hball : ∀ j ≤ P.grids, ∀ {ι : Type} {A : Set (ι × Plane)}, InBalls (R₃ L) A → InBalls (Real.exp (4 * L ^ (1 / 100 : ℝ)) - (j + 1) * s) A := fun j hj ι A hA =>
    hA.mono subset_rfl (by have := hjs j hj; rw [hgr] at this; unfold R₃; push_cast at n2; nlinarith)
  -- the empty collars
  have hC : ∀ G, GridSets 𝒟 L' G → ColAt S ω P.n₀ P.grids C₀ ε (Real.exp (4 * L ^ (1 / 100 : ℝ))) G (cuts P.m P.Y (L ^ (1 / 100 : ℝ))) := by
    rintro G ⟨a, ha, hG⟩
    refine hcolL _ fun z => ?_
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (thin (r := L ^ (1 / 4 : ℝ)) (ϱ := 2 * L' ^ (7 / 20 : ℝ)) (ℓ := 𝒟.ε₁ * L') (M := P.grids) (by have := n6 L' hLL; linarith) le_rfl ?_ z)
    · rintro j ⟨x, hx, hxz⟩
      refine ⟨x, fun hx' => hx ?_, hxz⟩
      rw [hG]
      have h2 := (ha j).2
      have h7 : 0 ≤ L' ^ (7 / 20 : ℝ) := by positivity
      exact gset_mono 𝒟 (ha j).2 hL'0.le j (t := 0) (by nlinarith) hx' (by rw [dist_self])
    · have := n4 L' hLL
      rw [hgr]; push_cast at this
      convert this using 2; ring
  have hC0 : 0 ≤ C₀ := (hC (fun i => gset 𝒟 2 L' i) ⟨fun _ => 2, fun _ => ⟨by norm_num, le_rfl⟩, fun _ => rfl⟩).C_nonneg
  have habsC : |C₀| = C₀ := abs_of_nonneg hC0
  have hKa : ∀ j ≤ P.grids, (3 : ℝ) ^ (j + 1) ≤ K₀ := fun j hj => by
    have h1 : (3 : ℝ) ^ (j + 1) ≤ 3 ^ (P.grids + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hK₀, habsC]; linarith
  have hKb : 2 * (2 * C₀ + 4) + 1 ≤ K₀ := by rw [hK₀, habsC]; linarith
  have hK0 : 0 ≤ K₀ := by rw [hK₀, habsC]; positivity
  -- the cells near a region
  have hnear : ∀ (ι : Type) [Fintype ι] (B : Set (ι × Plane)) (j : ℕ), InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) B → Fintype.card ι ≤ P.n₀ →
      ∃ F : Finset (ι × (𝒟.grid L' j).Z), {p : ι × (𝒟.grid L' j).Z | ∃ x ∈ (𝒟.grid L' j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L') B} ⊆ F ∧ (F.card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) := fun ι _ B j hB hι => by
    have h1 := n5 L' hLL
    have h2 := n6 L' hLL
    refine short_near 𝒟 (R := R₃ L + 3 * L ^ (1 / 4 : ℝ) + 𝒟.ε₁ * L') hL'0 h2 (by positivity) ?_ n7 j hB.nbhd hι
    have h3 : R₃ L + 3 * L ^ (1 / 4 : ℝ) ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) * (𝒟.ε₁ * L') := by
      have h5 : 1 ≤ R₃ L := Real.one_le_exp (by positivity)
      have h6 : Real.exp (4 * L ^ (1 / 100 : ℝ)) = R₃ L * Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) := by unfold R₃; rw [← Real.exp_add]; congr 1; ring
      have h7 : 8 / 5 ≤ Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) := by
        have h8 : 1 ≤ L ^ (1 / 100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        have h9 : Real.exp (1 / 2 : ℝ) ≤ Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by linarith)
        have h10 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        exact (show (8 : ℝ) / 5 ≤ 1 + 1 / 2 + (1 / 2) ^ 2 / 2 by norm_num).trans (h10.trans h9)
      have h9 : 1 + 3 * L ^ (1 / 4 : ℝ) ≤ 8 / 5 * (𝒟.ε₁ * L') := by linarith
      calc R₃ L + 3 * L ^ (1 / 4 : ℝ) ≤ R₃ L * (1 + 3 * L ^ (1 / 4 : ℝ)) := by nlinarith
        _ ≤ R₃ L * (Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) * (𝒟.ε₁ * L')) := mul_le_mul_of_nonneg_left (h9.trans (mul_le_mul_of_nonneg_right h7 (by linarith))) hR3.le
        _ = _ := by rw [h6]; ring
    linarith
  have hballB : ∀ {ι : Type} {B : Set (ι × Plane)}, InBalls (R₃ L) B → InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) B := fun hB => hB.mono subset_rfl (by linarith)
  have hocc : ∀ {I : Idx} {ψ : ℝ → ℝ} {Λ d e : ℝ}, IsCut P.m P.Y Λ d e ψ → ∀ (w : I.W) x, T.Occupied (cutH T ψ (I.ι w) x) := fun hψ w x => cutH_occupied hψ hm x
  refine ⟨hL1, fun j => fine_grid 𝒟 hL1 hLL (n6 L' hLL) j, fun ι _ B j hB => near_card 𝒟 (by positivity) fun hι => hnear ι B j hB hι, ?_, hstep, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ B X a j hι ha hB hX
    obtain ⟨F, hF, -⟩ := hnear ι B j (hballB hB) hι
    refine sub_cells 𝒟 (by positivity) ha (n3.trans (mul_le_mul_of_nonneg_left hq7 (by norm_num))) hL'0.le j ?_ hι ((Finset.finite_toSet F).subset hF)
    refine (nbhd_mono le_rfl hX).trans ((nbhd_nbhd _ _ _).trans (nbhd_mono ?_ subset_rfl))
    have h1 := n5 L' hLL
    have h2 : s ≤ L ^ (1 / 4 : ℝ) := by
      refine le_trans ?_ hstep
      have h4 : (0 : ℝ) ≤ P.grids := Nat.cast_nonneg _
      nlinarith
    linarith
  · rintro I ψ d e G X j x w ⟨Λ, hΛ, hψ, hd, hde, he⟩ hw
    have he0 : 0 ≤ e := by linarith
    have h1 : ∀ x, cutH T ψ (I.ι w) x = 0 := cutH_many hm hmT hψ (n₀_many P he hw) he0
    exact ⟨by rw [gpF_ap Em hψ]; exact h1 _, by rw [gwF_ap Em hψ]; exact h1 _⟩
  · -- the intersection
    rintro I X A ψ d e x Y' q ⟨Λ, hΛ, hψ, hd, hde, he⟩ hY hA hX hxA
    have he0 : 0 ≤ e := by linarith
    obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (isState_iff Em).1 hX
    obtain ⟨-, -, -, hv5⟩ := (isState_iff Em).1 hxA
    have hq := hv3.1
    have hEE : E ≤ E' := by
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (cc_le hc) (by positivity)))
    have hK5 : 5 ≤ K₀ := by
      have : (3 : ℝ) ^ 1 ≤ 3 ^ (P.grids + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hK₀, habsC]; linarith
    refine (isState_iff Em).2 ⟨hv1, ⟨u, hu, hvu.mono (fun w => ⟨norm_nonneg _, le_rfl⟩) (mul_le_mul_of_nonneg_left hEE hq)⟩, hv3,
      ((((hv3.smul hε0.le).add hv5).smul zero_le_two).add (hv4.add (hvu.smul zero_le_two))).mono (fun w => ⟨out_nonneg _ _, ?_⟩) ?_⟩
    · have h1 := out_nonneg (X w) (Em.emb _ (x w))
      have h2 := out_nonneg (A w) (Em.emb _ (x w))
      have h3 := norm_nonneg (x w - u w)
      have h4 : 0 ≤ ε * ‖x w‖ := by positivity
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · have h5 := out_inter hQ hw ((hA w).mono subset_rfl hR3R) (X w) (Em.emb _ (x w))
        rw [(Em.emb _).norm_map] at h5
        refine h5.trans ?_
        linarith
      · have h5 := cutH_sub_le hm hmT hψ hd hY (x w) (u w) (hv1 w) (hu w)
        rw [cutH_many hm hmT hψ (n₀_many P he hw) he0, zero_sub, norm_neg] at h5
        have h6 := out_le (X w ∩ nbhd (L ^ (1 / 5 : ℝ)) (A w)) (Em.emb _ (x w))
        rw [(Em.emb _).norm_map] at h6
        linarith
    · calc 2 * (ε * q + q * E) + (q * E + 2 * (q * E)) ≤ q * (K₀ * (E + ε)) := by
            have h1 : 5 * (E + ε) ≤ K₀ * (E + ε) := mul_le_mul_of_nonneg_right hK5 (by positivity)
            calc _ = q * (5 * E + 2 * ε) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hq
        _ ≤ q * E' := mul_le_mul_of_nonneg_left habs hq
  · -- the localization of the parts
    rintro I A ψ d e G X x j Y' q hj ⟨Λ, hΛ, hψ, hd, hde, he⟩ hA hx
    have he0 : 0 ≤ e := by linarith
    obtain ⟨-, -, hv3, hv4⟩ := (isState_iff Em).1 hx
    have hq := hv3.1
    refine isState_mk Em (fun w => by rw [gpF_ap Em hψ]; exact hocc hψ w _) (fun w => by rw [gpF_ap Em hψ]; exact cutH_energies hψ hm he0 _)
      (hv3.mono (fun w => ⟨norm_nonneg _, by rw [gpF_ap Em hψ]; exact (gpF_bd Em hψ G X j w _).trans_eq (one_mul _)⟩) le_rfl) (((hv4.add (hv3.smul hε0.le)).smul hK0).mono (fun w => ⟨out_nonneg _ _, ?_⟩) ?_)
    · rw [gpF_ap Em hψ]
      have h3 : 0 ≤ out (A w) (Em.emb _ (x w)) + ε * ‖x w‖ := add_nonneg (out_nonneg _ _) (by positivity)
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · have h1 := out_gp Em hQ hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hIn hω hm G (ov _ X) j (hball j hj (hA w)) (Em.emb _ (x w))
        rw [(Em.emb _).norm_map] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hKa j hj) h3)
      · rw [cutH_many hm hmT hψ (n₀_many P he hw) he0, map_zero]
        have h4 : ∀ Z : Set (I.ι w × Plane), out Z (0 : S.KK ω (I.ι w)) = 0 := fun Z => by unfold out; rw [map_zero, sub_zero, norm_zero]
        rw [h4]; positivity
    · calc K₀ * (q * E + ε * q) = q * (K₀ * (E + ε)) := by ring
        _ ≤ q * E' := mul_le_mul_of_nonneg_left habs hq
  · -- the localization of what is left
    rintro I A ψ d e G x j Y' q hj ⟨Λ, hΛ, hψ, hd, hde, he⟩ hA hx
    have he0 : 0 ≤ e := by linarith
    obtain ⟨-, -, hv3, hv4⟩ := (isState_iff Em).1 hx
    have hq := hv3.1
    refine isState_mk Em (fun w => by rw [gwF_ap Em hψ]; exact hocc hψ w _) (fun w => by rw [gwF_ap Em hψ]; exact cutH_energies hψ hm he0 _)
      (hv3.mono (fun w => ⟨norm_nonneg _, by rw [gwF_ap Em hψ]; exact (gwF_bd Em hψ G j w _).trans_eq (one_mul _)⟩) le_rfl) (((hv4.add (hv3.smul hε0.le)).smul hK0).mono (fun w => ⟨out_nonneg _ _, ?_⟩) ?_)
    · rw [gwF_ap Em hψ]
      have h3 : 0 ≤ out (A w) (Em.emb _ (x w)) + ε * ‖x w‖ := add_nonneg (out_nonneg _ _) (by positivity)
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · have h1 := out_gw Em hQ hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hIn hω hm G j (hball j hj (hA w)) (Em.emb _ (x w))
        rw [(Em.emb _).norm_map] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hKa j hj) h3)
      · rw [cutH_many hm hmT hψ (n₀_many P he hw) he0, map_zero]
        have h4 : ∀ Z : Set (I.ι w × Plane), out Z (0 : S.KK ω (I.ι w)) = 0 := fun Z => by unfold out; rw [map_zero, sub_zero, norm_zero]
        rw [h4]; positivity
    · calc K₀ * (q * E + ε * q) = q * (K₀ * (E + ε)) := by ring
        _ ≤ q * E' := mul_le_mul_of_nonneg_left habs hq
  · -- the sum of the parts
    rintro I A ψ d e G x Y' q hG ⟨Λ, hΛ, hψ, hd, hde, he⟩ hA hY hx
    have he0 : 0 ≤ e := by linarith
    obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (isState_iff Em).1 hx
    have hq := hv3.1
    refine norm_le_of_sqLe ((((hv4.add hvu).smul (show 0 ≤ 2 * C₀ + 4 by linarith)).add (hv3.smul hε0.le)).mono (fun w => ⟨norm_nonneg _, ?_⟩) ?_)
    · rw [lp.coeFn_sub, Pi.sub_apply, sum_ap]
      simp only [gpF_ap Em hψ]
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · exact dec_state Em (hC G hG) hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hm hmT hd hY ((hA w).mono subset_rfl hR3R) (x w) (u w) (hv1 w) (hu w)
      · have h1 : ∀ x, cutH T ψ (I.ι w) x = 0 := cutH_many hm hmT hψ (n₀_many P he hw) he0
        simp only [h1, Finset.sum_const_zero, sub_zero]
        have h2 := cutH_sub_le hm hmT hψ hd hY (x w) (u w) (hv1 w) (hu w)
        rw [h1, zero_sub, norm_neg] at h2
        have h3 := out_nonneg (A w) (Em.emb _ (x w))
        have h4 := norm_nonneg (x w - u w)
        have h5 : 0 ≤ ε * ‖x w‖ := by positivity
        nlinarith
    · calc (2 * C₀ + 4) * (q * E + q * E) + ε * q ≤ q * (K₀ * (E + ε)) := by
            have h1 : (2 * (2 * C₀ + 4) + 1) * (E + ε) ≤ K₀ * (E + ε) := mul_le_mul_of_nonneg_right hKb (by positivity)
            have h2 : (2 * C₀ + 4) * (E + E) + ε ≤ (2 * (2 * C₀ + 4) + 1) * (E + ε) := by nlinarith
            calc _ = q * ((2 * C₀ + 4) * (E + E) + ε) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) hq
        _ ≤ q * E' := mul_le_mul_of_nonneg_left habs hq
  · -- what is left after all parts
    rintro I A ψ d e G x Y' q hG ⟨Λ, hΛ, hψ, hd, hde, he⟩ hA hY hx
    have he0 : 0 ≤ e := by linarith
    obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (isState_iff Em).1 hx
    have hq := hv3.1
    refine norm_le_of_sqLe ((((hv4.add hvu).smul (show 0 ≤ 2 * C₀ + 2 by linarith)).add (hv3.smul hε0.le)).mono (fun w => ⟨norm_nonneg _, ?_⟩) ?_)
    · rw [gwF_ap Em hψ]
      have h3 := out_nonneg (A w) (Em.emb _ (x w))
      have h4 := norm_nonneg (x w - u w)
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · exact ((cutH_norm_le hψ _).trans (back_norm_le Em _)).trans (rem_state Em (hC G hG) hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hm hmT hd hY ((hA w).mono subset_rfl hR3R) (x w) (u w) (hv1 w) (hu w))
      · rw [cutH_many hm hmT hψ (n₀_many P he hw) he0, norm_zero]
        positivity
    · calc (2 * C₀ + 2) * (q * E + q * E) + ε * q ≤ q * (K₀ * (E + ε)) := by
            have h1 : (2 * (2 * C₀ + 4) + 1) * (E + ε) ≤ K₀ * (E + ε) := mul_le_mul_of_nonneg_right hKb (by positivity)
            have h2 : (2 * C₀ + 2) * (E + E) + ε ≤ (2 * (2 * C₀ + 4) + 1) * (E + ε) := by nlinarith
            calc _ = q * ((2 * C₀ + 2) * (E + E) + ε) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) hq
        _ ≤ q * E' := mul_le_mul_of_nonneg_left habs hq

end IsingCompleteness.Nrm
