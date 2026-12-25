-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialFam
public import IsingCompleteness.Calculus.StepsOne
public import IsingCompleteness.Calculus.SpecialRead

/-!
# The operators of the grids on the parts of a state

`opGrid` of a state is the sum of the operators for one grid each, applied to the parts of the state that are good for this grid. In particular the operator of the symbol one is the identity.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The new cells of the grid `j` in the definition of `opSum`. -/
noncomputable def newL (𝒟 : OpData P) (L : ℝ) (j : ℕ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) : Lists (𝒟.grid L j) J := reachL 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) Ψ

/-- The set of the new cells. -/
def newSet (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx} (𝒩 : Lists 𝒯 I) (Ψ : Sym I J) (z : J.W) : Set (J.ι z × 𝒯.Z) :=
  {x | ∃ (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (c : Fin n → 𝒯.Z) (t : Fin n → J.ι z) (l : Fin n → Pt), (∀ i, (o i, c i) ∈ 𝒩 w) ∧ 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0 ∧ ∃ i, x = (t i, c i)}

lemma reachL_eq (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx} (𝒩 : Lists 𝒯 I) (Ψ : Sym I J) (z : J.W) (h : (newSet 𝒟 𝒯 L 𝒩 Ψ z).Finite) : reachL 𝒟 𝒯 L 𝒩 Ψ z = h.toFinset := by
  unfold reachL; exact dite_eq_left h

lemma reach_reachL (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx} (𝒩 : Lists 𝒯 I) (Ψ : Sym I J) (h : ∀ z, (newSet 𝒟 𝒯 L 𝒩 Ψ z).Finite) : Reach 𝒟 𝒯 L 𝒩 (reachL 𝒟 𝒯 L 𝒩 Ψ) Ψ := by
  intro w z n o c t l h1 h2 i
  rw [reachL_eq 𝒟 𝒯 L 𝒩 Ψ z (h z), Set.Finite.mem_toFinset]
  exact ⟨w, n, o, c, t, l, h1, h2, i, rfl⟩

lemma newSet_subset {𝒟 : OpData P} {𝒯 : Cutting} {L : ℝ} {I J : Idx} {𝒩 : Lists 𝒯 I} {𝒩' : Lists 𝒯 J} {Ψ : Sym I J} (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) (z : J.W) : newSet 𝒟 𝒯 L 𝒩 Ψ z ⊆ 𝒩' z := by
  rintro _ ⟨w, n, o, c, t, l, h1, h2, i, rfl⟩
  exact h w z n o c t l h1 h2 i

/-- If the new cells lie in a short list, the list of the definition is short too. -/
lemma short_reachL {𝒟 : OpData P} {𝒯 : Cutting} {L L₁ : ℝ} {I J : Idx} {𝒩 : Lists 𝒯 I} {𝒩' : Lists 𝒯 J} {Ψ : Sym I J} (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) (hs : Short L₁ 𝒩') :
    (∀ z, (newSet 𝒟 𝒯 L 𝒩 Ψ z).Finite) ∧ Short L₁ (reachL 𝒟 𝒯 L 𝒩 Ψ) := by
  have hf : ∀ z, (newSet 𝒟 𝒯 L 𝒩 Ψ z).Finite := fun z => (𝒩' z).finite_toSet.subset (newSet_subset h z)
  refine ⟨hf, fun z => le_trans ?_ (hs z)⟩
  rw [reachL_eq 𝒟 𝒯 L 𝒩 Ψ z (hf z)]
  exact_mod_cast Finset.card_le_card fun x hx => newSet_subset h z ((Set.Finite.mem_toFinset _).1 hx)

/-- A symbol on the diagonal does not leave the cells. -/
lemma reach_diag (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I : Idx} (𝒩 : Lists 𝒯 I) (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) : Reach 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag f) := by
  classical
  intro w z n o c t l h1 h2 i
  by_cases h : w = z
  · subst h
    by_cases h3 : o = t ∧ Function.Surjective o
    · rw [← h3.1]; exact h1 i
    · refine absurd ?_ h2
      have : Sym.diag f w w n o t = fun _ => 0 := funext fun l => by rw [diag_self, if_neg h3]
      rw [this]; unfold OpData.blk; rw [mul_zero]
  · refine absurd ?_ h2
    have : Sym.diag f w z n o t = fun _ => 0 := funext fun l => diag_ne f h n o t l
    rw [this]; unfold OpData.blk; rw [mul_zero]

/-! ### The lists of the new cells do not matter -/

lemma quant_zero {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ) : T.quant z L (fun _ => 0) = 0 := by
  have h0 : ∀ a, hatF (fun _ : ν → Pt => (0 : ℂ)) a = 0 := fun a => by unfold hatF; simp
  have hex : ∃ A : T.HH ν →L[ℂ] T.HH ν, ∀ x, A x = ∫ a, hatF (fun _ : ν → Pt => (0 : ℂ)) a • T.expoN z L a x := ⟨0, fun x => by simp [h0]⟩
  have e : T.quant z L (fun _ : ν → Pt => (0 : ℂ)) = hex.choose := by unfold ScalingLimit.quant; exact dite_eq_left hex
  rw [e]
  ext x
  rw [hex.choose_spec x]; simp [h0]

lemma opCut_lists (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx} (𝒩 : Lists 𝒯 I) (Ψ : Sym I J) {𝒩₁ 𝒩₂ : Lists 𝒯 J} (h1 : Reach 𝒟 𝒯 L 𝒩 𝒩₁ Ψ) (h2 : Reach 𝒟 𝒯 L 𝒩 𝒩₂ Ψ) :
    opCut Em 𝒟 𝒯 L 𝒩 𝒩₁ Ψ = opCut Em 𝒟 𝒯 L 𝒩 𝒩₂ Ψ := by
  classical
  have key : ∀ w z, entry Em 𝒟 𝒯 L (𝒩 w) (𝒩₁ z) (fun n o t l => Ψ w z n o t l) = entry Em 𝒟 𝒯 L (𝒩 w) (𝒩₂ z) (fun n o t l => Ψ w z n o t l) := by
    intro w z
    unfold entry
    refine Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_)
    by_cases h : ∃ l, 𝒟.blk L p.base (Ψ w z n p.fac t) l ≠ 0
    · obtain ⟨l, hl⟩ := h
      rw [if_pos (h1 w z n p.fac (fun i => (p.1 i).2) t l (fun i => p.2.2 i) hl), if_pos (h2 w z n p.fac (fun i => (p.1 i).2) t l (fun i => p.2.2 i) hl)]
    · have h0 : 𝒟.blk L p.base (fun l => Ψ w z n p.fac t l) = fun _ => 0 := funext fun l => by_contra fun hl => h ⟨l, hl⟩
      rw [h0, quant_zero]
      simp
  unfold opCut
  congr 1
  funext w z
  rw [key]

/-! ### Bounds for the first step and for the parts -/

lemma norm_emb_le (ι : Type) [Fintype ι] : ‖(Em.emb ι).toContinuousLinearMap‖ ≤ 1 := (Em.emb ι).norm_toContinuousLinearMap_le

lemma norm_backL_le (ι : Type) [Fintype ι] : ‖Em.back ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact norm_back_le Em f

lemma norm_occL_le (ι : Type) [Fintype ι] : ‖T.occ (ι := ι)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact norm_occ_le f

lemma norm_comp_le' {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {A : Y →L[ℂ] Z} {B : X →L[ℂ] Y} {a b : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) : ‖A.comp B‖ ≤ a * b := (ContinuousLinearMap.opNorm_comp_le A B).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

lemma ends_norm (𝒟 : OpData P) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (ι : Type) [Fintype ι], ‖𝒟.ends T ι‖ ≤ M := by
  obtain ⟨Λ, hφ⟩ := 𝒟.φ_gevrey
  obtain ⟨M, hM, h⟩ := ecut_norm (T := T) hφ
  exact ⟨M, hM, fun ι _ => by have := norm_comp_le' (h ι) (norm_occL_le (T := T) ι); rwa [mul_one] at this⟩

lemma first_norm (𝒟 : OpData P) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (ι : Type) [Fintype ι] (B : Set (ι × Plane)), ‖𝒟.first Em B‖ ≤ M := by
  obtain ⟨Λ, hφ⟩ := 𝒟.φ₁_gevrey
  obtain ⟨M, hM, h⟩ := ecut_norm (T := T) hφ
  refine ⟨M, hM, fun ι _ B => ?_⟩
  have := norm_comp_le' (norm_occL_le (T := T) ι) (norm_comp_le' (h ι) (norm_comp_le' (norm_backL_le Em ι) (norm_comp_le' (LimB.norm_KE_le S B) (norm_emb_le Em ι))))
  simp only [one_mul, mul_one] at this
  exact this

lemma good_norm (𝒟 : OpData P) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (L : ℝ) (j : ℕ) (ι : Type) [Fintype ι], ‖𝒟.good Em L j ι‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := ends_norm (T := T) 𝒟
  refine ⟨M, hM, fun L j ι _ => ?_⟩
  have hl : ∀ l : List (S.KK ω ι →L[ℂ] S.KK ω ι), (∀ A ∈ l, ‖A‖ ≤ 1) → ‖l.prod‖ ≤ 1 := by
    intro l
    induction l with
    | nil => intro _; exact ContinuousLinearMap.norm_id_le
    | cons A l ih =>
      intro hA
      rw [List.prod_cons]
      have := norm_comp_le' (hA A List.mem_cons_self) (ih fun B hB => hA B (List.mem_cons_of_mem _ hB))
      rwa [mul_one] at this
  have h1 : ‖(((List.range j).map fun i => (1 - S.KE ω ((𝒟.gridW 2 L i).all ι) : S.KK ω ι →L[ℂ] S.KK ω ι)).reverse.prod)‖ ≤ 1 := by
    refine hl _ fun A hA => ?_
    rw [List.mem_reverse, List.mem_map] at hA
    obtain ⟨i, -, rfl⟩ := hA
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact LimB.norm_sub_KE_le S _ f
  have := norm_comp_le' (h ι) (norm_comp_le' (norm_backL_le Em ι) (norm_comp_le' (LimB.norm_KE_le S ((𝒟.gridW 2 L j).all ι)) (norm_comp_le' h1 (norm_emb_le Em ι))))
  simp only [mul_one] at this
  exact this

/-! ### The parts of a state -/

lemma isCell_three {I : Idx} {L : ℝ} (hL : 0 ≤ L) {B : Reg I} (hB : IsCell L B) : ∀ w, ∃ z : I.ι w → Plane, B w ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ))} := fun w => by
  obtain ⟨z, hz⟩ := hB w
  refine ⟨z, fun x hx => (hz hx).trans (Real.exp_le_exp.2 ?_)⟩
  have := Real.rpow_nonneg hL (1 / 100 : ℝ)
  linarith

/-- The new cells of the operator lie in finite, short lists, for every grid. -/
def Fine (𝒟 : OpData P) (L : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) : Prop :=
  ∀ j < P.grids, (∀ z, (newSet 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) Ψ z).Finite) ∧ Short L (newL 𝒟 L j B Ψ)

lemma exp_large : ∀ᶠ L : ℝ in atTop, L ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  filter_upwards [log_small 1 one_pos (by norm_num : (0 : ℝ) < 1 / 40), eventually_gt_atTop 0] with L h1 h2
  rw [one_mul, one_mul] at h1
  calc L = Real.exp (Real.log L) := (Real.exp_log h2).symm
    _ ≤ _ := Real.exp_le_exp.2 h1

/-- The norm of the sum over the grids. -/
lemma opSum_norm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) (K : ℕ → ℝ) : ∃ C L₀ : ℝ, 0 < C ∧ ∀ L ≥ L₀, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A : ℝ),
    IsSym P K L A Ψ → IsCell L B → Fine 𝒟 L B Ψ → ‖opSum Em 𝒟 L B Ψ‖ ≤ C * A * L ^ (1 / 50 : ℝ) := by
  obtain ⟨C, L₁, h1⟩ := opCut_apply Em 𝒟 hIn hω hm K
  obtain ⟨L₂, h2⟩ := grid_ok 𝒟
  obtain ⟨M, hM, h3⟩ := good_norm Em 𝒟
  obtain ⟨L₃, h4⟩ := eventually_atTop.1 (exp_large.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨P.grids * (|C| * M) + 1, max L₁ (max L₂ L₃), by positivity, fun L hL I J B Ψ A hΨ hB hf => ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨hLe, hL0⟩ := h4 L ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hA := hΨ.amp
  have hpow : 0 ≤ L ^ (1 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
  have key : ∀ j ∈ Finset.range P.grids, ‖(opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (reachL 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) Ψ) Ψ).comp (famMap T fun w => 𝒟.good Em L j (I.ι w))‖ ≤
      |C| * M * (A * L ^ (1 / 50 : ℝ)) := by
    intro j hj
    obtain ⟨g1, g2⟩ := h2 L hL2 I B (isCell_three (by linarith) hB) j (Finset.mem_range.1 hj)
    have h5 := (h1 L hL1 L (𝒟.grid L j) I J (nearL 𝒟 L j B) (newL 𝒟 L j B Ψ) Ψ A le_rfl hLe g1 g2 (hf j (Finset.mem_range.1 hj)).2 hΨ).1
    have h6 := (famMap_spec (T := T) (fun w => 𝒟.good Em L j (I.ι w)) (by linarith : 0 ≤ M) fun w => h3 L j _).2
    refine (norm_comp_le' h5 h6).trans ?_
    calc C * A * L ^ (1 / 50 : ℝ) * M = C * (M * (A * L ^ (1 / 50 : ℝ))) := by ring
      _ ≤ |C| * (M * (A * L ^ (1 / 50 : ℝ))) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = _ := by ring
  unfold opSum
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ key).trans ?_)
  rw [Finset.card_range, nsmul_eq_mul]
  nlinarith [mul_nonneg hA hpow]

/-- **The operator of the grids on the parts of a state.** -/
theorem opGrid_parts (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ c' > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, 0 < C ∧ ∀ L ≥ L₀,
    ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A : ℝ) (v : T.Fam I) (Y' q : ℝ), IsSym P K L A Ψ → IsCell L B → Tame P 𝒟.reach L B Ψ → Fine 𝒟 L B Ψ → Y' ≤ 401 / 400 * P.Y → IsState Em c L Y' q B v →
      ∃ u : ℕ → T.Fam I, ‖v - ∑ j ∈ Finset.range P.grids, u j‖ ≤ q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ∧
        (∀ j < P.grids, IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (cellReg (𝒟.grid L j) (nearL 𝒟 L j B) (L ^ (1 / 3 : ℝ))) (u j) ∧
          IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (Reg.nbhd (2 * L ^ (1 / 4 : ℝ)) B) (u j)) ∧
        ‖opGrid Em 𝒟 L B Ψ v - ∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B Ψ) Ψ (u j)‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨Cf, hCf, heq⟩ := opSum_eq Em hIn hω
  refine ⟨Cf P, hCf P, fun 𝒟 h𝒟 K c hc => ?_⟩
  obtain ⟨c₁, hc₁, L₁, h1⟩ := first_state_room Em 𝒟 hIn hω hm c hc
  obtain ⟨c₂, hc₂, L₂, h2⟩ := grids_split Em 𝒟 hIn hω hm c hc
  obtain ⟨Cn, L₃, hCn, h3⟩ := opSum_norm Em hIn hω hm 𝒟 K
  obtain ⟨L₄, h4⟩ := grid_ok 𝒟
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun N => ?_⟩
  obtain ⟨Ce, L₅, h5⟩ := heq P P hm hm 𝒟 𝒟 h𝒟 h𝒟 K c₂ hc₂ N
  have hY := P.m_pos.trans_le P.Y_large
  have ev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ (1 + 1 / (8 * Real.log L)) * (401 / 400 * P.Y) ≤ 81 / 80 * P.Y ∧ L ^ (1 / 50 : ℝ) * Real.exp (-(min c₁ c₂ * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(N : ℝ)) ∧ 0 < Real.log L := by
    have e1 : Tendsto (fun L : ℝ => (1 + 1 / (8 * Real.log L)) * (401 / 400 * P.Y)) atTop (nhds ((1 + 0) * (401 / 400 * P.Y))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8)))).mul_const _
    filter_upwards [eventually_ge_atTop 1, e1.eventually_le_const (show (1 + 0) * (401 / 400 * P.Y) < 81 / 80 * P.Y by linarith), asy_neg (1 / 50) N (lt_min hc₁ hc₂) (by norm_num : (0 : ℝ) < 1 / 20),
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with L a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨L₆, h6⟩ := eventually_atTop.1 ev
  refine ⟨2 * Cn + P.grids * (|Ce| * 2) + 1, max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆)))), by positivity, fun L hL I J B Ψ A v Y' q hΨ hB hT hf hY' hv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6⟩ := hL
  obtain ⟨hL0, hE, hsmall, hlog⟩ := h6 L hL6
  have hL00 : 0 ≤ L := by linarith
  have hs0 : 0 ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL00 _
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  have hA := hΨ.amp
  set e := Real.exp (-(min c₁ c₂ * L ^ (1 / 20 : ℝ))) with he
  have hr : 0 ≤ L ^ (1 / 20 : ℝ) := Real.rpow_nonneg hL00 _
  have hv1 : IsState Em c L Y' q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) v := isState_mono Em hv le_rfl hL00 le_rfl le_rfl fun w => Clus.subset_nbhd hs0 (B w)
  have f1 := h1 L hL1 I B v q hB (isState_mono Em hv le_rfl hL00 (by linarith) le_rfl fun w => subset_rfl)
  obtain ⟨u, hu1, hu2⟩ := h2 L hL2 I B v Y' q hB (by linarith) hv1
  have k1 : Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) ≤ e := by rw [he]; gcongr; exact min_le_left _ _
  have k2 : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ e := by rw [he]; gcongr; exact min_le_right _ _
  have hE' : (1 + 1 / (8 * Real.log L)) * Y' ≤ 81 / 80 * P.Y := le_trans (mul_le_mul_of_nonneg_left hY' (by positivity)) hE
  have hu3 : ∀ j < P.grids, IsState Em (min c₁ c₂) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (cellReg (𝒟.grid L j) (nearL 𝒟 L j B) (L ^ (1 / 3 : ℝ))) (u j) ∧
      IsState Em (min c₁ c₂) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (Reg.nbhd (2 * L ^ (1 / 4 : ℝ)) B) (u j) := fun j hj =>
    ⟨isState_mono Em (hu2 j hj).1 (min_le_right _ _) hL00 le_rfl le_rfl fun w => subset_rfl, isState_mono Em (hu2 j hj).2.1 (min_le_right _ _) hL00 le_rfl le_rfl fun w => subset_rfl⟩
  refine ⟨u, hu1.trans (mul_le_mul_of_nonneg_left k2 hq), hu3, ?_⟩
  set v₁ := famMap T (fun w => 𝒟.first Em (B w)) v with hv₁
  have e0 : opGrid Em 𝒟 L B Ψ v = opSum Em 𝒟 L B Ψ v₁ := rfl
  have e1 : ∀ j ∈ Finset.range P.grids, ‖opSum Em 𝒟 L B Ψ (u j) - opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B Ψ) Ψ (u j)‖ ≤ |Ce| * 2 * (A * q * L ^ (-(N : ℝ))) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨g1, g2⟩ := h4 L hL4 I B (isCell_three hL00 hB) j hj'
    have hr3 : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL00 _
    have hE'' : (1 + 1 / (8 * Real.log L)) * Y' ≤ 81 / 80 * min P.Y P.Y := by rw [min_self]; exact hE'
    refine (h5 L hL5 (𝒟.grid L j) I J B (nearL 𝒟 L j B) (newL 𝒟 L j B Ψ) Ψ A (2 * q) (u j) g1 g2 (hf j hj').2 hΨ hΨ hB hT (reach_reachL 𝒟 _ L _ Ψ (hf j hj').1)
      (isState_mono Em (hu2 j hj').2.1 le_rfl hL00 hE'' le_rfl fun w => subset_rfl)
      (isState_mono Em (hu2 j hj').1 le_rfl hL00 hE'' le_rfl fun w x hx => ?_)).trans ?_
    · obtain ⟨c, hc1, hc2⟩ := hx
      exact ⟨c, hc1, fun y hy => hc2 y (hy.trans (by linarith))⟩
    · have hp : 0 ≤ A * q * L ^ (-(N : ℝ)) := by positivity
      calc Ce * A * (2 * q) * L ^ (-(N : ℝ)) = Ce * 2 * (A * q * L ^ (-(N : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) zero_le_two) hp
  have e2 : ‖v₁ - ∑ j ∈ Finset.range P.grids, u j‖ ≤ 2 * (q * e) := by
    calc _ = ‖(v₁ - v) + (v - ∑ j ∈ Finset.range P.grids, u j)‖ := by congr 1; abel
      _ ≤ q * e + q * e := (norm_add_le _ _).trans (add_le_add (f1.trans (mul_le_mul_of_nonneg_left k1 hq)) (hu1.trans (mul_le_mul_of_nonneg_left k2 hq)))
      _ = _ := by ring
  have e3 : ‖opSum Em 𝒟 L B Ψ (v₁ - ∑ j ∈ Finset.range P.grids, u j)‖ ≤ 2 * Cn * (A * q * L ^ (-(N : ℝ))) := by
    refine ((opSum Em 𝒟 L B Ψ).le_of_opNorm_le (h3 L hL3 I J B Ψ A hΨ hB hf) _).trans ?_
    calc Cn * A * L ^ (1 / 50 : ℝ) * ‖v₁ - ∑ j ∈ Finset.range P.grids, u j‖ ≤ Cn * A * L ^ (1 / 50 : ℝ) * (2 * (q * e)) := by
          have := Real.rpow_nonneg hL00 (1 / 50 : ℝ); gcongr
      _ = 2 * Cn * (A * q * (L ^ (1 / 50 : ℝ) * e)) := by ring
      _ ≤ 2 * Cn * (A * q * L ^ (-(N : ℝ))) := by gcongr
  have e4 : opGrid Em 𝒟 L B Ψ v - ∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B Ψ) Ψ (u j) =
      opSum Em 𝒟 L B Ψ (v₁ - ∑ j ∈ Finset.range P.grids, u j) + ∑ j ∈ Finset.range P.grids, (opSum Em 𝒟 L B Ψ (u j) - opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B Ψ) Ψ (u j)) := by
    rw [e0, map_sub, map_sum, Finset.sum_sub_distrib]; abel
  rw [e4]
  refine (norm_add_le _ _).trans ((add_le_add e3 ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ e1))).trans ?_)
  rw [Finset.card_range, nsmul_eq_mul]
  have hp : 0 ≤ A * q * L ^ (-(N : ℝ)) := by positivity
  calc _ = (2 * Cn + P.grids * (|Ce| * 2)) * (A * q * L ^ (-(N : ℝ))) := by ring
    _ ≤ (2 * Cn + P.grids * (|Ce| * 2) + 1) * (A * q * L ^ (-(N : ℝ))) := mul_le_mul_of_nonneg_right (by linarith) hp
    _ = _ := by ring

/-- Symbols on the diagonal have short lists of new cells. -/
lemma fine_diag (𝒟 : OpData P) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ), IsCell L B → Fine 𝒟 L B (Sym.diag f) := by
  obtain ⟨L₀, h⟩ := grid_ok 𝒟
  refine ⟨max L₀ 0, fun L hL I B f hB j hj => ?_⟩
  exact short_reachL (reach_diag 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) f) (h L ((le_max_left _ _).trans hL) I B (isCell_three ((le_max_right _ _).trans hL) hB) j hj).2

lemma reach_pos (𝒟 : OpData P) : 0 < 𝒟.reach := by
  have h1 := 𝒟.ε₁_pos; have h2 := 𝒟.κ_pos; have h3 := P.m_pos
  unfold OpData.reach; positivity

/-- **The operator of the symbol one is the identity.** -/
theorem opGrid_unit (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, 0 < C ∧ ∀ L ≥ L₀,
    ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ P.Y → IsState Em c L Y' q B v → ‖opGrid Em 𝒟 L B (oneSym I) v - v‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := opGrid_parts Em hIn hω hm
  obtain ⟨C₂, hC₂, h2⟩ := opCut_one Em hIn hω hm
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun 𝒟 h𝒟 c hc N => ?_⟩
  have hε := 𝒟.ε₁_pos
  have h𝒟1 : C₁ * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (by gcongr; exact le_max_left _ _) h𝒟
  have h𝒟2 : C₂ * 𝒟.ε₁ ≤ 𝒟.κ := le_trans (by gcongr; exact le_max_right _ _) h𝒟
  obtain ⟨c', hc', h1'⟩ := h1 𝒟 h𝒟1 (fun _ => 1) c hc
  obtain ⟨C₃, L₃, hC₃, h3⟩ := h1' N
  obtain ⟨⟨C₄, L₄, h4⟩, -⟩ := h2 𝒟 h𝒟2 c' hc' N
  obtain ⟨L₅, h5⟩ := grid_ok 𝒟
  obtain ⟨L₆, h6⟩ := fine_diag 𝒟
  obtain ⟨L₇, h7⟩ := Tame.diag P 𝒟.reach (reach_pos 𝒟).le
  have hY := P.m_pos.trans_le P.Y_large
  have ev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ (1 + 1 / (8 * Real.log L)) * P.Y ≤ 81 / 80 * P.Y ∧ L ^ (0 : ℝ) * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(N : ℝ)) ∧ 0 < Real.log L := by
    have e1 : Tendsto (fun L : ℝ => (1 + 1 / (8 * Real.log L)) * P.Y) atTop (nhds ((1 + 0) * P.Y)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8)))).mul_const _
    filter_upwards [eventually_ge_atTop 1, e1.eventually_le_const (show (1 + 0) * P.Y < 81 / 80 * P.Y by linarith), asy_neg 0 N hc' (by norm_num : (0 : ℝ) < 1 / 20),
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with L a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨L₈, h8⟩ := eventually_atTop.1 ev
  refine ⟨C₃ + P.grids * (|C₄| * 2) + 1, max L₃ (max L₄ (max L₅ (max L₆ (max L₇ L₈)))), by positivity, fun L hL I B v Y' q hB hY' hv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL3, hL4, hL5, hL6, hL7, hL8⟩ := hL
  obtain ⟨hL0, hE, hsmall, hlog⟩ := h8 L hL8
  have hL00 : 0 ≤ L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  obtain ⟨u, u1, u2, u3⟩ := h3 L hL3 I I B (oneSym I) 1 v Y' q (oneSym_isSym P hL0) hB (h7 L hL7 I B _ hB) (h6 L hL6 I B _ hB) (by linarith) hv
  set nn := L ^ (-(N : ℝ)) with hnn
  have hnn0 : 0 ≤ nn := Real.rpow_nonneg hL00 _
  have e1 : ∀ j ∈ Finset.range P.grids, ‖opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B (oneSym I)) (oneSym I) (u j) - u j‖ ≤ |C₄| * 2 * (q * nn) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨g1, g2⟩ := h5 L hL5 I B (isCell_three hL00 hB) j hj'
    have hr3 : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL00 _
    have hE' : (1 + 1 / (8 * Real.log L)) * Y' ≤ 41 / 40 * P.Y := (le_trans (mul_le_mul_of_nonneg_left hY' (by positivity)) hE).trans (by linarith)
    have hst : IsState Em c' L (41 / 40 * P.Y) (2 * q) (cellReg (𝒟.grid L j) (nearL 𝒟 L j B) (L ^ (1 / 3 : ℝ) / 8)) (u j) :=
      isState_mono Em (u2 j hj').1 le_rfl hL00 hE' le_rfl fun w x hx => by
        obtain ⟨c, hc1, hc2⟩ := hx
        exact ⟨c, hc1, fun y hy => hc2 y (hy.trans (by linarith))⟩
    have h9 := h4 L hL4 (𝒟.grid L j) I (nearL 𝒟 L j B) (2 * q) (u j) g1 g2 hst
    have h10 := opCut_lists Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (oneSym I) (reach_diag 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) _) (reach_reachL 𝒟 _ L _ _ (h6 L hL6 I B _ hB j hj').1)
    rw [show newL 𝒟 L j B (oneSym I) = reachL 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (oneSym I) from rfl, ← h10]
    refine h9.trans ?_
    calc C₄ * (2 * q) * nn = C₄ * 2 * (q * nn) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) zero_le_two) (by positivity)
  rw [Real.rpow_zero, one_mul] at hsmall
  have e2 : opGrid Em 𝒟 L B (oneSym I) v - v = (opGrid Em 𝒟 L B (oneSym I) v - ∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B (oneSym I)) (oneSym I) (u j)) +
      ∑ j ∈ Finset.range P.grids, (opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B (oneSym I)) (oneSym I) (u j) - u j) - (v - ∑ j ∈ Finset.range P.grids, u j) := by
    rw [Finset.sum_sub_distrib]; abel
  rw [e2]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add u3 ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ e1)))) (u1.trans (mul_le_mul_of_nonneg_left hsmall hq))).trans ?_)
  rw [Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end

end IsingCompleteness.Spc
