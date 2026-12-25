-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOp

/-!
# The operator of a cutting is a sum of products

`cutN` is the part of the operator with `n` clusters, `syn ∘ blkOp ∘ ana`. The operator `opCut` is the sum of these parts.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section cut
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {I J : Idx} {n : ℕ}
  {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)}

/-- The motions commute with the projection to occupied vectors. -/
theorem occ_expoN {ν : Type} [Fintype ν] (z : ν → Plane) (L : ℝ) (a : ν → Vec3 × (ℝ × ℝ)) (x : T.HH ν) : T.occ (T.expoN z L a x) = T.expoN z L a (T.occ x) := by
  have h : ∀ i, (offVac T).comp (T.expo (z i) L (a i)) = (T.expo (z i) L (a i)).comp (offVac T) := fun i => by
    refine ContinuousLinearMap.ext fun ψ => ?_
    have h1 : ⟪T.vac, T.expo (z i) L (a i) ψ⟫_ℂ = ⟪T.vac, ψ⟫_ℂ := by
      conv_lhs => rw [← T.expo_vac (z i) L (a i)]
      exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.expo (z i) L (a i))).1 (T.expo_norm (z i) L (a i)) T.vac ψ
    simp only [ContinuousLinearMap.comp_apply, offVac_apply, map_sub, map_smul, h1, T.expo_vac]
  have e : (T.occ : T.HH ν →L[ℂ] T.HH ν).comp (T.expoN z L a) = (T.expoN z L a).comp T.occ := by
    rw [occ_eq, ScalingLimit.expoN, HT.map_comp, HT.map_comp]; exact congrArg HT.map (funext h)
  exact congrArg (fun A : T.HH ν →L[ℂ] T.HH ν => A x) e

theorem part_occupied {ν ι : Type} [Fintype ν] [Fintype ι] (o : ν → ι) (D : ν → Set Plane) (v : T.HH ι) : T.occ (Em.part o D v) = Em.part o D v :=
  occ_occ_apply T ν _

theorem blk_compact (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) : HasCompactSupport (𝒟.blk L z F) := by
  have h : HasCompactSupport fun l => (cutf 𝒟 n l : ℂ) := (cutf_compact 𝒟 n).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  exact h.mul_right

theorem blkF_eq_blk {L : ℝ} {Ψ : Sym I J} {x : NIx 𝒯 𝒩 n} {y : NIx 𝒯 𝒩' n} (h : ids x.2 = ids y.2) :
    blkF 𝒟 L Ψ x y = 𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) := funext fun _ => ite_eq_left h

theorem blkF_eq_zero {L : ℝ} {Ψ : Sym I J} {x : NIx 𝒯 𝒩 n} {y : NIx 𝒯 𝒩' n} (h : ids x.2 ≠ ids y.2) : blkF 𝒟 L Ψ x y = fun _ => 0 := funext fun _ => ite_eq_right h

open Classical in
/-- The part of one component with `n` clusters, computed with the names or with the new factors. -/
theorem targets_eq {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hΨ : IsSym P K L A Ψ) (w : I.W) (z : J.W) (x : Names 𝒯 (𝒩 w) n → T.HH (Fin n)) (hx : ∀ p, T.occ (x p) = x p) :
    ∑ q : Names 𝒯 (𝒩' z) n, Em.readH q.fac q.cell (T.occ (∑ p, T.quant p.base L (blkF 𝒟 L Ψ ⟨w, p⟩ ⟨z, q⟩) (x p))) =
      ∑ p : Names 𝒯 (𝒩 w) n, ∑ t : Fin n → J.ι z, if ∀ i, (t i, (p.1 i).2) ∈ 𝒩' z then Em.readH t p.cell (T.quant p.base L (𝒟.blk L p.base (Ψ w z n p.fac t)) (x p)) else 0 := by
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsm : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (𝒟.blk L p.base (Ψ w z n p.fac t)) := fun t => blk_contDiff 𝒟 n L _ (hΨ.smooth _ _ _ _ _)
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (sum_targets (𝒩 := 𝒩' z) (ids p)
    (fun t => if ∀ i, (t i, (p.1 i).2) ∈ 𝒩' z then Em.readH t p.cell (T.quant p.base L (𝒟.blk L p.base (Ψ w z n p.fac t)) (x p)) else 0) fun t ht => ?_)
  · by_cases h : ids p = ids q
    · have h1 : blkF 𝒟 L Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, q⟩ : NIx 𝒯 𝒩' n) = 𝒟.blk L p.base (Ψ w z n p.fac q.fac) := blkF_eq_blk 𝒟 (x := ⟨w, p⟩) (y := ⟨z, q⟩) h
      have h2 : ∀ i, (q.fac i, (p.1 i).2) ∈ 𝒩' z := fun i => by
        have : (q.fac i, (p.1 i).2) = q.1 i := Prod.ext rfl (congrFun h i)
        rw [this]; exact q.2.2 i
      rw [ite_eq_left h, ite_eq_left h2, h1, ← cell_of_ids h, quant_comm T (hsm q.fac) (blk_compact 𝒟 L _ _) p.base L T.occ (fun a y => occ_expoN p.base L a y), hx p]
    · have h1 : blkF 𝒟 L Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, q⟩ : NIx 𝒯 𝒩' n) = fun _ => 0 := blkF_eq_zero 𝒟 (x := ⟨w, p⟩) (y := ⟨z, q⟩) h
      rw [ite_eq_right h, h1, quant_zero]; simp
  · by_cases hmem : ∀ i, (t i, (p.1 i).2) ∈ 𝒩' z
    swap
    · exact absurd (ite_eq_right hmem) ht
    have h1 : ∃ l, 𝒟.blk L p.base (Ψ w z n p.fac t) l ≠ 0 := by
      by_contra hc
      push Not at hc
      refine ht ?_
      have : 𝒟.blk L p.base (Ψ w z n p.fac t) = fun _ => 0 := funext hc
      rw [this, quant_zero]; simp
    obtain ⟨l, hl⟩ := h1
    exact target_name 𝒟 hΨ p t hl hmem

/-- The part of the operator with `n` clusters. -/
noncomputable def cutN (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') (hn : n ≤ P.n₀) (L : ℝ) (Ψ : Sym I J) : T.Fam I →L[ℂ] T.Fam J :=
  (syn Em 𝒟 hm h' hn).comp ((blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ)).comp (ana Em 𝒟 hm h hn))

open Classical in
/-- The components of the part with `n` clusters. -/
theorem cutN_hasSum (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') (hn : n ≤ P.n₀) {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ)
    (v : T.Fam I) (z : J.W) :
    HasSum (fun w => ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ p : Names 𝒯 (𝒩 w) n, ∑ t : Fin n → J.ι z, if ∀ i, (t i, (p.1 i).2) ∈ 𝒩' z then
      Em.readH t p.cell (T.quant p.base L (𝒟.blk L p.base (Ψ w z n p.fac t)) (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w)))) else 0)) ((cutN Em 𝒟 hm h h' hn L Ψ v) z) := by
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K n
  have hF := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL le_rfl hΨ
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' n
  have hv := (hC L hL _ _ n _ _ _ A le_rfl hF).2 (ana Em 𝒟 hm h hn v)
  -- the sums for the blocks
  have h1 : ∀ q : Names 𝒯 (𝒩' z) n, HasSum (fun w => ∑ p : Names 𝒯 (𝒩 w) n, T.quant p.base L (blkF 𝒟 L Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, q⟩ : NIx 𝒯 𝒩' n)) (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w))))
      ((blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm h hn v)) (⟨z, q⟩ : NIx 𝒯 𝒩' n) : T.HH (Fin n)) := fun q => by
    obtain ⟨h2, h3, -⟩ := hv ⟨z, q⟩
    have h4 := h2.hasSum
    rw [← h3] at h4
    exact h4.sigma fun w => hasSum_fintype _
  -- the synthesis
  have h2 := hasSum_sum (s := Finset.univ) fun (q : Names 𝒯 (𝒩' z) n) _ => ((Em.readH q.fac q.cell).comp T.occ).hasSum (h1 q)
  have h3 := (((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z)).hasSum h2
  refine HasSum.congr_fun h3 fun w => ?_
  have h4 := targets_eq Em 𝒟 (n := n) (𝒩 := 𝒩) (𝒩' := 𝒩') hΨ w z (fun p => Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w))) fun p => part_occupied Em _ _ _
  rw [← h4]
  rfl

/-- The part with `n` clusters has a norm that grows at most slowly. -/
theorem cutN_norm (hm : P.m = T.m) (K : ℕ → ℝ) (N₀ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩')
    (n : ℕ) (hn : n ≤ P.n₀) (L A : ℝ) (Ψ : Sym I J), n ≤ N₀ → 1 ≤ L → IsSym P K L A Ψ → ‖cutN Em 𝒟 hm h h' hn L Ψ‖ ≤ C * A * L ^ (5 * N₀ * P.δ) := by
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K N₀
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' N₀
  refine ⟨Real.sqrt 2 * |C| * Real.sqrt (2 * N₀.factorial), by positivity, fun 𝒯 I J 𝒩 𝒩' h h' n hn L A Ψ hn₀ hL hΨ => ?_⟩
  have hF := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL hn₀ hΨ
  have h1 := (hC L hL _ _ n _ _ _ A hn₀ hF).1
  have hA := hΨ.amp
  have hL0 : 0 < L := hΨ.scale_pos
  have h2 : ‖blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩' n → (Fin n → Pt) → ℂ)‖ ≤ |C| * A * L ^ (5 * N₀ * P.δ) :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hA) (by positivity))
  have h3 : ‖ana Em 𝒟 hm h hn‖ ≤ Real.sqrt (2 * N₀.factorial) := (ana_norm Em 𝒟 hm h hn).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hn₀) (by norm_num)))
  calc ‖cutN Em 𝒟 hm h h' hn L Ψ‖ ≤ ‖syn Em 𝒟 hm h' hn‖ * (‖blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩' n → (Fin n → Pt) → ℂ)‖ * ‖ana Em 𝒟 hm h hn‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt 2 * ((|C| * A * L ^ (5 * N₀ * P.δ)) * Real.sqrt (2 * N₀.factorial)) := by
        refine mul_le_mul (syn_norm Em 𝒟 hm h' hn) (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)) (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-! ### The operator of the cutting -/

open Classical in
theorem entry_apply (L : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ] (𝒩₀ : Finset (ι × 𝒯.Z)) (𝒩₁ : Finset (κ × 𝒯.Z)) (Ψ : ∀ n : ℕ, (Fin n → ι) → (Fin n → κ) → (Fin n → Pt) → ℂ) (x : T.HH ι) :
    entry Em 𝒟 𝒯 L 𝒩₀ 𝒩₁ Ψ x = ∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩₀ n, ∑ t : Fin n → κ, if ∀ i, (t i, (p.1 i).2) ∈ 𝒩₁ then
      Em.readH t p.cell (T.quant p.base L (𝒟.blk L p.base (Ψ n p.fac t)) (Em.part p.fac p.cell x)) else 0 := by
  unfold entry
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [_root_.smul_apply, _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> rfl

/-- The sum of the parts gives the operator. -/
theorem cut_hasSum (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) (v : T.Fam I) (z : J.W) :
    HasSum (fun w => (𝒟.ends T (J.ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T (I.ι w) (v w))))
      ((∑ n : Fin (P.n₀ + 1), cutN Em 𝒟 hm h h' (Nat.lt_succ_iff.1 n.2) L Ψ) v z) := by
  have h1 := hasSum_sum (s := Finset.univ) fun (n : Fin (P.n₀ + 1)) _ => cutN_hasSum Em 𝒟 hm h h' (Nat.lt_succ_iff.1 n.2) hL hΨ v z
  have e : (∑ n : Fin (P.n₀ + 1), cutN Em 𝒟 hm h h' (Nat.lt_succ_iff.1 n.2) L Ψ) v z = ∑ n : Fin (P.n₀ + 1), (cutN Em 𝒟 hm h h' (Nat.lt_succ_iff.1 n.2) L Ψ v) z := by
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [e]
  refine HasSum.congr_fun h1 fun w => ?_
  rw [entry_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul]; congr!

theorem opCut_eq_sum (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) :
    opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ = ∑ n : Fin (P.n₀ + 1), cutN Em 𝒟 hm h h' (Nat.lt_succ_iff.1 n.2) L Ψ :=
  matOp_eq fun v z => ⟨(cut_hasSum Em 𝒟 hm h h' hL hΨ v z).summable, (cut_hasSum Em 𝒟 hm h h' hL hΨ v z).tsum_eq.symm⟩

/-- The exponent of the growth of the norms is small. -/
theorem growth_le (P : CalcParam) : 5 * (P.n₀ : ℝ) * P.δ ≤ 1 / 50 := by
  have hm := P.m_pos
  have hY := P.m_pos.trans_le P.Y_large
  set b := P.Y / P.m with hb
  have hb1 : 1 ≤ b := (one_le_div hm).2 P.Y_large
  have h1 : (P.n₀ : ℝ) < 2 * b + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * P.Y / P.m by positivity)
    calc (P.n₀ : ℝ) < 2 * P.Y / P.m + 1 := this
      _ = _ := by rw [hb]; ring
  have h2 := P.δ_small
  have hδ := P.δ_pos
  have h3 : (1 + b) * 8 ≤ (1 + b) ^ 4 := by
    have : (2 : ℝ) ^ 3 ≤ (1 + b) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith
  have h4 : P.δ * (1000 * ((1 + b) * 8)) ≤ 1 := le_trans (by gcongr) h2
  nlinarith

/-- **The operator of a cutting**: the norm and the formula. -/
theorem opCut_bound (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∃ C L₀ : ℝ, 1 ≤ L₀ ∧ 0 ≤ C ∧ ∀ L₁ ≥ L₀, ∀ (L : ℝ) (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z))
    (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ : Sym I J) (A : ℝ), L₁ ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) → 𝒯.Fits (𝒟.ε₁ * L) (L₁ ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L₁ ^ (1 / 40 : ℝ))) →
      (∀ z, ((𝒩' z).card : ℝ) ≤ Real.exp (L₁ ^ (1 / 40 : ℝ))) → IsSym P K L A Ψ → ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ‖ ≤ C * A * L ^ (1 / 50 : ℝ) ∧
      ∀ (v : T.Fam I) (z : J.W), HasSum (fun w => (𝒟.ends T (J.ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T (I.ι w) (v w)))) (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v z) := by
  obtain ⟨L₀, hL₀, hfr⟩ := exists_frameB Em hIn hω P.n₀ 𝒟.ε₁
  obtain ⟨C, hC0, hC⟩ := cutN_norm Em 𝒟 hm K P.n₀
  refine ⟨(P.n₀ + 1) * C, L₀, hL₀, by positivity, fun L₁ hL₁ L 𝒯 I J 𝒩 𝒩' Ψ A hL hLe hfit h𝒩 h𝒩' hΨ => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans (hL₁.trans hL)
  have hb := hfr L₁ hL₁ L 𝒯 I 𝒩 (by linarith) hLe hfit h𝒩
  have hb' := hfr L₁ hL₁ L 𝒯 J 𝒩' (by linarith) hLe hfit h𝒩'
  have e := opCut_eq_sum Em 𝒟 hm hb hb' hL1 hΨ
  have hA := hΨ.amp
  refine ⟨?_, fun v z => by rw [e]; exact cut_hasSum Em 𝒟 hm hb hb' hL1 hΨ v z⟩
  rw [e]
  have h1 : ∀ n : Fin (P.n₀ + 1), ‖cutN Em 𝒟 hm hb hb' (Nat.lt_succ_iff.1 n.2) L Ψ‖ ≤ C * A * L ^ (1 / 50 : ℝ) := fun n =>
    (hC 𝒯 I J 𝒩 𝒩' hb hb' n _ L A Ψ (Nat.lt_succ_iff.1 n.2) hL1 hΨ).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (growth_le P)) (by positivity))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => h1 n).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Adjoints -/

theorem occ_inner {ν : Type} [Fintype ν] (a b : T.HH ν) : ⟪T.occ a, b⟫_ℂ = ⟪a, T.occ b⟫_ℂ := by
  conv_lhs => rw [← occ_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint of the analysis is the synthesis, up to the number of the orders. -/
theorem ana_adjoint (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : ContinuousLinearMap.adjoint (ana Em 𝒟 hm h hn) = (n.factorial : ℂ) • syn Em 𝒟 hm h hn := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun y v => ?_).symm
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : HasSum (fun x : NIx 𝒯 𝒩 n => ⟪(y x : T.HH (Fin n)), Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (v x.1))⟫_ℂ) ⟪y, ana Em 𝒟 hm h hn v⟫_ℂ := lp.hasSum_inner y (ana Em 𝒟 hm h hn v)
  have h2 := h1.sigma fun w => hasSum_fintype _
  have h3 : HasSum (fun w : I.W => ⟪((n.factorial : ℂ) • syn Em 𝒟 hm h hn) y w, v w⟫_ℂ) ⟪((n.factorial : ℂ) • syn Em 𝒟 hm h hn) y, v⟫_ℂ := lp.hasSum_inner _ v
  refine h3.unique (HasSum.congr_fun h2 fun w => ?_)
  have e : ((n.factorial : ℂ) • syn Em 𝒟 hm h hn) y w = 𝒟.ends T (I.ι w) (∑ q : Names 𝒯 (𝒩 w) n, Em.readH q.fac q.cell (T.occ (y ⟨w, q⟩ : T.HH (Fin n)))) := by
    have : ((n.factorial : ℂ) • syn Em 𝒟 hm h hn) y w = (n.factorial : ℂ) • (syn Em 𝒟 hm h hn y) w := rfl
    rw [this, syn_apply, smul_smul, mul_inv_cancel₀ hf, one_smul]
  rw [e]
  have h4 : ∀ a b : T.HH (I.ι w), ⟪𝒟.ends T (I.ι w) a, b⟫_ℂ = ⟪a, 𝒟.ends T (I.ι w) b⟫_ℂ := fun a b => by
    conv_lhs => rw [← ends_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h4, sum_inner]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (ContinuousLinearMap.adjoint_inner_right (Em.readH q.fac q.cell) (T.occ (y ⟨w, q⟩ : T.HH (Fin n))) _).symm.trans (occ_inner _ _)

theorem syn_adjoint (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : ContinuousLinearMap.adjoint (syn Em 𝒟 hm h hn) = ((n.factorial : ℂ)⁻¹) • ana Em 𝒟 hm h hn := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have e : syn Em 𝒟 hm h hn = ((n.factorial : ℂ)⁻¹) • ContinuousLinearMap.adjoint (ana Em 𝒟 hm h hn) := by rw [ana_adjoint, smul_smul, inv_mul_cancel₀ hf, one_smul]
  rw [e, map_smulₛₗ, ContinuousLinearMap.adjoint_adjoint]
  simp

theorem blkF_adj {L : ℝ} {Ψ : Sym I J} : (fun (y : NIx 𝒯 𝒩' n) (x : NIx 𝒯 𝒩 n) l => star (blkF 𝒟 L Ψ x y l)) = blkF 𝒟 L Ψ.adj := by
  funext y x l
  by_cases h : ids x.2 = ids y.2
  · rw [blkF_eq_blk 𝒟 h, blkF_eq_blk 𝒟 h.symm, blk_eq, blk_eq]
    have hb : nbase x = nbase y := base_of_ids h
    rw [hb, star_mul']
    congr 1
    exact Complex.conj_ofReal _
  · rw [blkF_eq_zero 𝒟 h, blkF_eq_zero 𝒟 fun h' => h h'.symm, star_zero]

theorem cutN_adjoint (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') (hn : n ≤ P.n₀) {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) :
    ContinuousLinearMap.adjoint (cutN Em 𝒟 hm h h' hn L Ψ) = cutN Em 𝒟 hm h' h hn L Ψ.adj := by
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K n
  have hF := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL le_rfl hΨ
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold cutN
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, blk_adj K' hF, ana_adjoint, syn_adjoint, blkF_adj]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hf, inv_mul_cancel₀ hf, one_smul]

theorem symDeriv_star (L : ℝ) (N : ℕ) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv L N (fun l => star (F l)) l = symDeriv L N F l :=
  Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (fun u => F (movePts L l u)) 0 N

/-- The adjoint of a symbol is a symbol. -/
theorem isSym_adj {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hΨ : IsSym P K L A Ψ) : IsSym P K L A Ψ.adj where
  scale_pos := hΨ.scale_pos
  amp := hΨ.amp
  perm z w n π t o l := congrArg star (hΨ.perm w z n π o t l)
  smooth z w n t o := Complex.conjCLE.contDiff.comp_contDiffOn (hΨ.smooth w z n o t)
  row N z n t l hl s := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => ?_)) (hΨ.col N z n t l hl s)
    exact symDeriv_star L N (Ψ w z n o t) l
  col N w n o l hl s := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_)) (hΨ.row N w n o l hl s)
    exact symDeriv_star L N (Ψ w z n o t) l
  merge z w n n' π t o l l' hπ hl hr hd := congrArg star (hΨ.merge w z n n' π o t l l' hπ hl hr hd)
  occupied z w n t o l h := (hΨ.occupied w z n o t l fun h0 => h (by change star (Ψ w z n o t l) = 0; rw [h0, star_zero])).symm
  sep z w n t o l hr h c c' hc := hΨ.sep w z n o t l hr (fun h0 => h (by change star (Ψ w z n o t l) = 0; rw [h0, star_zero])) c c' fun hi => hc hi.symm

/-- The bounds for the parts, if the scale of the errors is the scale of the operator. -/
theorem exists_frame_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ≤ Real.exp (L ^ (1 / 40 : ℝ)) ∧ ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)),
    𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → FrameB Em N₀ 𝒩 := by
  obtain ⟨L₀, hL₀, h⟩ := exists_frameB Em hIn hω N₀ ε
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).bound zero_lt_one
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 h1
  refine ⟨max L₀ L₁, hL₀.trans (le_max_left _ _), fun L hL => ?_⟩
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
  have hLp : 0 < L := by linarith
  have h2 : L ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
    have h3 := hL₁ L ((le_max_right _ _).trans hL)
    rw [one_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ (1 / 40 : ℝ))] at h3
    exact (Real.log_le_iff_le_exp hLp).1 ((le_abs_self _).trans h3)
  exact ⟨h2, fun 𝒯 I 𝒩 hf hc => h L hL0 L 𝒯 I 𝒩 hLp.le h2 hf hc⟩

/-- **The adjoint of the operator of a cutting.** -/
theorem opCut_adjoint (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) :
    ContinuousLinearMap.adjoint (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ) = opCut Em 𝒟 𝒯 L 𝒩' 𝒩 Ψ.adj := by
  rw [opCut_eq_sum Em 𝒟 hm h h' hL hΨ, opCut_eq_sum Em 𝒟 hm h' h hL (isSym_adj hΨ), map_sum]
  exact Finset.sum_congr rfl fun n _ => cutN_adjoint Em 𝒟 hm h h' _ hL hΨ

end cut

end Steps
end IsingCompleteness
