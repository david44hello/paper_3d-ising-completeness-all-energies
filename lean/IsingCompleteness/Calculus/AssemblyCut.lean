-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyQuant
public import IsingCompleteness.Calculus.AssemblyFam

/-!
# The operators of one cutting depend linearly on the symbol, and only on its values at the names

Also: the finite sets of the new cells that a symbol reaches, for tame symbols and for symbols with values in given regions.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section alg
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The operator of a matrix is the only one that is given by the sums. -/
theorem matOp_eq {I J : Idx} {M : ∀ (w : I.W) (z : J.W), T.HH (I.ι w) →L[ℂ] T.HH (J.ι z)} (A : T.Fam I →L[ℂ] T.Fam J) (h : ∀ v z, (Summable fun w => M w z (v w)) ∧ A v z = ∑' w, M w z (v w)) :
    matOp T M = A := by
  classical
  have he : ∃ A : T.Fam I →L[ℂ] T.Fam J, ∀ v z, (Summable fun w => M w z (v w)) ∧ A v z = ∑' w, M w z (v w) := ⟨A, h⟩
  unfold matOp
  rw [dite_eq_left he]
  exact ContinuousLinearMap.ext fun v => lp.ext (funext fun z => ((he.choose_spec v z).2).trans (h v z).2.symm)

variable {𝒯 : Cutting} {L : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The operator between two components only depends on the functions that are quantized at the allowed names. -/
theorem entry_congr {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ 𝒩₂ : Finset (κ × 𝒯.Z)} {Ψ₁ Ψ₂ : ∀ n : ℕ, (Fin n → ι) → (Fin n → κ) → (Fin n → Pt) → ℂ}
    (h : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → κ), (∀ i, (o i, c i) ∈ 𝒩) →
      ((∀ i, (t i, c i) ∈ 𝒩₁) ∧ (∀ i, (t i, c i) ∈ 𝒩₂) ∧ 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₁ n o t) = 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₂ n o t)) ∨
      (((∀ i, (t i, c i) ∈ 𝒩₁) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₁ n o t) = fun _ => 0) ∧ ((∀ i, (t i, c i) ∈ 𝒩₂) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ₂ n o t) = fun _ => 0))) :
    entry Em 𝒟 𝒯 L 𝒩 𝒩₁ Ψ₁ = entry Em 𝒟 𝒯 L 𝒩 𝒩₂ Ψ₂ := by
  classical
  unfold entry
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  have ho : ∀ i, (p.fac i, (p.1 i).2) ∈ 𝒩 := fun i => p.2.2 i
  have hz : p.base = fun i => 𝒯.z (p.1 i).2 := rfl
  rcases h n p.fac (fun i => (p.1 i).2) t ho with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_left h2, hz, h3]
  · have k1 : (if ∀ i, (t i, (p.1 i).2) ∈ 𝒩₁ then
        (Em.readH t p.cell).comp ((T.quant p.base L (𝒟.blk L p.base (Ψ₁ n p.fac t))).comp (Em.part p.fac p.cell)) else 0) = 0 := by
      split_ifs with hc
      · rw [hz, h1 hc, quant_zero]; simp
      · rfl
    have k2 : (if ∀ i, (t i, (p.1 i).2) ∈ 𝒩₂ then
        (Em.readH t p.cell).comp ((T.quant p.base L (𝒟.blk L p.base (Ψ₂ n p.fac t))).comp (Em.part p.fac p.cell)) else 0) = 0 := by
      split_ifs with hc
      · rw [hz, h2 hc, quant_zero]; simp
      · rfl
    rw [k1, k2]

/-- The symbol zero gives the operator zero. -/
theorem entry_zero (𝒩 : Finset (ι × 𝒯.Z)) (𝒩' : Finset (κ × 𝒯.Z)) : entry Em 𝒟 𝒯 L 𝒩 𝒩' (fun _ _ _ _ => 0) = 0 := by
  classical
  unfold entry
  refine Finset.sum_eq_zero fun n _ => ?_
  have h0 : (∑ p : Names 𝒯 (ι := ι) 𝒩 n, ∑ t : Fin n → κ, if ∀ i, (t i, (p.1 i).2) ∈ 𝒩' then
      (Em.readH t p.cell).comp ((T.quant p.base L (𝒟.blk L p.base fun _ => 0)).comp (Em.part p.fac p.cell)) else 0 : T.HH ι →L[ℂ] T.HH κ) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun t _ => ?_
    split_ifs
    · have : 𝒟.blk L p.base (fun _ : Fin n → Pt => (0 : ℂ)) = fun _ => 0 := by funext l; unfold OpData.blk; rw [mul_zero]
      rw [this, quant_zero]; simp
    · rfl
  rw [h0, smul_zero]

variable {Ψ Φ : ∀ n : ℕ, (Fin n → ι) → (Fin n → κ) → (Fin n → Pt) → ℂ}

theorem entry_add (hΨ : ∀ n o t, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ n o t) {l | Room P.m P.Y (1 / 6) l}) (hΦ : ∀ n o t, ContDiffOn ℝ (⊤ : ℕ∞) (Φ n o t) {l | Room P.m P.Y (1 / 6) l})
    (𝒩 : Finset (ι × 𝒯.Z)) (𝒩' : Finset (κ × 𝒯.Z)) :
    entry Em 𝒟 𝒯 L 𝒩 𝒩' (fun n o t l => Ψ n o t l + Φ n o t l) = entry Em 𝒟 𝒯 L 𝒩 𝒩' Ψ + entry Em 𝒟 𝒯 L 𝒩 𝒩' Φ := by
  classical
  unfold entry
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [blk_add, quant_add _ _ (blk_smooth 𝒟 L _ (hΨ n _ _)) (blk_compact 𝒟 L _ _) (blk_smooth 𝒟 L _ (hΦ n _ _)) (blk_compact 𝒟 L _ _), ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  · rw [add_zero]

theorem entry_smul (hΨ : ∀ n o t, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ n o t) {l | Room P.m P.Y (1 / 6) l}) (a : ℂ) (𝒩 : Finset (ι × 𝒯.Z)) (𝒩' : Finset (κ × 𝒯.Z)) :
    entry Em 𝒟 𝒯 L 𝒩 𝒩' (fun n o t l => a * Ψ n o t l) = a • entry Em 𝒟 𝒯 L 𝒩 𝒩' Ψ := by
  classical
  unfold entry
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Eq.trans ?_ (smul_comm (((n : ℕ).factorial : ℂ)⁻¹) a _)
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [blk_smul, quant_smul _ _ a (blk_smooth 𝒟 L _ (hΨ n _ _)) (blk_compact 𝒟 L _ _), ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  · rw [smul_zero]

end alg

/-- Every power of a large number is below the exponential of its root. -/
theorem self_exp : ∀ᶠ L : ℝ in atTop, L ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  filter_upwards [ev_log 1 one_pos (show (0 : ℝ) < 1 / 40 by norm_num), eventually_gt_atTop 0] with L h1 h2
  exact (Real.log_le_iff_le_exp h2).1 (by linarith)

/-! ### The operators of one cutting -/

section cut
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {L : ℝ} {I J : Idx}
  {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)}

/-- More new cells than the symbol reaches change nothing. -/
theorem opCut_enlarge {𝒩₁ 𝒩₂ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {Ψ : Sym I J} (h₁ : Reach 𝒟 𝒯 L 𝒩 𝒩₁ Ψ) (h₂ : Reach 𝒟 𝒯 L 𝒩 𝒩₂ Ψ) : opCut Em 𝒟 𝒯 L 𝒩 𝒩₁ Ψ = opCut Em 𝒟 𝒯 L 𝒩 𝒩₂ Ψ := by
  unfold opCut
  congr 1; funext w z
  congr 2
  refine entry_congr Em 𝒟 fun n o c t ho => ?_
  by_cases hb : 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) = fun _ => 0
  · right; exact ⟨fun _ => hb, fun _ => hb⟩
  · left
    obtain ⟨l, hl⟩ : ∃ l, 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0 := by
      by_contra hc; push Not at hc; exact hb (funext hc)
    exact ⟨h₁ w z n o c t l ho hl, h₂ w z n o c t l ho hl, rfl⟩

/-- A symbol that vanishes at all names gives zero. -/
theorem opCut_eq_zero {Ψ : Sym I J} (h : ∀ w z n (o : Fin n → I.ι w) (c : Fin n → 𝒯.Z) (t : Fin n → J.ι z), (∀ i, (o i, c i) ∈ 𝒩 w) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) = fun _ => 0) :
    opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ = 0 := by
  unfold opCut
  refine matOp_eq 0 fun v z => ?_
  have e : ∀ w, ((𝒟.ends T (J.ι z)).comp ((entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) fun n o t l => Ψ w z n o t l).comp (𝒟.ends T (I.ι w)))) = 0 := fun w => by
    have h1 : entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) = entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun _ _ _ _ => 0) := by
      refine entry_congr Em 𝒟 fun n o c t ho => ?_
      right
      refine ⟨fun _ => h w z n o c t ho, fun _ => ?_⟩
      funext l; unfold OpData.blk; rw [mul_zero]
    rw [h1, entry_zero]; simp
  simp only [e, ContinuousLinearMap.zero_apply, tsum_zero, summable_zero, true_and]
  rfl

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
include hIn hω hm

/-- Linearity in the symbol. -/
theorem opCut_add (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ Φ : Sym I J) (A A' : ℝ),
    CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ → IsSym P K L A' Φ →
      opCut Em 𝒟 𝒯 L 𝒩 𝒩' (fun w z n o t l => Ψ w z n o t l + Φ w z n o t l) = opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ + opCut Em 𝒟 𝒯 L 𝒩 𝒩' Φ := by
  obtain ⟨C, L₀, h⟩ := opCut_apply Em 𝒟 hIn hω hm K
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 self_exp
  refine ⟨max L₀ L₁, fun L hL 𝒯 I J 𝒩 𝒩' Ψ Φ A A' h0 h1 h2 hΨ hΦ => ?_⟩
  have hse := hL₁ L ((le_max_right _ _).trans hL)
  obtain ⟨-, k1⟩ := h L ((le_max_left _ _).trans hL) L 𝒯 I J 𝒩 𝒩' Ψ A le_rfl hse h0 h1 h2 hΨ
  obtain ⟨-, k2⟩ := h L ((le_max_left _ _).trans hL) L 𝒯 I J 𝒩 𝒩' Φ A' le_rfl hse h0 h1 h2 hΦ
  refine matOp_eq _ fun v z => ?_
  have e : ∀ w, ((𝒟.ends T (J.ι z)).comp ((entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) fun n o t l => Ψ w z n o t l + Φ w z n o t l).comp (𝒟.ends T (I.ι w)))) (v w) =
      (𝒟.ends T (J.ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T (I.ι w) (v w))) +
        (𝒟.ends T (J.ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Φ w z n o t l) (𝒟.ends T (I.ι w) (v w))) := fun w => by
    rw [entry_add Em 𝒟 (fun n o t => hΨ.smooth w z n o t) (fun n o t => hΦ.smooth w z n o t)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]
  simp only [e]
  refine ⟨(k1 v z).1.add (k2 v z).1, ?_⟩
  rw [(k1 v z).1.tsum_add (k2 v z).1, ← (k1 v z).2, ← (k2 v z).2]; rfl

theorem opCut_smul (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (a : ℂ) (Ψ : Sym I J) (A : ℝ),
    CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ →
      opCut Em 𝒟 𝒯 L 𝒩 𝒩' (fun w z n o t l => a * Ψ w z n o t l) = a • opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ := by
  obtain ⟨C, L₀, h⟩ := opCut_apply Em 𝒟 hIn hω hm K
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 self_exp
  refine ⟨max L₀ L₁, fun L hL 𝒯 I J 𝒩 𝒩' a Ψ A h0 h1 h2 hΨ => ?_⟩
  have hse := hL₁ L ((le_max_right _ _).trans hL)
  obtain ⟨-, k1⟩ := h L ((le_max_left _ _).trans hL) L 𝒯 I J 𝒩 𝒩' Ψ A le_rfl hse h0 h1 h2 hΨ
  refine matOp_eq _ fun v z => ?_
  have e : ∀ w, ((𝒟.ends T (J.ι z)).comp ((entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) fun n o t l => a * Ψ w z n o t l).comp (𝒟.ends T (I.ι w)))) (v w) =
      a • (𝒟.ends T (J.ι z)) (entry Em 𝒟 𝒯 L (𝒩 w) (𝒩' z) (fun n o t l => Ψ w z n o t l) (𝒟.ends T (I.ι w) (v w))) := fun w => by
    rw [entry_smul Em 𝒟 (fun n o t => hΨ.smooth w z n o t)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]
  simp only [e]
  refine ⟨(k1 v z).1.const_smul a, ?_⟩
  rw [(k1 v z).1.tsum_const_smul, ← (k1 v z).2]; rfl

end cut

/-! ### The new cells that a symbol reaches -/

section target
variable {P : CalcParam} (𝒟 : OpData P) (𝒯 : Cutting) (L : ℝ) {I J : Idx}

/-- The pairs of a new factor and a cell that occur for the old cells `𝒩`. -/
def reached (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (Ψ : Sym I J) (z : J.W) : Set (J.ι z × 𝒯.Z) :=
  {p | ∃ w n, ∃ (o : Fin n → I.ι w) (c : Fin n → 𝒯.Z) (t : Fin n → J.ι z) (l : Fin n → Pt), (∀ i, (o i, c i) ∈ 𝒩 w) ∧ 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0 ∧ ∃ i, p = (t i, c i)}

variable {𝒟 𝒯 L} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {Ψ : Sym I J}

theorem reach_iff : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ ↔ ∀ z, reached 𝒟 𝒯 L 𝒩 Ψ z ⊆ 𝒩' z := by
  constructor
  · rintro h z _ ⟨w, n, o, c, t, l, ho, hl, i, rfl⟩
    exact h w z n o c t l ho hl i
  · intro h w z n o c t l ho hl i
    exact h z ⟨w, n, o, c, t, l, ho, hl, i, rfl⟩

theorem reachL_eq {z : J.W} (hf : (reached 𝒟 𝒯 L 𝒩 Ψ z).Finite) : reachL 𝒟 𝒯 L 𝒩 Ψ z = hf.toFinset := by
  classical
  unfold reachL
  exact dite_eq_left hf

theorem reach_tgt (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) : Reach 𝒟 𝒯 L 𝒩 (reachL 𝒟 𝒯 L 𝒩 Ψ) Ψ := by
  rw [reach_iff] at h ⊢
  intro z p hp
  have hf : (reached 𝒟 𝒯 L 𝒩 Ψ z).Finite := (Finset.finite_toSet _).subset (h z)
  rw [reachL_eq hf]
  exact Finset.mem_coe.2 ((Set.Finite.mem_toFinset hf).2 hp)

theorem tgt_subset (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) (z : J.W) : reachL 𝒟 𝒯 L 𝒩 Ψ z ⊆ 𝒩' z := by
  rw [reach_iff] at h
  have hf : (reached 𝒟 𝒯 L 𝒩 Ψ z).Finite := (Finset.finite_toSet _).subset (h z)
  rw [reachL_eq hf]
  exact fun p hp => Finset.mem_coe.1 (h z ((Set.Finite.mem_toFinset hf).1 hp))

theorem Reach.mono {𝒩₀ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩'' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (h : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) (h₀ : ∀ w, 𝒩₀ w ⊆ 𝒩 w) (h' : ∀ z, 𝒩' z ⊆ 𝒩'' z) : Reach 𝒟 𝒯 L 𝒩₀ 𝒩'' Ψ :=
  fun w z n o c t l ho hl i => h' z (h w z n o c t l (fun i => h₀ w (ho i)) hl i)

end target

end IsingCompleteness.Asm
