-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoSplit

/-!
# Two cuttings: the difference of the small motions

If every moved part is the sum of its moved pieces up to `ε w`, the small motions of the coarse cutting and the small motions in groups of the finer cutting differ by the norm of `ε`, times the mass of the densities and the number of the names.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

section small
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {I J : Idx}
  {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)} {ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)}

/-- The mass of the densities between two components. -/
noncomputable def massS (L' ρ : ℝ) (Ψ : Sym I J) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (w : I.W) (z : J.W) : ℝ :=
  ∑ n : Fin (P.n₀ + 1), ∑ p' : Names 𝒯 (ℳ z) n, ∑ p : Names 𝒯 (𝒩 w) n, ∫ a in smallM n ρ, ‖hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) a‖

/-- The difference of one pair of components. -/
theorem term_bound {L' ρ ε : ℝ} {Ψ : Sym I J} (w : I.W) (z : J.W) {n : ℕ} (N₀ : ℕ) (hD : ∀ (p : Names 𝒯 (𝒩 w) n) (p' : Names 𝒯 (ℳ z) n), Integrable (hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n))))
    (hsub : ∀ t d, (t, θ d) ∈ ℳ z → (∃ i, (i, d) ∈ 𝒩₁ w) → (t, d) ∈ ℳ₂ z) (v : T.HH (I.ι w))
    (hT : ∀ (p : Names 𝒯 (𝒩 w) n) (p' : Names 𝒯 (ℳ z) n), ids p = ids p' → ∀ a ∈ smallM n ρ, ‖Em.readH p'.fac p.cell (T.expoN p.base L' a (Em.part p.fac p.cell v)) - fineSum Em N₀ L' θ (𝒩₁ w) p p'.fac a v‖ ≤ ε) :
    ‖∑ p' : Names 𝒯 (ℳ z) n, Em.readH p'.fac p'.cell (∑ p : Names 𝒯 (𝒩 w) n, mInt T id (smallM n ρ) (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) p.base L' (Em.part p.fac p.cell v)) -
      ∑ p' : Names 𝒯 (ℳ z) n, ∑ p : Names 𝒯 (𝒩 w) n, ∫ a in smallM n ρ, hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) a • fineSum Em N₀ L' θ (𝒩₁ w) p p'.fac a v‖ ≤
      (∑ p' : Names 𝒯 (ℳ z) n, ∑ p : Names 𝒯 (𝒩 w) n, ∫ a in smallM n ρ, ‖hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) a‖) * ε := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' _ => ?_)
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  set G := blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n) with hG
  by_cases hi : ids p = ids p'
  swap
  · have e : G = fun _ => 0 := blkF_eq_zero 𝒟 (x := (⟨w, p⟩ : NIx 𝒯 𝒩 n)) (y := (⟨z, p'⟩ : NIx 𝒯 ℳ n)) hi
    have e2 : hatF G = fun _ => 0 := by rw [e]; exact funext hatF_zero
    rw [mInt_comp (hD p p')]
    change ‖(∫ a in smallM n ρ, hatF G a • Em.readH p'.fac p'.cell (T.expoN (p.base ∘ id) L' (a ∘ id) (Em.part p.fac p.cell v))) - ∫ a in smallM n ρ, hatF G a • fineSum Em N₀ L' θ (𝒩₁ w) p p'.fac a v‖ ≤ (∫ a in smallM n ρ, ‖hatF G a‖) * ε
    rw [e2]; simp
  have h1 := integrable_comp (T := T) (hD p p') id p.base L' (Em.readH p'.fac p'.cell) (Em.part p.fac p.cell v)
  have h2 := (int_fineSum (θ := θ) (𝒩₁ := 𝒩₁ w) (Fm := fun (p : Names 𝒯 (𝒩 w) n) (p' : Names 𝒯 (ℳ z) n) => blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) Em L' (smallM n ρ) v hD N₀ p p').1
  rw [mInt_comp (hD p p'), ← integral_sub h1.integrableOn h2.integrableOn, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((hD p p').norm.mul_const ε).integrableOn) ?_
  refine (ae_restrict_iff' (smallM_meas n ρ)).2 (Eventually.of_forall fun a ha => ?_)
  rw [← smul_sub, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← cell_of_ids hi]
  exact hT p p' hi a ha

theorem massS_nonneg {L' ρ : ℝ} {Ψ : Sym I J} (w : I.W) (z : J.W) : 0 ≤ massS 𝒟 L' ρ Ψ 𝒩 ℳ w z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

theorem massS_row {L' ρ R lam A Bm Cn : ℝ} {K : ℕ → ℝ} {Ψ : Sym I J} (hM : ∀ n ≤ P.n₀, IsMat R K lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) (hBm0 : 0 ≤ Bm) (hBm : ∀ n ≤ P.n₀, massC R K n * A * lam ^ (5 * n) ≤ Bm)
    (hCn : ∀ n ≤ P.n₀, ∀ w, (Fintype.card (Names 𝒯 (𝒩 w) n) : ℝ) ≤ Cn) (w : I.W) (s : Finset J.W) : ∑ z ∈ s, massS 𝒟 L' ρ Ψ 𝒩 ℳ w z ≤ (P.n₀ + 1) * Cn * Bm := by
  classical
  unfold massS
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun n _ => (?_ : _ ≤ Cn * Bm)).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring))
  have hn : (n : ℕ) ≤ P.n₀ := Nat.lt_succ_iff.1 n.2
  have e : ∑ z ∈ s, ∑ p' : Names 𝒯 (ℳ z) n, ∑ p : Names 𝒯 (𝒩 w) n, ∫ a in smallM n ρ, ‖hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) a‖ =
      ∑ p : Names 𝒯 (𝒩 w) n, ∑ y ∈ s.sigma fun _ => Finset.univ, ∫ a in smallM n ρ, ‖hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (y : NIx 𝒯 ℳ n)) a‖ := by
    rw [Finset.sum_comm (t := s.sigma fun _ => Finset.univ), Finset.sum_sigma]
  rw [e]
  refine (Finset.sum_le_sum fun p _ => ((set_row (hM n hn) _ _ _).trans (hBm n hn))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hCn n hn w) hBm0

theorem massS_col {L' ρ R lam A Bm Cn : ℝ} {K : ℕ → ℝ} {Ψ : Sym I J} (hM : ∀ n ≤ P.n₀, IsMat R K lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) (hBm0 : 0 ≤ Bm) (hBm : ∀ n ≤ P.n₀, massC R K n * A * lam ^ (5 * n) ≤ Bm)
    (hCn : ∀ n ≤ P.n₀, ∀ z, (Fintype.card (Names 𝒯 (ℳ z) n) : ℝ) ≤ Cn) (z : J.W) (s : Finset I.W) : ∑ w ∈ s, massS 𝒟 L' ρ Ψ 𝒩 ℳ w z ≤ (P.n₀ + 1) * Cn * Bm := by
  classical
  unfold massS
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun n _ => (?_ : _ ≤ Cn * Bm)).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring))
  have hn : (n : ℕ) ≤ P.n₀ := Nat.lt_succ_iff.1 n.2
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun p' _ => ?_ : _ ≤ ∑ _p' : Names 𝒯 (ℳ z) n, Bm).trans ?_
  · have e : ∑ w ∈ s, ∑ p : Names 𝒯 (𝒩 w) n, ∫ a in smallM n ρ, ‖hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) a‖ =
        ∑ x ∈ s.sigma fun _ => Finset.univ, ∫ a in smallM n ρ, ‖hatF (blkF 𝒟 L' Ψ (x : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) a‖ := by rw [Finset.sum_sigma]
    rw [e]
    exact (set_col (hM n hn) _ _ _).trans (hBm n hn)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hCn n hn z) hBm0

/-- **The small motions.** -/
theorem split_small (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (hb' : FrameB Em P.n₀ ℳ) (hb₁ : FrameB Em P.n₀ 𝒩₁) (hb₂ : FrameB Em P.n₀ ℳ₂) {L' ρ R lam A Bm Cn E : ℝ} {K : ℕ → ℝ} {Ψ : Sym I J}
    (hM : ∀ n ≤ P.n₀, IsMat R K lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) (hBm0 : 0 ≤ Bm) (hBm : ∀ n ≤ P.n₀, massC R K n * A * lam ^ (5 * n) ≤ Bm) (hCn0 : 0 ≤ Cn)
    (hCn : ∀ n ≤ P.n₀, ∀ w, (Fintype.card (Names 𝒯 (𝒩 w) n) : ℝ) ≤ Cn) (hCm : ∀ n ≤ P.n₀, ∀ z, (Fintype.card (Names 𝒯 (ℳ z) n) : ℝ) ≤ Cn) (hsub : ∀ w z t d, (t, θ d) ∈ ℳ z → (∃ i, (i, d) ∈ 𝒩₁ w) → (t, d) ∈ ℳ₂ z)
    (v : T.Fam I) (ε : I.W → ℝ) (hε : ∀ w, 0 ≤ ε w) (hE : 0 ≤ E) (hεE : ∀ s : Finset I.W, ∑ w ∈ s, ε w ^ 2 ≤ E ^ 2)
    (hT : ∀ n ≤ P.n₀, ∀ w z (p : Names 𝒯 (𝒩 w) n) (p' : Names 𝒯 (ℳ z) n), ids p = ids p' → ∀ a ∈ smallM n ρ,
      ‖Em.readH p'.fac p.cell (T.expoN p.base L' a (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w)))) - fineSum Em P.n₀ L' θ (𝒩₁ w) p p'.fac a (𝒟.ends T (I.ι w) (v w))‖ ≤ ε w) :
    ‖∑ n : Fin (P.n₀ + 1), syn Em 𝒟 hm hb' (Nat.lt_succ_iff.1 n.2) (intOp T id (smallM n ρ) (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v)) -
      ∑ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ) v‖ ≤ (P.n₀ + 1) * Cn * Bm * E := by
  classical
  -- the terms
  let tA : Fin (P.n₀ + 1) → I.W → ∀ z : J.W, T.HH (J.ι z) := fun n w z => (((n : ℕ).factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ p' : Names 𝒯 (ℳ z) n, Em.readH p'.fac p'.cell (∑ p : Names 𝒯 (𝒩 w) n,
        mInt T id (smallM n ρ) (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) p.base L' (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w)))))
  let tB : ∀ (n n' : Fin (P.n₀ + 1)) (_ : {σ : Fin n' → Fin n // Function.Surjective σ}), I.W → ∀ z : J.W, T.HH (J.ι z) := fun n n' σ w z => (((n' : ℕ).factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q' : Names 𝒯₁ (ℳ₂ z) n', Em.readH q'.fac q'.cell
        (∑ x : {x : Names 𝒯 (ι := I.ι w) (𝒩 w) n × Names 𝒯₁ (ι := I.ι w) (𝒩₁ w) n' // Over θ σ.1 x.1 x.2}, ∑ p' : Names 𝒯 (ι := J.ι z) (ℳ z) n,
          if Over θ σ.1 p' q' then mInt T σ.1 (smallM n ρ) (pairF (fun p p' => blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) x.1.1 x.1.2 p' q') x.1.1.base L' (Em.part x.1.2.fac x.1.2.cell (𝒟.ends T (I.ι w) (v w))) else 0))
  have hA : ∀ n z, HasSum (fun w => tA n w z) ((syn Em 𝒟 hm hb' (Nat.lt_succ_iff.1 n.2) (intOp T id (smallM n ρ) (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v))) z) := fun n z =>
    coarse_hasSum Em 𝒟 hm hb hb' (Nat.lt_succ_iff.1 n.2) (smallM n ρ) (hM n (Nat.lt_succ_iff.1 n.2)) v z
  have hB : ∀ n n' σ z, HasSum (fun w => tB n n' σ w z) ((grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ) v) z) := fun n n' σ z =>
    grp_hasSum Em 𝒟 hm hb₁ hb₂ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ) (hM n (Nat.lt_succ_iff.1 n.2)) v z
  refine vec_schur (F := fun z : J.W => T.HH (J.ι z)) (fun w z => ∑ n, tA n w z - ∑ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • tB n n' σ w z)
    (massS 𝒟 L' ρ Ψ 𝒩 ℳ) ε (by positivity) hE (massS_nonneg 𝒟) (massS_row 𝒟 hM hBm0 hBm hCn) (massS_col 𝒟 hM hBm0 hBm hCm) hε (fun w z => ?_) hεE _ fun z => ?_
  · -- one pair of components
    set v₀ := 𝒟.ends T (I.ι w) (v w) with hv₀
    have e1 : ∀ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • tB n n' σ w z =
        (((n : ℕ).factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ p' : Names 𝒯 (ℳ z) n, ∑ p : Names 𝒯 (𝒩 w) n, ∫ a in smallM n ρ, hatF (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) a • fineSum Em P.n₀ L' θ (𝒩₁ w) p p'.fac a v₀) := fun n => by
      rw [sum_terms (ℳ₂ := ℳ₂ z) (Fm := fun (p : Names 𝒯 (𝒩 w) n) (p' : Names 𝒯 (ℳ z) n) => blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) Em L' (smallM n ρ) v₀
        (fun p p' => (hM n (Nat.lt_succ_iff.1 n.2)).hat_integrable (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) (fun p p' hi => blkF_eq_zero 𝒟 (x := (⟨w, p⟩ : NIx 𝒯 𝒩 n)) (y := (⟨z, p'⟩ : NIx 𝒯 ℳ n)) hi) (hsub w z) P.n₀,
        map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n' _ => ?_
      rw [map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
    simp only [e1]
    rw [← Finset.sum_sub_distrib]
    unfold massS
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    have h2 := term_bound (θ := θ) (𝒩₁ := 𝒩₁) (ℳ₂ := ℳ₂) (𝒩 := 𝒩) (ℳ := ℳ) (n := n) Em 𝒟 w z P.n₀ (fun p p' => (hM n (Nat.lt_succ_iff.1 n.2)).hat_integrable (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) (hsub w z) v₀ (hT n (Nat.lt_succ_iff.1 n.2) w z)
    rw [← smul_sub, ← map_sub, norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : ((n : ℕ).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (n : ℕ).factorial_pos)
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((ends_norm_le 𝒟 _ _).trans h2)
  · have h1 := hasSum_sum (s := Finset.univ) fun (n : Fin (P.n₀ + 1)) _ => hA n z
    have h2 := hasSum_sum (s := Finset.univ) fun (n : Fin (P.n₀ + 1)) _ => hasSum_sum (s := Finset.univ) fun (n' : Fin (P.n₀ + 1)) _ => hasSum_sum (s := Finset.univ) fun (σ : {σ : Fin n' → Fin n // Function.Surjective σ}) _ => (hB n n' σ z).const_smul (((n : ℕ).factorial : ℂ)⁻¹)
    have h3 := h1.sub h2
    convert h3 using 1
    rw [lp.coeFn_sub, Pi.sub_apply]
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]

end small

end Steps
end IsingCompleteness
