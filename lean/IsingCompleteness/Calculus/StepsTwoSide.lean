-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoMatch
public import IsingCompleteness.Calculus.StepsTwoSmall

/-!
# Two cuttings: refinement

`side`: the operator of a cutting `𝒯` at the scale `L'`, on a family that lives on the cells of a finer cutting `𝒯₁`, is the operator of the finer cutting at the scale `L`, with cutoffs of any larger reach.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

section side
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P P₁ : CalcParam}

/-- The number of the groupings. -/
noncomputable def numG (n₀ : ℕ) : ℝ := ∑ n : Fin (n₀ + 1), ∑ n' : Fin (n₀ + 1), (Fintype.card {σ : Fin n' → Fin n // Function.Surjective σ} : ℝ)

/-- Sums over the groupings of terms with one bound. -/
theorem sum_groups_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (n₀ : ℕ) (g : ∀ n n' : Fin (n₀ + 1), {σ : Fin n' → Fin n // Function.Surjective σ} → X) {B : ℝ} (hg : ∀ n n' σ, ‖g n n' σ‖ ≤ B) :
    ‖∑ n : Fin (n₀ + 1), ∑ n' : Fin (n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • g n n' σ‖ ≤ numG n₀ * B := by
  unfold numG
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' _ => ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => (?_ : _ ≤ B)).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have h1 : ((n : ℕ).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (n : ℕ).factorial_pos)
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hg n n' σ)

variable (𝒟 : OpData P) {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)} {ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)}

/-- The operator of the finer cutting with the functions `G`. -/
noncomputable def fineOp (hm : P.m = T.m) (hb₁ : FrameB Em P.n₀ 𝒩₁) (hb₂ : FrameB Em P.n₀ ℳ₂) (L : ℝ) (G : ∀ n' : ℕ, NIx 𝒯₁ 𝒩₁ n' → NIx 𝒯₁ ℳ₂ n' → (Fin n' → Pt) → ℂ) (v : T.Fam I) : T.Fam J :=
  ∑ n' : Fin (P.n₀ + 1), syn Em 𝒟 hm hb₂ (Nat.lt_succ_iff.1 n'.2) (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n' => nbase x) L (G n') (ana Em 𝒟 hm hb₁ (Nat.lt_succ_iff.1 n'.2) v))

/-- **The four errors**, for one scale: the small motions, the large motions of both operators, the groups of clusters, and the names with different groupings. -/
theorem side_split (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (hb' : FrameB Em P.n₀ ℳ) (hb₁ : FrameB Em P.n₀ 𝒩₁) (hb₂ : FrameB Em P.n₀ ℳ₂) {L L' ρ R lam A A' q Es Et Eg Ev : ℝ} {K Ka Kb : ℕ → ℝ} {Ψ : Sym I J} (hL' : 1 ≤ L') (hΨ : IsSym P K L' A' Ψ)
    (hM : ∀ n ≤ P.n₀, IsMat R Ka lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) {G : ∀ n' : ℕ, NIx 𝒯₁ 𝒩₁ n' → NIx 𝒯₁ ℳ₂ n' → (Fin n' → Pt) → ℂ}
    (hG : ∀ n' ≤ P.n₀, IsBlk P Kb L A (fun x : NIx 𝒯₁ 𝒩₁ n' => nbase x) (fun y => nbase y) (G n')) (h𝒩 : ∀ w i d, (i, d) ∈ 𝒩₁ w → (i, θ d) ∈ 𝒩 w) (v : T.Fam I) (hv : ‖v‖ ≤ q)
    (hEt0 : 0 ≤ Et) (hEt : ∀ (n : ℕ) (hn : n ≤ P.n₀), (∀ w : NIx 𝒯 𝒩 n, ∀ s : Finset (NIx 𝒯 ℳ n), ∑ w' ∈ s, ∫ a in (smallM n ρ)ᶜ, ‖hatF (blkF 𝒟 L' Ψ w w') a‖ ≤ Et) ∧ ∀ w' : NIx 𝒯 ℳ n, ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ w ∈ s, ∫ a in (smallM n ρ)ᶜ, ‖hatF (blkF 𝒟 L' Ψ w w') a‖ ≤ Et)
    (hEt' : ∀ (n n' : ℕ) (_ : n ≤ P.n₀) (_ : n' ≤ P.n₀) (σ : Fin n' → Fin n), (∀ w : PIx θ 𝒩 𝒩₁ σ, ∀ s : Finset (PIx θ ℳ ℳ₂ σ), ∑ w' ∈ s, ∫ a in (smallM n ρ)ᶜ, ‖hatF (pF 𝒟 L' Ψ w w') a‖ ≤ Et) ∧ ∀ w' : PIx θ ℳ ℳ₂ σ, ∀ s : Finset (PIx θ 𝒩 𝒩₁ σ), ∑ w ∈ s, ∫ a in (smallM n ρ)ᶜ, ‖hatF (pF 𝒟 L' Ψ w w') a‖ ≤ Et)
    (hEs : ‖∑ n : Fin (P.n₀ + 1), syn Em 𝒟 hm hb' (Nat.lt_succ_iff.1 n.2) (intOp T id (smallM n ρ) (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v)) -
      ∑ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ) v‖ ≤ Es)
    (hEg : ∀ (n n' : ℕ) (_ : n ≤ P.n₀) (hn' : n' ≤ P.n₀) (σ : Fin n' → Fin n) (hσ : Function.Surjective σ),
      ‖(intOp T σ (smallM n ρ) (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ → PIx θ ℳ ℳ₂ σ → _) (pullF T (pmap_inj hσ) n' (ana Em 𝒟 hm hb₁ hn' v)) + intOp T σ (smallM n ρ)ᶜ (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ → PIx θ ℳ ℳ₂ σ → _) (pullF T (pmap_inj hσ) n' (ana Em 𝒟 hm hb₁ hn' v))) -
        blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) => G n' (pmap x) (pmap y)) (pullF T (pmap_inj hσ) n' (ana Em 𝒟 hm hb₁ hn' v))‖ ≤ Eg)
    (hEv : ∀ (n' : ℕ) (hn' : n' ≤ P.n₀), ‖blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n' => nbase x) L (fun x y l => ((1 - common θ 𝒩 ℳ P.n₀ x y : ℝ) : ℂ) * G n' x y l) (ana Em 𝒟 hm hb₁ hn' v)‖ ≤ Ev) :
    ‖opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v - fineOp Em 𝒟 hm hb₁ hb₂ L G v‖ ≤ Es + (P.n₀ + 1) * (Real.sqrt 2 * (Et * (Real.sqrt (2 * P.n₀.factorial) * q))) + numG P.n₀ * (Real.sqrt 2 * (Et * (Real.sqrt (2 * P.n₀.factorial) * q))) +
      numG P.n₀ * (Real.sqrt 2 * Eg) + (P.n₀ + 1) * (Real.sqrt 2 * Ev) := by
  have hq : 0 ≤ q := (norm_nonneg v).trans hv
  have hana : ∀ (𝒯' : Cutting) (𝒩' : ∀ w : I.W, Finset (I.ι w × 𝒯'.Z)) (h : FrameB Em P.n₀ 𝒩') (n : ℕ) (hn : n ≤ P.n₀), ‖ana Em 𝒟 hm h hn v‖ ≤ Real.sqrt (2 * P.n₀.factorial) * q := fun 𝒯' 𝒩' h n hn => by
    refine ((ana Em 𝒟 hm h hn).le_of_opNorm_le (ana_norm Em 𝒟 hm h hn) v).trans (mul_le_mul (Real.sqrt_le_sqrt ?_) hv (norm_nonneg _) (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hn) (by norm_num)
  have hsyn : ∀ (𝒯' : Cutting) (ℳ' : ∀ z : J.W, Finset (J.ι z × 𝒯'.Z)) (h : FrameB Em P.n₀ ℳ') (n : ℕ) (hn : n ≤ P.n₀) (y : T.Fam (Idx.pts (NIx 𝒯' ℳ' n) n)), ‖syn Em 𝒟 hm h hn y‖ ≤ Real.sqrt 2 * ‖y‖ := fun 𝒯' ℳ' h n hn y =>
    (syn Em 𝒟 hm h hn).le_of_opNorm_le (syn_norm Em 𝒟 hm h hn) y
  set qa := Real.sqrt (2 * P.n₀.factorial) * q with hqa
  have hs2 := Real.sqrt_nonneg 2
  -- the pieces of the operators
  set SA := ∑ n : Fin (P.n₀ + 1), syn Em 𝒟 hm hb' (Nat.lt_succ_iff.1 n.2) (intOp T id (smallM n ρ) (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v)) with hSA
  set LA := ∑ n : Fin (P.n₀ + 1), syn Em 𝒟 hm hb' (Nat.lt_succ_iff.1 n.2) (intOp T id (smallM n ρ)ᶜ (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v)) with hLA
  set SB := ∑ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ) v with hSB
  set LB := ∑ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ)ᶜ v with hLB
  let gB : ∀ n n' : Fin (P.n₀ + 1), {σ : Fin n' → Fin n // Function.Surjective σ} → T.Fam J := fun n n' σ => syn Em 𝒟 hm hb₂ (Nat.lt_succ_iff.1 n'.2) (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) σ.2) n'
    (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ.1 => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ.1) (y : PIx θ ℳ ℳ₂ σ.1) => G n' (pmap x) (pmap y)) (pullF T (pmap_inj σ.2) n' (ana Em 𝒟 hm hb₁ (Nat.lt_succ_iff.1 n'.2) v))))
  set GB := ∑ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • gB n n' σ with hGB
  have e1 : opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v = SA + LA := by
    rw [opCut_eq_sum Em 𝒟 hm hb hb' hL' hΨ, _root_.sum_apply, hSA, hLA, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => cutN_split Em 𝒟 hm hb hb' (Nat.lt_succ_iff.1 n.2) ρ (hM n (Nat.lt_succ_iff.1 n.2)) v
  have b1 : ‖LA‖ ≤ (P.n₀ + 1) * (Real.sqrt 2 * (Et * qa)) := by
    rw [hLA]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => (?_ : _ ≤ Real.sqrt 2 * (Et * qa))).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)))
    have hn := Nat.lt_succ_iff.1 n.2
    refine (hsyn _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hs2)
    have h1 := (intOp_spec T (hM n hn) id (smallM n ρ)ᶜ L' hEt0 (hEt n hn).1 (hEt n hn).2).1
    exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans (mul_le_mul_of_nonneg_left (hana _ _ _ _ _) hEt0)
  have b2 : ‖LB‖ ≤ numG P.n₀ * (Real.sqrt 2 * (Et * qa)) := by
    refine sum_groups_le P.n₀ (fun n n' σ => grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ)ᶜ v) fun n n' σ => ?_
    have hn := Nat.lt_succ_iff.1 n.2
    have hn' := Nat.lt_succ_iff.1 n'.2
    refine (hsyn _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ((extF_norm T _ _ _).trans ?_) hs2)
    have h1 := (intOp_spec T (pF_isMat (𝒩₁ := 𝒩₁) (ℳ₂ := ℳ₂) (θ := θ) 𝒟 (hM n hn) σ.1) σ.1 (smallM n ρ)ᶜ L' hEt0 (hEt' n n' hn hn' σ.1).1 (hEt' n n' hn hn' σ.1).2).1
    exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans (mul_le_mul_of_nonneg_left ((pullF_norm T _ _ _).trans (hana _ _ _ _ _)) hEt0)
  have b3 : ‖SB + LB - GB‖ ≤ numG P.n₀ * (Real.sqrt 2 * Eg) := by
    have e2 : SB + LB - GB = ∑ n : Fin (P.n₀ + 1), ∑ n' : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) •
        (grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ) v + grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ (Nat.lt_succ_iff.1 n'.2) σ.2 (smallM n ρ)ᶜ v - gB n n' σ) := by
      simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; rfl
    rw [e2]
    refine sum_groups_le P.n₀ _ fun n n' σ => ?_
    have hn := Nat.lt_succ_iff.1 n.2
    have hn' := Nat.lt_succ_iff.1 n'.2
    have e3 : grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ hn' σ.2 (smallM n ρ) v + grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ hn' σ.2 (smallM n ρ)ᶜ v - gB n n' σ =
        syn Em 𝒟 hm hb₂ hn' (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) σ.2) n' ((intOp T σ.1 (smallM n ρ) (fun x : PIx θ 𝒩 𝒩₁ σ.1 => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ.1 → PIx θ ℳ ℳ₂ σ.1 → _) (pullF T (pmap_inj σ.2) n' (ana Em 𝒟 hm hb₁ hn' v)) +
            intOp T σ.1 (smallM n ρ)ᶜ (fun x : PIx θ 𝒩 𝒩₁ σ.1 => gbase x) L' (pF 𝒟 L' Ψ : PIx θ 𝒩 𝒩₁ σ.1 → PIx θ ℳ ℳ₂ σ.1 → _) (pullF T (pmap_inj σ.2) n' (ana Em 𝒟 hm hb₁ hn' v))) -
          blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ.1 => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ.1) (y : PIx θ ℳ ℳ₂ σ.1) => G n' (pmap x) (pmap y)) (pullF T (pmap_inj σ.2) n' (ana Em 𝒟 hm hb₁ hn' v)))) := by
      simp only [map_sub, map_add]; rfl
    rw [e3]
    exact (hsyn _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ((extF_norm T _ _ _).trans (hEg n n' hn hn' σ.1 σ.2)) hs2)
  have b4 : ‖fineOp Em 𝒟 hm hb₁ hb₂ L G v - GB‖ ≤ (P.n₀ + 1) * (Real.sqrt 2 * Ev) := by
    have e2 : GB = ∑ n' : Fin (P.n₀ + 1), syn Em 𝒟 hm hb₂ (Nat.lt_succ_iff.1 n'.2) (∑ n : Fin (P.n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) σ.2) n'
        (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ.1 => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ.1) (y : PIx θ ℳ ℳ₂ σ.1) => G n' (pmap x) (pmap y)) (pullF T (pmap_inj σ.2) n' (ana Em 𝒟 hm hb₁ (Nat.lt_succ_iff.1 n'.2) v)))) := by
      rw [hGB, Finset.sum_comm]
      simp only [map_sum, map_smul]; rfl
    unfold fineOp
    rw [e2, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n' _ => (?_ : _ ≤ Real.sqrt 2 * Ev)).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)))
    have hn' := Nat.lt_succ_iff.1 n'.2
    rw [← map_sub]
    refine (hsyn _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hs2)
    rw [(sum_groupings (T := T) (θ := θ) (𝒩 := 𝒩) (ℳ := ℳ) (hG n' hn') hn' h𝒩 (ana Em 𝒟 hm hb₁ hn' v)).2]
    exact hEv n' hn'
  have e4 : opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v - fineOp Em 𝒟 hm hb₁ hb₂ L G v = (SA - SB) + LA - LB + (SB + LB - GB) - (fineOp Em 𝒟 hm hb₁ hb₂ L G v - GB) := by rw [e1]; abel
  rw [e4]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hEs b1)) b2)) b3)) b4)

end side

end Steps
end IsingCompleteness
