-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalBack
public import IsingCompleteness.Slow.FinalCount

/-!
# Step 4 from the key estimate

`KeyTight` is the key estimate: `W⁺ Π₁ W v`, with the projection `Π₁` to the components in which no factor is split in any step of the tower `W`, is localized in every factor at the scale of the end of the tower. It is tested with an arbitrary family `b`.
`step_tight_of_key` proves `StepTight` from it: the number of the factors bounds the part with a split factor (`count_cuts`), and `W⁺ W v ≈ v` (`tower_back`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### One selected factor in every component -/

/-- The components of `selOp`. -/
noncomputable def selC (J : Idx) (s : ∀ j, Option (J.ι j)) (A : T.H →L[ℂ] T.H) (j : J.W) : T.HH (J.ι j) →L[ℂ] T.HH (J.ι j) := (s j).elim 0 fun i => atF i A

theorem norm_selC_le (J : Idx) (s : ∀ j, Option (J.ι j)) (A : T.H →L[ℂ] T.H) (j : J.W) : ‖selC J s A j‖ ≤ ‖A‖ := by
  unfold selC
  rcases s j with _ | i
  · exact norm_zero.le.trans (norm_nonneg _)
  · exact norm_atF_le i A

/-- The operator `A` in one selected factor of every component; it is zero where no factor is selected. -/
noncomputable def selOp (T : ScalingLimit S) (J : Idx) (s : ∀ j, Option (J.ι j)) (A : T.H →L[ℂ] T.H) : T.Fam J →L[ℂ] T.Fam J := lp.mapCLM 2 (selC J s A) (norm_nonneg A) (norm_selC_le J s A)

theorem selOp_apply (J : Idx) (s : ∀ j, Option (J.ι j)) (A : T.H →L[ℂ] T.H) (v : T.Fam J) (j : J.W) : selOp T J s A v j = selC J s A j (v j) := rfl

theorem selOp_hasSum (J : Idx) (s : ∀ j, Option (J.ι j)) (A : T.H →L[ℂ] T.H) (v : T.Fam J) : HasSum (fun j => qf (selC J s A j) (v j)) (qf (selOp T J s A) v) :=
  Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) v (selOp T J s A v))

theorem selC_pos (J : Idx) (s : ∀ j, Option (J.ι j)) {A : T.H →L[ℂ] T.H} (hA : A.IsPositive) (j : J.W) : (selC J s A j).IsPositive := by
  unfold selC
  rcases s j with _ | i
  · exact ContinuousLinearMap.isPositive_zero
  · exact atF_pos i hA

theorem selOp_nonneg (J : Idx) (s : ∀ j, Option (J.ι j)) {A : T.H →L[ℂ] T.H} (hA : A.IsPositive) (v : T.Fam J) : 0 ≤ qf (selOp T J s A) v := (selOp_hasSum J s A v).nonneg fun j => qf_nonneg (selC_pos J s hA j) _

theorem selOp_comp (J : Idx) (s : ∀ j, Option (J.ι j)) (A B : T.H →L[ℂ] T.H) (v : T.Fam J) : selOp T J s A (selOp T J s B v) = selOp T J s (A.comp B) v := lp.ext (funext fun j => by
  rw [selOp_apply, selOp_apply, selOp_apply]
  unfold selC
  rcases s j with _ | i
  · rfl
  · change atF i A (atF i B (v j)) = atF i (A.comp B) (v j)
    rw [← atF_comp]; rfl)

theorem selOp_symm (J : Idx) (s : ∀ j, Option (J.ι j)) {A : T.H →L[ℂ] T.H} (hA : A.IsPositive) (v w : T.Fam J) : ⟪selOp T J s A v, w⟫_ℂ = ⟪v, selOp T J s A w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  have h := (selC_pos J s hA j).isSelfAdjoint
  rw [selOp_apply, selOp_apply, ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.1 h]

/-- For a projection the form is the square of the norm. -/
theorem selOp_proj (J : Idx) (s : ∀ j, Option (J.ι j)) {A : Set Vec3} (hA : MeasurableSet A) (v : T.Fam J) : ⟪selOp T J s (T.E A) v, v⟫_ℂ = ((‖selOp T J s (T.E A) v‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_self_cast]
  conv_rhs => rw [selOp_symm J s (E_isPositive hA), selOp_comp, E_comp hA hA, Set.inter_self]
  rw [selOp_symm J s (E_isPositive hA)]

open Classical in
/-- The factor with the number `m`, in the components with more than `m` and at most `k₀` factors. -/
noncomputable def selN (J : Idx) (k₀ m : ℕ) (j : J.W) : Option (J.ι j) :=
  if h : m < Fintype.card (J.ι j) ∧ Fintype.card (J.ι j) ≤ k₀ then some ((Fintype.equivFin (J.ι j)).symm ⟨m, h.1⟩) else none

/-- The sum over the factors as a sum over their numbers. -/
theorem factorRep_selN (J : Idx) (k₀ : ℕ) (A : T.H →L[ℂ] T.H) (v : T.Fam J) : qf ((factorRep T J k₀).Φ A) v = ∑ m ∈ Finset.range k₀, qf (selOp T J (selN J k₀ m) A) v := by
  refine (factorRep_hasSum J k₀ A v).unique ((hasSum_sum (s := Finset.range k₀) fun m _ => selOp_hasSum J (selN J k₀ m) A v).congr_fun fun j => ?_)
  unfold famSum
  have h0 : ∀ m, ¬ (m < Fintype.card (J.ι j) ∧ Fintype.card (J.ι j) ≤ k₀) → qf (selC J (selN J k₀ m) A j) (v j) = 0 := fun m h => by
    unfold selC selN
    rw [dif_neg h]
    simp [qf]
  split_ifs with hc
  · rw [qf_sumAt]
    have h1 : ∑ m ∈ Finset.range k₀, qf (selC J (selN J k₀ m) A j) (v j) = ∑ m ∈ Finset.range (Fintype.card (J.ι j)), qf (selC J (selN J k₀ m) A j) (v j) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hc) fun m _ hm => h0 m fun h => hm (Finset.mem_range.2 h.1)
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun m => qf (selC J (selN J k₀ m) A j) (v j)), ← (Fintype.equivFin (J.ι j)).symm.sum_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold selC selN
    rw [dif_pos ⟨m.2, hc⟩]
    rfl
  · rw [Finset.sum_eq_zero fun m _ => h0 m fun h => hc h.2]
    simp [qf]

/-! ### The key estimate -/

/-- **The key estimate** (Lemma 6.12 of the paper with Lemma 6.2): the part of a state in which no factor is split in any step of the tower is localized in every factor at the scale of the end of the tower. `s` selects one factor in the components where `b` does not vanish.
The constant `C₁` depends neither on the precision `ε` nor on the tower, and the compact operators do not depend on the tower. -/
def KeyTight (X : Wigner T) (𝒞 : Calculus Em P) (Z : Cut) (C₃ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε > 0, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∃ (t : ℝ × ℝ → X.h →L[ℂ] X.h) (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C), (∀ p, IsCompactOperator (t p) ∧ (t p).IsPositive) ∧
    ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X₀ : ℝ), InBalls X₀ B → Adm C₃ M ρs X₀ → ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS ρs) * Y' ≤ P.Y / 2 → IsState Em 1 (topS M ρs) Y' q B v →
      ∀ (s : ∀ w, Option (I.ι w)) (b : T.Fam I), (∀ w, s w = none → b w = 0) →
        ‖⟪b, 𝒞.back Z C₃ ρs I B (compP T _ (fun j => ¬ isCut (𝒞.orig Z C₃ ρs I B) j) ((𝒞.tower Z C₃ ρs I B).map v))⟫_ℂ‖ ≤ C₁ * q * Real.sqrt (qf (selOp T I s (fibOp X ht hb)) b) + ε * q * ‖b‖

/-! ### Two maps at one time -/

/-- What we use about two maps `A` and `W` at one time; `A` stands for the tower above the larger threshold, `W` for the steps between the two thresholds, `K` for the adjoint of `W`. `ŵ` is a state near `A x`, and `v₀` is a state near `x`. `η` bounds all errors. -/
structure TwoMaps {J J' : Idx} (k₀ : ℕ) (η : ℝ) (A : T.Fam Idx.one →L[ℂ] T.Fam J) (W : T.Fam J →L[ℂ] T.Fam J') (K : T.Fam J' →L[ℂ] T.Fam J) (orig : J'.W → J.W) (x v₀ : T.Fam Idx.one) (ŵ : T.Fam J) : Prop where
  near : ‖A x - ŵ‖ ≤ 6 * η
  near₀ : ‖A v₀ - ŵ‖ ≤ 4 * η
  norm_A : ‖A‖ ≤ 2
  norm_W : ‖W‖ ≤ 2
  norm_K : ‖K‖ ≤ 2
  inv : ‖K (W ŵ) - ŵ‖ ≤ 40 * η
  size : ‖ŵ‖ ≤ 4
  low : ∀ n, ‖cardProj T J n ŵ‖ ^ 2 - 320 * η ≤ ‖W (cardProj T J n ŵ)‖ ^ 2
  high : ∃ yr : T.Fam J', (∀ j, k₀ < Fintype.card (J'.ι j) → yr j = 0) ∧ ‖W ŵ - yr‖ ≤ 33 * η
  cut : ∃ par, CutLike W orig par

theorem exp_half_le {e : ℝ} (he : e ≤ 1 / 2) : Real.exp e ≤ 2 := (Real.exp_le_exp.2 he).trans (by
  have := Real.exp_bound' (x := 1 / 2) (n := 3) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at this ⊢; linarith)

/-- The first map: a state near the image. -/
theorem first_map {J : Idx} {B : Reg Idx.one} {B' : Reg J} {A : T.Fam Idx.one →L[ℂ] T.Fam J} {M E Λ top η : ℝ} (h : MapFacts Em P M E Λ top B B' A) (hE : 0 ≤ E) (hEη : E ≤ η) (hη1 : η ≤ 1 / 8) (hΛ : Λ ≤ 1 / 2)
    {x v₀ : T.Fam Idx.one} (hx : ‖x - v₀‖ ≤ η) (hv₀ : IsState Em 1 top (P.Y / 4) 2 B v₀) : ‖A‖ ≤ 2 ∧ ∃ ŵ, IsState Em 1 M (Real.exp Λ * (P.Y / 4)) 4 B' ŵ ∧ ‖A x - ŵ‖ ≤ 6 * η ∧ ‖A v₀ - ŵ‖ ≤ 4 * η := by
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hη0 : 0 ≤ η := hE.trans hEη
  have e1 : Real.exp E ≤ 2 := exp_half_le (by linarith)
  have hA : ‖A‖ ≤ 2 := h.norm.trans e1
  have hYΛ : Real.exp Λ * (P.Y / 4) ≤ P.Y := by have := exp_half_le hΛ; nlinarith
  obtain ⟨ŵ, h1, h2⟩ := h.state v₀ (P.Y / 4) 2 (by positivity) hYΛ hv₀
  have n0 : ‖A v₀ - ŵ‖ ≤ 4 * η := by
    refine h2.trans ?_
    calc E * Real.exp E * 2 ≤ η * 2 * 2 := by gcongr
      _ = _ := by ring
  refine ⟨hA, ŵ, IsState.relax h1 le_rfl (by linarith) le_rfl, ?_, n0⟩
  have n2 : ‖A x - A v₀‖ ≤ 2 * η := by rw [← map_sub]; exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA hx (norm_nonneg _) two_pos.le)
  linarith [norm_sub_le_norm_sub_add_norm_sub (A x) (A v₀) ŵ]

/-- **The two maps together.** -/
theorem exists_twoMaps (hm : P.m = T.m) {J J' : Idx} {B : Reg Idx.one} {B' : Reg J} {B'' : Reg J'} {A : T.Fam Idx.one →L[ℂ] T.Fam J} {W : T.Fam J →L[ℂ] T.Fam J'} {K : T.Fam J' →L[ℂ] T.Fam J} {M M' E₁ E₂ E₃ Λ₁ Λ₂ top η : ℝ}
    (h₁ : MapFacts Em P M' E₁ Λ₁ top B B' A) (h₂ : MapFacts Em P M E₂ Λ₂ M' B' B'' W) (h₃ : BackFacts Em P E₃ Λ₂ M' B' W K) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hE₃ : 0 ≤ E₃) (hE₁η : E₁ ≤ η) (hE₂η : E₂ ≤ η) (hE₃η : E₃ ≤ η) (hη1 : η ≤ 1 / 8)
    (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (hΛ : Λ₁ + Λ₂ ≤ 1 / 2) (hM : 8 * Real.exp (-(M ^ (1 / 20 : ℝ))) ≤ η) {origA : J.W → Idx.one.W} {parA : ∀ j, J.ι j → Idx.one.ι (origA j)} (hcA : CutLike A origA parA) {orig : J'.W → J.W} {par : ∀ j, J'.ι j → J.ι (orig j)} (hcW : CutLike W orig par)
    {x v₀ : T.Fam Idx.one} (hx : ‖x - v₀‖ ≤ η) (hv₀ : IsState Em 1 top (P.Y / 4) 2 B v₀) :
    ∃ ŵ, TwoMaps (maxF P) η A W K orig x v₀ ŵ ∧ ∃ Y', 0 ≤ Y' ∧ Real.exp Λ₂ * Y' ≤ P.Y / 2 ∧ IsState Em 1 M' Y' 4 B' ŵ := by
  have hη0 : 0 ≤ η := hE₁.trans hE₁η
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  obtain ⟨hA, ŵ, hŵ, n1, n0⟩ := first_map h₁ hE₁ hE₁η hη1 (by linarith) hx hv₀
  have e2 : Real.exp E₂ ≤ 2 := exp_half_le (by linarith)
  have hW : ‖W‖ ≤ 2 := h₂.norm.trans e2
  have hY₂0 : 0 ≤ Real.exp Λ₁ * (P.Y / 4) := by positivity
  have hYσ : Real.exp Λ₂ * (Real.exp Λ₁ * (P.Y / 4)) ≤ P.Y / 2 := by
    rw [← mul_assoc, ← Real.exp_add]
    have := exp_half_le (e := Λ₂ + Λ₁) (by linarith)
    nlinarith
  have hYσ' := hYσ.trans (by linarith : P.Y / 2 ≤ P.Y)
  have hWm : ∀ (p : T.Fam J) (d : ℝ), ‖p‖ ≤ d → ‖W p‖ ≤ 2 * d := fun p d hd => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hW hd (norm_nonneg _) two_pos.le)
  refine ⟨ŵ, ⟨n1, n0, hA, hW, h₃.norm.trans (exp_half_le (by linarith)), ?_, hŵ.norm, fun n => ?_, ?_, ⟨par, hcW⟩⟩, _, hY₂0, hYσ, hŵ⟩
  · refine (h₃.inv ŵ _ 4 hY₂0 hYσ' hŵ).trans ?_
    calc 5 * E₃ * Real.exp (4 * E₃) * 4 ≤ 5 * η * 2 * 4 := by gcongr; exact exp_half_le (by linarith)
      _ = _ := by ring
  · have hp : IsState Em 1 M' (Real.exp Λ₁ * (P.Y / 4)) 4 B' (cardProj T J n ŵ) := by rw [cardProj_eq]; exact IsState.compP hŵ _
    have e1 := h₂.lower _ _ 4 hY₂0 hYσ' hp
    have e3 : 10 * E₂ * Real.exp (4 * E₂) * 4 ^ 2 ≤ 320 * η := by
      calc _ ≤ 10 * η * 2 * 4 ^ 2 := by gcongr; exact exp_half_le (by linarith)
        _ = _ := by ring
    linarith
  · -- a vector without components with many factors, near the image
    obtain ⟨ŷ, hŷ, hŷ'⟩ := h₂.state ŵ _ 4 hY₂0 hYσ' hŵ
    have h0 : ∀ j, Fintype.card (J'.ι j) = 0 → W (A x) j = 0 := fun j hj => by
      by_contra hne
      have hempty : IsEmpty (J'.ι j) := Fintype.card_eq_zero_iff.1 hj
      obtain ⟨i, -⟩ := (hcW.comp hcA).surj x j hne (() : Unit)
      exact hempty.false i
    obtain ⟨yr, h9, h10⟩ := near_regular (v := W (A x)) hm hŷ (by linarith) h0
    refine ⟨yr, fun j hj => ?_, ?_⟩
    · by_contra hne
      exact absurd ((h10 j).2 hne).2 (not_le.2 hj)
    · have e1 : ‖W (A x) - W ŵ‖ ≤ 2 * (6 * η) := by rw [← map_sub]; exact hWm _ _ n1
      have e6 : ‖W ŵ - ŷ‖ ≤ 8 * η := by
        refine hŷ'.trans ?_
        calc E₂ * Real.exp E₂ * 4 ≤ η * 2 * 4 := by gcongr
          _ = _ := by ring
      have e7 : Real.exp E₂ * 4 * Real.exp (-(M ^ (1 / 20 : ℝ))) ≤ 1 * η := by
        calc _ ≤ 2 * 4 * Real.exp (-(M ^ (1 / 20 : ℝ))) := by gcongr
          _ ≤ _ := by linarith
      have e4 := norm_sub_le_norm_sub_add_norm_sub (W (A x)) (W ŵ) ŷ
      have e5 := norm_sub_le_norm_sub_add_norm_sub (W ŵ) (W (A x)) yr
      rw [norm_sub_rev (W ŵ) (W (A x))] at e5
      linarith

end

end IsingCompleteness.Fin6
