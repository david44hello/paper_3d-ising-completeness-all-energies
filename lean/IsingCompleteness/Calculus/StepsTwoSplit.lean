-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoSum

/-!
# Two cuttings: the small motions of the operator of a coarse cutting

The operator of a cutting is, up to the large motions and up to an exponentially small error, the sum over the groupings `σ` of the clusters of the finer cutting of the operators in which every group moves together.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

section types
variable {𝒯 𝒯₁ : Cutting} (θ : 𝒯₁.Z → 𝒯.Z) {I J : Idx} (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)) {n n' : ℕ}

/-- The pairs of a coarse name and a finer name over it by the map `σ`. -/
abbrev PIx (σ : Fin n' → Fin n) : Type := Σ w : I.W, {x : Names 𝒯 (ι := I.ι w) (𝒩 w) n × Names 𝒯₁ (ι := I.ι w) (𝒩₁ w) n' // Over θ σ x.1 x.2}

variable {θ 𝒩 𝒩₁}

/-- The finer name of a pair. -/
def pmap {σ : Fin n' → Fin n} (x : PIx θ 𝒩 𝒩₁ σ) : NIx 𝒯₁ 𝒩₁ n' := ⟨x.1, x.2.1.2⟩

theorem pmap_inj {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) : Function.Injective (pmap : PIx θ 𝒩 𝒩₁ σ → NIx 𝒯₁ 𝒩₁ n') := by
  rintro ⟨w, ⟨⟨p, q⟩, h⟩⟩ ⟨w', ⟨⟨p', q'⟩, h'⟩⟩ he
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 he
  have h3 : q = q' := eq_of_heq h2
  subst h3
  have h4 : p = p' := Over.unique hσ h h'
  subst h4
  rfl

/-- The base points of the groups. -/
def gbase {σ : Fin n' → Fin n} (x : PIx θ 𝒩 𝒩₁ σ) : Fin n → Plane := x.2.1.1.base

variable {ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)}

/-- The matrix of functions for pairs. -/
noncomputable def pF {P : CalcParam} (𝒟 : OpData P) (L' : ℝ) (Ψ : Sym I J) {σ : Fin n' → Fin n} (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) : (Fin n → Pt) → ℂ :=
  pairF (fun p p' => blkF 𝒟 L' Ψ (⟨x.1, p⟩ : NIx 𝒯 𝒩 n) (⟨y.1, p'⟩ : NIx 𝒯 ℳ n)) x.2.1.1 x.2.1.2 y.2.1.1 y.2.1.2

/-- Finite sums of a matrix with an indicator along maps that are injective where the indicator is one. -/
theorem sum_pull {X W : Type} (r : X → Prop) [DecidablePred r] (f : X → W) (hf : ∀ x₁ x₂, r x₁ → r x₂ → f x₁ = f x₂ → x₁ = x₂) (g : W → ℝ) {B : ℝ} (hB : ∀ s : Finset W, ∑ w ∈ s, g w ≤ B) (s : Finset X) :
    ∑ x ∈ s, (if r x then g (f x) else 0) ≤ B := by
  classical
  rw [← Finset.sum_filter]
  refine le_trans (le_of_eq ?_) (hB ((s.filter r).image f))
  rw [Finset.sum_image fun x₁ h₁ x₂ h₂ h => hf x₁ x₂ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2 h]

/-- The pairs over given coarse names with given cells of the pieces. -/
theorem pIx_inj {σ : Fin n' → Fin n} {x x' : PIx θ 𝒩 𝒩₁ σ} (h1 : (⟨x.1, x.2.1.1⟩ : NIx 𝒯 𝒩 n) = ⟨x'.1, x'.2.1.1⟩) (h2 : ids x.2.1.2 = ids x'.2.1.2) : x = x' := by
  obtain ⟨w, ⟨⟨p, q⟩, h⟩⟩ := x
  obtain ⟨w', ⟨⟨p', q'⟩, h'⟩⟩ := x'
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h1
  have h4 : p = p' := eq_of_heq h3
  subst h4
  have h5 : q = q' := names_ext (by rw [← h.fac, ← h'.fac]) h2
  subst h5
  rfl

theorem pF_isMat {P : CalcParam} (𝒟 : OpData P) {L' R lam A : ℝ} {K : ℕ → ℝ} {Ψ : Sym I J} (h : IsMat R K lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) (σ : Fin n' → Fin n) :
    IsMat R K lam A (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) (fun y : PIx θ ℳ ℳ₂ σ => gbase y) (pF 𝒟 L' Ψ) := by
  classical
  have e1 : ∀ (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ), ids x.2.1.2 = ids y.2.1.2 → pF 𝒟 L' Ψ x y = blkF 𝒟 L' Ψ (⟨x.1, x.2.1.1⟩ : NIx 𝒯 𝒩 n) (⟨y.1, y.2.1.1⟩ : NIx 𝒯 ℳ n) := fun x y hi => by
    unfold pF pairF; exact ite_eq_left hi
  have e2 : ∀ (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ), ids x.2.1.2 ≠ ids y.2.1.2 → pF 𝒟 L' Ψ x y = fun _ => 0 := fun x y hi => by
    unfold pF pairF; exact ite_eq_right hi
  have e3 : ∀ (N : ℕ) (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) (l : Fin n → Pt), ‖iteratedFDeriv ℝ N (pF 𝒟 L' Ψ x y) l‖ =
      if ids x.2.1.2 = ids y.2.1.2 then ‖iteratedFDeriv ℝ N (blkF 𝒟 L' Ψ (⟨x.1, x.2.1.1⟩ : NIx 𝒯 𝒩 n) (⟨y.1, y.2.1.1⟩ : NIx 𝒯 ℳ n)) l‖ else 0 := fun N x y l => by
    split_ifs with hi
    · rw [e1 x y hi]
    · rw [e2 x y hi]; simp
  refine ⟨h.lam_pos, h.amp, fun x y hne => ?_, fun x y => ?_, fun x y l hne => ?_, fun N x l s => ?_, fun N y l s => ?_⟩
  · by_cases hi : ids x.2.1.2 = ids y.2.1.2
    · rw [e1 x y hi] at hne; exact h.base _ _ hne
    · exact absurd (e2 x y hi) hne
  · by_cases hi : ids x.2.1.2 = ids y.2.1.2
    · rw [e1 x y hi]; exact h.smooth _ _
    · rw [e2 x y hi]; exact contDiff_const
  · by_cases hi : ids x.2.1.2 = ids y.2.1.2
    · rw [e1 x y hi] at hne; exact h.supp _ _ l hne
    · rw [e2 x y hi] at hne; exact absurd rfl hne
  · simp only [e3]
    exact sum_pull (fun y : PIx θ ℳ ℳ₂ σ => ids x.2.1.2 = ids y.2.1.2) (fun y => (⟨y.1, y.2.1.1⟩ : NIx 𝒯 ℳ n)) (fun y₁ y₂ h₁ h₂ he => pIx_inj he (h₁.symm.trans h₂))
      (fun y => ‖iteratedFDeriv ℝ N (blkF 𝒟 L' Ψ (⟨x.1, x.2.1.1⟩ : NIx 𝒯 𝒩 n) y) l‖) (h.row N _ l) s
  · simp only [e3]
    exact sum_pull (fun x : PIx θ 𝒩 𝒩₁ σ => ids x.2.1.2 = ids y.2.1.2) (fun x => (⟨x.1, x.2.1.1⟩ : NIx 𝒯 𝒩 n)) (fun x₁ x₂ h₁ h₂ he => pIx_inj he (h₁.trans h₂.symm))
      (fun x => ‖iteratedFDeriv ℝ N (blkF 𝒟 L' Ψ x (⟨y.1, y.2.1.1⟩ : NIx 𝒯 ℳ n)) l‖) (h.col N _ l) s

end types

section split
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {I J : Idx}
  {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)} {ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)}

/-- The components of a synthesis of sums. -/
theorem syn_hasSum (hm : P.m = T.m) {n : ℕ} (hb' : FrameB Em P.n₀ ℳ) (hn : n ≤ P.n₀) {Q : I.W → Type} [∀ w, Fintype (Q w)] (Y : T.Fam (Idx.pts (NIx 𝒯 ℳ n) n)) (e : (Σ w, Q w) → NIx 𝒯 ℳ n → T.HH (Fin n))
    (he : ∀ y, HasSum (fun x => e x y) (Y y : T.HH (Fin n))) (ho : ∀ x y, T.occ (e x y) = e x y) (z : J.W) :
    HasSum (fun w => ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q : Names 𝒯 (ℳ z) n, Em.readH q.fac q.cell (∑ k : Q w, e ⟨w, k⟩ ⟨z, q⟩))) ((syn Em 𝒟 hm hb' hn Y) z) := by
  have h1 : ∀ q : Names 𝒯 (ℳ z) n, HasSum (fun w => ∑ k : Q w, e ⟨w, k⟩ ⟨z, q⟩) (Y ⟨z, q⟩ : T.HH (Fin n)) := fun q => (he ⟨z, q⟩).sigma fun w => hasSum_fintype _
  have h2 := hasSum_sum (s := Finset.univ) fun (q : Names 𝒯 (ℳ z) n) _ => ((Em.readH q.fac q.cell).comp T.occ).hasSum (h1 q)
  have h3 := (((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z)).hasSum h2
  refine HasSum.congr_fun h3 fun w => ?_
  change _ = ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q : Names 𝒯 (ℳ z) n, Em.readH q.fac q.cell (T.occ (∑ k : Q w, e ⟨w, k⟩ ⟨z, q⟩)))
  simp only [map_sum, ho]

/-- The parts of the family in the cells of the finer cutting that lie over the coarse names. -/
noncomputable def pairV (hm : P.m = T.m) (hb₁ : FrameB Em P.n₀ 𝒩₁) {n n' : ℕ} (hn' : n' ≤ P.n₀) {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) (v : T.Fam I) : T.Fam (Idx.pts (PIx θ 𝒩 𝒩₁ σ) n') :=
  pullF T (pmap_inj (θ := θ) (𝒩 := 𝒩) (𝒩₁ := 𝒩₁) hσ) n' (ana Em 𝒟 hm hb₁ hn' v)

/-- The synthesis of the integrals over the motions in the set `Sm` for the grouping `σ`. -/
noncomputable def grpOp (hm : P.m = T.m) (hb₁ : FrameB Em P.n₀ 𝒩₁) (hb₂ : FrameB Em P.n₀ ℳ₂) (L' : ℝ) (Ψ : Sym I J) (θ : 𝒯₁.Z → 𝒯.Z) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) {n n' : ℕ} (hn' : n' ≤ P.n₀)
    {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) (Sm : Set (Fin n → Par)) (v : T.Fam I) : T.Fam J :=
  syn Em 𝒟 hm hb₂ hn' (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) hσ) n' (intOp T σ Sm (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ) (pairV Em 𝒟 (θ := θ) (𝒩 := 𝒩) hm hb₁ hn' hσ v)))

open Classical in
/-- The components of the grouped terms. -/
theorem grp_hasSum (hm : P.m = T.m) (hb₁ : FrameB Em P.n₀ 𝒩₁) (hb₂ : FrameB Em P.n₀ ℳ₂) {L' R lam A : ℝ} {K : ℕ → ℝ} {Ψ : Sym I J} {n n' : ℕ} (hn' : n' ≤ P.n₀) {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) (Sm : Set (Fin n → Par))
    (h : IsMat R K lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) (v : T.Fam I) (z : J.W) :
    HasSum (fun w => ((n'.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q' : Names 𝒯₁ (ℳ₂ z) n', Em.readH q'.fac q'.cell
        (∑ x : {x : Names 𝒯 (ι := I.ι w) (𝒩 w) n × Names 𝒯₁ (ι := I.ι w) (𝒩₁ w) n' // Over θ σ x.1 x.2}, ∑ p' : Names 𝒯 (ι := J.ι z) (ℳ z) n,
          if Over θ σ p' q' then mInt T σ Sm (pairF (fun p p' => blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) x.1.1 x.1.2 p' q') x.1.1.base L' (Em.part x.1.2.fac x.1.2.cell (𝒟.ends T (I.ι w) (v w))) else 0)))
      ((grpOp Em 𝒟 hm hb₁ hb₂ L' Ψ θ 𝒩 ℳ hn' hσ Sm v) z) := by
  have hM := pF_isMat (𝒩₁ := 𝒩₁) (ℳ₂ := ℳ₂) (θ := θ) 𝒟 h σ
  have hspec := (intOp_spec T hM σ Sm L' (B := massC R K n * A * lam ^ (5 * n)) (by have := massC_nonneg R K n; have := h.amp; have := h.lam_pos; positivity) (set_row hM Sm) (set_col hM Sm)).2 (pairV Em 𝒟 (θ := θ) (𝒩 := 𝒩) hm hb₁ hn' hσ v)
  have hint : ∀ (x : PIx θ 𝒩 𝒩₁ σ) (y : NIx 𝒯₁ ℳ₂ n') (p' : Names 𝒯 (ι := J.ι y.1) (ℳ y.1) n), Integrable (hatF (pairF (fun p p' => blkF 𝒟 L' Ψ (⟨x.1, p⟩ : NIx 𝒯 𝒩 n) (⟨y.1, p'⟩ : NIx 𝒯 ℳ n)) x.2.1.1 x.2.1.2 p' y.2)) := fun x y p' =>
    pairF_integrable (fun p p' => h.hat_integrable (⟨x.1, p⟩ : NIx 𝒯 𝒩 n) (⟨y.1, p'⟩ : NIx 𝒯 ℳ n)) _ _ _ _
  refine syn_hasSum Em 𝒟 (T := T) (Q := fun w => {x : Names 𝒯 (ι := I.ι w) (𝒩 w) n × Names 𝒯₁ (ι := I.ι w) (𝒩₁ w) n' // Over θ σ x.1 x.2}) hm hb₂ hn' _
    (fun x y => ∑ p' : Names 𝒯 (ι := J.ι y.1) (ℳ y.1) n, if Over θ σ p' y.2 then mInt T σ Sm (pairF (fun p p' => blkF 𝒟 L' Ψ (⟨x.1, p⟩ : NIx 𝒯 𝒩 n) (⟨y.1, p'⟩ : NIx 𝒯 ℳ n)) x.2.1.1 x.2.1.2 p' y.2) x.2.1.1.base L'
      (Em.part x.2.1.2.fac x.2.1.2.cell (𝒟.ends T (I.ι x.1) (v x.1))) else 0) (fun y => ?_) (fun x y => ?_) z
  · by_cases hy : ∃ p₀ : Names 𝒯 (ι := J.ι y.1) (ℳ y.1) n, Over θ σ p₀ y.2
    · obtain ⟨p₀, hp₀⟩ := hy
      have h1 := hspec ⟨y.1, ⟨(p₀, y.2), hp₀⟩⟩
      have h2 : (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) hσ) n' (intOp T σ Sm (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ) (pairV Em 𝒟 (θ := θ) (𝒩 := 𝒩) hm hb₁ hn' hσ v))) y =
          (intOp T σ Sm (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ) (pairV Em 𝒟 (θ := θ) (𝒩 := 𝒩) hm hb₁ hn' hσ v)) (⟨y.1, ⟨(p₀, y.2), hp₀⟩⟩ : PIx θ ℳ ℳ₂ σ) := by
        rw [extF_apply]
        exact extL_apply _ (⟨y.1, ⟨(p₀, y.2), hp₀⟩⟩ : PIx θ ℳ ℳ₂ σ) (pmap_inj hσ)
      rw [h2]
      refine HasSum.congr_fun h1 fun x => ?_
      rw [Fintype.sum_eq_single p₀ fun p' hp' => ite_eq_right fun hc => hp' (Over.unique hσ hc hp₀), ite_eq_left hp₀]
      rfl
    · have h2 : (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) hσ) n' (intOp T σ Sm (fun x : PIx θ 𝒩 𝒩₁ σ => gbase x) L' (pF 𝒟 L' Ψ) (pairV Em 𝒟 (θ := θ) (𝒩 := 𝒩) hm hb₁ hn' hσ v))) y = 0 := by
        rw [extF_apply]
        refine extL_zero _ ?_
        rintro ⟨z', ⟨⟨p', q'⟩, h'⟩⟩ rfl
        exact hy ⟨p', h'⟩
      rw [h2]
      refine HasSum.congr_fun hasSum_zero fun x => ?_
      exact Finset.sum_eq_zero fun p' _ => ite_eq_right fun hc => hy ⟨p', hc⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    split_ifs
    · rw [mInt_occ T (hint x y p'), part_occupied]
    · exact map_zero _

/-- The components of the coarse terms. -/
theorem coarse_hasSum (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (hb' : FrameB Em P.n₀ ℳ) {L' R lam A : ℝ} {K : ℕ → ℝ} {Ψ : Sym I J} {n : ℕ} (hn : n ≤ P.n₀) (Sm : Set (Fin n → Par))
    (h : IsMat R K lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) (v : T.Fam I) (z : J.W) :
    HasSum (fun w => ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ p' : Names 𝒯 (ℳ z) n, Em.readH p'.fac p'.cell (∑ p : Names 𝒯 (𝒩 w) n,
        mInt T id Sm (blkF 𝒟 L' Ψ (⟨w, p⟩ : NIx 𝒯 𝒩 n) (⟨z, p'⟩ : NIx 𝒯 ℳ n)) p.base L' (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w))))))
      ((syn Em 𝒟 hm hb' hn (intOp T id Sm (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb hn v))) z) := by
  have hspec := (intOp_spec T h id Sm L' (B := massC R K n * A * lam ^ (5 * n)) (by have := massC_nonneg R K n; have := h.amp; have := h.lam_pos; positivity) (set_row h Sm) (set_col h Sm)).2 (ana Em 𝒟 hm hb hn v)
  refine syn_hasSum Em 𝒟 (T := T) (Q := fun w => Names 𝒯 (ι := I.ι w) (𝒩 w) n) hm hb' hn _ (fun x y => mInt T id Sm (blkF 𝒟 L' Ψ x y) (nbase x) L' (Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (v x.1)))) hspec (fun x y => ?_) z
  rw [mInt_occ T (h.hat_integrable x y), part_occupied]

/-- The operator of the cutting is the sum of the small and of the large motions. -/
theorem cutN_split (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (hb' : FrameB Em P.n₀ ℳ) {L' R lam A : ℝ} {K : ℕ → ℝ} {Ψ : Sym I J} {n : ℕ} (hn : n ≤ P.n₀) (ρ : ℝ)
    (h : IsMat R K lam A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 ℳ n => nbase y) (blkF 𝒟 L' Ψ)) (v : T.Fam I) :
    cutN Em 𝒟 hm hb hb' hn L' Ψ v = syn Em 𝒟 hm hb' hn (intOp T id (smallM n ρ) (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb hn v)) +
      syn Em 𝒟 hm hb' hn (intOp T id (smallM n ρ)ᶜ (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb hn v)) := by
  rw [← map_add]
  change syn Em 𝒟 hm hb' hn (blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L' (blkF 𝒟 L' Ψ) (ana Em 𝒟 hm hb hn v)) = _
  congr 1
  have hB : 0 ≤ massC R K n * A * lam ^ (5 * n) := by have := massC_nonneg R K n; have := h.amp; have := h.lam_pos; positivity
  have h1 := (intOp_spec T h id (smallM n ρ) L' hB (set_row h _) (set_col h _)).2 (ana Em 𝒟 hm hb hn v)
  have h2 := (intOp_spec T h id (smallM n ρ)ᶜ L' hB (set_row h _) (set_col h _)).2 (ana Em 𝒟 hm hb hn v)
  have h3 := (blk_apply_aux T h (L := L')).2 (ana Em 𝒟 hm hb hn v)
  refine lp.ext (funext fun y => ?_)
  rw [(h3 y).2, lp.coeFn_add, Pi.add_apply]
  refine Eq.trans (tsum_congr fun x => ?_) ((h1 y).add (h2 y)).tsum_eq
  exact (quant_spec T (h.hat_integrable x y) (nbase x) L' _).trans (mInt_split T (h.hat_integrable x y) id ρ (nbase x) L' _)

end split

end Steps
end IsingCompleteness
