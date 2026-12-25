-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoPairs

/-!
# Two cuttings: the terms of one pair of components

The integrals over the small motions of the moved parts, compared with the integrals of their moved pieces, for one old and one new component.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

section comp
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {ι κ : Type} [Fintype ι] [Fintype κ] {𝒩 : Finset (ι × 𝒯.Z)} {ℳ : Finset (κ × 𝒯.Z)}
  {𝒩₁ : Finset (ι × 𝒯₁.Z)} {ℳ₂ : Finset (κ × 𝒯₁.Z)} {n : ℕ}

theorem hatF_zero {ν : Type} [Fintype ν] (a : ν → Par) : hatF (fun _ : ν → Pt => (0 : ℂ)) a = 0 := by unfold hatF; simp

/-- A bounded operator may be applied under the integral. -/
theorem mInt_comp {n' : ℕ} {G : (Fin n → Pt) → ℂ} (hD : Integrable (hatF G)) (π : Fin n' → Fin n) (A : Set (Fin n → Par)) (z : Fin n → Plane) (L : ℝ) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Q : T.HH (Fin n') →L[ℂ] X) (x : T.HH (Fin n')) :
    Q (mInt T π A G z L x) = ∫ a in A, hatF G a • Q (T.expoN (z ∘ π) L (a ∘ π) x) := by
  rw [mInt_spec T hD, ← ContinuousLinearMap.integral_comp_comm _ (integrable_group T hD π z L x).integrableOn]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul])

theorem integrable_comp {n' : ℕ} {G : (Fin n → Pt) → ℂ} (hD : Integrable (hatF G)) (π : Fin n' → Fin n) (z : Fin n → Plane) (L : ℝ) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (Q : T.HH (Fin n') →L[ℂ] X) (x : T.HH (Fin n')) :
    Integrable fun a => hatF G a • Q (T.expoN (z ∘ π) L (a ∘ π) x) := by
  refine (Q.integrable_comp (integrable_group T hD π z L x)).congr (Eventually.of_forall fun a => ?_)
  simp only [map_smul]

variable (Fm : Names 𝒯 (ι := ι) 𝒩 n → Names 𝒯 (ι := κ) ℳ n → (Fin n → Pt) → ℂ) (L' : ℝ) (Sm : Set (Fin n → Par)) (v : T.HH ι)

/-- One term: the integral of one moved piece `q` of `p`, read in the factors of `p'`. -/
noncomputable def atomI {n' : ℕ} (σ : Fin n' → Fin n) (p : Names 𝒯 (ι := ι) 𝒩 n) (p' : Names 𝒯 (ι := κ) ℳ n) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') : T.HH κ :=
  ∫ a in Sm, hatF (Fm p p') a • Em.readH (p'.fac ∘ σ) q.cell (T.expoN (p.base ∘ σ) L' (a ∘ σ) (Em.part q.fac q.cell v))

variable {Fm}

open Classical in
/-- The sum over the pieces, with the names of the finer cutting. -/
theorem fineSum_eq (N₀ : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n) (p' : Names 𝒯 (ι := κ) ℳ n) (a : Fin n → Par) : fineSum Em N₀ L' θ 𝒩₁ p p'.fac a v =
    ∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ∑ q : Names 𝒯₁ (ι := ι) 𝒩₁ n', if Over θ σ.1 p q then Em.readH (p'.fac ∘ σ.1) q.cell (T.expoN (p.base ∘ σ.1) L' (a ∘ σ.1) (Em.part q.fac q.cell v)) else 0 := by
  unfold fineSum
  refine Finset.sum_congr rfl fun n' _ => ?_
  congr 1
  rw [← sum_pieces p fun σ q => Em.readH (p'.fac ∘ σ) q.cell (T.expoN (p.base ∘ σ) L' (a ∘ σ) (Em.part q.fac q.cell v))]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : Function.Surjective s.fac
  · rw [ite_eq_left hs, ite_eq_left hs]; rfl
  · rw [ite_eq_right hs, ite_eq_right hs]

open Classical in
theorem int_fineSum (hD : ∀ p p', Integrable (hatF (Fm p p'))) (N₀ : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n) (p' : Names 𝒯 (ι := κ) ℳ n) :
    Integrable (fun a => hatF (Fm p p') a • fineSum Em N₀ L' θ 𝒩₁ p p'.fac a v) ∧ ∫ a in Sm, hatF (Fm p p') a • fineSum Em N₀ L' θ 𝒩₁ p p'.fac a v =
      ∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ∑ q : Names 𝒯₁ (ι := ι) 𝒩₁ n', if Over θ σ.1 p q then atomI Em Fm L' Sm v σ.1 p p' q else 0 := by
  have e1 : ∀ a, hatF (Fm p p') a • fineSum Em N₀ L' θ 𝒩₁ p p'.fac a v = ∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ∑ q : Names 𝒯₁ (ι := ι) 𝒩₁ n',
      if Over θ σ.1 p q then hatF (Fm p p') a • Em.readH (p'.fac ∘ σ.1) q.cell (T.expoN (p.base ∘ σ.1) L' (a ∘ σ.1) (Em.part q.fac q.cell v)) else 0 := fun a => by
    rw [fineSum_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rfl
    · exact smul_zero _
  have i1 : ∀ (n' : Fin (N₀ + 1)) (σ : {σ : Fin n' → Fin n // Function.Surjective σ}) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n'), Integrable fun a => if Over θ σ.1 p q then hatF (Fm p p') a • Em.readH (p'.fac ∘ σ.1) q.cell (T.expoN (p.base ∘ σ.1) L' (a ∘ σ.1) (Em.part q.fac q.cell v)) else 0 := fun n' σ q => by
    split_ifs
    · exact integrable_comp (hD p p') σ.1 p.base L' (Em.readH (p'.fac ∘ σ.1) q.cell) (Em.part q.fac q.cell v)
    · exact integrable_zero _ _ _
  have i2 : ∀ (n' : Fin (N₀ + 1)) (σ : {σ : Fin n' → Fin n // Function.Surjective σ}), Integrable fun a => ∑ q : Names 𝒯₁ (ι := ι) 𝒩₁ n', if Over θ σ.1 p q then hatF (Fm p p') a • Em.readH (p'.fac ∘ σ.1) q.cell (T.expoN (p.base ∘ σ.1) L' (a ∘ σ.1) (Em.part q.fac q.cell v)) else 0 :=
    fun n' σ => integrable_finsetSum _ fun q _ => i1 n' σ q
  have i3 : ∀ (n' : Fin (N₀ + 1)), Integrable fun a => (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ∑ q : Names 𝒯₁ (ι := ι) 𝒩₁ n', if Over θ σ.1 p q then hatF (Fm p p') a • Em.readH (p'.fac ∘ σ.1) q.cell (T.expoN (p.base ∘ σ.1) L' (a ∘ σ.1) (Em.part q.fac q.cell v)) else 0 :=
    fun n' => by
      have h := (integrable_finsetSum (Finset.univ : Finset {σ : Fin n' → Fin n // Function.Surjective σ}) fun σ _ => i2 n' σ).smul (((n' : ℕ).factorial : ℂ)⁻¹)
      exact h
  simp only [e1]
  refine ⟨integrable_finsetSum _ fun n' _ => i3 n', ?_⟩
  rw [integral_finsetSum _ fun n' _ => (i3 n').integrableOn]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [integral_smul, integral_finsetSum _ fun σ _ => (i2 n' σ).integrableOn]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun q _ => (i1 n' σ q).integrableOn]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rfl
  · exact integral_zero _ _

/-- The function for a pair of pieces: zero if the cells of the pieces are different. -/
noncomputable def pairF (Fm : Names 𝒯 (ι := ι) 𝒩 n → Names 𝒯 (ι := κ) ℳ n → (Fin n → Pt) → ℂ) {n' : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') (p' : Names 𝒯 (ι := κ) ℳ n) (q' : Names 𝒯₁ (ι := κ) ℳ₂ n') : (Fin n → Pt) → ℂ := by
  classical exact if ids q = ids q' then Fm p p' else fun _ => 0

theorem pairF_integrable (hD : ∀ p p', Integrable (hatF (Fm p p'))) {n' : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') (p' : Names 𝒯 (ι := κ) ℳ n) (q' : Names 𝒯₁ (ι := κ) ℳ₂ n') : Integrable (hatF (pairF Fm p q p' q')) := by
  unfold pairF
  split_ifs
  · exact hD p p'
  · have : hatF (fun _ : Fin n → Pt => (0 : ℂ)) = fun _ => 0 := funext hatF_zero
    rw [this]; exact integrable_zero _ _ _

open Classical in
/-- **The rearrangement of the finite sums**: the pieces of the coarse terms are the terms of the finer names. -/
theorem sum_terms (hD : ∀ p p', Integrable (hatF (Fm p p'))) (h0 : ∀ p p', ids p ≠ ids p' → Fm p p' = fun _ => 0) (hsub : ∀ t d, (t, θ d) ∈ ℳ → (∃ i, (i, d) ∈ 𝒩₁) → (t, d) ∈ ℳ₂) (N₀ : ℕ) :
    ∑ p' : Names 𝒯 (ι := κ) ℳ n, ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ∫ a in Sm, hatF (Fm p p') a • fineSum Em N₀ L' θ 𝒩₁ p p'.fac a v =
      ∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ∑ q' : Names 𝒯₁ (ι := κ) ℳ₂ n', Em.readH q'.fac q'.cell
        (∑ x : {x : Names 𝒯 (ι := ι) 𝒩 n × Names 𝒯₁ (ι := ι) 𝒩₁ n' // Over θ σ.1 x.1 x.2}, ∑ p' : Names 𝒯 (ι := κ) ℳ n,
          if Over θ σ.1 p' q' then mInt T σ.1 Sm (pairF Fm x.1.1 x.1.2 p' q') x.1.1.base L' (Em.part x.1.2.fac x.1.2.cell v) else 0) := by
  -- one term
  have t1 : ∀ (n' : Fin (N₀ + 1)) (σ : {σ : Fin n' → Fin n // Function.Surjective σ}) (q' : Names 𝒯₁ (ι := κ) ℳ₂ n') (p : Names 𝒯 (ι := ι) 𝒩 n) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') (p' : Names 𝒯 (ι := κ) ℳ n),
      Em.readH q'.fac q'.cell (if Over θ σ.1 p' q' then mInt T σ.1 Sm (pairF Fm p q p' q') p.base L' (Em.part q.fac q.cell v) else 0) = if Over θ σ.1 p' q' ∧ ids q = ids q' then atomI Em Fm L' Sm v σ.1 p p' q else 0 := fun n' σ q' p q p' => by
    by_cases h1 : Over θ σ.1 p' q'
    · by_cases h2 : ids q = ids q'
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
        have e : pairF Fm p q p' q' = Fm p p' := by unfold pairF; exact ite_eq_left h2
        rw [e, mInt_comp (hD p p')]
        unfold atomI
        rw [h1.fac, cell_of_ids h2]
      · rw [ite_eq_left h1, ite_eq_right fun h => h2 h.2, mInt_comp (pairF_integrable hD p q p' q')]
        have e : pairF Fm p q p' q' = fun _ => 0 := by unfold pairF; exact ite_eq_right h2
        rw [e]; simp only [hatF_zero, zero_smul, integral_zero]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1, map_zero]
  -- the sums over the finer new names
  have t2 : ∀ (n' : Fin (N₀ + 1)) (σ : {σ : Fin n' → Fin n // Function.Surjective σ}) (p : Names 𝒯 (ι := ι) 𝒩 n) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') (p' : Names 𝒯 (ι := κ) ℳ n), Over θ σ.1 p q →
      ∑ q' : Names 𝒯₁ (ι := κ) ℳ₂ n', (if Over θ σ.1 p' q' ∧ ids q = ids q' then atomI Em Fm L' Sm v σ.1 p p' q else 0) = atomI Em Fm L' Sm v σ.1 p p' q := fun n' σ p q p' h => by
    by_cases hp : ids p = ids p'
    · exact sum_target_over hsub h p' hp fun _ => atomI Em Fm L' Sm v σ.1 p p' q
    · have e : atomI Em Fm L' Sm v σ.1 p p' q = 0 := by
        unfold atomI
        rw [h0 p p' hp]; simp only [hatF_zero, zero_smul, integral_zero]
      rw [e]; simp
  simp only [(int_fineSum Em L' Sm v hD N₀ _ _).2]
  -- both sides are sums over all indices
  have r1 : ∀ (n' : Fin (N₀ + 1)) (σ : {σ : Fin n' → Fin n // Function.Surjective σ}), ∑ q' : Names 𝒯₁ (ι := κ) ℳ₂ n', Em.readH q'.fac q'.cell
        (∑ x : {x : Names 𝒯 (ι := ι) 𝒩 n × Names 𝒯₁ (ι := ι) 𝒩₁ n' // Over θ σ.1 x.1 x.2}, ∑ p' : Names 𝒯 (ι := κ) ℳ n,
          if Over θ σ.1 p' q' then mInt T σ.1 Sm (pairF Fm x.1.1 x.1.2 p' q') x.1.1.base L' (Em.part x.1.2.fac x.1.2.cell v) else 0) =
      ∑ p' : Names 𝒯 (ι := κ) ℳ n, ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ∑ q : Names 𝒯₁ (ι := ι) 𝒩₁ n', if Over θ σ.1 p q then atomI Em Fm L' Sm v σ.1 p p' q else 0 := fun n' σ => by
    simp only [map_sum, t1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Names 𝒯₁ (ι := κ) ℳ₂ n')))]
    have r2 : ∀ x : {x : Names 𝒯 (ι := ι) 𝒩 n × Names 𝒯₁ (ι := ι) 𝒩₁ n' // Over θ σ.1 x.1 x.2}, ∑ p' : Names 𝒯 (ι := κ) ℳ n, ∑ q' : Names 𝒯₁ (ι := κ) ℳ₂ n', (if Over θ σ.1 p' q' ∧ ids x.1.2 = ids q' then atomI Em Fm L' Sm v σ.1 x.1.1 p' x.1.2 else 0) =
        ∑ p' : Names 𝒯 (ι := κ) ℳ n, atomI Em Fm L' Sm v σ.1 x.1.1 p' x.1.2 := fun x => Finset.sum_congr rfl fun p' _ => t2 n' σ x.1.1 x.1.2 p' x.2
    rw [Finset.sum_congr rfl fun x _ => r2 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [← Finset.sum_subtype (Finset.univ.filter fun x : Names 𝒯 (ι := ι) 𝒩 n × Names 𝒯₁ (ι := ι) 𝒩₁ n' => Over θ σ.1 x.1 x.2) (fun x => by simp) fun x => atomI Em Fm L' Sm v σ.1 x.1 p' x.2]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [r1]
  simp only [Finset.smul_sum]
  rw [Finset.sum_congr rfl fun p' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [Finset.sum_congr rfl fun p' _ => Finset.sum_comm, Finset.sum_comm]

end comp

end Steps
end IsingCompleteness
