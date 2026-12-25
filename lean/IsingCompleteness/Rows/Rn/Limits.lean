-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Patches
public import IsingCompleteness.Rows.Rn.Extend
public import IsingCompleteness.Rows.Rn.Product

/-!
# The limit of large cubes for independent copies
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The weight of independent copies of a finite set of sites with free boundary. -/
noncomputable def boxN (κ : Type) [Fintype κ] [DecidableEq κ] (β : ℝ) (Λ : Finset Site) : Row (κ × Λ) → ℝ :=
  isingWeight (copyJ (bondJ β Λ)) 0

theorem boxN_eq (β : ℝ) (Λ : Finset Site) (σ : Row (κ × Λ)) : boxN κ β Λ σ = ∏ j, boxWeight β Λ 0 (part j σ) :=
  copy_weight (bondJ β Λ) 0 σ

/-- The rows of the copies as configurations, continued by `true`. -/
def extR (Λ : Finset Site) (σ : Row (κ × Λ)) : κ → Spins := fun j => ext Λ (part j σ)

/-- The mean over independent copies of the cube of radius `n` with free boundary. -/
noncomputable def meanN (β : ℝ) (n : ℕ) (F : (κ → Spins) → ℝ) : ℝ := meanW (boxN κ β (cube n)) fun σ => F (extR (cube n) σ)

theorem integral_patN (μ : Measure Spins) [IsProbabilityMeasure μ] (A : κ → Finset Site) (η : κ → Spins) :
    ∫ σ, patN A η σ ∂(Measure.pi fun _ : κ => μ) = ∏ j, cylProb μ (A j) (η j) := by
  simp only [patN_eq_prod]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun j => patS (A j) (η j))]
  exact Finset.prod_congr rfl fun j _ => integral_patS μ (A j) (η j)

theorem meanN_patN (β : ℝ) (n : ℕ) (A : κ → Finset Site) (η : κ → Spins) :
    meanN β n (patN A η) = ∏ j, cubeMean β n (patS (A j) (η j)) := by
  unfold meanN cubeMean
  simp only [patN_eq_prod]
  exact meanW_copies (w := fun _ => boxWeight β (cube n) 0) (boxN_eq β (cube n)) fun j ρ => patS (A j) (η j) (ext (cube n) ρ)

/-- **The law of the copies is the limit of the cubes** on functions of finitely many spins. -/
theorem bulkN_tendsto {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (A : κ → Finset Site) (F : (κ → Spins) → ℝ)
    (hF : ∀ σ τ, AgreeN A σ τ → F σ = F τ) :
    Tendsto (fun n => meanN β n F) atTop (nhds (∫ σ, F σ ∂(Measure.pi fun _ : κ => μ))) := by
  haveI := hμ.1
  rw [local_integralN _ A F hF]
  have e : ∀ n, meanN β n F = ∑ u : (∀ j, Row (A j)), F (extN A u) * meanN β n (patN A (extN A u)) := by
    intro n
    unfold meanN
    simp only [← meanW_const_mul, ← meanW_sum]
    congr 1
    funext σ
    exact local_expandN A F hF _
  simp only [e]
  refine tendsto_finset_sum _ fun u _ => Tendsto.const_mul _ ?_
  simp only [meanN_patN]
  rw [integral_patN]
  refine tendsto_finset_prod _ fun j _ => ?_
  rw [← integral_patS]
  exact bulk_tendsto hμ (A j) _ (patS_local (A j) _)

omit [DecidableEq κ] in
theorem boxN_nonneg [DecidableEq κ] (β : ℝ) (Λ : Finset Site) (σ : Row (κ × Λ)) : 0 ≤ boxN κ β Λ σ := (ising_pos _ _ σ).le

theorem meanN_nonneg {β : ℝ} {n : ℕ} {F : (κ → Spins) → ℝ} (h : ∀ σ, 0 ≤ F σ) : 0 ≤ meanN β n F :=
  meanW_nonneg (boxN_nonneg β _) fun σ => h _

theorem meanN_mono {β : ℝ} {n : ℕ} {F G : (κ → Spins) → ℝ} (h : ∀ σ, F σ ≤ G σ) : meanN β n F ≤ meanN β n G :=
  meanW_mono (boxN_nonneg β _) fun σ => h _

omit [Fintype κ] [DecidableEq κ] in
theorem local_mulN {A B : κ → Finset Site} {F G : (κ → Spins) → ℝ} (hF : ∀ σ τ, AgreeN A σ τ → F σ = F τ)
    (hG : ∀ σ τ, AgreeN B σ τ → G σ = G τ) (σ τ : κ → Spins) (h : AgreeN (fun j => A j ∪ B j) σ τ) : F σ * G σ = F τ * G τ := by
  rw [hF σ τ fun j x hx => h j x (Finset.mem_union_left _ hx), hG σ τ fun j x hx => h j x (Finset.mem_union_right _ hx)]

/-- The bound for patterns goes over to the bulk. -/
theorem defect_limitN {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) {q : ℕ} (Q : Fin q → (κ → Spins) → ℝ) (E : κ → Finset Site)
    (hQ : ∀ x σ τ, AgreeN E σ τ → Q x σ = Q x τ) (hQ0 : ∀ x σ, 0 ≤ Q x σ) (A B : κ → Finset Site)
    (η η' : κ → Spins) (ε : ℝ)
    (h : ∀ᶠ n in atTop, |meanN β n (fun σ => patN A η σ * patN B η' σ) - ∑ x, meanN β n (fun σ => patN A η σ * Q x σ) *
      meanN β n (fun σ => patN B η' σ * Q x σ) / meanN β n (Q x)| ≤ ε * (meanN β n (patN A η) * meanN β n (patN B η'))) :
    |defectG (Measure.pi fun _ : κ => μ) Q (patN A η) (patN B η')| ≤
      ε * ((∫ σ, patN A η σ ∂(Measure.pi fun _ : κ => μ)) * ∫ σ, patN B η' σ ∂(Measure.pi fun _ : κ => μ)) := by
  have hA := patN_local A η
  have hB := patN_local B η'
  have l1 := bulkN_tendsto hμ (fun j => A j ∪ B j) _ (local_mulN hA hB)
  have l2 : ∀ x, Tendsto (fun n => meanN β n (fun σ => patN A η σ * Q x σ) * meanN β n (fun σ => patN B η' σ * Q x σ) /
      meanN β n (Q x)) atTop (nhds ((∫ σ, patN A η σ * Q x σ ∂(Measure.pi fun _ : κ => μ)) *
        (∫ σ, patN B η' σ * Q x σ ∂(Measure.pi fun _ : κ => μ)) / ∫ σ, Q x σ ∂(Measure.pi fun _ : κ => μ))) := by
    intro x
    have hpq : ∀ (A : κ → Finset Site) (η σ : κ → Spins), 0 ≤ patN A η σ * Q x σ ∧ patN A η σ * Q x σ ≤ Q x σ := fun A η σ =>
      ⟨mul_nonneg (patN_bdd A η σ).1 (hQ0 x σ), mul_le_of_le_one_left (hQ0 x σ) (patN_bdd A η σ).2⟩
    exact tendsto_frac (bulkN_tendsto hμ (fun j => A j ∪ E j) _ (local_mulN hA (hQ x)))
      (bulkN_tendsto hμ (fun j => B j ∪ E j) _ (local_mulN hB (hQ x)))
      (bulkN_tendsto hμ E _ (hQ x)) (fun n => ⟨meanN_nonneg fun σ => (hpq A η σ).1, meanN_mono fun σ => (hpq A η σ).2⟩)
      fun n => ⟨meanN_nonneg fun σ => (hpq B η' σ).1, meanN_mono fun σ => (hpq B η' σ).2⟩
  have l3 := ((l1.sub (tendsto_finset_sum Finset.univ fun x _ => l2 x))).abs
  have l4 := ((bulkN_tendsto hμ A _ hA).mul (bulkN_tendsto hμ B _ hB)).const_mul ε
  exact le_of_tendsto_of_tendsto l3 l4 h

/-! ### Sets of sites in all copies -/

/-- The sites of the sets `A j` in the finite volume. -/
def allIn (Λ : Finset Site) (A : κ → Finset Site) : Finset (κ × Λ) := Finset.univ.filter fun z => z.2.1 ∈ A z.1

theorem mem_allIn {Λ : Finset Site} {A : κ → Finset Site} {z : κ × Λ} : z ∈ allIn Λ A ↔ z.2.1 ∈ A z.1 := by simp [allIn]

theorem slice_allIn (Λ : Finset Site) (A : κ → Finset Site) (j : κ) : slice j (allIn Λ A) = inside Λ (A j) := by
  ext x; rw [mem_slice, mem_allIn, mem_inside]

theorem patN_ext {A : κ → Finset Site} {Λ : Finset Site} (hA : ∀ j, A j ⊆ Λ) (η : κ → Spins) (σ : Row (κ × Λ)) :
    patN A η (extR Λ σ) = pat (allIn Λ A) (fun z => η z.1 z.2.1) σ := by
  rw [patN_eq_prod, pat_copies]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [slice_allIn]
  exact patS_ext (hA j) (η j) (part j σ)

theorem lik_eventuallyN {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (I A : κ → Finset Site) (hdis : ∀ j, Disjoint (I j) (A j))
    (K K' : ℝ) (hK : Fintype.card κ * (K + 1) ≤ K')
    (h : ∀ j, ∀ η : Spins, |Real.log (cylProb μ (I j ∪ A j) η / (cylProb μ (I j) η * cylProb μ (A j) η))| ≤ K) :
    ∀ᶠ n in atTop, ∀ a σ : Row (κ × cube n),
      Real.exp (-K') ≤ lik (allIn (cube n) I) (allIn (cube n) A) (boxN κ β (cube n)) a σ ∧
        lik (allIn (cube n) I) (allIn (cube n) A) (boxN κ β (cube n)) a σ ≤ Real.exp K' := by
  filter_upwards [eventually_all.2 fun j => lik_eventually hμ (I j) (A j) (hdis j) K (h j)] with n hn a σ
  refine lik_copies_bounds (w := fun _ => boxWeight β (cube n) 0) (boxN_eq β (cube n)) _ _ (K + 1) K' hK (fun j a σ => ?_) a σ
  rw [slice_allIn, slice_allIn]
  exact hn j a σ

end

end ReadingsAux
end IsingCompleteness
