-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoInt
public import IsingCompleteness.Calculus.StepsTwoTile

/-!
# Two cuttings: pairs of a coarse and a finer name

A finer name `q` lies over a coarse name `p` by the map `σ` if the clusters `i` of `q` lie in the factors and cells of the clusters `σ i` of `p`. The sum over the pieces in `tile_main` is a sum over `σ` and over the names `q` that lie over `p`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

/-! ### Restriction and extension of families -/

section maps
variable {S : ScalingSequence} (T : ScalingLimit S) {W W₁ : Type} {f : W₁ → W} (hf : Function.Injective f) (n : ℕ)

/-- The family along an injective map of the indices. -/
noncomputable def pullF : T.Fam (Idx.pts W n) →L[ℂ] T.Fam (Idx.pts W₁ n) :=
  famOp (E := fun _ : W => T.HH (Fin n)) (F := fun _ : W₁ => T.HH (Fin n)) (fun j => (lp.evalCLM ℂ (fun _ : W => T.HH (Fin n)) 2 (f j)).toLinearMap) 1 (fun v s => by
    classical
    have h := fam_sum_sq_le v (s.image f)
    rw [Finset.sum_image fun i _ j _ hij => hf hij] at h
    rw [one_mul]; exact h) zero_le_one

theorem pullF_norm (v : T.Fam (Idx.pts W n)) : ‖pullF T hf n v‖ ≤ ‖v‖ := by
  simpa using (pullF T hf n).le_of_opNorm_le (famOp_norm _ _ _ _) v

open Classical in
/-- The components of the extension by zero. -/
noncomputable def extL (f : W₁ → W) (n : ℕ) (w : W) : T.Fam (Idx.pts W₁ n) →ₗ[ℂ] T.HH (Fin n) :=
  if h : ∃ j, f j = w then (lp.evalCLM ℂ (fun _ : W₁ => T.HH (Fin n)) 2 h.choose).toLinearMap else 0

variable {T n} in
theorem extL_apply (y : T.Fam (Idx.pts W₁ n)) (j : W₁) (hf : Function.Injective f) : extL T f n (f j) y = y j := by
  have h : ∃ i, f i = f j := ⟨j, rfl⟩
  have h1 : extL T f n (f j) = (lp.evalCLM ℂ (fun _ : W₁ => T.HH (Fin n)) 2 h.choose).toLinearMap := by unfold extL; exact dite_eq_left h
  rw [h1]
  change y h.choose = y j
  rw [hf h.choose_spec]

variable {T n} in
theorem extL_zero (y : T.Fam (Idx.pts W₁ n)) {w : W} (h : ∀ j, f j ≠ w) : extL T f n w y = 0 := by
  have h' : ¬ ∃ j, f j = w := fun ⟨j, hj⟩ => h j hj
  have h1 : extL T f n w = 0 := by unfold extL; exact dite_eq_right h'
  rw [h1]; rfl

theorem extL_bound (hf : Function.Injective f) (y : lp (fun _ : W₁ => T.HH (Fin n)) 2) (s : Finset W) : ∑ w ∈ s, ‖extL T f n w y‖ ^ 2 ≤ (1 * ‖y‖) ^ 2 := by
  classical
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (fam_sum_sq_le y (s.preimage f hf.injOn))
  rw [← Finset.sum_filter_add_sum_filter_not s fun w => ∃ j, f j = w, Finset.sum_eq_zero (s := s.filter fun w => ¬ ∃ j, f j = w) fun w hw => by
    rw [extL_zero y fun j hj => (Finset.mem_filter.1 hw).2 ⟨j, hj⟩]; simp, add_zero]
  symm
  refine Finset.sum_bij (fun j _ => f j) (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hj, j, rfl⟩) (fun i _ j _ h => hf h) (fun w hw => ?_) fun j _ => by rw [extL_apply y j hf]
  obtain ⟨h1, j, rfl⟩ := Finset.mem_filter.1 hw
  exact ⟨j, Finset.mem_preimage.2 h1, rfl⟩

/-- The extension by zero. -/
noncomputable def extF : T.Fam (Idx.pts W₁ n) →L[ℂ] T.Fam (Idx.pts W n) :=
  famOp (E := fun _ : W₁ => T.HH (Fin n)) (F := fun _ : W => T.HH (Fin n)) (extL T f n) 1 (extL_bound T n hf) zero_le_one

theorem extF_apply (y : T.Fam (Idx.pts W₁ n)) (w : W) : (extF T hf n y) w = extL T f n w y := rfl

theorem extF_norm (y : T.Fam (Idx.pts W₁ n)) : ‖extF T hf n y‖ ≤ ‖y‖ := by
  simpa using (extF T hf n).le_of_opNorm_le (famOp_norm _ _ _ _) y

variable {T n} in
/-- States along an injective map. -/
theorem state_pull {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {c L Y q : ℝ} {B : Reg (Idx.pts W n)} {v : T.Fam (Idx.pts W n)} (h : IsState Em c L Y q B v) : IsState Em c L Y q (I := Idx.pts W₁ n) (fun j => B (f j)) (pullF T hf n v) := by
  classical
  have hsum : ∀ s : Finset W₁, ∑ j ∈ s, tw_tl Em (ι := Fin n) (B (f j)) (v (f j)) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := fun s => by
    have h1 := tw_state_tail Em h (s.image f)
    have h2 : ∑ w ∈ s.image f, tw_tl Em (ι := Fin n) (B w) (v w) ^ 2 = ∑ j ∈ s, tw_tl Em (ι := Fin n) (B (f j)) (v (f j)) ^ 2 := Finset.sum_image fun i _ j _ hij => hf hij
    exact h2.symm.trans_le h1
  have hs : Summable fun j => tw_tl Em (ι := Fin n) (B (f j)) (v (f j)) ^ 2 := summable_of_sum_le (fun j => sq_nonneg _) hsum
  obtain ⟨u, hu, hvu⟩ := h.energy
  refine ⟨fun j => h.occupied (f j), ⟨pullF T hf n u, fun j => hu (f j), ?_⟩, (pullF_norm T hf n v).trans h.norm, hs, hs.tsum_le_of_sum_le hsum⟩
  rw [← map_sub]
  exact (pullF_norm T hf n _).trans hvu

end maps

/-! ### Names over names -/

section names
variable {𝒯 𝒯₁ : Cutting} (θ : 𝒯₁.Z → 𝒯.Z) {ι κ : Type} {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ : Finset (ι × 𝒯₁.Z)} {n n' : ℕ}

/-- The finer name `q` lies over `p` by the map `σ`. -/
def Over (σ : Fin n' → Fin n) (p : Names 𝒯 (ι := ι) 𝒩 n) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') : Prop := ∀ i, p.1 (σ i) = (q.fac i, θ (ids q i))

variable {θ}

theorem Over.fac {σ : Fin n' → Fin n} {p : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯₁ (ι := ι) 𝒩₁ n'} (h : Over θ σ p q) : p.fac ∘ σ = q.fac := funext fun i => congrArg Prod.fst (h i)

theorem Over.ids {σ : Fin n' → Fin n} {p : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯₁ (ι := ι) 𝒩₁ n'} (h : Over θ σ p q) (i : Fin n') : Steps.ids p (σ i) = θ (Steps.ids q i) := congrArg Prod.snd (h i)

/-- The coarse name is determined by the finer one. -/
theorem Over.unique {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) {p p' : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯₁ (ι := ι) 𝒩₁ n'} (h : Over θ σ p q) (h' : Over θ σ p' q) : p = p' :=
  Subtype.ext (funext fun j => by obtain ⟨i, rfl⟩ := hσ j; rw [h i, h' i])

/-- The name of the pieces with the factors `Fin n`. -/
def Over.piece {σ : Fin n' → Fin n} {p : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯₁ (ι := ι) 𝒩₁ n'} (h : Over θ σ p q) : Names 𝒯₁ (subL θ 𝒩₁ p) n' :=
  ⟨fun i => (σ i, Steps.ids q i), fun i j hij => by
    have hij' : (σ i, Steps.ids q i) = (σ j, Steps.ids q j) := hij
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hij'
    simp only at h1 h2
    refine q.2.1 (Prod.ext ?_ h2)
    have h3 := h i
    rw [h1, h j] at h3
    exact (congrArg Prod.fst h3).symm, fun i => mem_subL.2 ⟨by
    have h1 : (p.fac (σ i), Steps.ids q i) = q.1 i := Prod.ext (congrFun h.fac i) rfl
    simp only [h1]
    exact q.2.2 i, (h.ids i).symm⟩⟩

open Classical in
/-- The sum over the pieces, as a sum over the finer names. -/
theorem sum_pieces {X : Type} [AddCommMonoid X] (p : Names 𝒯 (ι := ι) 𝒩 n) (G : (Fin n' → Fin n) → Names 𝒯₁ (ι := ι) 𝒩₁ n' → X) :
    ∑ s : Names 𝒯₁ (subL θ 𝒩₁ p) n', (if Function.Surjective s.fac then G s.fac (pcomp p s) else 0) = ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ∑ q : Names 𝒯₁ (ι := ι) 𝒩₁ n', if Over θ σ.1 p q then G σ.1 q else 0 := by
  refine Eq.trans ?_ (Finset.sum_product' Finset.univ Finset.univ (fun (σ : {σ : Fin n' → Fin n // Function.Surjective σ}) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') => if Over θ σ.1 p q then G σ.1 q else 0))
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun s hs => (⟨s.fac, (Finset.mem_filter.1 hs).2⟩, pcomp p s)) (fun x hx => (Finset.mem_filter.1 hx).2.piece) (fun s hs => ?_) (fun x hx => ?_) (fun s hs => ?_) (fun x hx => ?_) fun s hs => rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun i => ?_⟩
    exact Prod.ext rfl (mem_subL.1 (s.2.2 i)).2.symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.1.2⟩
  · exact Subtype.ext rfl
  · have h := (Finset.mem_filter.1 hx).2
    refine Prod.ext (Subtype.ext rfl) (names_ext ?_ rfl)
    exact h.fac

/-- The finer target name over a coarse target name with the same cells. -/
theorem target_over {𝒩' : Finset (κ × 𝒯.Z)} {𝒩₁' : Finset (κ × 𝒯₁.Z)} (hsub : ∀ t d, (t, θ d) ∈ 𝒩' → (∃ i, (i, d) ∈ 𝒩₁) → (t, d) ∈ 𝒩₁') {σ : Fin n' → Fin n} {p : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯₁ (ι := ι) 𝒩₁ n'} (h : Over θ σ p q)
    (p' : Names 𝒯 (ι := κ) 𝒩' n) (hp : ids p = ids p') : ∃ q' : Names 𝒯₁ (ι := κ) 𝒩₁' n', Over θ σ p' q' ∧ ids q = ids q' ∧ q'.fac = p'.fac ∘ σ := by
  have h1 : ∀ i, ids p' (σ i) = θ (ids q i) := fun i => by rw [← hp]; exact h.ids i
  refine ⟨⟨fun i => (p'.fac (σ i), ids q i), fun i j hij => ?_, fun i => hsub _ _ ?_ ⟨q.fac i, q.2.2 i⟩⟩, fun i => Prod.ext rfl (h1 i), rfl, rfl⟩
  · have hij' : (p'.fac (σ i), ids q i) = (p'.fac (σ j), ids q j) := hij
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hij'
    simp only at h2 h3
    have h4 : σ i = σ j := p'.2.1 (Prod.ext h2 (by change ids p' (σ i) = ids p' (σ j); rw [h1, h1, h3]))
    refine q.2.1 (Prod.ext ?_ h3)
    have h5 := h i
    rw [h4, h j] at h5
    exact (congrArg Prod.fst h5).symm
  · have h2 : (p'.fac (σ i), θ (ids q i)) = p'.1 (σ i) := Prod.ext rfl (h1 i).symm
    rw [h2]; exact p'.2.2 _

open Classical in
/-- For given pieces of the source there is one name of the pieces of the target. -/
theorem sum_target_over {X : Type} [AddCommMonoid X] {𝒩' : Finset (κ × 𝒯.Z)} {𝒩₁' : Finset (κ × 𝒯₁.Z)} (hsub : ∀ t d, (t, θ d) ∈ 𝒩' → (∃ i, (i, d) ∈ 𝒩₁) → (t, d) ∈ 𝒩₁') {σ : Fin n' → Fin n} {p : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯₁ (ι := ι) 𝒩₁ n'} (h : Over θ σ p q)
    (p' : Names 𝒯 (ι := κ) 𝒩' n) (hp : ids p = ids p') (G : (Fin n' → κ) → X) :
    ∑ q' : Names 𝒯₁ (ι := κ) 𝒩₁' n', (if Over θ σ p' q' ∧ ids q = ids q' then G q'.fac else 0) = G (p'.fac ∘ σ) := by
  obtain ⟨q₀, h1, h2, h3⟩ := target_over hsub h p' hp
  rw [Fintype.sum_eq_single q₀ fun q' hq' => ite_eq_right fun hc => hq' (names_ext (by rw [h3, hc.1.fac]) (hc.2.symm.trans h2)), ite_eq_left ⟨h1, h2⟩, h3]

end names

end Steps
end IsingCompleteness
