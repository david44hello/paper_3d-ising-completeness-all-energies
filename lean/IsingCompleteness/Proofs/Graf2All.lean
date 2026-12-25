-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Graf2Sym
public import IsingCompleteness.Proofs.Graf2Loc

/-!
# Tools for `Graf2`: the bounds for one type of points hold for all types of points

At most `Y / m` points are admissible, and a type with `n` points may be replaced by `Fin n`.
-/

@[expose] public section
namespace IsingCompleteness.Graf.G2
open scoped BigOperators InnerProductSpace
open MeasureTheory Finset

lemma weight_all (T : Noise) {m Y σ : ℝ} (hm : 0 < m) (hσ : 0 < σ) (N : ℕ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (E : ι → ℝ) (x : ι → V2) (a : Part ι), 0 < ε → Admissible m Y E →
      ‖iteratedFDeriv ℝ N (fun z : (ι → ℝ) × (ι → V2) => weight T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) a) (E, 0)‖ ≤ C := by
  obtain ⟨D, hD⟩ := uni ⌊Y / m⌋₊ (Q := fun n D => ∀ (a : Part (Fin n)) (ε : ℝ) (E : Fin n → ℝ) (x : Fin n → V2), 0 < ε →
      Admissible m Y E → ‖iteratedFDeriv ℝ N (fun z : (Fin n → ℝ) × (Fin n → V2) =>
        weight T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) a) (E, 0)‖ ≤ D)
    (fun n D D' h H a ε E x hε hE => (H a ε E x hε hE).trans h)
    (fun n => unf (Q := fun (a : Part (Fin n)) D => ∀ (ε : ℝ) (E : Fin n → ℝ) (x : Fin n → V2), 0 < ε →
      Admissible m Y E → ‖iteratedFDeriv ℝ N (fun z : (Fin n → ℝ) × (Fin n → V2) =>
        weight T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) a) (E, 0)‖ ≤ D)
      (fun a D D' h H ε E x hε hE => (H ε E x hε hE).trans h) fun a => weight_one T hm Y hσ N a)
  refine ⟨D, fun ι _ _ ε E x a hε hE => ?_⟩
  obtain ⟨π⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  have e : (fun z : (ι → ℝ) × (ι → V2) => weight T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) a) =
      (fun z : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card ι) → V2) =>
        weight T ε σ z.1 (fun c => z.1 c • ((x ∘ π.symm) c + ε • z.2 c)) (trE π a)) ∘ liso π := by
    funext z
    rw [Function.comp_apply, liso_apply, weight_tr]
    congr 1 <;> funext c <;> simp
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hD _ (card_adm hm hE) (trE π a) ε (E ∘ π.symm) (x ∘ π.symm) hε (admissible_tr π hE)

lemma R_all (T : Noise) {m Y σ : ℝ} (hm : 0 < m) (hσ : 0 < σ) (N : ℕ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (E : ι → ℝ) (x : ι → V2), 0 < ε → Admissible m Y E →
      ‖iteratedFDeriv ℝ N (fun z : (ι → ℝ) × (ι → V2) => (ε ^ 2)⁻¹ * (R T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) -
        ∑ c, z.1 c * ‖x c + ε • z.2 c‖ ^ 2)) (E, 0)‖ ≤ C := by
  obtain ⟨D, hD⟩ := uni ⌊Y / m⌋₊ (Q := fun n D => ∀ (ε : ℝ) (E : Fin n → ℝ) (x : Fin n → V2), 0 < ε →
      Admissible m Y E → ‖iteratedFDeriv ℝ N (fun z : (Fin n → ℝ) × (Fin n → V2) =>
        (ε ^ 2)⁻¹ * (R T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) - ∑ c, z.1 c * ‖x c + ε • z.2 c‖ ^ 2)) (E, 0)‖ ≤ D)
    (fun n D D' h H ε E x hε hE => (H ε E x hε hE).trans h) (fun n => R_one T hm Y hσ N)
  refine ⟨D, fun ι _ _ ε E x hε hE => ?_⟩
  obtain ⟨π⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  have e : (fun z : (ι → ℝ) × (ι → V2) => (ε ^ 2)⁻¹ * (R T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) -
        ∑ c, z.1 c * ‖x c + ε • z.2 c‖ ^ 2)) =
      (fun z : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card ι) → V2) =>
        (ε ^ 2)⁻¹ * (R T ε σ z.1 (fun c => z.1 c • ((x ∘ π.symm) c + ε • z.2 c)) -
          ∑ c, z.1 c * ‖(x ∘ π.symm) c + ε • z.2 c‖ ^ 2)) ∘ liso π := by
    funext z
    rw [Function.comp_apply, liso_apply, R_tr T π]
    have h1 : ∑ c, (z.1 ∘ π.symm) c * ‖(x ∘ π.symm) c + ε • (z.2 ∘ π.symm) c‖ ^ 2 = ∑ c, z.1 c * ‖x c + ε • z.2 c‖ ^ 2 :=
      π.symm.sum_comp fun c => z.1 c * ‖x c + ε • z.2 c‖ ^ 2
    have h2 : (z.1 ∘ π.symm) ∘ π = z.1 := by funext c; simp
    have h3 : (fun c => (z.1 ∘ π.symm) c • ((x ∘ π.symm) c + ε • (z.2 ∘ π.symm) c)) ∘ π =
        fun c => z.1 c • (x c + ε • z.2 c) := by funext c; simp
    dsimp only
    rw [h1, h2, h3]
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hD _ (card_adm hm hE) ε (E ∘ π.symm) (x ∘ π.symm) hε (admissible_tr π hE)

lemma loc_all (T : Noise) {m Y ε σ K : ℝ} (hm : 0 < m) (hε : 0 < ε) (hσ : 0 < σ) (j : ℕ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (k η : ι → V2), Admissible m Y E → (∀ c, ‖k c‖ ≤ K) →
      |iteratedDeriv j (fun s : ℝ => R T ε σ E (k + s • η)) 0| ≤ C * Real.sqrt (etaSq ε σ E k η) ^ j ∧
      ∀ a : Part ι, |iteratedDeriv j (fun s : ℝ => weight T ε σ E (k + s • η) a) 0| ≤ C * Real.sqrt (etaSq ε σ E k η) ^ j := by
  have mono : ∀ {D D' t x : ℝ}, D ≤ D' → 0 ≤ t → x ≤ D * t ^ j → x ≤ D' * t ^ j := fun h1 h2 h3 =>
    h3.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg h2 j))
  obtain ⟨D, hD⟩ := uni ⌊Y / m⌋₊ (Q := fun n D => ∀ (E : Fin n → ℝ) (k η : Fin n → V2), Admissible m Y E → (∀ c, ‖k c‖ ≤ K) →
      |iteratedDeriv j (fun s : ℝ => R T ε σ E (k + s • η)) 0| ≤ D * Real.sqrt (etaSq ε σ E k η) ^ j ∧
      ∀ a : Part (Fin n), |iteratedDeriv j (fun s : ℝ => weight T ε σ E (k + s • η) a) 0| ≤ D * Real.sqrt (etaSq ε σ E k η) ^ j)
    (fun n D D' h H E k η hE hk => ⟨mono h (Real.sqrt_nonneg _) (H E k η hE hk).1,
      fun a => mono h (Real.sqrt_nonneg _) ((H E k η hE hk).2 a)⟩) (fun n => loc_one T hm Y hε hσ K j)
  refine ⟨D, fun ι _ _ E k η hE hk => ?_⟩
  obtain ⟨π⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  have back : ∀ {X : Type} (f : ι → X), (f ∘ π.symm) ∘ π = f := fun f => by funext c; simp
  have h0 := etaSq_tr π ε σ (E ∘ π.symm) (k ∘ π.symm) (η ∘ π.symm)
  rw [back, back, back] at h0
  have h1 : ∀ s : ℝ, (k ∘ π.symm + s • (η ∘ π.symm)) ∘ π = k + s • η := fun s => by funext c; simp
  obtain ⟨h2, h3⟩ := hD _ (card_adm hm hE) (E ∘ π.symm) (k ∘ π.symm) (η ∘ π.symm) (admissible_tr π hE) fun c => hk _
  rw [h0] at h2 h3
  constructor
  · simpa only [R_tr T π, back, h1] using h2
  · intro a
    simpa only [weight_tr T π, back, h1] using h3 (trE π a)
end IsingCompleteness.Graf.G2
