-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersNum

/-!
# Clusters on the infinite row

Section 3 of the paper, for independent copies of the row: locality, an empty collar, products and independent dynamics.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **Lemma 3.1, locality.** -/
theorem lem_ql (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀,
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)), d₀ ≤ s → Covered p A →
      (∀ t : ι → ℕ, ‖(1 - S.EB k (nbhd s A)).comp ((S.heatN k t).comp (S.EB k A))‖ ≤ C * p * Real.exp (-(ν * s))) ∧
      ∀ X : Set (ι × Plane), ‖(1 - S.EB k (nbhd s A)).comp ((S.EB k X).comp (S.EB k A))‖ ≤ C * p * Real.exp (-(ν * s)) :=
  Clus.lem_ql' T hIn ν hν hνm

/-- **Lemma 3.1 for functions of the energy.** -/
theorem lem_ql_fun (hIn : LatticeInputs T) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ (C c d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ k ≥ k₀,
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s Λ : ℝ) (F : ℝ → ℝ) (A : Set (ι × Plane)), d₀ ≤ s → 1 ≤ Λ → F ∈ Gevrey Λ a b → Covered p A →
      ‖(1 - S.EB k (nbhd s A)).comp ((funOf F (S.step1 ι k)).comp (S.EB k A))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) :=
  Clus.lem_ql_fun' T hIn a b ha hab

/-- **Proposition 3.3, an empty collar.** The rows of at most `n₁` copies; `B` is a ball in every copy. -/
theorem prop_collars (hIn : LatticeInputs T) (γ y : ℝ) (n₀ n₁ q : ℕ) (N : ℝ) (hγ : 0 < γ) (hγm : γ < T.m) (hy : 0 < y) (hn : y < (n₀ + 1) * γ)
    (hq : 2 * n₀ < q) : ∃ (C ρ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ k ≥ k₀, ∀ (ι : Type) [Fintype ι] (ρ r : ℝ) (Cs : Fin q → Set (ι × Plane)) (w : ι → Plane)
      (f : S.L2 ι k), Fintype.card ι ≤ n₁ → ρ₀ ≤ ρ → r ≤ Real.exp (ρ ^ (1 / 4 : ℝ)) →
      (∀ z : ι × Plane, {j : Fin q | ∃ x ∈ Cs j, x.1 = z.1 ∧ dist x.2 z.2 ≤ Real.sqrt ρ}.ncard ≤ 2) →
      ⟪S.oneN ι k, f⟫_ℂ = 0 → S.EB k Set.univ f = f → EnergiesIn (S.step1 ι k) (Set.Iic y) f →
      ‖(List.ofFn fun j => 1 - S.EB k (Cs j)ᶜ).prod f‖ ≤
        C * ‖f - S.EB k {x | dist x.2 (w x.1) ≤ r} f‖ + Real.exp (-(N * ρ ^ (1 / 4 : ℝ))) * ‖f‖ := by
  obtain ⟨C, ρ₀, k₀, hC, h⟩ := Clus.prop_collars' T hIn γ y n₀ n₁ q N hγ hγm hy hn hq
  exact ⟨C, ρ₀, k₀, hC, fun k hk ι _ ρ r Cs w f h1 h2 h3 h4 _ _ h5 => h k hk ι ρ r Cs w f h1 h2 h3 h4 h5⟩

/-- **Proposition 3.4, products.** `β` puts the pieces `B_i` of the region `B` into the copies `κ`; pieces in the same copy have distance at least `D`. The constants do not
depend on the numbers of copies. -/
theorem prop_products (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀,
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Covered p B → SeparatedBy β D B →
      C * p * Real.exp (-(ν * (D / 3))) ≤ 1 / 2 →
      S.IsReading k β B (S.readN k β B) ∧ ‖S.readN k β B‖ ≤ 2 ∧
      (∀ f g : S.L2 ι k, ‖⟪S.readN k β B f, S.readN k β B g⟫_ℂ - ⟪S.EB k B f, S.EB k B g⟫_ℂ‖ ≤ C * p * Real.exp (-(ν * (D / 3))) * ‖f‖ * ‖g‖) ∧
      (∀ (t : κ → ℕ) (f : S.L2 ι k), ‖S.heatN k t (S.readN k β B f) - S.readN k β (nbhd (D / 3) B) (S.heatN k (t ∘ β) (S.EB k B f))‖ ≤
        C * p * Real.exp (-(ν * (D / 3))) * ‖f‖) ∧
      ∀ (X : Set (κ × Plane)) (f : S.L2 ι k), ‖S.EB k X (S.readN k β B f) - S.readN k β (nbhd (D / 3) B) (S.EB k (liftReg β X) (S.EB k B f))‖ ≤
        C * p * Real.exp (-(ν * (D / 3))) * ‖f‖ := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := Clus.prop_products' T hIn ν hν hνm
  refine ⟨C, d₀, k₀, hC, hd₀, fun k hk ι κ _ _ β p D B hD hB hs hp => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h k hk ι κ β p D B hD hB hs hp
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Proposition 3.4 (iii), functions of the total energy.** -/
theorem prop_products_fun (hIn : LatticeInputs T) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ (C c d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ k ≥ k₀,
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D Λ : ℝ) (F : ℝ → ℝ) (B : Set (ι × Plane)), d₀ ≤ D → 1 ≤ Λ → F ∈ Gevrey Λ a b →
      Covered p B → SeparatedBy β D B → C * p * Real.exp (-(c * D)) ≤ 1 → Function.Surjective β → ∀ f : S.L2 ι k,
        ‖funOf F (S.step1 κ k) (S.readN k β B f) - S.readN k β (nbhd (D / 3) B) (funOf F (S.step1 ι k) (S.EB k B f))‖ ≤
          C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (D / Λ))) * ‖f‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := Clus.prop_products_fun' T hIn a b ha hab
  exact ⟨C, c, d₀, k₀, hC, hc, fun k hk ι κ _ _ β p D Λ F B h1 h2 h3 h4 h5 h6 _ => h k hk ι κ β p D Λ F B h1 h2 h3 h4 h5 h6⟩

/-- Readings can be composed. -/
theorem read_comp (S : ScalingSequence) (k : ℕ) {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (β : ι → κ) (β' : κ → κ') (B : Set (ι × Plane)) (B' : Set (κ × Plane))
    (hB : B ⊆ liftReg β B') (h : S.IsReading k β B (S.readN k β B)) (h' : S.IsReading k β' B' (S.readN k β' B')) :
    S.IsReading k (β' ∘ β) B (S.readN k (β' ∘ β) B) ∧ (S.readN k β' B').comp (S.readN k β B) = S.readN k (β' ∘ β) B :=
  Clus.read_comp' S k β β' B B' hB h h'

end

end IsingCompleteness
