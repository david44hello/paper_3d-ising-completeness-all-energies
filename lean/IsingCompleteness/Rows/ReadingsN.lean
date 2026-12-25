-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.Basic
public import IsingCompleteness.Rows.Rn.Final
public import IsingCompleteness.Rows.Rn.Height

/-!
# Finite readings for independent copies and for unions of boxes

Lemma 2.4 with the proof of Appendix A.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

/-- A geometry for the copies `ι`: in the copy `i` a finite union of closed boxes `box (lo i j) (hi i j)`, a compact set `Nn i` in its interior, a compact neighborhood `Cc i` of its boundary that is disjoint from `Nn i`. -/
structure Geometry (ι : Type) where
  n : ι → ℕ
  lo : ∀ i, Fin (n i) → Vec3
  hi : ∀ i, Fin (n i) → Vec3
  Nn : ι → Set Vec3
  Cc : ι → Set Vec3
  compactN : ∀ i, IsCompact (Nn i)
  inside : ∀ i, Nn i ⊆ interior (⋃ j, box (lo i j) (hi i j))
  compactC : ∀ i, IsCompact (Cc i)
  collar : ∀ i, Cc i ∈ nhdsSet (frontier (⋃ j, box (lo i j) (hi i j)))
  disjoint : ∀ i, Disjoint (Cc i) (Nn i)

/-- The union of the boxes in the copy `i`. -/
def Geometry.body {ι : Type} (G : Geometry ι) (i : ι) : Set Vec3 := ⋃ j, box (G.lo i j) (G.hi i j)

/-- The sites of all copies over a set in every copy. -/
def sitesN (S : ScalingSequence) {ι : Type} (k : ℕ) (A : ι → Set Vec3) : Set (ι × Site) := {z | z.2 ∈ sitesIn S k (A z.1)}

/-- Noisy readings of finitely many boxes, each in one copy: noisy readings with a copy `c l` for the box `l`. Boxes in the same copy are disjoint. -/
structure ReadingsN (ι : Type) where
  /-- number of boxes -/
  r : ℕ
  /-- number of values -/
  q : ℕ
  /-- the copy of the box -/
  c : Fin r → ι
  lo : Fin r → Vec3
  hi : Fin r → Vec3
  /-- the variances of the noise -/
  var : Fin r → NNReal
  /-- the value as a function of the readings -/
  bin : (Fin r → ℝ) → Fin q
  var_pos : ∀ l, 0 < var l
  disjoint : ∀ l l', l ≠ l' → c l = c l' → Disjoint (box (lo l) (hi l)) (box (lo l') (hi l'))
  measurable : Measurable bin

/-- The probability of the value `x` given the spins of all copies, if the box `l` is read in the copy `γ (c l)`. -/
noncomputable def ReadingsN.prob {ι κ : Type} (W : ReadingsN ι) (γ : ι → κ) (S : ScalingSequence) (k : ℕ) (x : Fin W.q) (σ : κ → Spins) : ℝ :=
  (Measure.pi fun l => ProbabilityTheory.gaussianReal (stepIntegral S k (W.lo l) (W.hi l) (σ (γ (W.c l)))) (W.var l)).real (W.bin ⁻¹' {x})

namespace ReadingsAux

theorem exists_le_all {X : Type} [Finite X] (f : X → ℝ) (hf : ∀ x, 0 < f x) : ∃ e : ℝ, 0 < e ∧ ∀ x, e ≤ f x := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨1, one_pos, fun x => h.elim x⟩
  · obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
    exact ⟨f x₀, hf x₀, hx₀⟩

theorem body_compact {ι : Type} (G : Geometry ι) (i : ι) : IsCompact (G.body i) := isCompact_iUnion fun _ => isCompact_Icc

theorem frontier_compact {K : Set Vec3} (hK : IsCompact K) : IsCompact (frontier K) :=
  hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset

/-- The height function of a geometry is large on the inner set and very negative outside of the body and of the collar. -/
theorem geometry_heights {κ : Type} (H : Geometry κ) (Z : κ → Set Vec3) (hZ : ∀ j, IsCompact (Z j)) (hHZ : ∀ j, frontier (H.body j) ⊆ Z j)
    (u : ℝ) (hu1 : u ≤ 1) (hC : ∀ j, Metric.cthickening (8 * u) (Z j) ⊆ H.Cc j) :
    (∀ j, ∀ x ∈ H.Nn j, 8 * u < signedDist (H.body j) (Z j) x) ∧
      ∀ j, ∀ x ∈ (H.body j ∪ H.Cc j)ᶜ, signedDist (H.body j) (Z j) x < -(8 * u) :=
  ⟨fun j _ hx => signedDist_deep (body_compact H j) (hHZ j) (hZ j) (interior_subset (H.inside j hx))
      fun h => Set.disjoint_left.1 (H.disjoint j) (hC j h) hx,
    fun j _ hx => signedDist_outside (hZ j) (by linarith) (fun h => hx (Or.inl h)) fun h => hx (Or.inr (hC j h))⟩

end ReadingsAux

section
variable {S : ScalingSequence} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Lemma 2.4, finite readings**, for two systems with the same collars at once: the independent copies `ι` with the geometry `G`, and the copies `κ` with a geometry `H`, where the collars of `G` are put into the copies `κ` by `β`. One family of readings serves both. -/
theorem lem_readingsN (hScr : ScreeningInputs S) (G : Geometry ι) (β : ι → κ) (H : Geometry κ) (hC : ∀ j, H.Cc j = ⋃ i ∈ {i | β i = j}, G.Cc i)
    (hd : ∀ i i', i ≠ i' → β i = β i' → Disjoint (G.Cc i) (G.Cc i')) (ε : ℝ) (hε : 0 < ε) :
    ∃ (W : ReadingsN ι) (k₀ : ℕ), (∀ l, box (W.lo l) (W.hi l) ⊆ G.Cc (W.c l)) ∧ ∀ k ≥ k₀,
      (∀ f g : (ι → Spins) → ℝ, Measurable[copyAlg (sitesN S k G.Nn)] f → Measurable[copyAlg (sitesN S k fun i => (G.body i ∪ G.Cc i)ᶜ)] g → Integrable f (S.lawN ι k) → Integrable g (S.lawN ι k) →
        |∫ σ, f σ * g σ ∂(S.lawN ι k) - ∑ x, (∫ σ, f σ * W.prob id S k x σ ∂(S.lawN ι k)) * (∫ σ, g σ * W.prob id S k x σ ∂(S.lawN ι k)) / ∫ σ, W.prob id S k x σ ∂(S.lawN ι k)| ≤
          ε * (∫ σ, |f σ| ∂(S.lawN ι k)) * ∫ σ, |g σ| ∂(S.lawN ι k)) ∧
      ∀ f g : (κ → Spins) → ℝ, Measurable[copyAlg (sitesN S k H.Nn)] f → Measurable[copyAlg (sitesN S k fun i => (H.body i ∪ H.Cc i)ᶜ)] g → Integrable f (S.lawN κ k) → Integrable g (S.lawN κ k) →
        |∫ σ, f σ * g σ ∂(S.lawN κ k) - ∑ x, (∫ σ, f σ * W.prob β S k x σ ∂(S.lawN κ k)) * (∫ σ, g σ * W.prob β S k x σ ∂(S.lawN κ k)) / ∫ σ, W.prob β S k x σ ∂(S.lawN κ k)| ≤
          ε * (∫ σ, |f σ| ∂(S.lawN κ k)) * ∫ σ, |g σ| ∂(S.lawN κ k) := by
  classical
  -- the boundaries of both systems, in the copies `ι`
  let F : ι → Set Vec3 := fun i => frontier (G.body i) ∪ (frontier (H.body (β i)) ∩ G.Cc i)
  have hF : ∀ i, IsCompact (F i) := fun i =>
    (ReadingsAux.frontier_compact (ReadingsAux.body_compact G i)).union
      ((ReadingsAux.frontier_compact (ReadingsAux.body_compact H (β i))).inter (G.compactC i))
  have hGi : ∀ i, frontier (G.body i) ⊆ interior (G.Cc i) := fun i => subset_interior_iff_mem_nhdsSet.2 (G.collar i)
  have hHj : ∀ j, frontier (H.body j) ⊆ interior (H.Cc j) := fun j => subset_interior_iff_mem_nhdsSet.2 (H.collar j)
  have hmemC : ∀ j x, x ∈ H.Cc j ↔ ∃ i, β i = j ∧ x ∈ G.Cc i := fun j x => by rw [hC]; simp
  have hFi : ∀ i, F i ⊆ interior (G.Cc i) := by
    rintro i x (hx | ⟨hx, hxi⟩)
    · exact hGi i hx
    · -- the other collars in the same copy are closed and do not contain the point
      have hcl : IsClosed (⋃ i' ∈ {i' | i' ≠ i ∧ β i' = β i}, G.Cc i') :=
        (Set.toFinite _).isClosed_biUnion fun i' _ => (G.compactC i').isClosed
      refine mem_interior.2 ⟨interior (H.Cc (β i)) ∩ (⋃ i' ∈ {i' | i' ≠ i ∧ β i' = β i}, G.Cc i')ᶜ, ?_,
        isOpen_interior.inter hcl.isOpen_compl, hHj _ hx, ?_⟩
      · rintro y ⟨hy, hy'⟩
        obtain ⟨i', hi', hyi⟩ := (hmemC _ _).1 (interior_subset hy)
        by_cases h : i' = i
        · rwa [h] at hyi
        · exact absurd (Set.mem_biUnion (show i' ∈ {i' | i' ≠ i ∧ β i' = β i} from ⟨h, hi'⟩) hyi) hy'
      · intro h
        obtain ⟨i', ⟨hne, hi'⟩, hxi'⟩ := Set.mem_iUnion₂.1 h
        exact Set.disjoint_left.1 (hd i' i hne hi') hxi' hxi
  have hpG : ∀ i, frontier (G.body i) ⊆ ReadingsAux.pushed F id i := fun i x hx => ReadingsAux.mem_pushed.2 ⟨i, rfl, Or.inl hx⟩
  have hpH : ∀ j, frontier (H.body j) ⊆ ReadingsAux.pushed F β j := by
    intro j x hx
    obtain ⟨i, hi, hxi⟩ := (hmemC j x).1 (interior_subset (hHj j hx))
    exact ReadingsAux.mem_pushed.2 ⟨i, hi, Or.inr ⟨by rwa [hi], hxi⟩⟩
  have hqG : ∀ i, ReadingsAux.pushed F id i ⊆ interior (G.Cc i) := by
    intro i x hx
    obtain ⟨i', hi', hxi⟩ := ReadingsAux.mem_pushed.1 hx
    have h : i' = i := hi'
    rw [← h]
    exact hFi i' hxi
  have hqH : ∀ j, ReadingsAux.pushed F β j ⊆ interior (H.Cc j) := by
    intro j x hx
    obtain ⟨i, hi, hxi⟩ := ReadingsAux.mem_pushed.1 hx
    exact interior_mono (fun y hy => (hmemC j y).2 ⟨i, hi, hy⟩) (hFi i hxi)
  have hcG := ReadingsAux.pushed_compact (γ := (id : ι → ι)) hF
  have hcH := ReadingsAux.pushed_compact (γ := β) hF
  -- the width of the neighborhoods
  choose ρ₁ hρ₁ hρ₁' using fun i => (hcG i).exists_cthickening_subset_open isOpen_interior (hqG i)
  choose ρ₂ hρ₂ hρ₂' using fun j => (hcH j).exists_cthickening_subset_open isOpen_interior (hqH j)
  obtain ⟨e₁, he₁, he₁'⟩ := ReadingsAux.exists_le_all ρ₁ hρ₁
  obtain ⟨e₂, he₂, he₂'⟩ := ReadingsAux.exists_le_all ρ₂ hρ₂
  let u : ℝ := min 1 (min e₁ e₂) / 8
  have hu : 0 < u := by positivity
  have hm0 : 0 < min 1 (min e₁ e₂) := by positivity
  have hu8 : 8 * u = min 1 (min e₁ e₂) := by simp only [u]; ring
  have hu1 : u ≤ 1 := by linarith [min_le_left 1 (min e₁ e₂)]
  have hue₁ : 8 * u ≤ e₁ := by rw [hu8]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hue₂ : 8 * u ≤ e₂ := by rw [hu8]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hCG : ∀ i, Metric.cthickening (8 * u) (ReadingsAux.pushed F id i) ⊆ G.Cc i := fun i =>
    (Metric.cthickening_mono (hue₁.trans (he₁' i)) _).trans ((hρ₁' i).trans interior_subset)
  have hCH : ∀ j, Metric.cthickening (8 * u) (ReadingsAux.pushed F β j) ⊆ H.Cc j := fun j =>
    (Metric.cthickening_mono (hue₂.trans (he₂' j)) _).trans ((hρ₂' j).trans interior_subset)
  have hCF : ∀ i, Metric.cthickening (4 * u) (F i) ⊆ G.Cc i := fun i =>
    ((Metric.cthickening_mono (by linarith) _).trans
      (Metric.cthickening_subset_of_subset _ fun x hx => ReadingsAux.mem_pushed.2 ⟨i, rfl, hx⟩)).trans (hCG i)
  -- the height functions of both systems
  obtain ⟨a₁, ha₁⟩ := ReadingsAux.heights_signedDist (γ := (id : ι → ι)) hF G.body (ReadingsAux.body_compact G) hpG G.Cc u hu hu1 hCF
    fun i i' h h' => absurd h' h
  obtain ⟨a₂, ha₂⟩ := ReadingsAux.heights_signedDist (γ := β) hF H.body (ReadingsAux.body_compact H) hpH G.Cc u hu hu1 hCF hd
  obtain ⟨hNG, hOG⟩ := ReadingsAux.geometry_heights G _ hcG hpG u hu1 hCG
  obtain ⟨hNH, hOH⟩ := ReadingsAux.geometry_heights H _ hcH hpH u hu1 hCH
  -- one reading for both
  obtain ⟨r, q, c, lo, hi, var, bin, hvar, hdis, hbin, hbox, k₀, hk₀⟩ :=
    ReadingsAux.readings_mainN hScr F u hu (max a₁ a₂) (max (Fintype.card ι) (Fintype.card κ)) ε hε
  refine ⟨⟨r, q, c, lo, hi, var, bin, hvar, hdis, hbin⟩, k₀, fun l => (hbox l).trans (hCF (c l)), fun k hk => ⟨?_, ?_⟩⟩
  · intro f g hf hg _ hgi
    exact hk₀ k hk ι (le_max_left _ _) id _ (ha₁ _ (le_max_left _ _)) G.Nn (fun i => (G.body i ∪ G.Cc i)ᶜ) hNG hOG f g hf hg hgi
  · intro f g hf hg _ hgi
    exact hk₀ k hk κ (le_max_right _ _) β _ (ha₂ _ (le_max_right _ _)) H.Nn (fun j => (H.body j ∪ H.Cc j)ᶜ) hNH hOH f g hf hg hgi

end

end IsingCompleteness
