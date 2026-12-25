-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.LemPins
public import IsingCompleteness.Proofs.LocaltraceSymm
public import IsingCompleteness.Proofs.Readings.Core
public import IsingCompleteness.Proofs.Readings.Extend

/-!
# The Markov property of the rows

The row at time zero separates the future from the past. The finite-volume Gibbs property holds for finite separating sets; the row is infinite, and the spins
of a far shell are removed with the bound for pinned spins.
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators
open MeasureTheory Filter PinsAux ReadingsAux

/-- The past with the row at time zero. -/
def past : Set Site := {x | x.2.2 ≤ 0}

/-- The row at time zero. -/
def now : Set Site := {x | x.2.2 = 0}

theorem now_subset_past : now ⊆ past := fun _ hx => le_of_eq hx

/-- `F` depends on the spins of the finite set `A`. -/
def LocalOn {E : Type*} (A : Finset Site) (F : Spins → E) : Prop := ∀ σ τ, AgreeOn A σ τ → F σ = F τ

section gibbs
variable {β : ℝ} {μ : Measure Spins}

/-- The mean of a pattern on a cube. -/
theorem meanW_pat (n : ℕ) (A : Finset Site) (η : Spins) :
    meanW (isingWeight (bondJ β (cube n)) 0) (fun σ => if AgreeOn (cubeSet n A) (fun x => η x.1) σ then 1 else 0) = cubeProb β n A η := by
  unfold meanW cubeProb margW
  simp only [cubeWeight_eq_box, boxWeight_eq, mul_ite, mul_one, mul_zero]

theorem agree_cubeSet_union (n : ℕ) (A B : Finset Site) (η : cube n → Bool) (σ : cube n → Bool) :
    AgreeOn (cubeSet n (A ∪ B)) η σ ↔ AgreeOn (cubeSet n A) η σ ∧ AgreeOn (cubeSet n B) η σ := by
  rw [cubeSet_union]
  constructor
  · exact fun h => ⟨fun x hx => h x (Finset.mem_union_left _ hx), fun x hx => h x (Finset.mem_union_right _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases Finset.mem_union.1 hx with h | h
    exacts [h1 x h, h2 x h]

/-- Separated sets are independent given the separating set, in a cube. -/
theorem cube_sep (n : ℕ) (C : Site → Prop) (U W P : Finset Site) (hU : ∀ x ∈ U, C x) (hW : ∀ x ∈ W, ¬ C x)
    (hsep : ∀ x y, C x → ¬ C y → x ∉ P → y ∉ P → ¬ Adj x y) (η : Spins) :
    cubeProb β n (U ∪ W ∪ P) η * cubeProb β n P η = cubeProb β n (U ∪ P) η * cubeProb β n (W ∪ P) η := by
  classical
  set J := bondJ β (cube n) with hJ
  set ηn : cube n → Bool := fun x => η x.1 with hηn
  let ind : Finset Site → (cube n → Bool) → ℝ := fun A σ => if AgreeOn (cubeSet n A) ηn σ then 1 else 0
  have hm : ∀ A, meanW (isingWeight J 0) (ind A) = cubeProb β n A η := fun A => meanW_pat n A η
  have hpos : ∀ σ, 0 < isingWeight J 0 σ := fun σ => Real.exp_pos _
  have hZ : (∑ σ, isingWeight J 0 σ) ≠ 0 := (Finset.sum_pos (fun σ _ => hpos σ) ⟨ηn, Finset.mem_univ _⟩).ne'
  have key := markov J 0 (cubeSet n P) (fun x : cube n => C x.1) (fun x y hx hy h1 h2 => by
    have hx' : x.1 ∉ P := fun h => hx (mem_cubeSet.2 h)
    have hy' : y.1 ∉ P := fun h => hy (mem_cubeSet.2 h)
    have h3 := hsep x.1 y.1 h1 h2 hx' hy'
    have h4 : ¬ Adj y.1 x.1 := fun h => h3 (adj_comm.1 h)
    simp only [hJ, bondJ, h3, h4, ite_false, and_self]) (ind (U ∪ P)) (ind (W ∪ P)) (fun σ τ h => by
      have : AgreeOn (cubeSet n (U ∪ P)) ηn σ ↔ AgreeOn (cubeSet n (U ∪ P)) ηn τ := by
        have h' : ∀ x ∈ cubeSet n (U ∪ P), σ x = τ x := fun x hx => h x (by
          rcases Finset.mem_union.1 (mem_cubeSet.1 hx) with h | h
          exacts [Or.inl (hU _ h), Or.inr (mem_cubeSet.2 h)])
        exact ⟨fun g x hx => (g x hx).trans (h' x hx), fun g x hx => (g x hx).trans (h' x hx).symm⟩
      simp only [ind, this]) (fun σ τ h => by
      have : AgreeOn (cubeSet n (W ∪ P)) ηn σ ↔ AgreeOn (cubeSet n (W ∪ P)) ηn τ := by
        have h' : ∀ x ∈ cubeSet n (W ∪ P), σ x = τ x := fun x hx => h x (by
          rcases Finset.mem_union.1 (mem_cubeSet.1 hx) with h | h
          exacts [Or.inl (hW _ h), Or.inr (mem_cubeSet.2 h)])
        exact ⟨fun g x hx => (g x hx).trans (h' x hx), fun g x hx => (g x hx).trans (h' x hx).symm⟩
      simp only [ind, this])
  have e1 : (fun σ => ind (U ∪ P) σ * ind (W ∪ P) σ) = ind (U ∪ W ∪ P) := by
    funext σ
    have h1 := agree_cubeSet_union n U P ηn σ
    have h2 := agree_cubeSet_union n W P ηn σ
    have h3 := agree_cubeSet_union n (U ∪ W) P ηn σ
    have h4 := agree_cubeSet_union n U W ηn σ
    by_cases a : AgreeOn (cubeSet n U) ηn σ <;> by_cases b : AgreeOn (cubeSet n W) ηn σ <;> by_cases c : AgreeOn (cubeSet n P) ηn σ <;>
      simp only [ind, h1, h2, h3, h4, a, b, c] <;> norm_num
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = cmean (cubeSet n P) (isingWeight J 0) (ind (U ∪ P)) ηn := ⟨_, rfl⟩
  have e2 : (fun σ => cmean (cubeSet n P) (isingWeight J 0) (ind (U ∪ P)) σ * ind (W ∪ P) σ) = fun σ => c * ind (W ∪ P) σ := by
    funext σ
    by_cases a : AgreeOn (cubeSet n (W ∪ P)) ηn σ
    · rw [hc, cmean_congr _ _ _ (((agree_cubeSet_union n W P ηn σ).1 a).2 : AgreeOn (cubeSet n P) ηn σ)]
    · simp [ind, a]
  have e3 : ∀ A, meanW (isingWeight J 0) (fun σ => c * ind A σ) = c * cubeProb β n A η := fun A => by
    have h1 : ∑ σ, isingWeight J 0 σ * (c * ind A σ) = c * ∑ σ, isingWeight J 0 σ * ind A σ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _
    rw [← hm A, meanW, meanW, h1, mul_div_assoc]
  rw [e1, hm, e2, e3] at key
  -- the constant
  have e4 : c * cubeProb β n P η = cubeProb β n (U ∪ P) η := by
    rw [← hm P, ← hm (U ∪ P), hc]
    have hpin : ∀ σ, pinW (cubeSet n P) ηn (isingWeight J 0) σ = isingWeight J 0 σ * ind P σ := fun σ => by
      unfold pinW
      by_cases a : AgreeOn (cubeSet n P) ηn σ <;> simp [ind, a]
    have h1 : ∀ σ, ind P σ * ind (U ∪ P) σ = ind (U ∪ P) σ := fun σ => by
      have h1 := agree_cubeSet_union n U P ηn σ
      by_cases a : AgreeOn (cubeSet n U) ηn σ <;> by_cases c : AgreeOn (cubeSet n P) ηn σ <;> simp [ind, h1, a, c]
    have h2 : (∑ σ, isingWeight J 0 σ * ind P σ) ≠ 0 := by
      refine (Finset.sum_pos' (fun σ _ => mul_nonneg (hpos σ).le ?_) ⟨ηn, Finset.mem_univ _, ?_⟩).ne'
      · simp only [ind]; split_ifs <;> norm_num
      · have : AgreeOn (cubeSet n P) ηn ηn := fun _ _ => rfl
        simp only [ind, this, ite_true, mul_one]; exact hpos _
    unfold cmean meanW
    simp only [hpin, mul_assoc, h1]
    field_simp
  rw [key, mul_right_comm, e4]

/-- Separated sets are independent given the separating set, in the bulk. -/
theorem cyl_sep (hμ : IsBulkLaw β μ) (C : Site → Prop) (U W P : Finset Site) (hU : ∀ x ∈ U, C x) (hW : ∀ x ∈ W, ¬ C x)
    (hsep : ∀ x y, C x → ¬ C y → x ∉ P → y ∉ P → ¬ Adj x y) (η : Spins) :
    cylProb μ (U ∪ W ∪ P) η * cylProb μ P η = cylProb μ (U ∪ P) η * cylProb μ (W ∪ P) η := by
  refine tendsto_nhds_unique ((cubeProb_tendsto hμ _ η).mul (cubeProb_tendsto hμ _ η)) ?_
  refine ((cubeProb_tendsto hμ _ η).mul (cubeProb_tendsto hμ _ η)).congr fun n => ?_
  exact (cube_sep n C U W P hU hW hsep η).symm

end gibbs

section patterns
variable (μ : Measure Spins) [IsProbabilityMeasure μ]

theorem integral_patS (A : Finset Site) (η : Spins) : ∫ σ, patS A η σ ∂μ = cylProb μ A η := by
  have : patS A η = Set.indicator {σ : Spins | AgreeOn A η σ} (1 : Spins → ℝ) := by
    funext σ
    by_cases h : AgreeOn A η σ <;> simp [patS, Set.indicator, h]
  rw [this, integral_indicator_one (ReadingsAux.measurableSet_agree A η)]
  rfl

theorem patS_union (U A : Finset Site) (η τ σ : Spins) (hd : Disjoint U A) :
    patS U η σ * patS A τ σ = patS (U ∪ A) (splice U η τ) σ := by
  have : AgreeOn (U ∪ A) (splice U η τ) σ ↔ AgreeOn U η σ ∧ AgreeOn A τ σ := by
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [← h x (Finset.mem_union_left _ hx), splice_of_mem hx]
      · rw [← h x (Finset.mem_union_right _ hx), splice_of_notMem (fun h' => (Finset.disjoint_left.1 hd h') hx)]
    · rintro ⟨h1, h2⟩ x hx
      by_cases hU : x ∈ U
      · rw [splice_of_mem hU]; exact h1 x hU
      · rw [splice_of_notMem hU]; exact h2 x ((Finset.mem_union.1 hx).resolve_left hU)
  unfold patS
  by_cases a : AgreeOn U η σ <;> by_cases b : AgreeOn A τ σ <;> simp [this, a, b]

/-- The integral of a pattern on `U` and a function on `A`. -/
theorem integral_pat_mul (U A : Finset Site) (hd : Disjoint U A) (η : Spins) (K : Spins → ℝ) (hK : LocalOn A K) :
    ∫ σ, patS U η σ * K σ ∂μ = ∑ u : Row A, K (ReadingsAux.ext A u) * cylProb μ (U ∪ A) (splice U η (ReadingsAux.ext A u)) := by
  have e : ∀ σ, patS U η σ * K σ = ∑ u : Row A, K (ReadingsAux.ext A u) * patS (U ∪ A) (splice U η (ReadingsAux.ext A u)) σ := by
    intro σ
    rw [local_expand A K hK σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← patS_union U A η _ σ hd]
    unfold patS
    ring
  simp only [e]
  rw [integral_finset_sum _ fun u _ => (patS_integrable μ _ _).const_mul _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_const_mul, integral_patS]

/-- The probability of the pattern `η` on `U` given the spins on `A`. -/
noncomputable def condPat (U A : Finset Site) (η σ : Spins) : ℝ := cylProb μ (U ∪ A) (splice U η σ) / cylProb μ A σ

theorem condPat_local (U A : Finset Site) (η : Spins) : LocalOn A (condPat μ U A η) := by
  intro σ τ h
  unfold condPat
  rw [cylProb_congr μ h, cylProb_congr μ (A := U ∪ A) (η := splice U η σ) (θ := splice U η τ)]
  intro x hx
  by_cases hU : x ∈ U
  · rw [splice_of_mem hU, splice_of_mem hU]
  · rw [splice_of_notMem hU, splice_of_notMem hU]; exact h x ((Finset.mem_union.1 hx).resolve_left hU)

theorem condPat_integral (hpos : ∀ A η, 0 < cylProb μ A η) (U A : Finset Site) (hd : Disjoint U A) (η : Spins) (K : Spins → ℝ) (hK : LocalOn A K) :
    ∫ σ, condPat μ U A η σ * K σ ∂μ = ∫ σ, patS U η σ * K σ ∂μ := by
  rw [integral_pat_mul μ U A hd η K hK, local_integral μ A _ fun σ τ h => by rw [condPat_local μ U A η σ τ h, hK σ τ h]]
  refine Finset.sum_congr rfl fun u _ => ?_
  have := (hpos A (ReadingsAux.ext A u)).ne'
  unfold condPat
  field_simp

theorem localOn_measurable {A : Finset Site} {F : Spins → ℝ} (hF : LocalOn A F) : Measurable[spinsOn (A : Set Site)] F := by
  have e : F = fun σ => ∑ u : Row A, F (ReadingsAux.ext A u) * patS A (ReadingsAux.ext A u) σ := by
    funext σ
    exact local_expand A F hF σ
  rw [e]
  refine Finset.measurable_sum _ fun u _ => Measurable.const_mul (Measurable.ite ?_ measurable_const measurable_const) _
  have : {σ : Spins | AgreeOn A (ReadingsAux.ext A u) σ} = ⋂ x ∈ A, (fun σ : Spins => σ x) ⁻¹' {ReadingsAux.ext A u x} := by
    ext σ
    simp only [Set.mem_setOf_eq, AgreeOn, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
  rw [this]
  refine MeasurableSet.biInter A.countable_toSet fun x hx => ?_
  exact MeasurableSpace.measurableSet_iSup.2 (MeasurableSpace.GenerateMeasurable.basic _ ⟨x, by
    exact MeasurableSpace.measurableSet_iSup.2 (MeasurableSpace.GenerateMeasurable.basic _ ⟨hx, ⟨_, trivial, rfl⟩⟩)⟩)

/-- It is the conditional expectation. -/
theorem condPat_ae (hpos : ∀ A η, 0 < cylProb μ A η) (U A : Finset Site) (hd : Disjoint U A) (η : Spins) :
    condPat μ U A η =ᵐ[μ] μ[patS U η | spinsOn (A : Set Site)] := by
  have hm := spinsOn_le' (A : Set Site)
  have hloc := condPat_local μ U A η
  have hint := local_integrable μ A _ hloc
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (patS_integrable μ U η) (fun _ _ _ => hint.integrableOn) (fun s hs _ => ?_)
    (localOn_measurable hloc).stronglyMeasurable.aestronglyMeasurable
  have hsm : Measurable[spinsOn (A : Set Site)] (Set.indicator s (1 : Spins → ℝ)) := Measurable.indicator (@measurable_const _ _ _ (spinsOn (A : Set Site)) (1 : ℝ)) hs
  have hsl : LocalOn A (Set.indicator s (1 : Spins → ℝ)) := fun σ τ h => eq_of_spinsOn hsm fun x hx => h x hx
  have h := condPat_integral μ hpos U A hd η _ hsl
  rw [← integral_indicator (hm s hs), ← integral_indicator (hm s hs)]
  have e : ∀ G : Spins → ℝ, (fun σ => G σ * Set.indicator s (1 : Spins → ℝ) σ) = Set.indicator s G := fun G => by
    funext σ
    by_cases h : σ ∈ s <;> simp [h]
  rw [e, e] at h
  exact h

end patterns

section shell
variable {S : ScalingSequence} {k : ℕ}

theorem exp_sub_one_bound {r m δ : ℝ} (hr : 0 < r) (hm : 0 < m) (hm1 : m ≤ 1) (h : |Real.log (r / m)| ≤ δ) : |r - m| ≤ Real.exp δ - 1 := by
  have hq : 0 < r / m := div_pos hr hm
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 : r / m ≤ Real.exp δ := by rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 h2
  have e2 : Real.exp (-δ) ≤ r / m := by rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 h1
  have e3 : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
    have a1 := Real.add_one_le_exp δ
    have a2 := Real.add_one_le_exp (-δ)
    linarith
  have hr' : r = r / m * m := by field_simp
  have hδ : 0 ≤ Real.exp δ - 1 := by have := (abs_nonneg _).trans h; have := Real.add_one_le_exp δ; linarith
  have h3 : |r / m - 1| ≤ Real.exp δ - 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |r - m| = |r / m - 1| * m := by
        rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]; congr 1; field_simp
    _ ≤ (Real.exp δ - 1) * 1 := mul_le_mul h3 hm1 hm.le hδ
    _ = _ := mul_one _

/-- The shell around the cube of radius `L`. -/
def shell (L : ℕ) : Finset Site := cube (L + 1) \ cube L

/-- The probability of a pattern at positive times given a finite separating set that contains a part of the past, and given the row alone. -/
theorem condPat_shell (hμ : IsBulkLaw (S.β k) (S.μ k)) {C ν d : ℝ} (hP : S.PinsBulk k d C ν) (U B : Finset Site) (hU : ∀ x ∈ U, 0 < x.2.2)
    (hB : ∀ x ∈ B, x.2.2 ≤ 0) (m L : ℕ) (hUm : U ⊆ cube m) (hBm : B ⊆ cube m) (hmL : m ≤ L) (hd : d * S.R k ≤ (L : ℝ) + 1 - m) (η : Spins)
    (H : Spins → ℝ) (hH : LocalOn B H) (M : ℝ) (hM : ∀ σ, |H σ| ≤ M) :
    |∫ σ, patS U η σ * H σ ∂(S.μ k) - ∫ σ, condPat (S.μ k) U (cutSet now L) η σ * H σ ∂(S.μ k)| ≤
      M * (Real.exp (C * U.card * Real.exp (-(ν * d))) - 1) := by
  classical
  haveI := hμ.1
  have hpos : ∀ A ζ, 0 < cylProb (S.μ k) A ζ := fun A ζ => cylProb_pos _ _ hμ A ζ
  set N := cutSet now L with hN
  set P := shell L ∪ N with hPdef
  set A := B ∪ P with hA
  set δ := C * U.card * Real.exp (-(ν * d)) with hδ
  have hcube : ∀ n (x : Site), x ∈ cube n ↔ (-(n : ℤ) ≤ x.1 ∧ x.1 ≤ n) ∧ (-(n : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ n) ∧ -(n : ℤ) ≤ x.2.2 ∧ x.2.2 ≤ n := fun n x => ReadingsAux.mem_cube
  have hsh : ∀ x, x ∈ shell L ↔ x ∈ cube (L + 1) ∧ x ∉ cube L := fun x => Finset.mem_sdiff
  have hNm : ∀ x, x ∈ N ↔ x ∈ cube L ∧ x.2.2 = 0 := fun x => mem_cutSet
  have hUL : ∀ x ∈ U, x ∈ cube L := fun x hx => ReadingsAux.cube_subset hmL (hUm hx)
  have hBL : ∀ x ∈ B, x ∈ cube L := fun x hx => ReadingsAux.cube_subset hmL (hBm hx)
  have hUN : Disjoint U N := Finset.disjoint_left.2 fun x h1 h2 => by have := hU x h1; have := ((hNm x).1 h2).2; omega
  have hUD : Disjoint U (shell L) := Finset.disjoint_left.2 fun x h1 h2 => ((hsh x).1 h2).2 (hUL x h1)
  have hDN : Disjoint (shell L) N := Finset.disjoint_left.2 fun x h1 h2 => ((hsh x).1 h1).2 ((hNm x).1 h2).1
  have hUB : Disjoint U B := Finset.disjoint_left.2 fun x h1 h2 => by have := hU x h1; have := hB x h2; omega
  have hUA : Disjoint U A := Finset.disjoint_union_right.2 ⟨hUB, Finset.disjoint_union_right.2 ⟨hUD, hUN⟩⟩
  have hHA : LocalOn A H := fun σ τ h => hH σ τ fun x hx => h x (Finset.mem_union_left _ hx)
  have hNA : N ⊆ A := fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hcA : LocalOn A fun σ => condPat (S.μ k) U N η σ * H σ := fun σ τ h => by
    change _ * _ = _ * _
    rw [hHA σ τ h, condPat_local (S.μ k) U N η σ τ fun x hx => h x (hNA hx)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM η)
  rw [integral_pat_mul _ U A hUA η H hHA, local_integral _ A _ hcA, ← Finset.sum_sub_distrib]
  -- every pattern
  have key : ∀ u : Row A, |H (ReadingsAux.ext A u) * cylProb (S.μ k) (U ∪ A) (splice U η (ReadingsAux.ext A u)) -
      condPat (S.μ k) U N η (ReadingsAux.ext A u) * H (ReadingsAux.ext A u) * cylProb (S.μ k) A (ReadingsAux.ext A u)| ≤
      M * (Real.exp δ - 1) * cylProb (S.μ k) A (ReadingsAux.ext A u) := by
    intro u
    set τ := ReadingsAux.ext A u
    set ζ := splice U η τ with hζ
    have hoff : ∀ Q : Finset Site, Disjoint U Q → cylProb (S.μ k) Q ζ = cylProb (S.μ k) Q τ := fun Q hQ =>
      cylProb_congr _ fun x hx => splice_of_notMem fun h => Finset.disjoint_left.1 hQ h hx
    have h1 := cyl_sep hμ (fun x => 0 < x.2.2 ∧ x ∈ cube L) U B P (fun x hx => ⟨hU x hx, hUL x hx⟩)
      (fun x hx h => by have := hB x hx; omega) (fun x y hx hy hxP hyP hadj => by
        have h2 := adj_bounds hadj
        have h3 := (hcube L x).1 hx.2
        have hxt := hx.1
        by_cases hyL : y ∈ cube L
        · have h4 : ¬ 0 < y.2.2 := fun h => hy ⟨h, hyL⟩
          have h5 : y.2.2 = 0 := by omega
          exact hyP (Finset.mem_union_right _ ((hNm y).2 ⟨hyL, h5⟩))
        · refine hyP (Finset.mem_union_left _ ((hsh y).2 ⟨(hcube _ _).2 ?_, hyL⟩))
          push_cast
          omega) ζ
    rw [Finset.union_assoc, ← hA, hoff A hUA, hoff P (Finset.disjoint_union_right.2 ⟨hUD, hUN⟩)] at h1
    have h2 := hP U.card U (shell L) N hUD hUN hDN ⟨fun i => (U.equivFin.symm i).1, fun x hx => ⟨U.equivFin ⟨x, hx⟩, by
      simp only [Equiv.symm_apply_apply, siteDist, sub_self, abs_zero, max_self]; exact Int.natCast_nonneg _⟩⟩ (fun x hx y hy => by
        refine hd.trans ?_
        have h3 := (hcube m x).1 (hUm hx)
        have h4 : ¬ _ := fun h => ((hsh y).1 hy).2 ((hcube L y).2 h)
        have h5 : (L : ℤ) + 1 - m ≤ siteDist x y := by
          rw [siteDist_eq]
          omega
        exact_mod_cast h5) ζ
    change |Real.log (cylProb (S.μ k) (U ∪ shell L ∪ N) ζ * cylProb (S.μ k) N ζ / (cylProb (S.μ k) (U ∪ N) ζ * cylProb (S.μ k) (shell L ∪ N) ζ))| ≤ δ at h2
    rw [Finset.union_assoc, ← hPdef, hoff N hUN, hoff P (Finset.disjoint_union_right.2 ⟨hUD, hUN⟩)] at h2
    set r := cylProb (S.μ k) (U ∪ P) ζ / cylProb (S.μ k) P τ
    set c := condPat (S.μ k) U N η τ with hc
    have hc' : c = cylProb (S.μ k) (U ∪ N) ζ / cylProb (S.μ k) N τ := rfl
    have hr0 : 0 < r := div_pos (hpos _ _) (hpos _ _)
    have hc0 : 0 < c := div_pos (hpos _ _) (hpos _ _)
    have hc1 : c ≤ 1 := by
      rw [hc', div_le_one (hpos _ _), ← hoff N hUN]
      exact measureReal_mono fun σ hσ x hx => hσ x (Finset.mem_union_right _ hx)
    have e : cylProb (S.μ k) (U ∪ P) ζ * cylProb (S.μ k) N τ / (cylProb (S.μ k) (U ∪ N) ζ * cylProb (S.μ k) P τ) = r / c := by
      have a1 := (hpos P τ).ne'; have a2 := (hpos N τ).ne'; have a3 := (hpos (U ∪ N) ζ).ne'
      simp only [r, hc']; field_simp
    rw [e] at h2
    have h3 := exp_sub_one_bound hr0 hc0 hc1 h2
    have h4 : cylProb (S.μ k) (U ∪ A) ζ = r * cylProb (S.μ k) A τ := by
      have a1 := (hpos P τ).ne'
      simp only [r]; field_simp; linarith
    rw [h4]
    have e2 : H τ * (r * cylProb (S.μ k) A τ) - c * H τ * cylProb (S.μ k) A τ = H τ * (r - c) * cylProb (S.μ k) A τ := by ring
    rw [e2, abs_mul, abs_mul, abs_of_pos (hpos A τ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hM τ) h3 (abs_nonneg _) hM0) (hpos A τ).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => key u).trans ?_)
  rw [← Finset.mul_sum]
  have h1 := local_integral (S.μ k) A (fun _ => 1) fun _ _ _ => rfl
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h1
  rw [← h1, mul_one]

/-- **The Markov property** for a pattern at positive times and a function of finitely many spins at times up to zero. -/
theorem pat_markov (hμ : IsBulkLaw (S.β k) (S.μ k)) (hR : 1 ≤ S.R k) {C ν d₀ : ℝ} (hν : 0 < ν) (hP : ∀ d, d₀ ≤ d → S.PinsBulk k d C ν)
    (U B : Finset Site) (hU : ∀ x ∈ U, 0 < x.2.2) (hB : ∀ x ∈ B, x.2.2 ≤ 0) (η : Spins) (H : Spins → ℝ) (hH : LocalOn B H) :
    ∫ σ, patS U η σ * H σ ∂(S.μ k) = ∫ σ, (S.μ k)[patS U η | spinsOn now] σ * H σ ∂(S.μ k) := by
  haveI := hμ.1
  have hpos : ∀ A ζ, 0 < cylProb (S.μ k) A ζ := fun A ζ => cylProb_pos _ _ hμ A ζ
  obtain ⟨M, hM0, hM⟩ := local_bdd B H hH
  obtain ⟨m, hUm, hBm⟩ := ((eventually_subset_cube U).and (eventually_subset_cube B)).exists
  have hHm := local_measurable B H hH
  have hR0 : (0 : ℝ) < S.R k := by exact_mod_cast hR
  -- the finite parts of the row
  have h1 : Tendsto (fun L => ∫ σ, condPat (S.μ k) U (cutSet now L) η σ * H σ ∂(S.μ k)) atTop
      (nhds (∫ σ, (S.μ k)[patS U η | spinsOn now] σ * H σ ∂(S.μ k))) := by
    have hd : ∀ L, Disjoint U (cutSet now L) := fun L => Finset.disjoint_left.2 fun x h1 h2 => by
      have := hU x h1; have h3 : x.2.2 = 0 := (mem_cutSet.1 h2).2; omega
    have hi : ∀ g : Spins → ℝ, Integrable g (S.μ k) → Integrable (fun σ => g σ * H σ) (S.μ k) := fun g hg =>
      hg.mul_bdd (c := M) hHm.aestronglyMeasurable (Eventually.of_forall hM)
    refine tendsto_integral_of_L1' _ (Eventually.of_forall fun L => hi _ (local_integrable _ _ _ (condPat_local _ _ _ _))) ?_
    have h2 := tendsto_eLpNorm_condExp (μ := S.μ k) (ℱ := cutFiltration now) (patS U η)
    rw [iSup_cutFiltration] at h2
    have h3 : Tendsto (fun L => ENNReal.ofReal M * eLpNorm ((S.μ k)[patS U η | cutFiltration now L] - (S.μ k)[patS U η | spinsOn now]) 1 (S.μ k)) atTop (nhds 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) h2 (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun L => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ ?_ 1
    · exact ((hi _ (local_integrable _ _ _ (condPat_local _ _ _ _))).sub (hi _ integrable_condExp)).aestronglyMeasurable
    · have h4 : condPat (S.μ k) U (cutSet now L) η =ᵐ[S.μ k] (S.μ k)[patS U η | cutFiltration now L] := condPat_ae (S.μ k) hpos U (cutSet now L) (hd L) η
      filter_upwards [h4] with σ hσ
      simp only [Pi.sub_apply]
      rw [← hσ, ← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM σ) (norm_nonneg _)
  -- the far shell
  set d : ℕ → ℝ := fun L => ((L : ℝ) + 1 - m) / S.R k with hd
  have hdt : Tendsto d atTop atTop := by
    refine Tendsto.atTop_div_const hR0 ?_
    have := tendsto_atTop_add_const_right atTop (1 - (m : ℝ)) (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun L => by ring
  have h2 : Tendsto (fun L => M * (Real.exp (C * U.card * Real.exp (-(ν * d L))) - 1)) atTop (nhds 0) := by
    have a1 : Tendsto (fun L => Real.exp (-(ν * d L))) atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hdt.const_mul_atTop hν)
    have a2 := ((Real.continuous_exp.tendsto _).comp (a1.const_mul (C * U.card))).sub_const 1 |>.const_mul M
    simpa using a2
  have h3 : ∀ᶠ L in atTop, |∫ σ, patS U η σ * H σ ∂(S.μ k) - ∫ σ, condPat (S.μ k) U (cutSet now L) η σ * H σ ∂(S.μ k)| ≤
      M * (Real.exp (C * U.card * Real.exp (-(ν * d L))) - 1) := by
    filter_upwards [hdt.eventually_ge_atTop d₀, eventually_ge_atTop m] with L hL hmL
    refine condPat_shell hμ (hP _ hL) U B hU hB m L hUm hBm hmL ?_ η H hH M hM
    simp only [hd]; exact (div_mul_cancel₀ _ hR0.ne').le
  have h4 : Tendsto (fun L => ∫ σ, patS U η σ * H σ ∂(S.μ k) - ∫ σ, condPat (S.μ k) U (cutSet now L) η σ * H σ ∂(S.μ k)) atTop (nhds 0) :=
    squeeze_zero_norm' h3 h2
  have h5 := h4.add h1
  simp only [sub_add_cancel, zero_add] at h5
  exact tendsto_nhds_unique tendsto_const_nhds h5

theorem cond_bdd {μ : Measure Spins} [IsProbabilityMeasure μ] {F : Spins → ℝ} {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) :
    ∀ᵐ σ ∂μ, |μ[F | spinsOn now] σ| ≤ M := by
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have h := ae_bdd_condExp_of_ae_bdd (μ := μ) (m := spinsOn now) (R := ⟨M, h0⟩) (f := F) (Eventually.of_forall hM)
  exact h

/-- The Markov property for functions of finitely many spins. -/
theorem local_markov (hμ : IsBulkLaw (S.β k) (S.μ k)) (hR : 1 ≤ S.R k) {C ν d₀ : ℝ} (hν : 0 < ν) (hP : ∀ d, d₀ ≤ d → S.PinsBulk k d C ν)
    (A : Finset Site) (hA : ∀ x ∈ A, 0 ≤ x.2.2) (F : Spins → ℝ) (hF : LocalOn A F) (H : Spins → ℝ) (hH : Measurable[spinsOn past] H)
    (M : ℝ) (hM : ∀ σ, |H σ| ≤ M) :
    ∫ σ, F σ * H σ ∂(S.μ k) = ∫ σ, (S.μ k)[F | spinsOn now] σ * H σ ∂(S.μ k) := by
  classical
  haveI := hμ.1
  have hnow := spinsOn_le' now
  -- patterns and local functions
  have h1 : ∀ (η : Spins) (B : Finset Site) (K : Spins → ℝ), (∀ x ∈ B, x.2.2 ≤ 0) → LocalOn B K →
      ∫ σ, patS A η σ * K σ ∂(S.μ k) = ∫ σ, (S.μ k)[patS A η | spinsOn now] σ * K σ ∂(S.μ k) := by
    intro η B K hB hK
    set U := A.filter fun x => 0 < x.2.2
    set N := A.filter fun x => x.2.2 = 0
    have hUN : ∀ σ, patS A η σ = patS N η σ * patS U η σ := fun σ => by
      have : AgreeOn A η σ ↔ AgreeOn N η σ ∧ AgreeOn U η σ := by
        constructor
        · exact fun h => ⟨fun x hx => h x (Finset.mem_filter.1 hx).1, fun x hx => h x (Finset.mem_filter.1 hx).1⟩
        · rintro ⟨g1, g2⟩ x hx
          rcases (hA x hx).lt_or_eq with h | h
          · exact g2 x (Finset.mem_filter.2 ⟨hx, h⟩)
          · exact g1 x (Finset.mem_filter.2 ⟨hx, h.symm⟩)
      unfold patS
      by_cases a : AgreeOn N η σ <;> by_cases b : AgreeOn U η σ <;> simp [this, a, b]
    have hNl : LocalOn N (patS N η) := fun σ τ h => by
      have : AgreeOn N η σ ↔ AgreeOn N η τ := ⟨fun g x hx => (g x hx).trans (h x hx), fun g x hx => (g x hx).trans (h x hx).symm⟩
      simp only [patS, this]
    have hNm : Measurable[spinsOn now] (patS N η) := (localOn_measurable hNl).mono (spinsOn_mono' fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2) le_rfl
    have hKl : LocalOn (N ∪ B) fun σ => patS N η σ * K σ := fun σ τ h => by
      change _ * _ = _ * _
      rw [hNl σ τ fun x hx => h x (Finset.mem_union_left _ hx), hK σ τ fun x hx => h x (Finset.mem_union_right _ hx)]
    have h2 := pat_markov hμ hR hν hP U (N ∪ B) (fun x hx => (Finset.mem_filter.1 hx).2) (fun x hx => by
      rcases Finset.mem_union.1 hx with h | h
      exacts [(Finset.mem_filter.1 h).2.le, hB x h]) η _ hKl
    have h3 : (S.μ k)[patS A η | spinsOn now] =ᵐ[S.μ k] patS N η * (S.μ k)[patS U η | spinsOn now] := by
      have e : patS A η = patS N η * patS U η := funext hUN
      rw [e]
      exact condExp_stronglyMeasurable_mul_of_bound hnow hNm.stronglyMeasurable (patS_integrable _ _ _) 1 (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (patS_bdd N η σ).1]; exact (patS_bdd N η σ).2)
    have h4 : ∫ σ, (S.μ k)[patS A η | spinsOn now] σ * K σ ∂(S.μ k) = ∫ σ, (S.μ k)[patS U η | spinsOn now] σ * (patS N η σ * K σ) ∂(S.μ k) := by
      refine integral_congr_ae ?_
      filter_upwards [h3] with σ hσ
      rw [hσ, Pi.mul_apply]; ring
    rw [h4, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [hUN]; ring
  -- linear combinations
  obtain ⟨MF, hMF0, hMF⟩ := local_bdd A F hF
  have hFi := local_integrable (S.μ k) A F hF
  have h2 : ∀ (B : Finset Site) (K : Spins → ℝ), (∀ x ∈ B, x.2.2 ≤ 0) → LocalOn B K →
      ∫ σ, F σ * K σ ∂(S.μ k) = ∫ σ, (S.μ k)[F | spinsOn now] σ * K σ ∂(S.μ k) := by
    intro B K hB hK
    obtain ⟨MK, -, hMK⟩ := local_bdd B K hK
    have hKm := local_measurable B K hK
    have hi : ∀ g : Spins → ℝ, Integrable g (S.μ k) → Integrable (fun σ => g σ * K σ) (S.μ k) := fun g hg =>
      hg.mul_bdd (c := MK) hKm.aestronglyMeasurable (Eventually.of_forall hMK)
    have e : F = ∑ u : Row A, F (ReadingsAux.ext A u) • patS A (ReadingsAux.ext A u) := by
      funext σ
      rw [Finset.sum_apply]
      exact local_expand A F hF σ
    have e2 : (S.μ k)[F | spinsOn now] =ᵐ[S.μ k] ∑ u : Row A, F (ReadingsAux.ext A u) • (S.μ k)[patS A (ReadingsAux.ext A u) | spinsOn now] := by
      conv_lhs => rw [e]
      refine (condExp_finsetSum (fun u _ => (patS_integrable _ _ _).smul _) _).trans ?_
      refine eventuallyEq_sum fun u _ => condExp_smul _ _ _
    have e3 : ∫ σ, F σ * K σ ∂(S.μ k) = ∑ u : Row A, F (ReadingsAux.ext A u) * ∫ σ, patS A (ReadingsAux.ext A u) σ * K σ ∂(S.μ k) := by
      simp only [← integral_const_mul]
      rw [← integral_finset_sum _ fun u _ => (hi _ (patS_integrable _ _ _)).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change F σ * K σ = _
      conv_lhs => rw [e]
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have e4 : ∫ σ, (S.μ k)[F | spinsOn now] σ * K σ ∂(S.μ k) =
        ∑ u : Row A, F (ReadingsAux.ext A u) * ∫ σ, (S.μ k)[patS A (ReadingsAux.ext A u) | spinsOn now] σ * K σ ∂(S.μ k) := by
      simp only [← integral_const_mul]
      rw [← integral_finset_sum _ fun u _ => (hi _ integrable_condExp).const_mul _]
      refine integral_congr_ae ?_
      filter_upwards [e2] with σ hσ
      rw [hσ, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e3, e4]
    exact Finset.sum_congr rfl fun u _ => by rw [h1 _ B K hB hK]
  -- all functions of the past
  have hHm : Measurable H := hH.mono (spinsOn_le' past) le_rfl
  have hHi : Integrable H (S.μ k) := Integrable.of_bound hHm.aestronglyMeasurable M (Eventually.of_forall hM)
  have hcb := cond_bdd (μ := S.μ k) hMF
  have hFm := local_measurable A F hF
  have hstep : ∀ δ > 0, |∫ σ, F σ * H σ ∂(S.μ k) - ∫ σ, (S.μ k)[F | spinsOn now] σ * H σ ∂(S.μ k)| ≤ 2 * MF * δ := by
    intro δ hδ
    obtain ⟨B, K, hBp, hK, hKδ⟩ := exists_local (S.μ k) past H hH hHi δ hδ
    have hKi := local_integrable (S.μ k) B K hK
    have hdi := (hHi.sub hKi)
    have g : ∀ G : Spins → ℝ, AEStronglyMeasurable G (S.μ k) → (∀ᵐ σ ∂(S.μ k), |G σ| ≤ MF) →
        |∫ σ, G σ * H σ ∂(S.μ k) - ∫ σ, G σ * K σ ∂(S.μ k)| ≤ MF * δ := by
      intro G hG hGb
      rw [← integral_sub (hHi.bdd_mul (c := MF) hG hGb) (hKi.bdd_mul (c := MF) hG hGb)]
      refine (abs_integral_le_integral_abs).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hKδ hMF0)
      rw [← integral_const_mul]
      refine integral_mono_ae ((hHi.bdd_mul (c := MF) hG hGb).sub (hKi.bdd_mul (c := MF) hG hGb)).abs (hdi.abs.const_mul MF) ?_
      filter_upwards [hGb] with σ hσ
      change |G σ * H σ - G σ * K σ| ≤ MF * |H σ - K σ|
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
    have g1 := g F hFm.aestronglyMeasurable (Eventually.of_forall hMF)
    have g2 := g _ integrable_condExp.aestronglyMeasurable hcb
    rw [h2 B K (fun x hx => hBp hx) hK] at g1
    rw [abs_le] at g1 g2 ⊢
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]
  refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)))
  refine (hstep (ε / (2 * MF + 1)) (by positivity)).trans ?_
  rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end shell

/-- `g` is a bounded function of the row at time zero that has the same integrals as `G` against functions of the past and present. -/
structure IsMean (μ : Measure Spins) (G g : Spins → ℂ) : Prop where
  meas : Measurable[spinsOn now] g
  bdd : ∃ M : ℝ, ∀ σ, ‖g σ‖ ≤ M
  eq : ∀ h : Spins → ℂ, Measurable[spinsOn past] h → (∃ M : ℝ, ∀ σ, ‖h σ‖ ≤ M) → ∫ σ, G σ * h σ ∂μ = ∫ σ, g σ * h σ ∂μ

/-- The Markov property holds at the scale `k`. -/
def MarkovAt (S : ScalingSequence) (k : ℕ) : Prop :=
  ∀ (A : Finset Site), (∀ x ∈ A, 0 ≤ x.2.2) → ∀ G : Spins → ℂ, LocalOn A G → ∃ g, IsMean (S.μ k) G g

theorem integral_split {μ : Measure Spins} [IsProbabilityMeasure μ] {a b c d : Spins → ℝ} {M : ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (hMa : ∀ᵐ σ ∂μ, |a σ| ≤ M) (hMb : ∀ᵐ σ ∂μ, |b σ| ≤ M) (hMc : ∀ σ, |c σ| ≤ M) (hMd : ∀ σ, |d σ| ≤ M) :
    ∫ σ, ((a σ : ℂ) + b σ * Complex.I) * ((c σ : ℂ) + d σ * Complex.I) ∂μ =
      ((∫ σ, a σ * c σ ∂μ - ∫ σ, b σ * d σ ∂μ : ℝ) : ℂ) + ((∫ σ, a σ * d σ ∂μ + ∫ σ, b σ * c σ ∂μ : ℝ) : ℂ) * Complex.I := by
  have hi : ∀ u v : Spins → ℝ, Measurable u → Measurable v → (∀ᵐ σ ∂μ, |u σ| ≤ M) → (∀ σ, |v σ| ≤ M) → Integrable (fun σ => u σ * v σ) μ := by
    intro u v hu hv hMu hMv
    refine Integrable.of_bound (hu.mul hv).aestronglyMeasurable (M * M) ?_
    filter_upwards [hMu] with σ hσ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hσ (hMv σ) (abs_nonneg _) ((abs_nonneg _).trans hσ)
  have i1 := hi a c ha hc hMa hMc
  have i2 := hi b d hb hd hMb hMd
  have i3 := hi a d ha hd hMa hMd
  have i4 := hi b c hb hc hMb hMc
  have e : ∀ σ, ((a σ : ℂ) + b σ * Complex.I) * ((c σ : ℂ) + d σ * Complex.I) =
      ((a σ * c σ - b σ * d σ : ℝ) : ℂ) + ((a σ * d σ + b σ * c σ : ℝ) : ℂ) * Complex.I := fun σ => by
    push_cast
    linear_combination (b σ : ℂ) * d σ * Complex.I_mul_I
  simp only [e]
  rw [integral_add (i1.sub i2).ofReal ((i3.add i4).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_sub i1 i2, integral_add i3 i4]

/-- The conditional mean, cut off at its bound. -/
noncomputable def clip (M x : ℝ) : ℝ := max (-M) (min M x)

theorem clip_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {M x : ℝ} (h : |x| ≤ M) : clip M x = x := by
  have := abs_le.1 h
  rw [clip, min_eq_right this.2, max_eq_right this.1]

/-- **The Markov property** holds at all large scales. -/
theorem markov_eventually {S : ScalingSequence} (T : ScalingLimit S) (hIn : LatticeInputs T) : ∀ᶠ k in atTop, MarkovAt S k := by
  obtain ⟨C, d₀, k₀, -, -, hP⟩ := lem_pins_proof T hIn.extremal hIn.exterior (T.m / 2) (half_pos T.m_pos) (half_lt_self T.m_pos)
  filter_upwards [T.R_tendsto.eventually_ge_atTop 1, eventually_ge_atTop k₀] with k hR hk A hA G hG
  have hμ := S.bulk k
  have := hμ.1
  have hP' : ∀ d, d₀ ≤ d → S.PinsBulk k d C (T.m / 2) := fun d hd => (hP k d hk hd).1
  have hre : LocalOn A fun σ => (G σ).re := fun σ τ h => by change (G σ).re = _; rw [hG σ τ h]
  have him : LocalOn A fun σ => (G σ).im := fun σ τ h => by change (G σ).im = _; rw [hG σ τ h]
  obtain ⟨M₁, hM₁0, hM₁⟩ := local_bdd A _ hre
  obtain ⟨M₂, hM₂0, hM₂⟩ := local_bdd A _ him
  have hnow := spinsOn_le' now
  have hpast := spinsOn_le' past
  set a := (S.μ k)[fun σ => (G σ).re | spinsOn now] with ha
  set b := (S.μ k)[fun σ => (G σ).im | spinsOn now] with hb
  have ham : Measurable[spinsOn now] a := stronglyMeasurable_condExp.measurable
  have hbm : Measurable[spinsOn now] b := stronglyMeasurable_condExp.measurable
  have hab := cond_bdd (μ := S.μ k) hM₁
  have hbb := cond_bdd (μ := S.μ k) hM₂
  have hclip : ∀ M, Measurable (clip M) := fun M => measurable_const.max (measurable_const.min measurable_id)
  refine ⟨fun σ => (clip M₁ (a σ) : ℂ) + clip M₂ (b σ) * Complex.I, ?_, ⟨M₁ + M₂, fun σ => ?_⟩, fun h hh hhb => ?_⟩
  · exact (Complex.measurable_ofReal.comp ((hclip M₁).comp ham)).add ((Complex.measurable_ofReal.comp ((hclip M₂).comp hbm)).mul_const _)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]; exact clip_abs hM₁0 _
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact clip_abs hM₂0 _
  · obtain ⟨Mh, hMh⟩ := hhb
    have hhr : Measurable[spinsOn past] fun σ => (h σ).re := Complex.measurable_re.comp hh
    have hhi : Measurable[spinsOn past] fun σ => (h σ).im := Complex.measurable_im.comp hh
    have br : ∀ σ, |(h σ).re| ≤ Mh := fun σ => (Complex.abs_re_le_norm _).trans (hMh σ)
    have bi : ∀ σ, |(h σ).im| ≤ Mh := fun σ => (Complex.abs_im_le_norm _).trans (hMh σ)
    have key := fun F hF H hH hM => local_markov hμ hR (half_pos T.m_pos) hP' A hA F hF H hH Mh hM
    set M := max (max M₁ M₂) Mh with hMdef
    have m1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have m2 : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have m3 : Mh ≤ M := le_max_right _ _
    have hGm := local_measurable A _ hre
    have hGm' := local_measurable A _ him
    have e1 : ∫ σ, G σ * h σ ∂(S.μ k) = ∫ σ, (((G σ).re : ℂ) + (G σ).im * Complex.I) * (((h σ).re : ℂ) + (h σ).im * Complex.I) ∂(S.μ k) := by
      simp only [Complex.re_add_im]
    have e2 : ∫ σ, ((clip M₁ (a σ) : ℂ) + clip M₂ (b σ) * Complex.I) * h σ ∂(S.μ k) =
        ∫ σ, ((a σ : ℂ) + b σ * Complex.I) * (((h σ).re : ℂ) + (h σ).im * Complex.I) ∂(S.μ k) := by
      refine integral_congr_ae ?_
      filter_upwards [hab, hbb] with σ h1 h2
      rw [Complex.re_add_im, clip_eq h1, clip_eq h2]
    rw [e1, e2, integral_split hGm hGm' (hhr.mono hpast le_rfl) (hhi.mono hpast le_rfl) (Eventually.of_forall fun σ => (hM₁ σ).trans m1)
      (Eventually.of_forall fun σ => (hM₂ σ).trans m2) (fun σ => (br σ).trans m3) (fun σ => (bi σ).trans m3),
      integral_split (ham.mono hnow le_rfl) (hbm.mono hnow le_rfl) (hhr.mono hpast le_rfl) (hhi.mono hpast le_rfl) (hab.mono fun σ h => h.trans m1)
      (hbb.mono fun σ h => h.trans m2) (fun σ => (br σ).trans m3) (fun σ => (bi σ).trans m3),
      key _ hre _ hhr br, key _ him _ hhi bi, key _ hre _ hhi bi, key _ him _ hhr br]

end IsingCompleteness.Emb
