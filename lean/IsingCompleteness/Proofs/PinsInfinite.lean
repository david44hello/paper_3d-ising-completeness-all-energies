-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.PiSystem
public import IsingCompleteness.Defs.Localization

/-!
# Mixing with pinned spins for infinite sets
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

/-! ### Positivity of cylinder probabilities -/

private def siteNbrs (x : Site) : Finset Site :=
  {(x.1 + 1, x.2.1, x.2.2), (x.1 - 1, x.2.1, x.2.2),
   (x.1, x.2.1 + 1, x.2.2), (x.1, x.2.1 - 1, x.2.2),
   (x.1, x.2.1, x.2.2 + 1), (x.1, x.2.1, x.2.2 - 1)}

private lemma adj_symm {x y : Site} (h : Adj x y) : Adj y x := by
  simp only [Adj] at h ⊢
  rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2.1 x.2.1, abs_sub_comm y.2.2 x.2.2]
  exact h

private lemma mem_siteNbrs_of_adj {x y : Site} (h : Adj x y) : y ∈ siteNbrs x := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  simp only [Adj, siteNbrs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  rcases abs_cases (x1 - y1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (x2 - y2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (x3 - y3) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  (rw [h1, h2, h3] at h; omega)

private lemma card_siteNbrs_le (x : Site) : (siteNbrs x).card ≤ 6 := by
  unfold siteNbrs
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

private lemma abs_spin_mul_sub_le (a b c d : Bool) :
    |spin a * spin b - spin c * spin d| ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin]

private lemma sum_adj_le (n : ℕ) (x : Site) :
    (∑ j : cube n, if Adj x j.1 then (2 : ℝ) else 0) ≤ 12 := by
  calc
    (∑ j : cube n, if Adj x j.1 then (2 : ℝ) else 0)
        ≤ ∑ j : cube n, if j.1 ∈ siteNbrs x then (2 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (mem_siteNbrs_of_adj h1) h2
          · norm_num
          · exact le_rfl
    _ = ((Finset.univ.filter fun j : cube n => j.1 ∈ siteNbrs x).card : ℝ) * 2 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((siteNbrs x).card : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by norm_num)
          exact Finset.card_le_card_of_injOn Subtype.val
            (fun j hj => (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Subtype.ext h)
    _ ≤ (6 : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_siteNbrs_le x) (by norm_num)
    _ = 12 := by norm_num

private lemma sum_mem_finset_le (n : ℕ) (A : Finset Site) :
    (∑ i : cube n, if i.1 ∈ A then (12 : ℝ) else 0) ≤ 12 * (A.card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by norm_num)
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h => Subtype.ext h)

private def clampCube (A : Finset Site) (η : Spins) (n : ℕ) (σ : cube n → Bool) :
    cube n → Bool :=
  fun x => if x.1 ∈ A then η x.1 else σ x

private lemma cubeWeight_le_clamp (β : ℝ) (n : ℕ) (A : Finset Site) (η : Spins)
    (σ : cube n → Bool) :
    cubeWeight β n σ ≤
      Real.exp (12 * |β| * (A.card : ℝ)) * cubeWeight β n (clampCube A η n σ) := by
  let τ := clampCube A η n σ
  have hterm (i j : cube n) :
      |(if Adj i.1 j.1 then spin (σ i) * spin (σ j) else 0) -
        (if Adj i.1 j.1 then spin (τ i) * spin (τ j) else 0)| ≤
      (if i.1 ∈ A then (if Adj i.1 j.1 then (2 : ℝ) else 0) else 0) +
        (if j.1 ∈ A then (if Adj i.1 j.1 then (2 : ℝ) else 0) else 0) := by
    by_cases hadj : Adj i.1 j.1
    · simp only [hadj, ↓reduceIte]
      by_cases hi : i.1 ∈ A
      · simp only [hi, ↓reduceIte]
        have hle := abs_spin_mul_sub_le (σ i) (σ j) (τ i) (τ j)
        have hnn : (0 : ℝ) ≤ if j.1 ∈ A then 2 else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases hj : j.1 ∈ A
        · simp only [hi, hj, ↓reduceIte, zero_add]
          exact abs_spin_mul_sub_le (σ i) (σ j) (τ i) (τ j)
        · simp only [hi, hj, ↓reduceIte, add_zero]
          have h1 : τ i = σ i := by simp [τ, clampCube, hi]
          have h2 : τ j = σ j := by simp [τ, clampCube, hj]
          rw [h1, h2, sub_self, abs_zero]
    · simp [hadj]
  have hsum :
      |∑ i : cube n, ∑ j : cube n,
        ((if Adj i.1 j.1 then spin (σ i) * spin (σ j) else 0) -
          (if Adj i.1 j.1 then spin (τ i) * spin (τ j) else 0))| ≤ 24 * (A.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => hterm i j)).trans ?_
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ i : cube n, ∑ j : cube n,
        if i.1 ∈ A then (if Adj i.1 j.1 then (2 : ℝ) else 0) else 0) ≤ 12 * (A.card : ℝ) := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans (sum_mem_finset_le n A)
      split_ifs
      · exact sum_adj_le n i.1
      · simp
    have h2 : (∑ i : cube n, ∑ j : cube n,
        if j.1 ∈ A then (if Adj i.1 j.1 then (2 : ℝ) else 0) else 0) ≤ 12 * (A.card : ℝ) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_mem_finset_le n A)
      split_ifs
      · calc
          (∑ i : cube n, if Adj i.1 j.1 then (2 : ℝ) else 0)
              = ∑ i : cube n, if Adj j.1 i.1 then (2 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases h : Adj i.1 j.1
                · simp [h, adj_symm h]
                · have h' : ¬ Adj j.1 i.1 := fun h' => h (adj_symm h')
                  simp [h, h']
          _ ≤ 12 := sum_adj_le n j.1
      · simp
    linarith
  change cubeWeight β n σ ≤ Real.exp (12 * |β| * (A.card : ℝ)) * cubeWeight β n τ
  unfold cubeWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set S1 := ∑ i : cube n, ∑ j : cube n,
    if Adj i.1 j.1 then spin (σ i) * spin (σ j) else 0
  set S2 := ∑ i : cube n, ∑ j : cube n,
    if Adj i.1 j.1 then spin (τ i) * spin (τ j) else 0
  have hsub : S1 - S2 = ∑ i : cube n, ∑ j : cube n,
      ((if Adj i.1 j.1 then spin (σ i) * spin (σ j) else 0) -
        (if Adj i.1 j.1 then spin (τ i) * spin (τ j) else 0)) := by
    simp only [S1, S2, ← Finset.sum_sub_distrib]
  have hle : β / 2 * (S1 - S2) ≤ 12 * |β| * (A.card : ℝ) := by
    calc
      β / 2 * (S1 - S2) ≤ |β / 2 * (S1 - S2)| := le_abs_self _
      _ = |β| / 2 * |S1 - S2| := by
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |β| / 2 * (24 * (A.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hsub]
            exact hsum
      _ = 12 * |β| * (A.card : ℝ) := by ring
  linarith

private lemma card_clampCube_fiber_le (n : ℕ) (A : Finset Site) (η : Spins)
    (τ : cube n → Bool) :
    (Finset.univ.filter fun σ : cube n → Bool => clampCube A η n σ = τ).card ≤ 2 ^ A.card := by
  have hcard : (Finset.univ : Finset (A → Bool)).card = 2 ^ A.card := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun σ (a : A) => if h : a.1 ∈ cube n then σ ⟨a.1, h⟩ else false)
    (fun _ _ => Finset.mem_univ _) ?_
  intro σ₁ h₁ σ₂ h₂ heq
  have hc₁ : clampCube A η n σ₁ = τ := (Finset.mem_filter.mp h₁).2
  have hc₂ : clampCube A η n σ₂ = τ := (Finset.mem_filter.mp h₂).2
  funext x
  by_cases hx : x.1 ∈ A
  · have h := congr_fun heq ⟨x.1, hx⟩
    simp only [dif_pos x.2] at h
    exact h
  · have h1 := congr_fun hc₁ x
    have h2 := congr_fun hc₂ x
    simp only [clampCube, hx, ↓reduceIte] at h1 h2
    exact h1.trans h2.symm

private lemma cube_ratio_ge (β : ℝ) (n : ℕ) (A : Finset Site) (η : Spins) :
    (Real.exp (12 * |β| * (A.card : ℝ)) * (2 : ℝ) ^ A.card)⁻¹ ≤
      (∑ σ : cube n → Bool,
          if ∀ x : cube n, x.1 ∈ A → σ x = η x.1 then cubeWeight β n σ else 0) /
        ∑ σ : cube n → Bool, cubeWeight β n σ := by
  let Good : Finset (cube n → Bool) :=
    Finset.univ.filter fun τ : cube n → Bool => ∀ x : cube n, x.1 ∈ A → τ x = η x.1
  let Num : ℝ := ∑ σ : cube n → Bool,
    if ∀ x : cube n, x.1 ∈ A → σ x = η x.1 then cubeWeight β n σ else 0
  let Den : ℝ := ∑ σ : cube n → Bool, cubeWeight β n σ
  have hfib : ∑ τ ∈ Good, ∑ σ ∈ Finset.univ.filter (fun σ => clampCube A η n σ = τ),
      cubeWeight β n (clampCube A η n σ) =
      ∑ σ : cube n → Bool, cubeWeight β n (clampCube A η n σ) :=
    Finset.sum_fiberwise_of_maps_to (g := clampCube A η n)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [clampCube, hx]⟩)
      _
  have hsum_clamp : (∑ σ : cube n → Bool, cubeWeight β n (clampCube A η n σ)) ≤
      (2 : ℝ) ^ A.card * Num := by
    rw [← hfib, show Num = ∑ τ ∈ Good, cubeWeight β n τ from (Finset.sum_filter _ _).symm,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hcongr : (∑ σ ∈ Finset.univ.filter (fun σ => clampCube A η n σ = τ),
        cubeWeight β n (clampCube A η n σ)) =
        ((Finset.univ.filter (fun σ => clampCube A η n σ = τ)).card : ℝ) *
          cubeWeight β n τ := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact_mod_cast card_clampCube_fiber_le n A η τ
  have hDen_le : Den ≤ Real.exp (12 * |β| * (A.card : ℝ)) * (2 : ℝ) ^ A.card * Num := by
    calc
      Den ≤ ∑ σ : cube n → Bool,
            Real.exp (12 * |β| * (A.card : ℝ)) * cubeWeight β n (clampCube A η n σ) :=
            Finset.sum_le_sum fun σ _ => cubeWeight_le_clamp β n A η σ
      _ = Real.exp (12 * |β| * (A.card : ℝ)) *
            ∑ σ : cube n → Bool, cubeWeight β n (clampCube A η n σ) := by
            rw [← Finset.mul_sum]
      _ ≤ Real.exp (12 * |β| * (A.card : ℝ)) * ((2 : ℝ) ^ A.card * Num) :=
            mul_le_mul_of_nonneg_left hsum_clamp (Real.exp_pos _).le
      _ = Real.exp (12 * |β| * (A.card : ℝ)) * (2 : ℝ) ^ A.card * Num := by ring
  have hDen_pos : 0 < Den :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hCpos : 0 < Real.exp (12 * |β| * (A.card : ℝ)) * (2 : ℝ) ^ A.card := by positivity
  change (Real.exp (12 * |β| * (A.card : ℝ)) * (2 : ℝ) ^ A.card)⁻¹ ≤ Num / Den
  rw [inv_eq_one_div, div_le_div_iff₀ hCpos hDen_pos]
  linarith

private lemma cylProb_pos {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ)
    (A : Finset Site) (η : Spins) : 0 < μ.real {σ | AgreeOn A η σ} := by
  have hpos : 0 < (Real.exp (12 * |β| * (A.card : ℝ)) * (2 : ℝ) ^ A.card)⁻¹ := by positivity
  exact lt_of_lt_of_le hpos (ge_of_tendsto' (hμ.2 A η) fun n => cube_ratio_ge β n A η)

/-! ### Sigma-algebras generated by spins and finite conditional expectations -/

private lemma spinsOn_le (A : Set Site) :
    spinsOn A ≤ (inferInstance : MeasurableSpace Spins) := by
  refine iSup₂_le fun x _ => ?_
  exact le_iSup_of_le x (MeasurableSpace.comap_mono fun _ _ => MeasurableSet.of_discrete)

private lemma spinsOn_mono {A B : Set Site} (h : A ⊆ B) : spinsOn A ≤ spinsOn B :=
  iSup₂_le fun x hx => le_iSup₂_of_le x (h hx) le_rfl

private lemma spinsOn_iUnion (A : ℕ → Set Site) :
    spinsOn (⋃ n, A n) = ⨆ n, spinsOn (A n) := by
  refine le_antisymm ?_ (iSup_le fun n => spinsOn_mono (Set.subset_iUnion A n))
  refine iSup₂_le fun x hx => ?_
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  exact le_iSup_of_le n (le_iSup₂_of_le x hn le_rfl)

private lemma spinsOn_le_comap_restrict (A : Set Site) :
    spinsOn A ≤ MeasurableSpace.comap (fun σ : Spins => fun x : A => σ x.1) ⊤ := by
  refine iSup₂_le fun x hx => ?_
  intro s hs
  rcases hs with ⟨t, -, rfl⟩
  exact ⟨{p : A → Bool | p ⟨x, hx⟩ ∈ t}, trivial, rfl⟩

private lemma mem_iff_of_measurableSet_spinsOn {A : Set Site} {s : Set Spins}
    (hs : MeasurableSet[spinsOn A] s) {σ τ : Spins} (hστ : ∀ x ∈ A, σ x = τ x) :
    σ ∈ s ↔ τ ∈ s := by
  rcases spinsOn_le_comap_restrict A s hs with ⟨t, -, rfl⟩
  have hreq : (fun x : A => σ x.1) = (fun x : A => τ x.1) := funext fun x => hστ x.1 x.2
  simp [Set.mem_preimage, hreq]

private lemma eq_of_measurable_spinsOn {A : Set Site} {f : Spins → ℝ}
    (hf : Measurable[spinsOn A] f) {σ τ : Spins} (hστ : ∀ x ∈ A, σ x = τ x) :
    f σ = f τ := by
  have h := mem_iff_of_measurableSet_spinsOn (hf (measurableSet_singleton (f σ))) hστ
  exact (Set.mem_singleton_iff.mp (h.mp (Set.mem_singleton (f σ)))).symm

private lemma measurableSet_agreeOn_spinsOn (A : Finset Site) (η : Spins) :
    MeasurableSet[spinsOn (A : Set Site)] {σ | AgreeOn A η σ} := by
  have heq : {σ : Spins | AgreeOn A η σ} =
      ⋂ x ∈ (A : Set Site), (fun σ : Spins => σ x) ⁻¹' {η x} := by
    ext σ
    simp [AgreeOn, eq_comm]
  rw [heq]
  refine MeasurableSet.biInter (Finset.countable_toSet A) fun x hx => ?_
  have hle : MeasurableSpace.comap (fun σ : Spins => σ x) ⊤ ≤ spinsOn (A : Set Site) :=
    le_iSup₂_of_le x hx le_rfl
  exact hle _ ⟨{η x}, trivial, rfl⟩

private lemma measurableSet_agreeOn (A : Finset Site) (η : Spins) :
    MeasurableSet {σ | AgreeOn A η σ} :=
  spinsOn_le (A : Set Site) _ (measurableSet_agreeOn_spinsOn A η)

private lemma isFiniteMeasure_trim_of_le {μ : Measure Spins} [hμ : IsFiniteMeasure μ]
    {m : MeasurableSpace Spins} (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace Spins)) :
    IsFiniteMeasure (μ.trim hm) := by
  refine ⟨?_⟩
  rw [trim_measurableSet_eq hm (@MeasurableSet.univ Spins m)]
  exact hμ.measure_univ_lt_top

private lemma integrable_of_bdd01 {μ : Measure Spins} [IsFiniteMeasure μ]
    {h : Spins → ℝ} (hm : Measurable h) (hb : ∀ σ, 0 ≤ h σ ∧ h σ ≤ 1) :
    Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb σ).1]
    exact (hb σ).2)

private def spliceSub (A : Finset Site) (u : A → Bool) (σ : Spins) : Spins :=
  fun x => if hx : x ∈ A then u ⟨x, hx⟩ else σ x

private def extend (A : Finset Site) (u : A → Bool) : Spins :=
  spliceSub A u fun _ => false

private lemma agreeOn_extend_iff (A : Finset Site) (u : A → Bool) (σ : Spins) :
    AgreeOn A (extend A u) σ ↔ u = fun x : A => σ x.1 := by
  constructor
  · intro h
    funext ⟨x, hx⟩
    have hx' := h x hx
    simp only [extend, spliceSub, dif_pos hx] at hx'
    exact hx'
  · rintro rfl x hx
    simp [extend, spliceSub, hx]

private lemma measurable_of_agreeOn_eq {A : Finset Site} {f : Spins → ℝ}
    (hf : ∀ σ τ, AgreeOn A σ τ → f σ = f τ) : Measurable[spinsOn (A : Set Site)] f := by
  have heq : f = fun σ => ∑ u : A → Bool,
      Set.indicator {τ | AgreeOn A (extend A u) τ} (fun _ => f (extend A u)) σ := by
    funext σ
    let u₀ : A → Bool := fun x => σ x.1
    rw [Finset.sum_eq_single u₀]
    · have h0 : σ ∈ {τ | AgreeOn A (extend A u₀) τ} := (agreeOn_extend_iff A u₀ σ).mpr rfl
      rw [Set.indicator_of_mem h0, hf (extend A u₀) σ h0]
    · intro u _ hne
      have hnot : σ ∉ {τ | AgreeOn A (extend A u) τ} := by
        show ¬ AgreeOn A (extend A u) σ
        rw [agreeOn_extend_iff]
        exact hne
      exact Set.indicator_of_notMem hnot _
    · intro h
      exact absurd (Finset.mem_univ u₀) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun u _ => ?_
  exact measurable_const.indicator (measurableSet_agreeOn_spinsOn A (extend A u))

private lemma setIntegral_union_of_integrable {μ : Measure Spins} {f : Spins → ℝ}
    (hf : Integrable f μ) {s t : Set Spins} (hdisj : Disjoint s t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x in s ∪ t, f x ∂μ = (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ := by
  rw [← integral_indicator (hs.union ht), ← integral_indicator hs, ← integral_indicator ht,
    ← integral_add (hf.indicator hs) (hf.indicator ht)]
  congr 1
  funext x
  by_cases hxs : x ∈ s
  · have hxt : x ∉ t := Set.disjoint_left.mp hdisj hxs
    simp [Set.indicator_of_mem hxs, Set.indicator_of_notMem hxt,
      Set.indicator_of_mem (Set.mem_union_left t hxs)]
  · by_cases hxt : x ∈ t
    · simp [Set.indicator_of_notMem hxs, Set.indicator_of_mem hxt,
        Set.indicator_of_mem (Set.mem_union_right s hxt)]
    · have hxst : x ∉ s ∪ t := fun h => h.elim hxs hxt
      simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxt,
        Set.indicator_of_notMem hxst]

private lemma integral_finset_biUnion_aux {ι : Type*} [DecidableEq ι]
    {μ : Measure Spins} {f : Spins → ℝ} (hf : Integrable f μ)
    (I : Finset ι) (s : ι → Set Spins)
    (hs : ∀ i ∈ I, MeasurableSet (s i))
    (hdisj : Set.PairwiseDisjoint (I : Set ι) s) :
    ∫ x in ⋃ i ∈ I, s i, f x ∂μ = ∑ i ∈ I, ∫ x in s i, f x ∂μ := by
  induction I using Finset.induction with
  | empty => simp
  | @insert a I ha ih =>
    have hunion : (⋃ i ∈ insert a I, s i) = s a ∪ ⋃ i ∈ I, s i := by
      ext x
      simp
    have hdisj' : Disjoint (s a) (⋃ i ∈ I, s i) := by
      refine Set.disjoint_left.mpr fun x hxa hxI => ?_
      rcases Set.mem_iUnion₂.mp hxI with ⟨i, hi, hxi⟩
      exact Set.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a I))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi)))
        hxa hxi
    have hmI : MeasurableSet (⋃ i ∈ I, s i) :=
      MeasurableSet.biUnion (Finset.countable_toSet I) fun i hi =>
        hs i (Finset.mem_insert_of_mem hi)
    rw [hunion, Finset.sum_insert ha,
      setIntegral_union_of_integrable hf hdisj' (hs a (Finset.mem_insert_self a I)) hmI,
      ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I)))]

private noncomputable def finCond (μ : Measure Spins) (N : Finset Site) (h : Spins → ℝ) :
    Spins → ℝ :=
  fun σ => (∫ τ in {τ | AgreeOn N σ τ}, h τ ∂μ) / μ.real {τ | AgreeOn N σ τ}

private lemma agreeOn_set_eq {N : Finset Site} {σ τ : Spins} (hστ : AgreeOn N σ τ) :
    {ω | AgreeOn N σ ω} = {ω | AgreeOn N τ ω} := by
  ext ω
  exact ⟨fun h x hx => (hστ x hx).symm.trans (h x hx), fun h x hx => (hστ x hx).trans (h x hx)⟩

private lemma finCond_ae_eq_condExp {μ : Measure Spins} [IsProbabilityMeasure μ]
    (N : Finset Site) (hpos : ∀ η : Spins, 0 < μ.real {σ | AgreeOn N η σ})
    {h : Spins → ℝ} (hh : Integrable h μ) :
    finCond μ N h =ᵐ[μ] μ[h | spinsOn (N : Set Site)] := by
  have hm : spinsOn (N : Set Site) ≤ (MeasurableSpace.pi : MeasurableSpace Spins) :=
    spinsOn_le (N : Set Site)
  haveI : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim_of_le hm
  have hdep : ∀ σ τ, AgreeOn N σ τ → finCond μ N h σ = finCond μ N h τ := fun σ τ hστ => by
    simp only [finCond, agreeOn_set_eq hστ]
  have hmeas_m : Measurable[spinsOn (N : Set Site)] (finCond μ N h) :=
    measurable_of_agreeOn_eq hdep
  have hmeas : Measurable (finCond μ N h) := hmeas_m.mono hm le_rfl
  have hfc_int : Integrable (finCond μ N h) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (∑ u : N → Bool, ‖finCond μ N h (extend N u)‖) (ae_of_all μ fun σ => ?_)
    let u₀ : N → Bool := fun x => σ x.1
    have h0 : AgreeOn N (extend N u₀) σ := (agreeOn_extend_iff N u₀ σ).mpr rfl
    rw [← hdep (extend N u₀) σ h0]
    exact Finset.single_le_sum
      (fun u _ => norm_nonneg (finCond μ N h (extend N u))) (Finset.mem_univ u₀)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
    (fun s _ _ => hfc_int.integrableOn) (fun s _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => ?_) hmeas_m.stronglyMeasurable.aestronglyMeasurable
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hm hh hs]
  classical
  let I : Finset (N → Bool) := Finset.univ.filter fun u => extend N u ∈ s
  have hs_eq : s = ⋃ u ∈ I, {σ | AgreeOn N (extend N u) σ} := by
    ext σ
    simp only [Set.mem_iUnion, exists_prop, Set.mem_setOf_eq, I, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hσ
      refine ⟨fun x => σ x.1, ?_, (agreeOn_extend_iff N (fun x => σ x.1) σ).mpr rfl⟩
      have h0 : AgreeOn N (extend N (fun x => σ x.1)) σ :=
        (agreeOn_extend_iff N (fun x => σ x.1) σ).mpr rfl
      exact (mem_iff_of_measurableSet_spinsOn hs fun x hx =>
        h0 x (Finset.mem_coe.mp hx)).mpr hσ
    · rintro ⟨u, hu, hσ⟩
      exact (mem_iff_of_measurableSet_spinsOn hs fun x hx =>
        hσ x (Finset.mem_coe.mp hx)).mp hu
  have hdisj : Set.PairwiseDisjoint (I : Set (N → Bool))
      (fun u => {σ | AgreeOn N (extend N u) σ}) := by
    intro u₁ _ u₂ _ hne
    refine Set.disjoint_left.mpr fun σ h₁ h₂ => hne ?_
    change AgreeOn N (extend N u₁) σ at h₁
    change AgreeOn N (extend N u₂) σ at h₂
    rw [agreeOn_extend_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  rw [hs_eq,
    integral_finset_biUnion_aux hfc_int I _ (fun u _ => measurableSet_agreeOn N _) hdisj,
    integral_finset_biUnion_aux hh I _ (fun u _ => measurableSet_agreeOn N _) hdisj]
  refine Finset.sum_congr rfl fun u _ => ?_
  let C : Set Spins := {σ | AgreeOn N (extend N u) σ}
  have hcongr : ∫ σ in C, finCond μ N h σ ∂μ =
      ∫ _ in C, finCond μ N h (extend N u) ∂μ :=
    setIntegral_congr_fun (measurableSet_agreeOn N (extend N u)) fun σ hσ =>
      (hdep (extend N u) σ hσ).symm
  change ∫ σ in C, finCond μ N h σ ∂μ = ∫ σ in C, h σ ∂μ
  rw [hcongr, setIntegral_const, smul_eq_mul]
  change μ.real C * ((∫ τ in C, h τ ∂μ) / μ.real C) = ∫ σ in C, h σ ∂μ
  have hC : μ.real C ≠ 0 := (hpos (extend N u)).ne'
  rw [mul_comm, div_mul_cancel₀ _ hC]

/-! ### Step 1: Finite `U`, `V`, `N` -/

private lemma setIntegral_agreeOn_of_depends {μ : Measure Spins} [IsProbabilityMeasure μ]
    {A N : Finset Site} (hAN : Disjoint A N) {h : Spins → ℝ}
    (hh_int : Integrable h μ) (hh_dep : ∀ σ τ, AgreeOn A σ τ → h σ = h τ) (σ : Spins) :
    ∫ τ in {τ | AgreeOn N σ τ}, h τ ∂μ =
      ∑ u : A → Bool, h (spliceSub A u σ) * μ.real {τ | AgreeOn (A ∪ N) (spliceSub A u σ) τ} := by
  let s (u : A → Bool) : Set Spins := {τ | AgreeOn (A ∪ N) (spliceSub A u σ) τ}
  have hEq : {τ | AgreeOn N σ τ} = ⋃ u ∈ (Finset.univ : Finset (A → Bool)), s u := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, s]
    constructor
    · intro hτ
      refine ⟨fun x => τ x.1, fun x hx => ?_⟩
      rcases Finset.mem_union.mp hx with hxA | hxN
      · simp [spliceSub, hxA]
      · have hnot : x ∉ A := Finset.disjoint_right.mp hAN hxN
        simp [spliceSub, hnot, hτ x hxN]
    · rintro ⟨u, hu⟩ x hxN
      have hnot : x ∉ A := Finset.disjoint_right.mp hAN hxN
      have hx := hu x (Finset.mem_union_right A hxN)
      simpa [spliceSub, hnot] using hx
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (A → Bool)) s := by
    intro u₁ _ u₂ _ hne
    refine Set.disjoint_left.mpr fun τ h₁ h₂ => hne ?_
    funext ⟨x, hx⟩
    have hx₁ := h₁ x (Finset.mem_union_left N hx)
    have hx₂ := h₂ x (Finset.mem_union_left N hx)
    simp only [spliceSub, dif_pos hx] at hx₁ hx₂
    exact hx₁.trans hx₂.symm
  rw [hEq, integral_finset_biUnion_aux hh_int Finset.univ s
    (fun u _ => measurableSet_agreeOn (A ∪ N) _) hdisj]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcongr : ∫ τ in s u, h τ ∂μ = ∫ _ in s u, h (spliceSub A u σ) ∂μ :=
    setIntegral_congr_fun (measurableSet_agreeOn (A ∪ N) _) fun τ hτ =>
      (hh_dep (spliceSub A u σ) τ fun x hx => hτ x (Finset.mem_union_left N hx)).symm
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]

private lemma setIntegral_agreeOn_prod {μ : Measure Spins} [IsProbabilityMeasure μ]
    {U V N : Finset Site} (hUV : Disjoint U V) (hUN : Disjoint U N) (hVN : Disjoint V N)
    {f g : Spins → ℝ} (hfg_int : Integrable (fun τ => f τ * g τ) μ)
    (hf_dep : ∀ σ τ, AgreeOn U σ τ → f σ = f τ)
    (hg_dep : ∀ σ τ, AgreeOn V σ τ → g σ = g τ) (σ : Spins) :
    ∫ τ in {τ | AgreeOn N σ τ}, f τ * g τ ∂μ =
      ∑ u : U → Bool, ∑ v : V → Bool,
        (f (spliceSub U u σ) * g (spliceSub V v σ)) *
          μ.real {τ | AgreeOn (U ∪ V ∪ N) (spliceSub U u (spliceSub V v σ)) τ} := by
  let s (q : (U → Bool) × (V → Bool)) : Set Spins :=
    {τ | AgreeOn (U ∪ V ∪ N) (spliceSub U q.1 (spliceSub V q.2 σ)) τ}
  have hEq : {τ | AgreeOn N σ τ} =
      ⋃ q ∈ (Finset.univ : Finset ((U → Bool) × (V → Bool))), s q := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, s]
    constructor
    · intro hτ
      refine ⟨(fun x => τ x.1, fun y => τ y.1), fun x hx => ?_⟩
      rcases Finset.mem_union.mp hx with hxUV | hxN
      · rcases Finset.mem_union.mp hxUV with hxU | hxV
        · simp [spliceSub, hxU]
        · have hnotU : x ∉ U := Finset.disjoint_right.mp hUV hxV
          simp [spliceSub, hnotU, hxV]
      · have hnotU : x ∉ U := Finset.disjoint_right.mp hUN hxN
        have hnotV : x ∉ V := Finset.disjoint_right.mp hVN hxN
        simp [spliceSub, hnotU, hnotV, hτ x hxN]
    · rintro ⟨q, hq⟩ x hxN
      have hnotU : x ∉ U := Finset.disjoint_right.mp hUN hxN
      have hnotV : x ∉ V := Finset.disjoint_right.mp hVN hxN
      have hx := hq x (Finset.mem_union_right (U ∪ V) hxN)
      simpa [spliceSub, hnotU, hnotV] using hx
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ((U → Bool) × (V → Bool))) s := by
    intro q₁ _ q₂ _ hne
    refine Set.disjoint_left.mpr fun τ h₁ h₂ => hne ?_
    ext x
    · have hx₁ := h₁ x.1 (Finset.mem_union_left N (Finset.mem_union_left V x.2))
      have hx₂ := h₂ x.1 (Finset.mem_union_left N (Finset.mem_union_left V x.2))
      simp only [spliceSub, dif_pos x.2] at hx₁ hx₂
      exact hx₁.trans hx₂.symm
    · have hnotU : x.1 ∉ U := Finset.disjoint_right.mp hUV x.2
      have hx₁ := h₁ x.1 (Finset.mem_union_left N (Finset.mem_union_right U x.2))
      have hx₂ := h₂ x.1 (Finset.mem_union_left N (Finset.mem_union_right U x.2))
      simp only [spliceSub, dif_neg hnotU, dif_pos x.2] at hx₁ hx₂
      exact hx₁.trans hx₂.symm
  rw [hEq, integral_finset_biUnion_aux hfg_int Finset.univ s
    (fun q _ => measurableSet_agreeOn (U ∪ V ∪ N) _) hdisj, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hcongr : ∫ τ in s (u, v), f τ * g τ ∂μ =
      ∫ _ in s (u, v), f (spliceSub U u σ) * g (spliceSub V v σ) ∂μ := by
    refine setIntegral_congr_fun (measurableSet_agreeOn (U ∪ V ∪ N) _) fun τ hτ => ?_
    have hfτ : f (spliceSub U u σ) = f τ := hf_dep _ _ fun x hx => by
      have h := hτ x (Finset.mem_union_left N (Finset.mem_union_left V hx))
      simpa [spliceSub, hx] using h
    have hgτ : g (spliceSub V v σ) = g τ := hg_dep _ _ fun y hy => by
      have hnotU : y ∉ U := Finset.disjoint_right.mp hUV hy
      have h := hτ y (Finset.mem_union_left N (Finset.mem_union_right U hy))
      simpa [spliceSub, hnotU, hy] using h
    rw [hfτ, hgτ]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]

private lemma pinsBulk_ratio_bounds {S : ScalingSequence} {k : ℕ} {d C ν : ℝ}
    (h : S.PinsBulk k d C ν) {p : ℕ} {U V N : Finset Site}
    (hUV : Disjoint U V) (hUN : Disjoint U N) (hVN : Disjoint V N)
    (hcov : CoveredBy (S.R k) p (U : Set Site))
    (hdist : ∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ)) (η : Spins) :
    let δ := C * p * Real.exp (-(ν * d))
    let μ := S.μ k
    Real.exp (-δ) * ((μ.real {σ | AgreeOn (U ∪ N) η σ} / μ.real {σ | AgreeOn N η σ}) *
        (μ.real {σ | AgreeOn (V ∪ N) η σ} / μ.real {σ | AgreeOn N η σ})) ≤
      μ.real {σ | AgreeOn (U ∪ V ∪ N) η σ} / μ.real {σ | AgreeOn N η σ} ∧
    μ.real {σ | AgreeOn (U ∪ V ∪ N) η σ} / μ.real {σ | AgreeOn N η σ} ≤
      Real.exp δ * ((μ.real {σ | AgreeOn (U ∪ N) η σ} / μ.real {σ | AgreeOn N η σ}) *
        (μ.real {σ | AgreeOn (V ∪ N) η σ} / μ.real {σ | AgreeOn N η σ})) := by
  dsimp only
  set μ := S.μ k
  set δ := C * p * Real.exp (-(ν * d))
  set pUVN := μ.real {σ | AgreeOn (U ∪ V ∪ N) η σ}
  set pN := μ.real {σ | AgreeOn N η σ}
  set pUN := μ.real {σ | AgreeOn (U ∪ N) η σ}
  set pVN := μ.real {σ | AgreeOn (V ∪ N) η σ}
  have hpUVN : 0 < pUVN := cylProb_pos (S.bulk k) (U ∪ V ∪ N) η
  have hpN : 0 < pN := cylProb_pos (S.bulk k) N η
  have hpUN : 0 < pUN := cylProb_pos (S.bulk k) (U ∪ N) η
  have hpVN : 0 < pVN := cylProb_pos (S.bulk k) (V ∪ N) η
  set r := pUVN * pN / (pUN * pVN)
  have hr_pos : 0 < r := by positivity
  have hlog : |Real.log r| ≤ δ := h p U V N hUV hUN hVN hcov hdist η
  rcases abs_le.mp hlog with ⟨hlo, hhi⟩
  have hr_lo : Real.exp (-δ) ≤ r := by
    simpa [Real.exp_log hr_pos] using Real.exp_le_exp.mpr hlo
  have hr_hi : r ≤ Real.exp δ := by
    simpa [Real.exp_log hr_pos] using Real.exp_le_exp.mpr hhi
  have hfac_pos : 0 ≤ (pUN / pN) * (pVN / pN) := by positivity
  have hid : r * ((pUN / pN) * (pVN / pN)) = pUVN / pN := by
    dsimp only [r]
    field_simp [hpN.ne', hpUN.ne', hpVN.ne']
  constructor
  · rw [← hid]
    exact mul_le_mul_of_nonneg_right hr_lo hfac_pos
  · rw [← hid]
    exact mul_le_mul_of_nonneg_right hr_hi hfac_pos

private lemma pins_finite_finCond {S : ScalingSequence} {k : ℕ} {d C ν : ℝ}
    (h : S.PinsBulk k d C ν) {p : ℕ} {U V N : Finset Site}
    (hUV : Disjoint U V) (hUN : Disjoint U N) (hVN : Disjoint V N)
    (hcov : CoveredBy (S.R k) p (U : Set Site))
    (hdist : ∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ))
    {f g : Spins → ℝ} (hf_meas : Measurable[spinsOn (U : Set Site)] f)
    (hg_meas : Measurable[spinsOn (V : Set Site)] g)
    (hf_bdd : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (hg_bdd : ∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) (σ : Spins) :
    let δ := C * p * Real.exp (-(ν * d))
    let μ := S.μ k
    finCond μ N (fun τ => f τ * g τ) σ ≤
      Real.exp δ * (finCond μ N f σ * finCond μ N g σ) ∧
    Real.exp (-δ) * (finCond μ N f σ * finCond μ N g σ) ≤
      finCond μ N (fun τ => f τ * g τ) σ := by
  dsimp only
  set μ := S.μ k
  haveI : IsProbabilityMeasure μ := (S.bulk k).1
  set δ := C * p * Real.exp (-(ν * d))
  have hf_int : Integrable f μ :=
    integrable_of_bdd01 (hf_meas.mono (spinsOn_le _) le_rfl) hf_bdd
  have hg_int : Integrable g μ :=
    integrable_of_bdd01 (hg_meas.mono (spinsOn_le _) le_rfl) hg_bdd
  have hfg_int : Integrable (fun τ => f τ * g τ) μ :=
    integrable_of_bdd01 ((hf_meas.mono (spinsOn_le _) le_rfl).mul
      (hg_meas.mono (spinsOn_le _) le_rfl))
      fun τ => ⟨mul_nonneg (hf_bdd τ).1 (hg_bdd τ).1,
        by nlinarith [(hf_bdd τ).1, (hf_bdd τ).2, (hg_bdd τ).1, (hg_bdd τ).2]⟩
  have hf_dep : ∀ σ₁ σ₂, AgreeOn U σ₁ σ₂ → f σ₁ = f σ₂ := fun σ₁ σ₂ h12 =>
    eq_of_measurable_spinsOn hf_meas fun x hx => h12 x (Finset.mem_coe.mp hx)
  have hg_dep : ∀ σ₁ σ₂, AgreeOn V σ₁ σ₂ → g σ₁ = g σ₂ := fun σ₁ σ₂ h12 =>
    eq_of_measurable_spinsOn hg_meas fun x hx => h12 x (Finset.mem_coe.mp hx)
  have hfc_f : finCond μ N f σ = ∑ u : U → Bool,
      f (spliceSub U u σ) * (μ.real {τ | AgreeOn (U ∪ N) (spliceSub U u σ) τ} /
        μ.real {τ | AgreeOn N σ τ}) := by
    unfold finCond
    rw [setIntegral_agreeOn_of_depends hUN hf_int hf_dep σ, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => mul_div_assoc _ _ _
  have hfc_g : finCond μ N g σ = ∑ v : V → Bool,
      g (spliceSub V v σ) * (μ.real {τ | AgreeOn (V ∪ N) (spliceSub V v σ) τ} /
        μ.real {τ | AgreeOn N σ τ}) := by
    unfold finCond
    rw [setIntegral_agreeOn_of_depends hVN hg_int hg_dep σ, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => mul_div_assoc _ _ _
  have hfc_fg : finCond μ N (fun τ => f τ * g τ) σ =
      ∑ u : U → Bool, ∑ v : V → Bool,
        (f (spliceSub U u σ) * g (spliceSub V v σ)) *
          (μ.real {τ | AgreeOn (U ∪ V ∪ N) (spliceSub U u (spliceSub V v σ)) τ} /
            μ.real {τ | AgreeOn N σ τ}) := by
    unfold finCond
    rw [setIntegral_agreeOn_prod hUV hUN hVN hfg_int hf_dep hg_dep σ, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => mul_div_assoc _ _ _
  have hprod : finCond μ N f σ * finCond μ N g σ =
      ∑ u : U → Bool, ∑ v : V → Bool,
        (f (spliceSub U u σ) * g (spliceSub V v σ)) *
          ((μ.real {τ | AgreeOn (U ∪ N) (spliceSub U u σ) τ} / μ.real {τ | AgreeOn N σ τ}) *
            (μ.real {τ | AgreeOn (V ∪ N) (spliceSub V v σ) τ} / μ.real {τ | AgreeOn N σ τ})) := by
    rw [hfc_f, hfc_g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hterm_bounds (u : U → Bool) (v : V → Bool) :
      Real.exp (-δ) * ((μ.real {τ | AgreeOn (U ∪ N) (spliceSub U u σ) τ} /
          μ.real {τ | AgreeOn N σ τ}) *
          (μ.real {τ | AgreeOn (V ∪ N) (spliceSub V v σ) τ} /
            μ.real {τ | AgreeOn N σ τ})) ≤
        μ.real {τ | AgreeOn (U ∪ V ∪ N) (spliceSub U u (spliceSub V v σ)) τ} /
          μ.real {τ | AgreeOn N σ τ} ∧
      μ.real {τ | AgreeOn (U ∪ V ∪ N) (spliceSub U u (spliceSub V v σ)) τ} /
          μ.real {τ | AgreeOn N σ τ} ≤
        Real.exp δ * ((μ.real {τ | AgreeOn (U ∪ N) (spliceSub U u σ) τ} /
            μ.real {τ | AgreeOn N σ τ}) *
            (μ.real {τ | AgreeOn (V ∪ N) (spliceSub V v σ) τ} /
              μ.real {τ | AgreeOn N σ τ})) := by
    let η := spliceSub U u (spliceSub V v σ)
    have hUN_eq : {τ | AgreeOn (U ∪ N) η τ} = {τ | AgreeOn (U ∪ N) (spliceSub U u σ) τ} := by
      refine agreeOn_set_eq fun x hx => ?_
      rcases Finset.mem_union.mp hx with hxU | hxN
      · simp [η, spliceSub, hxU]
      · have hnotU : x ∉ U := Finset.disjoint_right.mp hUN hxN
        have hnotV : x ∉ V := Finset.disjoint_right.mp hVN hxN
        simp [η, spliceSub, hnotU, hnotV]
    have hVN_eq : {τ | AgreeOn (V ∪ N) η τ} = {τ | AgreeOn (V ∪ N) (spliceSub V v σ) τ} := by
      refine agreeOn_set_eq fun x hx => ?_
      rcases Finset.mem_union.mp hx with hxV | hxN
      · have hnotU : x ∉ U := Finset.disjoint_right.mp hUV hxV
        simp [η, spliceSub, hnotU, hxV]
      · have hnotU : x ∉ U := Finset.disjoint_right.mp hUN hxN
        have hnotV : x ∉ V := Finset.disjoint_right.mp hVN hxN
        simp [η, spliceSub, hnotU, hnotV]
    have hN_eq : {τ | AgreeOn N η τ} = {τ | AgreeOn N σ τ} := by
      refine agreeOn_set_eq fun x hxN => ?_
      have hnotU : x ∉ U := Finset.disjoint_right.mp hUN hxN
      have hnotV : x ∉ V := Finset.disjoint_right.mp hVN hxN
      simp [η, spliceSub, hnotU, hnotV]
    simpa only [hUN_eq, hVN_eq, hN_eq] using
      pinsBulk_ratio_bounds h hUV hUN hVN hcov hdist η
  constructor
  · rw [hfc_fg, hprod, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hnn : 0 ≤ f (spliceSub U u σ) * g (spliceSub V v σ) :=
      mul_nonneg (hf_bdd _).1 (hg_bdd _).1
    have hle := mul_le_mul_of_nonneg_left (hterm_bounds u v).2 hnn
    linarith
  · rw [hfc_fg, hprod, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hnn : 0 ≤ f (spliceSub U u σ) * g (spliceSub V v σ) :=
      mul_nonneg (hf_bdd _).1 (hg_bdd _).1
    have hle := mul_le_mul_of_nonneg_left (hterm_bounds u v).1 hnn
    linarith

/-! ### Conditional expectation bounds and Lévy's upward theorem -/

private lemma condExp_bdd01_ae {μ : Measure Spins} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Spins} (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace Spins))
    {h : Spins → ℝ} (hh_int : Integrable h μ) (hh_bdd : ∀ σ, 0 ≤ h σ ∧ h σ ≤ 1) :
    ∀ᵐ σ ∂μ, 0 ≤ μ[h | m] σ ∧ μ[h | m] σ ≤ 1 := by
  haveI : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim_of_le hm
  have h0 : 0 ≤ᵐ[μ] μ[h | m] := condExp_nonneg (ae_of_all μ fun σ => (hh_bdd σ).1)
  have h1_eq : μ[fun _ : Spins => (1 : ℝ) | m] = fun _ => (1 : ℝ) :=
    condExp_of_stronglyMeasurable hm stronglyMeasurable_const (integrable_const 1)
  have h1_le : μ[h | m] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    rw [← h1_eq]
    exact condExp_mono hh_int (integrable_const 1) (ae_of_all μ fun σ => (hh_bdd σ).2)
  filter_upwards [h0, h1_le] with σ hσ0 hσ1
  exact ⟨hσ0, hσ1⟩

private lemma condExp_iSup_tendsto_ae (μ : Measure Spins) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Spins)) (h : Spins → ℝ) :
    ∀ᵐ σ ∂μ, Tendsto (fun n => μ[h | ℱ n] σ) atTop (nhds (μ[h | ⨆ n, ℱ n] σ)) :=
  MeasureTheory.tendsto_ae_condExp h

/-! ### Exhausting countable sets of sites by cubes -/

private noncomputable def exhaustFinset (A : Set Site) (n : ℕ) : Finset Site :=
  by classical exact (cube n).filter fun x => x ∈ A

private lemma cube_mono : Monotone cube := by
  intro m n hmn x hx
  simp only [cube, Finset.mem_product, Finset.mem_Icc] at hx ⊢
  have h : (m : ℤ) ≤ n := Int.ofNat_le.mpr hmn
  omega

private lemma exhaustFinset_mono (A : Set Site) : Monotone (exhaustFinset A) := by
  intro m n hmn x hx
  simp only [exhaustFinset, Finset.mem_filter] at hx ⊢
  exact ⟨cube_mono hmn hx.1, hx.2⟩

private lemma exhaustFinset_subset (A : Set Site) (n : ℕ) :
    (exhaustFinset A n : Set Site) ⊆ A := by
  intro x hx
  simp only [exhaustFinset, Finset.mem_coe, Finset.mem_filter] at hx
  exact hx.2

private lemma iUnion_exhaustFinset (A : Set Site) :
    (⋃ n : ℕ, (exhaustFinset A n : Set Site)) = A := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n => exhaustFinset_subset A n) ?_
  intro x hx
  let n := max x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)
  have h1 : (x.1.natAbs : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have h2 : (x.2.1.natAbs : ℤ) ≤ (n : ℤ) :=
    Int.ofNat_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
  have h3 : (x.2.2.natAbs : ℤ) ≤ (n : ℤ) :=
    Int.ofNat_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  simp only [exhaustFinset, Finset.mem_coe, Finset.mem_filter, cube, Finset.mem_product,
    Finset.mem_Icc]
  refine ⟨⟨?_, ?_, ?_⟩, hx⟩ <;> omega

private noncomputable def exhaustFiltration (A : Set Site) :
    Filtration ℕ (inferInstance : MeasurableSpace Spins) where
  seq n := spinsOn (exhaustFinset A n : Set Site)
  mono' _ _ hmn := spinsOn_mono (Finset.coe_subset.mpr (exhaustFinset_mono A hmn))
  le' n := spinsOn_le (exhaustFinset A n : Set Site)

private lemma iSup_exhaustFiltration (A : Set Site) :
    (⨆ n, exhaustFiltration A n) = spinsOn A := by
  change (⨆ n, spinsOn (exhaustFinset A n : Set Site)) = spinsOn A
  rw [← spinsOn_iUnion, iUnion_exhaustFinset]

/-! ### Step 2: Infinite `V`, finite `N` -/

private lemma pins_infV_finN {S : ScalingSequence} {k : ℕ} {d C ν : ℝ}
    (h : S.PinsBulk k d C ν) {p : ℕ} {U N : Finset Site} {V : Set Site}
    (hUV : Disjoint (U : Set Site) V) (hUN : Disjoint U N)
    (hVN : Disjoint V (N : Set Site))
    (hcov : CoveredBy (S.R k) p (U : Set Site))
    (hdist : ∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ))
    {f g : Spins → ℝ} (hf_meas : Measurable[spinsOn (U : Set Site)] f)
    (hg_meas : Measurable[spinsOn V] g)
    (hf_bdd : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (hg_bdd : ∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) :
    let δ := C * p * Real.exp (-(ν * d))
    let μ := S.μ k
    (μ[fun σ => f σ * g σ | spinsOn (N : Set Site)] ≤ᵐ[μ]
      fun σ => Real.exp δ * (μ[f | spinsOn (N : Set Site)] σ *
        μ[g | spinsOn (N : Set Site)] σ)) ∧
    ((fun σ => Real.exp (-δ) * (μ[f | spinsOn (N : Set Site)] σ *
        μ[g | spinsOn (N : Set Site)] σ)) ≤ᵐ[μ]
      μ[fun σ => f σ * g σ | spinsOn (N : Set Site)]) := by
  dsimp only
  set μ := S.μ k
  haveI : IsProbabilityMeasure μ := (S.bulk k).1
  set δ := C * p * Real.exp (-(ν * d))
  let ℱ := exhaustFiltration V
  have hf_m : Measurable f := hf_meas.mono (spinsOn_le _) le_rfl
  have hg_m : Measurable g := hg_meas.mono (spinsOn_le _) le_rfl
  have hf_int : Integrable f μ := integrable_of_bdd01 hf_m hf_bdd
  have hg_int : Integrable g μ := integrable_of_bdd01 hg_m hg_bdd
  have hfg_int : Integrable (fun σ => f σ * g σ) μ :=
    integrable_of_bdd01 (hf_m.mul hg_m) fun σ =>
      ⟨mul_nonneg (hf_bdd σ).1 (hg_bdd σ).1,
        by nlinarith [(hf_bdd σ).1, (hf_bdd σ).2, (hg_bdd σ).1, (hg_bdd σ).2]⟩
  let g' : ℕ → Spins → ℝ := fun j σ => max 0 (min 1 (μ[g | ℱ j] σ))
  have hg'_bdd (j : ℕ) (σ : Spins) : 0 ≤ g' j σ ∧ g' j σ ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg'_meas (j : ℕ) : Measurable[spinsOn (exhaustFinset V j : Set Site)] (g' j) :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hg'_ae (j : ℕ) : g' j =ᵐ[μ] μ[g | ℱ j] := by
    filter_upwards [condExp_bdd01_ae (ℱ.le j) hg_int hg_bdd] with σ hσ
    simp only [g', min_eq_right hσ.2, max_eq_right hσ.1]
  have hg_str : StronglyMeasurable[⨆ j, ℱ j] g := by
    change StronglyMeasurable[⨆ j, exhaustFiltration V j] g
    rw [iSup_exhaustFiltration V]
    exact hg_meas.stronglyMeasurable
  have h_levy : ∀ᵐ τ ∂μ, Tendsto (fun j => μ[g | ℱ j] τ) atTop (nhds (g τ)) :=
    hg_int.tendsto_ae_condExp hg_str
  have hg'_tendsto : ∀ᵐ τ ∂μ, Tendsto (fun j => g' j τ) atTop (nhds (g τ)) := by
    filter_upwards [h_levy, ae_all_iff.mpr hg'_ae] with τ hτ heq
    simpa only [heq] using hτ
  have hpw (σ : Spins) :
      finCond μ N (fun τ => f τ * g τ) σ ≤
        Real.exp δ * (finCond μ N f σ * finCond μ N g σ) ∧
      Real.exp (-δ) * (finCond μ N f σ * finCond μ N g σ) ≤
        finCond μ N (fun τ => f τ * g τ) σ := by
    let C : Set Spins := {τ | AgreeOn N σ τ}
    have h_int_g : Tendsto (fun j => ∫ τ in C, g' j τ ∂μ) atTop (nhds (∫ τ in C, g τ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun j => ((hg'_meas j).mono (spinsOn_le _) le_rfl).aestronglyMeasurable)
        (integrable_const 1)
        (fun j => ae_of_all _ fun τ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg'_bdd j τ).1]
          exact (hg'_bdd j τ).2)
        (ae_restrict_of_ae hg'_tendsto)
    have h_int_fg : Tendsto (fun j => ∫ τ in C, f τ * g' j τ ∂μ) atTop
        (nhds (∫ τ in C, f τ * g τ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun j => (hf_m.mul ((hg'_meas j).mono (spinsOn_le _) le_rfl)).aestronglyMeasurable)
        (integrable_const 1)
        (fun j => ae_of_all _ fun τ => by
          have hnn : 0 ≤ f τ * g' j τ := mul_nonneg (hf_bdd τ).1 (hg'_bdd j τ).1
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          nlinarith [(hf_bdd τ).1, (hf_bdd τ).2, (hg'_bdd j τ).1, (hg'_bdd j τ).2])
        (ae_restrict_of_ae (hg'_tendsto.mono fun τ hτ => hτ.const_mul (f τ)))
    have h_fc_g : Tendsto (fun j => finCond μ N (g' j) σ) atTop (nhds (finCond μ N g σ)) :=
      h_int_g.div_const (μ.real C)
    have h_fc_fg : Tendsto (fun j => finCond μ N (fun τ => f τ * g' j τ) σ) atTop
        (nhds (finCond μ N (fun τ => f τ * g τ) σ)) :=
      h_int_fg.div_const (μ.real C)
    have hfin (j : ℕ) := pins_finite_finCond h
      (Finset.disjoint_coe.mp (hUV.mono_right (exhaustFinset_subset V j))) hUN
      (Finset.disjoint_coe.mp (hVN.mono_left (exhaustFinset_subset V j))) hcov
      (fun x hx y hy => hdist x hx y (exhaustFinset_subset V j hy))
      hf_meas (hg'_meas j) hf_bdd (hg'_bdd j) σ
    constructor
    · exact le_of_tendsto_of_tendsto' h_fc_fg
        ((h_fc_g.const_mul (finCond μ N f σ)).const_mul (Real.exp δ)) fun j => (hfin j).1
    · exact le_of_tendsto_of_tendsto'
        ((h_fc_g.const_mul (finCond μ N f σ)).const_mul (Real.exp (-δ))) h_fc_fg
        fun j => (hfin j).2
  have hposN : ∀ η : Spins, 0 < μ.real {σ | AgreeOn N η σ} := cylProb_pos (S.bulk k) N
  have hce_fg := finCond_ae_eq_condExp N hposN hfg_int
  have hce_f := finCond_ae_eq_condExp N hposN hf_int
  have hce_g := finCond_ae_eq_condExp N hposN hg_int
  constructor
  · filter_upwards [hce_fg, hce_f, hce_g] with σ hfg hf hg
    rw [← hfg, ← hf, ← hg]
    exact (hpw σ).1
  · filter_upwards [hce_fg, hce_f, hce_g] with σ hfg hf hg
    rw [← hfg, ← hf, ← hg]
    exact (hpw σ).2

/-! ### Main theorem: Step 3 (infinite `V` and `N`) -/

/-- **From finite to infinite sets.** The bound for finite sets `V` and `N` gives the bound for the conditional
expectations given infinitely many spins. -/
theorem pins_infinite_of_finite (S : ScalingSequence) (k : ℕ) (d C ν : ℝ) (hC : 0 ≤ C)
    (h : S.PinsBulk k d C ν) : S.PinsBulkInfinite k d C ν := by
  let _ := hC
  intro p U V N hUV hUN hVN hcov hdist f g hf_meas hg_meas hf_bdd hg_bdd
  dsimp only
  set μ := S.μ k
  haveI : IsProbabilityMeasure μ := (S.bulk k).1
  set δ := C * p * Real.exp (-(ν * d))
  let ℱ := exhaustFiltration N
  have hstep (i : ℕ) := pins_infV_finN h hUV
    (Finset.disjoint_coe.mp (hUN.mono_right (exhaustFinset_subset N i)))
    (hVN.mono_right (exhaustFinset_subset N i)) hcov hdist hf_meas hg_meas hf_bdd hg_bdd
  have hall_hi : ∀ᵐ σ ∂μ, ∀ i,
      μ[fun τ => f τ * g τ | ℱ i] σ ≤
        Real.exp δ * (μ[f | ℱ i] σ * μ[g | ℱ i] σ) :=
    ae_all_iff.mpr fun i => (hstep i).1
  have hall_lo : ∀ᵐ σ ∂μ, ∀ i,
      Real.exp (-δ) * (μ[f | ℱ i] σ * μ[g | ℱ i] σ) ≤
        μ[fun τ => f τ * g τ | ℱ i] σ :=
    ae_all_iff.mpr fun i => (hstep i).2
  have ht_fg : ∀ᵐ σ ∂μ, Tendsto (fun i => μ[fun τ => f τ * g τ | ℱ i] σ) atTop
      (nhds (μ[fun τ => f τ * g τ | spinsOn N] σ)) := by
    have ht := condExp_iSup_tendsto_ae μ ℱ (fun τ => f τ * g τ)
    rw [iSup_exhaustFiltration N] at ht
    exact ht
  have ht_f : ∀ᵐ σ ∂μ, Tendsto (fun i => μ[f | ℱ i] σ) atTop (nhds (μ[f | spinsOn N] σ)) := by
    have ht := condExp_iSup_tendsto_ae μ ℱ f
    rw [iSup_exhaustFiltration N] at ht
    exact ht
  have ht_g : ∀ᵐ σ ∂μ, Tendsto (fun i => μ[g | ℱ i] σ) atTop (nhds (μ[g | spinsOn N] σ)) := by
    have ht := condExp_iSup_tendsto_ae μ ℱ g
    rw [iSup_exhaustFiltration N] at ht
    exact ht
  constructor
  · filter_upwards [hall_hi, ht_fg, ht_f, ht_g] with σ hhi hfg hf hg
    exact le_of_tendsto_of_tendsto' hfg ((hf.mul hg).const_mul (Real.exp δ)) hhi
  · filter_upwards [hall_lo, ht_fg, ht_f, ht_g] with σ hlo hfg hf hg
    exact le_of_tendsto_of_tendsto' ((hf.mul hg).const_mul (Real.exp (-δ))) hfg hlo

end IsingCompleteness
