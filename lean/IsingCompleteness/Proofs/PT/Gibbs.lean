-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Lagrange
public import IsingCompleteness.Defs.AllInputs
public import IsingCompleteness.Proofs.PerronExists

@[expose] public section

namespace IsingCompleteness.PairTorus
open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Filter

/-! ### One flipped spin -/

/-- The spin at `x` is reversed. -/
def flipAt {V : Type*} [DecidableEq V] (x : V) (σ : Row V) : Row V := Function.update σ x (!σ x)

lemma flipAt_flipAt {V : Type*} [DecidableEq V] (x : V) (σ : Row V) : flipAt x (flipAt x σ) = σ := by
  funext y; by_cases h : y = x
  · subst h; simp [flipAt]
  · simp [flipAt, h]

lemma spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

/-- A quadratic form after one flip. -/
lemma quad_flip {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ) (s : ι → ℝ) (u : ι) (hK : K u u = 0) :
    ∑ i, ∑ j, K i j * (Function.update s u (-s u) i * Function.update s u (-s u) j) =
      ∑ i, ∑ j, K i j * (s i * s j) - 2 * s u * ∑ j, (K u j + K j u) * s j := by
  have hs : ∀ i, Function.update s u (-s u) i = s i - 2 * s u * (if i = u then 1 else 0) := by
    intro i; by_cases h : i = u
    · subst h; simp; ring
    · simp [h]
  simp only [hs]
  have e : ∀ i j, K i j * ((s i - 2 * s u * (if i = u then 1 else 0)) * (s j - 2 * s u * (if j = u then 1 else 0))) =
      K i j * (s i * s j) - 2 * s u * ((if i = u then K i j * s j else 0) + (if j = u then K i j * s i else 0)) +
        4 * s u ^ 2 * (if i = u then (if j = u then K i j else 0) else 0) := by
    intro i j; by_cases h1 : i = u <;> by_cases h2 : j = u <;> simp [h1, h2] <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, ∑ j, (if i = u then K i j * s j else 0) = ∑ j, K u j * s j := by
    rw [Finset.sum_comm]; simp
  have h2 : ∑ i, ∑ j, (if j = u then K i j * s i else 0) = ∑ j, K j u * s j := by simp
  have h3 : ∑ i, ∑ j, (if i = u then (if j = u then K i j else 0) else 0) = K u u := by
    rw [Finset.sum_comm]; simp
  rw [h1, h2, h3, hK]
  simp only [add_mul, Finset.sum_add_distrib]; ring

/-! ### Neighbors -/

/-- The six neighbors of a site. -/
def nbrs (x : Site) : Finset Site :=
  {(x.1 + 1, x.2.1, x.2.2), (x.1 - 1, x.2.1, x.2.2), (x.1, x.2.1 + 1, x.2.2), (x.1, x.2.1 - 1, x.2.2),
    (x.1, x.2.1, x.2.2 + 1), (x.1, x.2.1, x.2.2 - 1)}

lemma adj_iff (x y : Site) : Adj x y ↔ y ∈ nbrs x := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only [Adj, nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases abs_cases (a - a') with h1 | h1 <;> rcases abs_cases (b - b') with h2 | h2 <;>
    rcases abs_cases (c - c') with h3 | h3 <;> omega

/-- The sum of the spins next to `x`. -/
noncomputable def nb (ζ : Spins) (x : Site) : ℝ := ∑ y ∈ nbrs x, spin (ζ y)

/-- The factor of one flip. -/
noncomputable def hfac (β : ℝ) (ζ : Spins) (x : Site) : ℝ := Real.exp (-(2 * β * (spin (ζ x) * nb ζ x)))

/-! ### Cylinder sets in the bulk -/

lemma measurableSet_agree (A : Finset Site) (η : Spins) : MeasurableSet {σ : Spins | AgreeOn A η σ} := by
  have : {σ : Spins | AgreeOn A η σ} = ⋂ x ∈ A, (fun σ : Spins => σ x) ⁻¹' {η x} := by
    ext σ; simp only [AgreeOn, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact forall₂_congr fun _ _ => eq_comm
  rw [this]
  exact Finset.measurableSet_biInter A fun x _ => measurableSet_preimage (measurable_pi_apply x) (measurableSet_singleton _)

/-- The configuration `κ` on `A`, and `η` elsewhere. -/
def ext (A : Finset Site) (η : Spins) (κ : A → Bool) : Spins := fun x => if h : x ∈ A then κ ⟨x, h⟩ else η x

lemma ext_of_mem {A : Finset Site} {η : Spins} {κ : A → Bool} {x : Site} (h : x ∈ A) : ext A η κ x = κ ⟨x, h⟩ := by
  simp [ext, h]

lemma ext_of_not_mem {A : Finset Site} {η : Spins} {κ : A → Bool} {x : Site} (h : x ∉ A) : ext A η κ x = η x := by
  simp [ext, h]

/-- The expectation of a function of finitely many spins is a finite sum. -/
lemma integral_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Spins) [IsFiniteMeasure μ] (A : Finset Site) (η : Spins) (f : Spins → E)
    (hf : ∀ σ τ, AgreeOn A σ τ → f σ = f τ) :
    ∫ σ, f σ ∂μ = ∑ κ : A → Bool, cylProb μ A (ext A η κ) • f (ext A η κ) := by
  classical
  have h1 : ∀ σ, f σ = ∑ κ : A → Bool, ({σ | AgreeOn A (ext A η κ) σ} : Set Spins).indicator (fun _ => f (ext A η κ)) σ := by
    intro σ
    rw [Finset.sum_eq_single (fun x => σ x.1)]
    · rw [Set.indicator_of_mem]
      · exact hf _ _ fun x hx => (ext_of_mem (η := η) (κ := fun x => σ x.1) hx).symm
      · intro x hx; exact ext_of_mem hx
    · intro κ _ hκ
      rw [Set.indicator_of_notMem]
      intro h
      refine hκ (funext fun x => ?_)
      have := h x.1 x.2
      rw [ext_of_mem x.2] at this; exact this
    · simp
  have h2 : (fun σ => f σ) = fun σ => ∑ κ : A → Bool, ({σ | AgreeOn A (ext A η κ) σ} : Set Spins).indicator (fun _ => f (ext A η κ)) σ :=
    funext h1
  rw [h2, integral_finset_sum _ (fun κ _ => (integrable_const _).indicator (measurableSet_agree A _))]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [integral_indicator_const _ (measurableSet_agree A _)]
  rfl

/-- The probability of a pattern on `A` is the sum over the patterns on a larger set. -/
lemma cylProb_split (μ : Measure Spins) [IsFiniteMeasure μ] {I A Q : Finset Site} (hA : A ⊆ Q) (hI : ∀ x ∈ Q, x ∉ I → x ∈ A)
    (hIQ : I ⊆ Q) (η : Spins) :
    cylProb μ A η = ∑ κ : I → Bool, if AgreeOn A η (ext I η κ) then cylProb μ Q (ext I η κ) else 0 := by
  classical
  have h := integral_local (E := ℝ) μ Q η (({σ | AgreeOn A η σ} : Set Spins).indicator fun _ => 1) (by
    intro σ τ hs
    have : (AgreeOn A η σ) ↔ AgreeOn A η τ :=
      ⟨fun h x hx => (h x hx).trans (hs x (hA hx)), fun h x hx => (h x hx).trans (hs x (hA hx)).symm⟩
    by_cases h : AgreeOn A η σ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt this.2 h)])
  rw [integral_indicator_const _ (measurableSet_agree A _), smul_eq_mul, mul_one] at h
  unfold cylProb at h ⊢
  rw [h]
  symm
  refine Finset.sum_of_injOn (fun κ : I → Bool => fun x : Q => ext I η κ x.1) ?_ ?_ ?_ ?_
  · intro κ _ κ' _ hk
    funext x
    have := congrFun hk ⟨x.1, hIQ x.2⟩
    simp only [ext_of_mem x.2] at this
    exact this
  · intro κ _; simp
  · intro κ _ hκ
    rw [Set.indicator_of_notMem, smul_zero]
    intro hag
    refine hκ ⟨fun x => κ ⟨x.1, hIQ x.2⟩, by simp, ?_⟩
    funext x
    by_cases hx : x.1 ∈ I
    · simp only [ext_of_mem hx]
    · simp only [ext_of_not_mem hx]
      have := hag x.1 (hI x.1 x.2 hx)
      rw [this, ext_of_mem x.2]
  · intro κ _
    have e : ext Q η (fun x : Q => ext I η κ x.1) = ext I η κ := by
      funext x
      by_cases hx : x ∈ Q
      · rw [ext_of_mem hx]
      · rw [ext_of_not_mem hx, ext_of_not_mem (fun h => hx (hIQ h))]
    rw [e]
    by_cases h : AgreeOn A η (ext I η κ)
    · rw [if_pos h, Set.indicator_of_mem (by exact h), smul_eq_mul, mul_one]
    · rw [if_neg h, Set.indicator_of_notMem (by exact h), smul_zero]

/-- **The Gibbs property of the bulk law**: one flipped spin. -/
lemma cylProb_flip {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (Q : Finset Site) (x : Site) (hx : x ∈ Q)
    (hn : nbrs x ⊆ Q) (ζ : Spins) : cylProb μ Q (flipAt x ζ) = cylProb μ Q ζ * hfac β ζ x := by
  classical
  have h1 := hμ.2 Q (flipAt x ζ)
  have h2 := (hμ.2 Q ζ).mul_const (hfac β ζ x)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Q ⊆ cube N := by
    refine ⟨Q.sup fun y => (max |y.1| (max |y.2.1| |y.2.2|)).toNat, fun y hy => ?_⟩
    have := Finset.le_sup (f := fun y : Site => (max |y.1| (max |y.2.1| |y.2.2|)).toNat) hy
    simp only [cube, Finset.mem_product, Finset.mem_Icc]
    have h1 := abs_le.1 (le_max_left |y.1| (max |y.2.1| |y.2.2|))
    have h2 := abs_le.1 ((le_max_left |y.2.1| |y.2.2|).trans (le_max_right |y.1| _))
    have h3 := abs_le.1 ((le_max_right |y.2.1| |y.2.2|).trans (le_max_right |y.1| _))
    omega
  filter_upwards [eventually_ge_atTop N] with n hnN
  have hQ : Q ⊆ cube n := hN.trans fun y hy => by
    simp only [cube, Finset.mem_product, Finset.mem_Icc] at hy ⊢; omega
  have hxn : x ∈ cube n := hQ hx
  let u : cube n := ⟨x, hxn⟩
  rw [div_mul_eq_mul_div]
  congr 1
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv ⟨flipAt u, flipAt u, flipAt_flipAt u, flipAt_flipAt u⟩ _ _ fun σ => ?_
  simp only [Equiv.coe_fn_mk]
  have hiff : (∀ y : cube n, y.1 ∈ Q → σ y = ζ y.1) ↔ (∀ y : cube n, y.1 ∈ Q → flipAt u σ y = flipAt x ζ y.1) := by
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    by_cases hy : y = u
    · subst hy; simp [flipAt, u]
    · have hy' : y.1 ≠ x := fun h => hy (Subtype.ext h)
      simp [flipAt, hy, hy']
  by_cases h : ∀ y : cube n, y.1 ∈ Q → σ y = ζ y.1
  · rw [if_pos h, if_pos (hiff.1 h)]
    unfold cubeWeight hfac
    rw [← Real.exp_add]
    congr 1
    have hq := quad_flip (fun i j : cube n => if Adj i.1 j.1 then (1 : ℝ) else 0) (fun i => spin (σ i)) u (by simp [Adj])
    have e1 : ∀ i, Function.update (fun i => spin (σ i)) u (-spin (σ u)) i = spin (flipAt u σ i) := by
      intro i; by_cases hi : i = u
      · subst hi; simp [flipAt, spin_not]
      · simp [flipAt, hi]
    simp only [e1, ite_mul, one_mul, zero_mul] at hq
    rw [hq]
    have hsym : ∀ i j : Site, Adj i j ↔ Adj j i := fun i j => by
      unfold Adj; rw [abs_sub_comm i.1, abs_sub_comm i.2.1, abs_sub_comm i.2.2]
    have e2 : ∑ j : cube n, ((if Adj u.1 j.1 then (1 : ℝ) else 0) + (if Adj j.1 u.1 then 1 else 0)) * spin (σ j) = 2 * nb ζ x := by
      unfold nb
      have e3 : ∀ j : cube n, ((if Adj u.1 j.1 then (1 : ℝ) else 0) + (if Adj j.1 u.1 then 1 else 0)) * spin (σ j) =
          2 * (if j.1 ∈ nbrs x then spin (ζ j.1) else 0) := by
        intro j
        by_cases hj : Adj x j.1
        · have hj2 := (adj_iff x j.1).1 hj
          rw [if_pos hj, if_pos ((hsym _ _).1 hj), if_pos hj2, h j (hn hj2)]; ring
        · have hj2 := mt (adj_iff x j.1).2 hj
          rw [if_neg hj, if_neg (mt (hsym _ _).2 hj), if_neg hj2]; ring
      simp only [e3, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_coe_sort (cube n) (fun j => if j ∈ nbrs x then spin (ζ j) else 0), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hQ (hn h), h⟩⟩
    rw [e2, h u hx]
    ring
  · rw [if_neg h, if_neg (mt hiff.2 h), zero_mul]

end IsingCompleteness.PairTorus
