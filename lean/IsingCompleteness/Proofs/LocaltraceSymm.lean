-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Analysis.Complex.Trigonometric
public import IsingCompleteness.Proofs.PinsBulk

/-!
# Symmetries of the bulk law

The second Griffiths inequality shows that the means of products of spins in finite volume increase with the volume. So the limit over the cubes
does not depend on their position, and the bulk law is invariant under every symmetry of the lattice and under the spin flip.
-/

@[expose] public section

namespace IsingCompleteness.Localtrace
open scoped BigOperators
open MeasureTheory Filter PinsAux

/-! ### Products of spins, and the inequalities of Griffiths -/

section GKS
variable {V : Type*} [DecidableEq V]

/-- The product of the spins on `A`. -/
noncomputable def chi (A : Finset V) (σ : Row V) : ℝ := ∏ x ∈ A, spin (σ x)

lemma spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

lemma chi_empty (σ : Row V) : chi (∅ : Finset V) σ = 1 := Finset.prod_empty

lemma chi_sq (A : Finset V) (σ : Row V) : chi A σ * chi A σ = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ => spin_sq _

lemma chi_eq (A : Finset V) (σ : Row V) : chi A σ = 1 ∨ chi A σ = -1 := mul_self_eq_one_iff.1 (chi_sq A σ)

lemma chi_mul (A B : Finset V) (σ : Row V) : chi A σ * chi B σ = chi (symmDiff A B) σ := by
  have h1 : chi A σ = chi (A \ B) σ * chi (A ∩ B) σ := by
    unfold chi
    rw [mul_comm, Finset.prod_inter_mul_prod_diff]
  have h2 : chi B σ = chi (B \ A) σ * chi (A ∩ B) σ := by
    unfold chi
    rw [mul_comm, Finset.inter_comm, Finset.prod_inter_mul_prod_diff]
  have h3 : chi (symmDiff A B) σ = chi (A \ B) σ * chi (B \ A) σ := by
    unfold chi
    rw [show symmDiff A B = (A \ B) ∪ (B \ A) from rfl, Finset.prod_union]
    exact disjoint_sdiff_sdiff
  rw [h1, h2, h3]
  linear_combination (chi (A \ B) σ * chi (B \ A) σ) * chi_sq (A ∩ B) σ

variable [Fintype V]

lemma sum_chi_nonneg (A : Finset V) : 0 ≤ ∑ σ : Row V, chi A σ := by
  have h : ∑ σ : Row V, chi A σ = ∏ x : V, ∑ b : Bool, if x ∈ A then spin b else 1 := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold chi
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h]
  refine Finset.prod_nonneg fun x _ => ?_
  by_cases hx : x ∈ A <;> simp [hx, spin]

variable {ι : Type*} [DecidableEq ι] (D : ι → Finset V)

/-- The weight `∏ (a_i + b_i σ_{D_i})`. -/
noncomputable def wt (a b : ι → ℝ) (s : Finset ι) (σ : Row V) : ℝ := ∏ i ∈ s, (a i + b i * chi (D i) σ)

lemma wt_insert (a b : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) (σ : Row V) :
    wt D a b (insert i s) σ = (a i + b i * chi (D i) σ) * wt D a b s σ := Finset.prod_insert hi

lemma sum_insert (a b : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) (C : Finset V) :
    ∑ σ, chi C σ * wt D a b (insert i s) σ =
      a i * ∑ σ, chi C σ * wt D a b s σ + b i * ∑ σ, chi (symmDiff C (D i)) σ * wt D a b s σ := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [wt_insert D a b hi, ← chi_mul]
  ring

/-- **First Griffiths inequality.** -/
lemma gks1 (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (s : Finset ι) :
    ∀ C : Finset V, 0 ≤ ∑ σ, chi C σ * wt D a b s σ := by
  induction s using Finset.induction_on with
  | empty => intro C; simpa [wt] using sum_chi_nonneg C
  | insert i s hi ih =>
    intro C
    rw [sum_insert D a b hi]
    exact add_nonneg (mul_nonneg (ha i) (ih _)) (mul_nonneg (hb i) (ih _))

/-- The product of two rows. -/
def mulRow (σ τ : Row V) : Row V := fun x => σ x == τ x

omit [DecidableEq V] [Fintype V] in
lemma mulRow_mulRow (σ τ : Row V) : mulRow σ (mulRow σ τ) = τ := by
  funext x
  unfold mulRow
  cases σ x <;> cases τ x <;> rfl

omit [Fintype V] in
lemma chi_mulRow (A : Finset V) (σ τ : Row V) : chi A (mulRow σ τ) = chi A σ * chi A τ := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold mulRow
  cases σ x <;> cases τ x <;> norm_num [spin]

lemma sum_mulRow (σ : Row V) (F : Row V → ℝ) : ∑ τ, F (mulRow σ τ) = ∑ τ, F τ :=
  Equiv.sum_comp (Function.Involutive.toPerm (mulRow σ) (mulRow_mulRow σ)) F

/-- **Second Griffiths inequality**, by the duplicate variables of Ginibre. -/
lemma gks2 (a b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i ≤ a i) (s : Finset ι) (A B : Finset V) :
    (∑ σ, chi A σ * wt D a b s σ) * (∑ σ, chi B σ * wt D a b s σ) ≤
      (∑ σ, chi (symmDiff A B) σ * wt D a b s σ) * ∑ σ, wt D a b s σ := by
  have ha : ∀ i, 0 ≤ a i := fun i => (hb i).trans (hab i)
  have key : ∑ τ : Row V, (1 - chi B τ) * ∑ σ : Row V, chi (symmDiff A B) σ *
      wt D (fun i => a i ^ 2 + b i ^ 2 * chi (D i) τ) (fun i => a i * b i * (1 + chi (D i) τ)) s σ =
      (∑ σ, chi (symmDiff A B) σ * wt D a b s σ) * (∑ σ, wt D a b s σ) -
        (∑ σ, chi A σ * wt D a b s σ) * ∑ σ, chi B σ * wt D a b s σ := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib, ← sum_mulRow σ fun τ => chi (symmDiff A B) σ * wt D a b s σ * wt D a b s τ -
      chi A σ * wt D a b s σ * (chi B τ * wt D a b s τ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h : wt D (fun i => a i ^ 2 + b i ^ 2 * chi (D i) τ) (fun i => a i * b i * (1 + chi (D i) τ)) s σ =
        wt D a b s σ * wt D a b s (mulRow σ τ) := by
      unfold wt
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [chi_mulRow]
      linear_combination (-(b i ^ 2 * chi (D i) τ)) * chi_sq (D i) σ
    rw [h, chi_mulRow, ← chi_mul]
    ring
  have hle : ∀ (C : Finset V) (τ : Row V), -1 ≤ chi C τ ∧ chi C τ ≤ 1 := fun C τ => by
    rcases chi_eq C τ with h | h <;> rw [h] <;> norm_num
  have hpos : 0 ≤ ∑ τ : Row V, (1 - chi B τ) * ∑ σ : Row V, chi (symmDiff A B) σ *
      wt D (fun i => a i ^ 2 + b i ^ 2 * chi (D i) τ) (fun i => a i * b i * (1 + chi (D i) τ)) s σ := by
    refine Finset.sum_nonneg fun τ _ => mul_nonneg (by linarith [(hle B τ).2]) (gks1 D _ _ (fun i => ?_) (fun i => ?_) s _)
    · have h1 := (hle (D i) τ).1
      have h2 : b i ^ 2 ≤ a i ^ 2 := pow_le_pow_left₀ (hb i) (hab i) 2
      nlinarith [sq_nonneg (b i)]
    · exact mul_nonneg (mul_nonneg (ha i) (hb i)) (by linarith [(hle (D i) τ).1])
  linarith [key ▸ hpos]

lemma wt_pos (a b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i < a i) (s : Finset ι) (σ : Row V) : 0 < wt D a b s σ := by
  refine Finset.prod_pos fun i _ => ?_
  rcases chi_eq (D i) σ with h | h <;> rw [h] <;> linarith [hb i, hab i]

/-- The mean of a product of spins increases with the set of the bonds. -/
lemma gks_mono (a b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i < a i) (s u : Finset ι) (hsu : Disjoint s u) (A : Finset V) :
    (∑ σ, chi A σ * wt D a b s σ) * (∑ σ, wt D a b (u ∪ s) σ) ≤ (∑ σ, chi A σ * wt D a b (u ∪ s) σ) * ∑ σ, wt D a b s σ := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | insert i u hi ih =>
    have hsu' : Disjoint s u := Finset.disjoint_of_subset_right (Finset.subset_insert i u) hsu
    have hi' : i ∉ u ∪ s := by
      rw [Finset.mem_union, not_or]
      exact ⟨hi, fun h => Finset.disjoint_left.1 hsu h (Finset.mem_insert_self i u)⟩
    have h0 : ∀ t : Finset ι, ∑ σ, wt D a b t σ = ∑ σ, chi ∅ σ * wt D a b t σ := fun t => by simp [chi_empty]
    have ih' := ih hsu'
    have hg := gks2 D a b hb (fun i => (hab i).le) (u ∪ s) A (D i)
    have hY := gks1 D a b (fun i => (hb i).trans (hab i).le) hb (u ∪ s) (D i)
    have hZ : 0 < ∑ σ, wt D a b (u ∪ s) σ :=
      Finset.sum_pos (fun σ _ => wt_pos D a b hb hab _ σ) ⟨fun _ => true, Finset.mem_univ _⟩
    have hZs : 0 < ∑ σ, wt D a b s σ :=
      Finset.sum_pos (fun σ _ => wt_pos D a b hb hab _ σ) ⟨fun _ => true, Finset.mem_univ _⟩
    rw [Finset.insert_union, sum_insert D a b hi', h0 (insert i (u ∪ s)), sum_insert D a b hi', ← h0]
    have he : symmDiff (∅ : Finset V) (D i) = D i := by
      rw [← Finset.bot_eq_empty, bot_symmDiff]
    rw [he]
    set Xs := ∑ σ, chi A σ * wt D a b s σ
    set X := ∑ σ, chi A σ * wt D a b (u ∪ s) σ
    set XY := ∑ σ, chi (symmDiff A (D i)) σ * wt D a b (u ∪ s) σ
    set Y := ∑ σ, chi (D i) σ * wt D a b (u ∪ s) σ
    set Z := ∑ σ, wt D a b (u ∪ s) σ
    set Zs := ∑ σ, wt D a b s σ
    have h1 : Xs * Y ≤ XY * Zs := by
      refine le_of_mul_le_mul_right ?_ hZ
      calc Xs * Y * Z = (Xs * Z) * Y := by ring
        _ ≤ (X * Zs) * Y := mul_le_mul_of_nonneg_right ih' hY
        _ = (X * Y) * Zs := by ring
        _ ≤ (XY * Z) * Zs := mul_le_mul_of_nonneg_right hg hZs.le
        _ = XY * Zs * Z := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (hb i)
    have h3 := mul_le_mul_of_nonneg_left ih' ((hb i).trans (hab i).le)
    linarith

end GKS

/-! ### Functions of finitely many spins -/

/-- The configuration that is `u` on `A`. -/
def extA (A : Finset Site) (u : A → Bool) : Spins := fun x => if h : x ∈ A then u ⟨x, h⟩ else false

lemma extA_mem {A : Finset Site} (u : A → Bool) (x : A) : extA A u x.1 = u x := by
  unfold extA
  rw [dif_pos x.2]

lemma agreeOn_extA {A : Finset Site} (u : A → Bool) (σ : Spins) : AgreeOn A (extA A u) σ ↔ (fun x : A => σ x.1) = u := by
  constructor
  · intro h
    funext x
    rw [← h x.1 x.2, extA_mem]
  · rintro rfl x hx
    exact extA_mem (A := A) (fun x : A => σ x.1) ⟨x, hx⟩

lemma measurableSet_agree (A : Finset Site) (η : Spins) : MeasurableSet {σ : Spins | AgreeOn A η σ} := by
  have h : {σ : Spins | AgreeOn A η σ} = ⋂ x ∈ A, (fun σ : Spins => σ x) ⁻¹' {η x} := by
    ext σ
    simp [AgreeOn, eq_comm]
  rw [h]
  exact Finset.measurableSet_biInter A fun x _ => measurable_pi_apply x (MeasurableSet.of_discrete)

/-- A function of the spins on `A` is a sum over the patterns. -/
lemma local_eq_sum {E : Type*} [AddCommGroup E] (A : Finset Site) (G : Spins → E)
    (hG : ∀ σ τ, AgreeOn A σ τ → G σ = G τ) (σ : Spins) :
    G σ = ∑ u : A → Bool, {σ : Spins | AgreeOn A (extA A u) σ}.indicator (fun _ => G (extA A u)) σ := by
  classical
  rw [Finset.sum_eq_single (fun x : A => σ x.1)]
  · have h : AgreeOn A (extA A fun x : A => σ x.1) σ := (agreeOn_extA _ _).2 rfl
    rw [Set.indicator_of_mem (show σ ∈ {τ : Spins | AgreeOn A (extA A fun x : A => σ x.1) τ} from h)]
    exact (hG _ _ h).symm
  · intro u _ hu
    exact Set.indicator_of_notMem (fun h => hu ((agreeOn_extA u σ).1 h).symm) _
  · exact fun h => absurd (Finset.mem_univ _) h

lemma measurable_local {E : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] (A : Finset Site) (G : Spins → E)
    (hG : ∀ σ τ, AgreeOn A σ τ → G σ = G τ) : Measurable G := by
  rw [show G = fun σ => ∑ u : A → Bool, {σ : Spins | AgreeOn A (extA A u) σ}.indicator (fun _ => G (extA A u)) σ from
    funext (local_eq_sum A G hG)]
  exact Finset.measurable_fun_sum _ fun u _ => measurable_const.indicator (measurableSet_agree A _)

lemma bounded_local {E : Type*} [NormedAddCommGroup E] (A : Finset Site) (G : Spins → E)
    (hG : ∀ σ τ, AgreeOn A σ τ → G σ = G τ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ, ‖G σ‖ ≤ M := by
  refine ⟨∑ u : A → Bool, ‖G (extA A u)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun σ => ?_⟩
  rw [hG σ (extA A fun x : A => σ x.1) fun x hx => (((agreeOn_extA _ _).2 rfl : AgreeOn A (extA A fun x : A => σ x.1) σ) x hx).symm]
  exact Finset.single_le_sum (f := fun u : A → Bool => ‖G (extA A u)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

/-- The mean of a function of the spins on `A`. -/
lemma integral_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure Spins) [IsFiniteMeasure μ]
    (A : Finset Site) (G : Spins → E) (hG : ∀ σ τ, AgreeOn A σ τ → G σ = G τ) :
    ∫ σ, G σ ∂μ = ∑ u : A → Bool, μ.real {σ | AgreeOn A (extA A u) σ} • G (extA A u) := by
  rw [show (fun σ => G σ) = fun σ => ∑ u : A → Bool, {σ : Spins | AgreeOn A (extA A u) σ}.indicator (fun _ => G (extA A u)) σ from
    funext (local_eq_sum A G hG)]
  rw [integral_finsetSum _ fun u _ => (integrable_const _).indicator (measurableSet_agree A _)]
  exact Finset.sum_congr rfl fun u _ => integral_indicator_const _ (measurableSet_agree A _)

/-- A law on the configurations is determined by the probabilities of finite patterns. -/
lemma measure_ext_agree {μ ν : Measure Spins} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (A : Finset Site) (η : Spins), μ.real {σ | AgreeOn A η σ} = ν.real {σ | AgreeOn A η σ}) : μ = ν := by
  classical
  refine ext_of_generate_finite (measurableCylinders fun _ : Site => Bool) (generateFrom_measurableCylinders (α := fun _ : Site => Bool)).symm
    isPiSystem_measurableCylinders (fun s hs => ?_) (by simp)
  obtain ⟨A, U, hU, rfl⟩ := (mem_measurableCylinders s).1 hs
  have hm : MeasurableSet (cylinder A U) := MeasurableSet.cylinder A (α := fun _ : Site => Bool) hU
  have h1 : ∀ ρ : Measure Spins, IsProbabilityMeasure ρ → ρ.real (cylinder A U) =
      ∑ u : A → Bool, ρ.real {σ | AgreeOn A (extA A u) σ} • (cylinder A U).indicator (fun _ => (1 : ℝ)) (extA A u) := by
    intro ρ hρ
    rw [← integral_local ρ A ((cylinder A U).indicator fun _ => (1 : ℝ)), integral_indicator_const _ hm, smul_eq_mul, mul_one]
    intro σ τ hστ
    have : σ ∈ cylinder A U ↔ τ ∈ cylinder A U := by
      rw [mem_cylinder, mem_cylinder, show A.restrict σ = A.restrict τ from funext fun x => hστ x.1 x.2]
    simp only [Set.indicator_apply, this]
  have h2 : μ.real (cylinder A U) = ν.real (cylinder A U) := by
    rw [h1 μ inferInstance, h1 ν inferInstance]
    exact Finset.sum_congr rfl fun u _ => by rw [h]
  exact (measureReal_eq_measureReal_iff).1 h2

lemma agree_eq_chi (A : Finset Site) (η σ : Spins) :
    {σ : Spins | AgreeOn A η σ}.indicator (fun _ => (1 : ℝ)) σ = (2 ^ A.card)⁻¹ * ∑ B ∈ A.powerset, chi B η * chi B σ := by
  classical
  have h1 : ∑ B ∈ A.powerset, chi B η * chi B σ = ∏ x ∈ A, (spin (η x) * spin (σ x) + 1) := by
    rw [Finset.prod_add_one]
    refine Finset.sum_congr rfl fun B _ => ?_
    unfold chi
    rw [Finset.prod_mul_distrib]
  rw [h1]
  by_cases h : AgreeOn A η σ
  · rw [Set.indicator_of_mem (show σ ∈ {σ : Spins | AgreeOn A η σ} from h), Finset.prod_congr rfl fun x hx => show
      spin (η x) * spin (σ x) + 1 = 2 by rw [h x hx, spin_sq]; norm_num, Finset.prod_const, inv_mul_cancel₀ (by positivity)]
  · rw [Set.indicator_of_notMem (show σ ∉ {σ : Spins | AgreeOn A η σ} from h)]
    have : ∃ x ∈ A, η x ≠ σ x := by
      by_contra hc
      push Not at hc
      exact h hc
    obtain ⟨x, hx, hne⟩ := this
    rw [Finset.prod_eq_zero hx, mul_zero]
    revert hne
    cases η x <;> cases σ x <;> norm_num [spin]

lemma chi_agree {A : Finset Site} {σ τ : Spins} (h : AgreeOn A σ τ) : chi A σ = chi A τ :=
  Finset.prod_congr rfl fun x hx => by rw [h x hx]

lemma integrable_local {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Spins) [IsFiniteMeasure μ] (A : Finset Site) (G : Spins → E)
    (hG : ∀ σ τ, AgreeOn A σ τ → G σ = G τ) : Integrable G μ := by
  obtain ⟨M, -, hM⟩ := bounded_local A G hG
  exact (integrable_const M).mono' (measurable_local A G hG).aestronglyMeasurable (Eventually.of_forall hM)

/-- A law on the configurations is determined by the means of the products of spins. -/
lemma measure_ext_chi {μ ν : Measure Spins} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Finset Site, ∫ σ, chi A σ ∂μ = ∫ σ, chi A σ ∂ν) : μ = ν := by
  refine measure_ext_agree fun A η => ?_
  have h1 : ∀ ρ : Measure Spins, IsProbabilityMeasure ρ → ρ.real {σ | AgreeOn A η σ} =
      (2 ^ A.card)⁻¹ * ∑ B ∈ A.powerset, chi B η * ∫ σ, chi B σ ∂ρ := by
    intro ρ hρ
    have h2 := integral_indicator_const (μ := ρ) (1 : ℝ) (measurableSet_agree A η)
    rw [smul_eq_mul, mul_one] at h2
    rw [← h2, integral_congr_ae (Eventually.of_forall (agree_eq_chi A η)), integral_const_mul,
      integral_finsetSum _ fun B _ => (integrable_local ρ B (chi B) fun _ _ => chi_agree).const_mul _]
    simp_rw [integral_const_mul]
  rw [h1 μ inferInstance, h1 ν inferInstance]
  simp_rw [h]

/-! ### Means of products of spins on the cubes -/

/-- The mean of the product of the spins on `A` in the cube with free boundary. -/
noncomputable def cubeMean (β : ℝ) (n : ℕ) (A : Finset Site) : ℝ :=
  (∑ σ, chi (cubeSet n A) σ * cubeWeight β n σ) / ∑ σ, cubeWeight β n σ

lemma cubeMean_eq {β : ℝ} {n : ℕ} {A : Finset Site} (hA : A ⊆ cube n) :
    cubeMean β n A = ∑ u : A → Bool, cubeProb β n A (extA A u) * chi A (extA A u) := by
  classical
  unfold cubeMean cubeProb margW
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let u₀ : A → Bool := fun x => σ ⟨x.1, hA x.2⟩
  have hiff : ∀ u : A → Bool, AgreeOn (cubeSet n A) (fun x => extA A u x.1) σ ↔ u = u₀ := by
    intro u
    constructor
    · intro h
      funext x
      have := h ⟨x.1, hA x.2⟩ (mem_cubeSet.2 x.2)
      rw [← extA_mem u x]
      exact this
    · rintro rfl x hx
      exact extA_mem u₀ ⟨x.1, mem_cubeSet.1 hx⟩
  rw [Finset.sum_eq_single u₀]
  · rw [if_pos ((hiff u₀).2 rfl), mul_comm]
    congr 1
    unfold chi
    refine Finset.prod_bij (fun x _ => x.1) (fun x hx => mem_cubeSet.1 hx) (fun x _ y _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, hA hx⟩, mem_cubeSet.2 hx, rfl⟩) fun x hx => ?_
    congr 1
    exact (extA_mem u₀ ⟨x.1, mem_cubeSet.1 hx⟩).symm
  · intro u _ hu
    rw [if_neg fun h => hu ((hiff u).1 h), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma cubeMean_tendsto {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (A : Finset Site) :
    Tendsto (fun n => cubeMean β n A) atTop (nhds (∫ σ, chi A σ ∂μ)) := by
  haveI := hμ.1
  rw [integral_local μ A (chi A) fun _ _ => chi_agree]
  have h : Tendsto (fun n => ∑ u : A → Bool, cubeProb β n A (extA A u) * chi A (extA A u)) atTop
      (nhds (∑ u : A → Bool, μ.real {σ | AgreeOn A (extA A u) σ} • chi A (extA A u))) :=
    tendsto_finsetSum _ fun u _ => (cubeProb_tendsto hμ A (extA A u)).mul_const _
  refine h.congr' ?_
  filter_upwards [eventually_subset_cube A] with n hn
  exact (cubeMean_eq hn).symm

/-- The coupling of two sites of the cube. -/
noncomputable def coup (β : ℝ) (n : ℕ) (q : cube n × cube n) : ℝ := if Adj q.1.1 q.2.1 then β / 2 else 0

lemma exp_mul_sign (K : ℝ) {x : ℝ} (hx : x = 1 ∨ x = -1) : Real.exp (K * x) = Real.cosh K + Real.sinh K * x := by
  rcases hx with rfl | rfl
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

lemma cubeWeight_eq_wt (β : ℝ) (n : ℕ) (σ : cube n → Bool) : cubeWeight β n σ =
    wt (fun q : cube n × cube n => symmDiff {q.1} {q.2}) (fun q => Real.cosh (coup β n q)) (fun q => Real.sinh (coup β n q))
      Finset.univ σ := by
  rw [cubeWeight_eq, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h : chi (symmDiff {q.1} {q.2}) σ = spin (σ q.1) * spin (σ q.2) := by
    rw [← chi_mul]
    simp [chi]
  rw [← exp_mul_sign _ (chi_eq _ σ), h]
  unfold coup
  split_ifs <;> simp

/-- The number of the rows outside of a piece. -/
noncomputable def outCard {Q V : Type} [Fintype V] (e : Q ↪ V) : ℝ := by
  classical exact (Fintype.card (Row {v // v ∉ Set.range e}) : ℝ)

lemma outCard_pos {Q V : Type} [Fintype V] (e : Q ↪ V) : 0 < outCard e := by
  classical
  unfold outCard
  have h : 0 < Fintype.card (Row {v // v ∉ Set.range e}) := Fintype.card_pos
  exact_mod_cast lt_of_lt_of_eq h (by congr!)

/-- The sum of a function of the spins on a piece. -/
lemma sum_comp_emb {Q V : Type} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V] (e : Q ↪ V) (F : Row Q → ℝ) :
    ∑ σ : Row V, F (σ ∘ e) = outCard e * ∑ ρ, F ρ := by
  classical
  unfold outCard
  rw [← (glueEquiv e).sum_comp fun σ => F (σ ∘ e), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h : ∀ ρ', F (glueEquiv e (ρ, ρ') ∘ e) = F ρ := fun ρ' => congrArg F (glue_comp e ρ ρ')
  rw [Finset.sum_congr rfl fun ρ' _ => h ρ', Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  congr!

section volume
variable (φ : Site ≃ Site) (hφ : ∀ x y, Adj (φ x) (φ y) ↔ Adj x y)

/-- The image of a cube in a larger one. -/
def cubeMap {n' n : ℕ} (h : (cube n').map φ.toEmbedding ⊆ cube n) : cube n' ↪ cube n :=
  ⟨fun x => ⟨φ x.1, h (Finset.mem_map_of_mem _ x.2)⟩, fun x y hxy => Subtype.ext (φ.injective (congrArg Subtype.val hxy))⟩

include hφ in
/-- The mean of a product of spins increases if the cube is replaced by a larger one. -/
lemma cubeMean_le {β : ℝ} (hβ : 0 ≤ β) {n' n : ℕ} (h : (cube n').map φ.toEmbedding ⊆ cube n) {A : Finset Site} (hA : A ⊆ cube n') :
    cubeMean β n' A ≤ cubeMean β n (A.map φ.toEmbedding) := by
  classical
  let e := cubeMap φ h
  let D : cube n × cube n → Finset (cube n) := fun q => symmDiff {q.1} {q.2}
  let a : cube n × cube n → ℝ := fun q => Real.cosh (coup β n q)
  let b : cube n × cube n → ℝ := fun q => Real.sinh (coup β n q)
  let s : Finset (cube n × cube n) := Finset.univ.map (e.prodMap e)
  have hK : ∀ q, 0 ≤ coup β n q := fun q => by unfold coup; split_ifs <;> linarith
  have hb : ∀ q, 0 ≤ b q := fun q => Real.sinh_nonneg_iff.2 (hK q)
  have hab : ∀ q, b q < a q := fun q => Real.sinh_lt_cosh _
  have hs : ∀ σ : cube n → Bool, wt D a b s σ = cubeWeight β n' (σ ∘ e) := by
    intro σ
    rw [cubeWeight_eq_wt]
    unfold wt
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hc : coup β n ((e.prodMap e) q) = coup β n' q := by
      unfold coup
      have : Adj ((e.prodMap e) q).1.1 ((e.prodMap e) q).2.1 ↔ Adj q.1.1 q.2.1 := hφ _ _
      simp only [this]
    have hx : chi (D ((e.prodMap e) q)) σ = chi (symmDiff {q.1} {q.2}) (σ ∘ e) := by
      simp only [D]
      rw [← chi_mul, ← chi_mul]
      simp [chi]
    simp only [a, b, hc, hx]
  have hchi : ∀ σ : cube n → Bool, chi (cubeSet n (A.map φ.toEmbedding)) σ = chi (cubeSet n' A) (σ ∘ e) := by
    intro σ
    unfold chi
    symm
    refine Finset.prod_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ hxy => e.injective hxy) (fun y hy => ?_) fun x _ => rfl
    · exact mem_cubeSet.2 (Finset.mem_map_of_mem _ (mem_cubeSet.1 hx))
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 (mem_cubeSet.1 hy)
      exact ⟨⟨x, hA hx⟩, mem_cubeSet.2 hx, Subtype.ext hxy⟩
  have hsum := sum_comp_emb e
  have hmono := gks_mono D a b hb hab s sᶜ disjoint_compl_right (cubeSet n (A.map φ.toEmbedding))
  rw [Finset.union_comm, Finset.union_compl] at hmono
  have h1 : ∑ σ, chi (cubeSet n (A.map φ.toEmbedding)) σ * wt D a b s σ =
      outCard e * ∑ ρ, chi (cubeSet n' A) ρ * cubeWeight β n' ρ := by
    rw [← hsum fun ρ => chi (cubeSet n' A) ρ * cubeWeight β n' ρ]
    exact Finset.sum_congr rfl fun σ _ => by rw [hs, hchi]
  have h2 : ∑ σ, wt D a b s σ = outCard e * ∑ ρ, cubeWeight β n' ρ := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun σ _ => hs σ
  have h3 : ∀ σ, wt D a b Finset.univ σ = cubeWeight β n σ := fun σ => (cubeWeight_eq_wt β n σ).symm
  simp only [h3] at hmono
  rw [h1, h2] at hmono
  have hc := outCard_pos e
  unfold cubeMean
  rw [div_le_div_iff₀ (cubeSum_pos β n') (cubeSum_pos β n)]
  refine le_of_mul_le_mul_left ?_ hc
  linarith

include hφ in
lemma bulk_chi_le {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (A : Finset Site) :
    ∫ σ, chi A σ ∂μ ≤ ∫ σ, chi (A.map φ.toEmbedding) σ ∂μ := by
  refine le_of_tendsto (cubeMean_tendsto hμ A) ?_
  filter_upwards [eventually_subset_cube A] with n' hn'
  refine ge_of_tendsto (cubeMean_tendsto hμ (A.map φ.toEmbedding)) ?_
  filter_upwards [eventually_subset_cube ((cube n').map φ.toEmbedding)] with n hn
  exact cubeMean_le φ hφ hβ hn hn'

include hφ in
/-- The bulk law is invariant under the symmetries of the lattice. -/
theorem bulk_symm {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) :
    MeasurePreserving (fun σ : Spins => fun x => σ (φ x)) μ μ := by
  haveI := hμ.1
  have hm : Measurable (fun σ : Spins => fun x => σ (φ x)) := measurable_pi_iff.2 fun x => measurable_pi_apply (φ x)
  haveI : IsProbabilityMeasure (μ.map fun σ : Spins => fun x => σ (φ x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨hm, measure_ext_chi fun A => ?_⟩
  rw [integral_map hm.aemeasurable (measurable_local A (chi A) fun _ _ => chi_agree).aestronglyMeasurable]
  have h1 : ∀ σ : Spins, chi A (fun x => σ (φ x)) = chi (A.map φ.toEmbedding) σ := fun σ => by
    unfold chi
    rw [Finset.prod_map]
    rfl
  simp_rw [h1]
  refine le_antisymm ?_ (bulk_chi_le φ hφ hβ hμ A)
  have h2 := bulk_chi_le φ.symm (fun x y => by rw [← hφ, φ.apply_symm_apply, φ.apply_symm_apply]) hβ hμ (A.map φ.toEmbedding)
  rw [Finset.map_map] at h2
  have h3 : φ.toEmbedding.trans φ.symm.toEmbedding = Function.Embedding.refl _ := by
    refine Function.Embedding.ext fun x => ?_
    exact φ.symm_apply_apply x
  rwa [h3, Finset.map_refl] at h2

end volume

/-- Translation of the lattice. -/
def shiftSite (e : Site) : Site ≃ Site := Equiv.addRight e

/-- Reflection of the time on the lattice. -/
def reflSite : Site ≃ Site where
  toFun x := (x.1, x.2.1, -x.2.2)
  invFun x := (x.1, x.2.1, -x.2.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The configuration seen from the point `e`. -/
def shiftS (e : Site) (σ : Spins) : Spins := fun x => σ (x + e)

/-- The configuration with the time reflected. -/
def reflS (σ : Spins) : Spins := fun x => σ (x.1, x.2.1, -x.2.2)

section bulk
variable {β : ℝ} {μ : Measure Spins}

theorem bulk_shift (hβ : 0 ≤ β) (hμ : IsBulkLaw β μ) (e : Site) : MeasurePreserving (shiftS e) μ μ :=
  bulk_symm (shiftSite e) (fun x y => by simp [shiftSite, Adj]) hβ hμ

theorem bulk_refl (hβ : 0 ≤ β) (hμ : IsBulkLaw β μ) : MeasurePreserving reflS μ μ :=
  bulk_symm reflSite (fun x y => by
    have : -x.2.2 - -y.2.2 = -(x.2.2 - y.2.2) := by ring
    simp only [reflSite, Equiv.coe_fn_mk, Adj, this, abs_neg]) hβ hμ

/-- The correlations are not negative. -/
theorem bulk_chi_nonneg (hβ : 0 ≤ β) (hμ : IsBulkLaw β μ) (A : Finset Site) : 0 ≤ ∫ σ, chi A σ ∂μ := by
  refine ge_of_tendsto' (cubeMean_tendsto hμ A) fun n => div_nonneg ?_ (cubeSum_pos β n).le
  simp_rw [cubeWeight_eq_wt]
  have hK : ∀ q, 0 ≤ coup β n q := fun q => by unfold coup; split_ifs <;> linarith
  exact gks1 _ _ _ (fun q => (Real.cosh_pos _).le) (fun q => Real.sinh_nonneg_iff.2 (hK q)) _ _

lemma chi_pair (x y : Site) (σ : Spins) : chi (symmDiff {x} {y}) σ = spin (σ x) * spin (σ y) := by
  rw [← chi_mul]
  simp [chi]

/-- The mean of a function of finitely many spins under a map that preserves the law. -/
lemma mp_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Φ : Spins → Spins} (h : MeasurePreserving Φ μ μ) (A : Finset Site) (G : Spins → E) (hG : ∀ σ τ, AgreeOn A σ τ → G σ = G τ) :
    ∫ σ, G (Φ σ) ∂μ = ∫ σ, G σ ∂μ := by
  rw [← integral_map h.measurable.aemeasurable (measurable_local A G hG).aestronglyMeasurable, h.map_eq]

theorem bulk_pair (hβ : 0 ≤ β) (hμ : IsBulkLaw β μ) (x y : Site) : ∫ σ, spin (σ x) * spin (σ y) ∂μ = pairCorr μ (y - x) := by
  unfold pairCorr
  rw [← mp_integral (bulk_shift hβ hμ x) {0, y - x} fun σ : Spins => spin (σ 0) * spin (σ (y - x))]
  · simp [shiftS]
  · intro σ τ h
    rw [h 0 (by simp), h (y - x) (by simp)]

theorem pairCorr_nonneg (hβ : 0 ≤ β) (hμ : IsBulkLaw β μ) (x : Site) : 0 ≤ pairCorr μ x := by
  have h := bulk_chi_nonneg hβ hμ (symmDiff {0} {x})
  simp_rw [chi_pair] at h
  exact h

end bulk

end IsingCompleteness.Localtrace
