-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PT.Bulk

@[expose] public section

namespace IsingCompleteness.PairTorus
open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Filter

/-! ### The first Griffiths inequality -/

section griffiths
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The product of the spins at the sites of a list. -/
noncomputable def mono (l : List V) (σ : Row V) : ℝ := (l.map fun x => spin (σ x)).prod

/-- All correlations with the weight `g` are nonnegative. -/
def PosCor (g : Row V → ℝ) : Prop := ∀ l : List V, 0 ≤ ∑ σ, mono l σ * g σ

lemma posCor_one : PosCor (fun _ : Row V => (1 : ℝ)) := by
  intro l
  simp only [mul_one]
  have h1 : ∀ σ : Row V, mono l σ = ∏ x, spin (σ x) ^ l.count x := by
    intro σ
    unfold mono
    rw [Finset.prod_list_map_count]
    refine Finset.prod_subset (Finset.subset_univ _) fun x _ hx => ?_
    rw [List.mem_toFinset] at hx
    rw [List.count_eq_zero_of_not_mem hx, pow_zero]
  simp only [h1]
  have h2 := (Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool)) (fun x b => spin b ^ l.count x)).symm
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  refine Finset.prod_nonneg fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [spin, if_true, Bool.false_eq_true, if_false, one_pow]
  rcases neg_one_pow_eq_or ℝ (l.count x) with h | h <;> rw [h] <;> norm_num

lemma PosCor.mul_bond {g : Row V → ℝ} (hg : PosCor g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : V) :
    PosCor fun σ => g σ * (a + b * (spin (σ x) * spin (σ y))) := by
  intro l
  have h : ∑ σ, mono l σ * (g σ * (a + b * (spin (σ x) * spin (σ y)))) = a * (∑ σ, mono l σ * g σ) + b * ∑ σ, mono (x :: y :: l) σ * g σ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [mono, List.map_cons, List.prod_cons]; ring
  rw [h]
  exact add_nonneg (mul_nonneg ha (hg l)) (mul_nonneg hb (hg _))

lemma exp_bond (t : ℝ) (b b' : Bool) : Real.exp (t * (spin b * spin b')) = Real.cosh t + Real.sinh t * (spin b * spin b') := by
  cases b <;> cases b' <;> simp [spin, Real.cosh_add_sinh, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Ferromagnetic weights have nonnegative correlations. -/
lemma posCor_exp (K : V × V → ℝ) (hK : ∀ p, 0 ≤ K p) : PosCor fun σ => Real.exp (∑ p, K p * (spin (σ p.1) * spin (σ p.2))) := by
  have h : ∀ s : Finset (V × V), PosCor fun σ => Real.exp (∑ p ∈ s, K p * (spin (σ p.1) * spin (σ p.2))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using posCor_one (V := V)
    | insert p s hp ih =>
      have h1 := ih.mul_bond (Real.cosh_pos (K p)).le (Real.sinh_nonneg_iff.2 (hK p)) p.1 p.2
      intro l
      have h2 := h1 l
      refine le_of_le_of_eq h2 (Finset.sum_congr rfl fun σ _ => ?_)
      simp only
      rw [Finset.sum_insert hp, Real.exp_add, exp_bond, mul_comm (Real.cosh _ + _)]
  exact h Finset.univ

end griffiths

/-- **The first Griffiths inequality in the bulk.** -/
lemma bulk_gks {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) {m : ℕ} (x : Fin m → Site) :
    0 ≤ ∫ σ, ∏ i, spin (σ (x i)) ∂μ := by
  classical
  haveI := hμ.1
  set A : Finset Site := Finset.univ.image x with hA
  have hxA : ∀ i, x i ∈ A := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hloc : ∀ σ τ : Spins, AgreeOn A σ τ → ∏ i, spin (σ (x i)) = ∏ i, spin (τ (x i)) := fun σ τ h =>
    Finset.prod_congr rfl fun i _ => by rw [h _ (hxA i)]
  rw [integral_local μ A (fun _ => true) _ hloc]
  -- the limit of the finite sums
  have hlim : Tendsto (fun n : ℕ => ∑ κ : A → Bool, ((∑ σ : cube n → Bool,
        if ∀ y : cube n, y.1 ∈ A → σ y = ext A (fun _ => true) κ y.1 then cubeWeight β n σ else 0) / ∑ σ : cube n → Bool, cubeWeight β n σ) •
          ∏ i, spin (ext A (fun _ => true) κ (x i))) atTop
      (nhds (∑ κ : A → Bool, cylProb μ A (ext A (fun _ => true) κ) • ∏ i, spin (ext A (fun _ => true) κ (x i)))) :=
    tendsto_finset_sum _ fun κ _ => (hμ.2 A _).smul_const _
  refine ge_of_tendsto hlim ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, A ⊆ cube N := by
    refine ⟨A.sup fun y => (max |y.1| (max |y.2.1| |y.2.2|)).toNat, fun y hy => ?_⟩
    have h0 := Finset.le_sup (f := fun y : Site => (max |y.1| (max |y.2.1| |y.2.2|)).toNat) hy
    have h1 := abs_le.1 (le_max_left |y.1| (max |y.2.1| |y.2.2|))
    have h2 := abs_le.1 ((le_max_left |y.2.1| |y.2.2|).trans (le_max_right |y.1| _))
    have h3 := abs_le.1 ((le_max_right |y.2.1| |y.2.2|).trans (le_max_right |y.1| _))
    rw [mem_cube]
    omega
  filter_upwards [eventually_ge_atTop N] with n hn
  have hAn : A ⊆ cube n := hN.trans (cube_mono hn)
  have hZ : 0 < ∑ σ : cube n → Bool, cubeWeight β n σ := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  let x' : Fin m → cube n := fun i => ⟨x i, hAn (hxA i)⟩
  have h1 : ∑ κ : A → Bool, ((∑ σ : cube n → Bool,
        if ∀ y : cube n, y.1 ∈ A → σ y = ext A (fun _ => true) κ y.1 then cubeWeight β n σ else 0) / ∑ σ : cube n → Bool, cubeWeight β n σ) •
          ∏ i, spin (ext A (fun _ => true) κ (x i)) = (∑ σ : cube n → Bool, mono (List.ofFn x') σ * cubeWeight β n σ) / ∑ σ : cube n → Bool, cubeWeight β n σ := by
    simp only [smul_eq_mul, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (fun y : A => σ ⟨y.1, hAn y.2⟩)]
    · rw [if_pos (fun y hy => by rw [ext_of_mem hy]), mul_comm]
      congr 1
      unfold mono
      rw [List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ext_of_mem (hxA i)]; rfl
    · intro κ _ hκ
      rw [if_neg, zero_mul]
      intro h
      refine hκ (funext fun y => ?_)
      have := h ⟨y.1, hAn y.2⟩ y.2
      rw [ext_of_mem y.2] at this
      exact this.symm
    · simp
  rw [h1]
  refine div_nonneg ?_ hZ.le
  have h2 := posCor_exp (V := cube n) (fun p => if Adj p.1.1 p.2.1 then β / 2 else 0) (fun p => by split_ifs <;> linarith) (List.ofFn x')
  refine le_of_le_of_eq h2 (Finset.sum_congr rfl fun σ _ => ?_)
  congr 1
  unfold cubeWeight
  beta_reduce
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Adj i.1 j.1 <;> simp [h]

/-- Coefficients that are dominated give smaller second moments. -/
lemma second_moment_dom {β : ℝ} (hβ : 0 ≤ β) {μ : Measure Spins} (hμ : IsBulkLaw β μ) (Λ : Finset Site) (m : ℕ) (D G : (Fin m → Λ) → ℝ)
    (δ : ℝ) (hDG : ∀ I, |D I| ≤ δ * G I) (hG : ∀ I, 0 ≤ G I) (hδ : 0 ≤ δ) :
    ∫ σ, (∑ I, D I * ∏ l, spin (σ (I l))) ^ 2 ∂μ ≤ δ ^ 2 * ∫ σ, (∑ I, G I * ∏ l, spin (σ (I l))) ^ 2 ∂μ := by
  classical
  haveI := hμ.1
  have hint : ∀ I I' : Fin m → Λ, Integrable (fun σ : Spins => (∏ l, spin (σ (I l))) * ∏ l, spin (σ (I' l))) μ := fun I I' =>
    integrable_local μ Λ _ fun σ τ h => by
      congr 1 <;> exact Finset.prod_congr rfl fun l _ => by rw [h _ (Subtype.prop _)]
  have hpos : ∀ I I' : Fin m → Λ, 0 ≤ ∫ σ, (∏ l, spin (σ (I l))) * ∏ l, spin (σ (I' l)) ∂μ := by
    intro I I'
    have h := bulk_gks hβ hμ (Fin.append (fun l => (I l).1) (fun l => (I' l).1))
    simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] using h
  have hexp : ∀ c : (Fin m → Λ) → ℝ, ∫ σ, (∑ I, c I * ∏ l, spin (σ (I l))) ^ 2 ∂μ =
      ∑ I, ∑ I', c I * c I' * ∫ σ, (∏ l, spin (σ (I l))) * ∏ l, spin (σ (I' l)) ∂μ := by
    intro c
    have e : ∀ σ : Spins, (∑ I, c I * ∏ l, spin (σ (I l))) ^ 2 = ∑ I, ∑ I', c I * c I' * ((∏ l, spin (σ (I l))) * ∏ l, spin (σ (I' l))) := by
      intro σ
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => by ring
    simp only [e]
    rw [integral_finset_sum _ fun I _ => integrable_finset_sum _ fun I' _ => (hint I I').const_mul _]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finset_sum _ fun I' _ => (hint I I').const_mul _]
    exact Finset.sum_congr rfl fun I' _ => integral_const_mul _ _
  rw [hexp, hexp, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I' _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hpos I I')
  calc D I * D I' ≤ |D I| * |D I'| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (δ * G I) * (δ * G I') := mul_le_mul (hDG I) (hDG I') (abs_nonneg _) (mul_nonneg hδ (hG I))
    _ = _ := by ring

end IsingCompleteness.PairTorus
