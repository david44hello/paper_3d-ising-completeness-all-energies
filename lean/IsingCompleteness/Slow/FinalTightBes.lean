-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalStep
public import IsingCompleteness.Calculus.OneGridKK
public import IsingCompleteness.Calculus.SpecialKK

/-!
# Bessel's inequality for the cells of a lattice

`cellB K R u` is the product of the balls of radius `K R` about the points `R (u i)`. If `f` has mean zero in the copies `J`, the square norms of the conditional expectations of `f` for different positions of the cells in the copies `J` add up to at most a constant times `‖f‖²`. The constant depends neither on `R` nor on the number of the cells:
the conditional expectations for two cells that are far from each other in a copy from `J` are orthogonal up to an error that is exponentially small in the distance.
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-- The point of the lattice with the spacing `R`. -/
noncomputable def gridPt (R : ℝ) (z : ℤ × ℤ) : Plane := (R * z.1, R * z.2)

/-- The product of the balls of radius `K R` about the points `R (u i)` of the lattice. -/
noncomputable def cellB {ι : Type} (K R : ℝ) (u : ι → ℤ × ℤ) : Set (ι × Plane) := balls (fun i => gridPt R (u i)) fun _ => K * R

/-! ### The weights -/

/-- The size of an integer vector. -/
def nrm (z : ℤ × ℤ) : ℕ := max z.1.natAbs z.2.natAbs

/-- A summable weight. -/
noncomputable def wtZ (z : ℤ × ℤ) : ℝ := (1 / 2) ^ z.1.natAbs * (1 / 2) ^ z.2.natAbs

theorem wtZ_nonneg (z : ℤ × ℤ) : 0 ≤ wtZ z := by unfold wtZ; positivity

theorem wtZ_ge {z : ℤ × ℤ} {n : ℕ} (h : nrm z ≤ n) : (1 / 2 : ℝ) ^ (2 * n) ≤ wtZ z := by
  have h1 : z.1.natAbs ≤ n := (le_max_left _ _).trans h
  have h2 : z.2.natAbs ≤ n := (le_max_right _ _).trans h
  unfold wtZ
  rw [two_mul, pow_add]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) h1) (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2) (by positivity) (by positivity)

theorem wtZ_symm (z z' : ℤ × ℤ) : wtZ (z - z') = wtZ (z' - z) := by
  unfold wtZ
  rw [← neg_sub z' z, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg, Int.natAbs_neg]

theorem summable_wtZ : Summable wtZ := by
  have h1 : Summable fun n : ℤ => (1 / 2 : ℝ) ^ n.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using summable_geometric_two
    · simpa using summable_geometric_two
  exact h1.mul_of_nonneg h1 (fun _ => by positivity) fun _ => by positivity

/-- The sum of the weights. -/
noncomputable def sigZ : ℝ := ∑' z, wtZ z

theorem one_le_sigZ : 1 ≤ sigZ := by
  have h := summable_wtZ.sum_le_tsum {(0 : ℤ × ℤ)} fun z _ => wtZ_nonneg z
  rw [Finset.sum_singleton] at h
  have h1 : wtZ 0 = 1 := by simp [wtZ]
  rw [h1] at h; exact h

theorem sum_wtZ_le (z₀ : ℤ × ℤ) (F : Finset (ℤ × ℤ)) : ∑ z ∈ F, wtZ (z₀ - z) ≤ sigZ := by
  have h := summable_wtZ.sum_le_tsum (F.map ⟨fun z => z₀ - z, fun a b hab => sub_right_injective hab⟩) fun z _ => wtZ_nonneg z
  rwa [Finset.sum_map] at h

theorem sum_prod_wtZ_le {ι : Type} [Fintype ι] [DecidableEq ι] {k₀ : ℕ} (hk : Fintype.card ι ≤ k₀) (u : ι → ℤ × ℤ) (N : Finset (ι → ℤ × ℤ)) : ∑ u' ∈ N, ∏ i, wtZ (u i - u' i) ≤ sigZ ^ k₀ := by
  classical
  let t : ι → Finset (ℤ × ℤ) := fun i => N.image fun u' => u' i
  have h1 : N ⊆ Fintype.piFinset t := fun u' hu' => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hu'
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun u' _ _ => Finset.prod_nonneg fun i _ => wtZ_nonneg _).trans ?_
  rw [← Finset.prod_univ_sum t fun i z => wtZ (u i - z)]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun z _ => wtZ_nonneg _) fun i _ => sum_wtZ_le (u i) (t i)).trans ?_
  rw [Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_right₀ one_le_sigZ hk

/-! ### Schur's test -/

theorem schur {A X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (N : Finset A) (a : A → X) (w : A → A → ℝ) (hsym : ∀ u u', w u u' = w u' u) {s : ℝ} (hs : ∀ u ∈ N, ∑ u' ∈ N, w u u' ≤ s) (hw : ∀ u u', 0 ≤ w u u')
    (h : ∀ u ∈ N, ∀ u' ∈ N, ‖⟪a u, a u'⟫_ℂ‖ ≤ w u u' * (‖a u‖ * ‖a u'‖)) : ‖∑ u ∈ N, a u‖ ^ 2 ≤ s * ∑ u ∈ N, ‖a u‖ ^ 2 := by
  have h1 : ‖∑ u ∈ N, a u‖ ^ 2 ≤ ∑ u ∈ N, ∑ u' ∈ N, w u u' * (‖a u‖ * ‖a u'‖) := by
    have e : ‖∑ u ∈ N, a u‖ ^ 2 = ‖⟪∑ u ∈ N, a u, ∑ u ∈ N, a u⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [e, sum_inner]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [inner_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' hu' => h u hu u' hu')
  have h2 : ∑ u ∈ N, ∑ u' ∈ N, w u u' * (‖a u‖ * ‖a u'‖) ≤ ∑ u ∈ N, ∑ u' ∈ N, (w u u' * (‖a u‖ ^ 2 / 2) + w u u' * (‖a u'‖ ^ 2 / 2)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a u‖ - ‖a u'‖)]) (hw u u')
  have h3 : ∑ u ∈ N, ∑ u' ∈ N, w u u' * (‖a u‖ ^ 2 / 2) ≤ s * ∑ u ∈ N, ‖a u‖ ^ 2 / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hs u hu) (by positivity)
  have h4 : ∑ u ∈ N, ∑ u' ∈ N, w u u' * (‖a u'‖ ^ 2 / 2) ≤ s * ∑ u ∈ N, ‖a u‖ ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) h3
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by rw [hsym]
  refine (h1.trans h2).trans ?_
  simp only [Finset.sum_add_distrib]
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  rw [← Finset.sum_div]; ring

/-! ### Two cells -/

theorem dist_gridPt {R : ℝ} (hR : 0 ≤ R) (z z' : ℤ × ℤ) : dist (gridPt R z) (gridPt R z') = R * nrm (z - z') := by
  have h : ∀ a b : ℤ, dist (R * (a : ℝ)) (R * b) = R * ((a - b).natAbs : ℝ) := fun a b => by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hR, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  unfold gridPt nrm
  rw [Prod.dist_eq, h, h, Prod.fst_sub, Prod.snd_sub, ← mul_max_of_nonneg _ _ hR, Nat.cast_max]

/-- A polynomial is bounded by an exponential function. -/
theorem sq_le_exp {K c R : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hR : 0 ≤ R) : (1 + K * R) ^ 2 ≤ (1 + 2 * K / c) ^ 2 * Real.exp (c * R) := by
  have h1 : 1 + K * R ≤ (1 + 2 * K / c) * Real.exp (c / 2 * R) := by
    have h2 := Real.add_one_le_exp (c / 2 * R)
    have h3 : 1 ≤ Real.exp (c / 2 * R) := Real.one_le_exp (by positivity)
    have h4 : c / 2 * R ≤ Real.exp (c / 2 * R) := by linarith
    have h5 : K * R = 2 * K / c * (c / 2 * R) := by field_simp
    rw [h5, add_mul, one_mul]
    exact add_le_add h3 (mul_le_mul_of_nonneg_left h4 (by positivity))
  calc _ ≤ ((1 + 2 * K / c) * Real.exp (c / 2 * R)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

theorem KE_copies {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (J : Set ι) (f : S.KK ω ι) : S.KE ω B (S.KE ω (Spc.cpl J) f) = S.KE ω (Spc.cpl J) (S.KE ω B f) := by
  have h : (S.KE ω B).comp (S.KE ω (Spc.cpl J)) = (S.KE ω (Spc.cpl J)).comp (S.KE ω B) := by
    unfold ScalingSequence.KE
    rw [Ultra.map_comp _ _ (Emb.opBdd_EB _) (Emb.opBdd_EB _), Ultra.map_comp _ _ (Emb.opBdd_EB _) (Emb.opBdd_EB _)]
    congr 1; funext k; ext1 f
    exact (Spc.EB_copies S k B J f).1.trans (Spc.EB_copies S k B J f).2.symm
  exact congrArg (fun A => A f) h

/-- **Two cells**: functions over cells with different positions in the copies `J`, with mean zero in these copies, are almost orthogonal. -/
theorem exists_two_cells (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {K : ℝ} (hK : 0 ≤ K) (k₀ : ℕ) : ∃ A R₀ : ℝ, 1 ≤ A ∧ 1 ≤ R₀ ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ k₀ → ∀ R ≥ R₀, ∀ (J : Set ι) (u u' : ι → ℤ × ℤ), (∀ i, i ∉ J → u i = u' i) →
    ∀ a b : S.KK ω ι, S.KE ω (cellB K R u) a = a → S.KE ω (cellB K R u') b = b → (∀ i ∈ J, S.KE ω (Spc.cpl {i}ᶜ) b = 0) → ‖⟪a, b⟫_ℂ‖ ≤ (A * ∏ i, wtZ (u i - u' i)) * (‖a‖ * ‖b‖) := by
  classical
  have hm := T.m_pos
  obtain ⟨C₁, d₀, hC₁, hd₀, hql⟩ := OG.ql_KK (ω := ω) T hIn hω
  let n₁ : ℕ := ⌈4 * K⌉₊ + 1
  let A₁ : ℝ := C₁ * (100 * (1 + 2 * K / (T.m / 8)) ^ 2 * k₀)
  have hA₁ : 0 ≤ A₁ := by positivity
  let R₀ : ℝ := max (max 1 (2 * d₀)) (8 * (2 * k₀ * Real.log 2) / T.m)
  refine ⟨2 ^ (2 * k₀ * n₁) + A₁, R₀, le_add_of_le_of_nonneg (one_le_pow₀ one_le_two) hA₁, (le_max_left _ _).trans (le_max_left _ _), fun ι _ hι R hR J u u' hJ a b ha hb hb0 => ?_⟩
  have hR1 : 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRd : 2 * d₀ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRk : 8 * (2 * k₀ * Real.log 2) / T.m ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 ≤ R := by linarith
  -- the largest distance
  let n : ℕ := Finset.univ.sup fun i => nrm (u i - u' i)
  have hn : ∀ i, nrm (u i - u' i) ≤ n := fun i => Finset.le_sup (f := fun i => nrm (u i - u' i)) (Finset.mem_univ i)
  have hw : (1 / 2 : ℝ) ^ (2 * k₀ * n) ≤ ∏ i, wtZ (u i - u' i) := by
    calc (1 / 2 : ℝ) ^ (2 * k₀ * n) ≤ (1 / 2 : ℝ) ^ (2 * n * Fintype.card ι) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      _ = ∏ _i : ι, (1 / 2 : ℝ) ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, pow_mul]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => wtZ_ge (hn i)
  have hw0 : 0 ≤ ∏ i, wtZ (u i - u' i) := Finset.prod_nonneg fun i _ => wtZ_nonneg _
  have hab : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  by_cases hnear : n < n₁
  · -- near cells
    refine (norm_inner_le_norm a b).trans (le_mul_of_one_le_left hab ?_)
    have h1 : (1 : ℝ) = 2 ^ (2 * k₀ * n) * (1 / 2) ^ (2 * k₀ * n) := by rw [← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ (2 * k₀ * n) ≤ 2 ^ (2 * k₀ * n₁) := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hnear.le)
    calc (1 : ℝ) = 2 ^ (2 * k₀ * n) * (1 / 2) ^ (2 * k₀ * n) := h1
      _ ≤ 2 ^ (2 * k₀ * n₁) * ∏ i, wtZ (u i - u' i) := mul_le_mul h2 hw (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₁) hw0
  · -- far cells
    push Not at hnear
    have hn1 : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le _)).trans hnear
    have hnK : 4 * K ≤ n := by
      have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast hnear
      have h2 : 4 * K ≤ n₁ := by simp only [n₁]; push_cast; linarith [Nat.le_ceil (4 * K)]
      linarith
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have : n = 0 := by simp only [n, h0, Finset.sup_empty]; rfl
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun i => nrm (u i - u' i)
    have hi' : nrm (u i - u' i) = n := hi.symm
    have hiJ : i ∈ J := by
      by_contra h0
      rw [hJ i h0, sub_self] at hi'
      simp only [nrm, Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, max_self] at hi'
      omega
    set X := cellB K R u with hX
    let X' : Set (ι × Plane) := X ∩ {x | x.1 ≠ i}
    set s : ℝ := R * n / 2 with hs
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hds : d₀ ≤ s := by rw [hs]; nlinarith
    obtain ⟨p, hp, hpc⟩ := LimB.covered_balls (fun j => gridPt R (u' j)) (max (K * R) 1) (le_max_right _ _)
    have hcov : Covered p (cellB K R u') := by
      obtain ⟨z, hz⟩ := hp
      exact ⟨z, fun x hx => hz x (le_trans (show dist x.2 (gridPt R (u' x.1)) ≤ K * R from hx) (le_max_left _ _))⟩
    have hfar : ∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ cellB K R u' → s ≤ dist x.2 y := fun x hx hx' y hy => by
      have h1 : x.1 = i := by by_contra h2; exact hx' ⟨hx, h2⟩
      have h2 : dist x.2 (gridPt R (u i)) ≤ K * R := by rw [← h1]; exact hx
      have h3 : dist y (gridPt R (u' i)) ≤ K * R := by rw [← h1]; exact hy
      have h4 : dist (gridPt R (u i)) (gridPt R (u' i)) = R * n := by rw [dist_gridPt hR0, hi']
      have h5 := dist_triangle4 (gridPt R (u i)) x.2 y (gridPt R (u' i))
      rw [h4, dist_comm (gridPt R (u i))] at h5
      have h6 : 2 * (K * R) ≤ R * n / 2 := by nlinarith
      rw [hs]; linarith
    have h1 := hql ι p s (cellB K R u') X X' hds hcov Set.inter_subset_left hfar
    have h2 : S.KE ω X' b = 0 := by
      have h3 : X' ⊆ Spc.cpl ({i}ᶜ : Set ι) := fun x hx => hx.2
      rw [← OG.KE_left h3, hb0 i hiJ, map_zero]
    have h4 : ‖S.KE ω X b‖ ≤ C₁ * p * Real.exp (-(T.m / 2 * s)) * ‖b‖ := by
      have h5 := ContinuousLinearMap.le_of_opNorm_le _ h1 b
      change ‖S.KE ω X (S.KE ω (cellB K R u') b) - S.KE ω X' (S.KE ω (cellB K R u') b)‖ ≤ _ at h5
      rwa [hb, h2, sub_zero] at h5
    have h5 : ⟪a, b⟫_ℂ = ⟪a, S.KE ω X b⟫_ℂ := by rw [← OG.KE_inner, ha]
    rw [h5]
    refine (norm_inner_le_norm _ _).trans ?_
    -- the numbers
    have hp' : (p : ℝ) ≤ 25 * (1 + K * R) ^ 2 * 4 * k₀ := by
      have h6 : 1 + max (K * R) 1 ≤ 2 * (1 + K * R) := by
        have : 0 ≤ K * R := by positivity
        rcases max_cases (K * R) 1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
      have h7 : (Fintype.card ι : ℝ) ≤ k₀ := by exact_mod_cast hι
      calc (p : ℝ) ≤ 25 * (1 + max (K * R) 1) ^ 2 * Fintype.card ι := hpc
        _ ≤ 25 * (2 * (1 + K * R)) ^ 2 * k₀ := by gcongr
        _ = _ := by ring
    have hexp : Real.exp (-(T.m / 2 * s)) ≤ Real.exp (-(T.m / 8 * R)) * (1 / 2) ^ (2 * k₀ * n) := by
      have h6 : 2 * k₀ * Real.log 2 ≤ T.m / 8 * R := by
        rw [div_le_iff₀ hm] at hRk; linarith
      have h7 : (1 / 2 : ℝ) ^ (2 * k₀ * n) = Real.exp (-(2 * k₀ * Real.log 2 * n)) := by
        rw [one_div, inv_pow, Real.exp_neg, ← Real.exp_log (show (0 : ℝ) < 2 ^ (2 * k₀ * n) by positivity), Real.log_pow]
        congr 2; push_cast; ring
      rw [h7, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h8 : T.m / 8 * R ≤ T.m / 8 * R * n := le_mul_of_one_le_right (by positivity) hn1'
      have h9 : 2 * k₀ * Real.log 2 * n ≤ T.m / 8 * R * n := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _)
      have h10 : T.m / 2 * s = T.m / 8 * R * n + T.m / 8 * R * n := by rw [hs]; ring
      linarith
    have h6 := sq_le_exp hK (show 0 < T.m / 8 by positivity) hR0
    have h7 : C₁ * p * Real.exp (-(T.m / 2 * s)) ≤ A₁ * ∏ i, wtZ (u i - u' i) := by
      have e1 : Real.exp (T.m / 8 * R) * Real.exp (-(T.m / 8 * R)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc C₁ * p * Real.exp (-(T.m / 2 * s)) ≤ C₁ * (25 * ((1 + 2 * K / (T.m / 8)) ^ 2 * Real.exp (T.m / 8 * R)) * 4 * k₀) * (Real.exp (-(T.m / 8 * R)) * (1 / 2) ^ (2 * k₀ * n)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hp'.trans ?_) hC₁.le) hexp (Real.exp_pos _).le (by positivity)
            gcongr
        _ = A₁ * (1 / 2) ^ (2 * k₀ * n) * (Real.exp (T.m / 8 * R) * Real.exp (-(T.m / 8 * R))) := by simp only [A₁]; ring
        _ = A₁ * (1 / 2) ^ (2 * k₀ * n) := by rw [e1, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hw hA₁
    have h8 : A₁ * ∏ i, wtZ (u i - u' i) ≤ (2 ^ (2 * k₀ * n₁) + A₁) * ∏ i, wtZ (u i - u' i) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hw0
    calc ‖a‖ * ‖S.KE ω X b‖ ≤ ‖a‖ * ((2 ^ (2 * k₀ * n₁) + A₁) * (∏ i, wtZ (u i - u' i)) * ‖b‖) := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (h7.trans h8) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring

/-- **Bessel's inequality for the cells of a lattice.** -/
theorem exists_bessel (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {K : ℝ} (hK : 0 ≤ K) (k₀ : ℕ) : ∃ A R₀ : ℝ, 1 ≤ A ∧ 1 ≤ R₀ ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ k₀ → ∀ R ≥ R₀, ∀ (J : Set ι) (N : Finset (ι → ℤ × ℤ)), (∀ u ∈ N, ∀ u' ∈ N, ∀ i, i ∉ J → u i = u' i) →
    ∀ f : S.KK ω ι, (∀ i ∈ J, S.KE ω (Spc.cpl {i}ᶜ) f = 0) → ∑ u ∈ N, ‖S.KE ω (cellB K R u) f‖ ^ 2 ≤ A * ‖f‖ ^ 2 := by
  classical
  obtain ⟨A, R₀, hA, hR₀, h⟩ := exists_two_cells T hIn hω hK k₀
  refine ⟨A * sigZ ^ k₀, R₀, one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ one_le_sigZ), hR₀, fun ι _ hι R hR J N hN f hf => ?_⟩
  let a : (ι → ℤ × ℤ) → S.KK ω ι := fun u => S.KE ω (cellB K R u) f
  have ha : ∀ u, S.KE ω (cellB K R u) (a u) = a u := fun u => OG.KE_idem _ f
  have ha0 : ∀ u, ∀ i ∈ J, S.KE ω (Spc.cpl {i}ᶜ) (a u) = 0 := fun u i hi => by rw [← KE_copies, hf i hi, map_zero]
  have hA0 : 0 ≤ A := by linarith
  have h1 := schur N a (fun u u' => A * ∏ i, wtZ (u i - u' i)) (fun u u' => by simp only [wtZ_symm]) (s := A * sigZ ^ k₀) (fun u _ => by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_prod_wtZ_le hι u N) hA0) (fun u u' => mul_nonneg hA0 (Finset.prod_nonneg fun i _ => wtZ_nonneg _))
    fun u hu u' hu' => h ι hι R hR J u u' (hN u hu u' hu') (a u) (a u') (ha u) (ha u') (ha0 u')
  set Q := ∑ u ∈ N, ‖a u‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (Q : ℂ) = ⟪f, ∑ u ∈ N, a u⟫_ℂ := by
    rw [hQ, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have e1 : ⟪f, a u⟫_ℂ = ⟪a u, a u⟫_ℂ := by
      change ⟪f, a u⟫_ℂ = ⟪S.KE ω (cellB K R u) f, a u⟫_ℂ
      rw [OG.KE_inner, ha]
    rw [e1, inner_self_eq_norm_sq_to_K]; rfl
  have h3 : Q ≤ ‖f‖ * ‖∑ u ∈ N, a u‖ := by
    have h4 := norm_inner_le_norm (𝕜 := ℂ) f (∑ u ∈ N, a u)
    rwa [← h2, Complex.norm_real, Real.norm_of_nonneg hQ0] at h4
  have h5 : Q * Q ≤ A * sigZ ^ k₀ * ‖f‖ ^ 2 * Q := by
    calc Q * Q ≤ (‖f‖ * ‖∑ u ∈ N, a u‖) * (‖f‖ * ‖∑ u ∈ N, a u‖) := mul_self_le_mul_self hQ0 h3
      _ = ‖f‖ ^ 2 * ‖∑ u ∈ N, a u‖ ^ 2 := by ring
      _ ≤ ‖f‖ ^ 2 * (A * sigZ ^ k₀ * Q) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by ring
  rcases hQ0.eq_or_lt with h6 | h6
  · change Q ≤ _
    rw [← h6]
    have : 0 ≤ sigZ ^ k₀ := (zero_le_one.trans (one_le_pow₀ one_le_sigZ))
    positivity
  · exact le_of_mul_le_mul_right h5 h6

end

end IsingCompleteness.Fin6.Tight
