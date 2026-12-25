-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ApproxDefs
public import IsingCompleteness.Velocity.MainMass

/-!
# Particle states with velocities in disjoint sets are dense in the Fock space

1. The spectral projections of energy and momentum keep the particle states, and velocities lie in the closed ball of radius one of the maximum norm. So particle states of bounded energy are dense.
2. The norm of a sum of products with orthogonal tensors is bounded by the sum of the squares.
3. A vector of one mass shell gives the measure zero to every single velocity, so two particles have equal velocities with probability zero.
4. A grid of cells for the velocities: the terms with cells that are not close to each other are products of adapted families, and the other terms have a small sum.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

namespace OutDense
open HR
variable {S : ScalingSequence} {T : ScalingLimit S}

/-! ### Projections of particle states -/

/-- The spectral projections of energy and momentum keep the particle states. -/
lemma E_particles {A : Set Vec3} (hA : MeasurableSet A) {x : T.H} (hx : x ∈ T.particles) : T.E A x ∈ T.particles := by
  have h1 : T.particles ≤ T.particles.comap (T.E A).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) ((Submodule.isClosed_topologicalClosure _).preimage (T.E A).continuous)
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_))
    change T.E A u ∈ T.massSpace {μ}
    rw [mem_massSpace T (measurableSet_singleton μ), E_comm T (measurable_shell μ) hA, (mem_massSpace T (measurableSet_singleton μ) u).1 hu]
  exact h1 hx

lemma measurable_velocityOf : Measurable velocityOf := by unfold velocityOf; fun_prop

lemma measurable_energy_le (y : ℝ) : MeasurableSet {k : Vec3 | k.2.2 ≤ y} := measurableSet_le (by fun_prop) measurable_const

lemma measurable_energy_lt (y : ℝ) : MeasurableSet {k : Vec3 | y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)

/-- Velocities of vectors in the forward cone. -/
lemma velocityOf_mem {k : Vec3} (h : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2) : velocityOf k ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
  have h1 : |k.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.2.1]) h.1
  have h2 : |k.2.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.1]) h.1
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  simp only [velocityOf, Real.norm_eq_abs, abs_div, abs_of_nonneg h.1]
  exact ⟨div_le_one_of_le₀ h1 h.1, div_le_one_of_le₀ h2 h.1⟩

lemma spec_velocity (x : T.H) : T.spec x {k | velocityOf k ∉ Metric.closedBall (0 : ℝ × ℝ) 1} = 0 :=
  measure_mono_null (fun _ hk h => hk (velocityOf_mem h)) (T.spec_cone x)

lemma spec_E_null {A B : Set Vec3} (hA : MeasurableSet A) (hB : MeasurableSet B) {x : T.H} (h : T.spec x B = 0) : T.spec (T.E A x) B = 0 := by
  rw [spec_E_apply T hA hB]
  exact measure_mono_null Set.inter_subset_left h

lemma energy_bound (y : ℝ) (x : T.H) : T.spec (T.E {k | k.2.2 ≤ y} x) {k | y < k.2.2} = 0 := by
  rw [spec_E_apply T (measurable_energy_le y) (measurable_energy_lt y)]
  refine measure_mono_null (t := ∅) (fun k hk => ?_) measure_empty
  have h1 : y < k.2.2 := hk.1
  have h2 : k.2.2 ≤ y := hk.2
  exact absurd h2 (not_le.2 h1)

/-- Cutoffs of the energy converge to the vector. -/
lemma cutoff_tendsto (x : T.H) : Tendsto (fun n : ℕ => T.E {k | k.2.2 ≤ n} x) atTop (nhds x) := by
  refine E_tendsto T (fun n => measurable_energy_le n) (fun a b hab k (hk : k.2.2 ≤ a) => hk.trans (Nat.cast_le.2 hab)) ?_
  rw [Set.compl_iUnion]
  refine measure_mono_null (t := ∅) (fun k hk => ?_) measure_empty
  obtain ⟨n, hn⟩ := exists_nat_ge k.2.2
  exact (Set.mem_iInter.1 hk n hn).elim

/-! ### The grid -/

/-- The corner of the cell of `v` in the grid with the width `ε`. -/
noncomputable def cell (ε : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := ((⌊v.1 / ε⌋ : ℝ) * ε, (⌊v.2 / ε⌋ : ℝ) * ε)

lemma measurable_cell (ε : ℝ) : Measurable (cell ε) := by
  have h : Measurable fun n : ℤ => (n : ℝ) := measurable_from_top
  exact ((h.comp (measurable_fst.div_const ε).floor).mul_const ε).prodMk ((h.comp (measurable_snd.div_const ε).floor).mul_const ε)

lemma floor_dist {ε : ℝ} (hε : 0 < ε) (r : ℝ) : |r - (⌊r / ε⌋ : ℝ) * ε| ≤ ε := by
  have h1 := Int.floor_le (r / ε)
  have h2 := Int.lt_floor_add_one (r / ε)
  have h3 : r / ε * ε = r := div_mul_cancel₀ r hε.ne'
  rw [abs_le]
  constructor <;> nlinarith

lemma dist_cell {ε : ℝ} (hε : 0 < ε) (v : ℝ × ℝ) : dist v (cell ε v) ≤ ε := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨floor_dist hε v.1, floor_dist hε v.2⟩

/-- Finitely many cells cover the closed ball of radius one. -/
lemma exists_grid {ε : ℝ} (hε : 0 < ε) : ∃ t : Finset (ℝ × ℝ), ∀ v ∈ Metric.closedBall (0 : ℝ × ℝ) 1, cell ε v ∈ t := by
  classical
  refine ⟨((Finset.Icc ⌊-1 / ε⌋ ⌊1 / ε⌋) ×ˢ (Finset.Icc ⌊-1 / ε⌋ ⌊1 / ε⌋)).image fun a => ((a.1 : ℝ) * ε, (a.2 : ℝ) * ε), fun v hv => ?_⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hv
  have h1 : ∀ r : ℝ, -1 ≤ r ∧ r ≤ 1 → ⌊r / ε⌋ ∈ Finset.Icc ⌊-1 / ε⌋ ⌊1 / ε⌋ := fun r hr =>
    Finset.mem_Icc.2 ⟨Int.floor_mono (div_le_div_of_nonneg_right hr.1 hε.le), Int.floor_mono (div_le_div_of_nonneg_right hr.2 hε.le)⟩
  exact Finset.mem_image.2 ⟨(⌊v.1 / ε⌋, ⌊v.2 / ε⌋), Finset.mem_product.2 ⟨h1 _ hv.1, h1 _ hv.2⟩, rfl⟩

/-- The sum of the projections on the cells. -/
lemma sum_cells {g : Vec3 → ℝ × ℝ} (hg : Measurable g) (x : T.H) (t : Finset (ℝ × ℝ)) : ∑ c ∈ t, T.E {k | g k = c} x = T.E {k | g k ∈ t} x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h : {k | g k ∈ (∅ : Finset (ℝ × ℝ))} = (∅ : Set Vec3) := by ext k; simp
    rw [Finset.sum_empty, h, E_empty]
  | insert c t hc ih =>
    have h1 : MeasurableSet {k | g k = c} := hg (measurableSet_singleton c)
    have h2 : MeasurableSet {k | g k ∈ t} := hg t.measurableSet
    have h3 : Disjoint {k | g k = c} {k | g k ∈ t} := Set.disjoint_left.2 fun k (hk : g k = c) (hk' : g k ∈ t) => hc (hk ▸ hk')
    have h : {k | g k ∈ insert c t} = {k | g k = c} ∪ {k | g k ∈ t} := by ext k; simp
    rw [Finset.sum_insert hc, ih, h, E_union T h1 h2 h3]

/-! ### Sums of products -/

/-- The norm of a sum of products whose tensors are orthogonal to each other. -/
lemma norm_sum_prod_le {h : Type} [NormedAddCommGroup h] [InnerProductSpace ℂ h] (F : BosonFock h) (n : ℕ) {α : Type} (s : Finset α) (y : α → Fin n → h)
    (ho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i, ⟪y a i, y b i⟫_ℂ = 0) : ‖∑ a ∈ s, F.prod n (y a)‖ ≤ n.factorial * Real.sqrt (∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2) := by
  have h1 : ∀ π : Equiv.Perm (Fin n), ‖∑ a ∈ s, (HT.tp fun i => y a (π i) : HT fun _ : Fin n => h)‖ = Real.sqrt (∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2) := fun π => by
    have e1 : ⟪∑ a ∈ s, (HT.tp fun i => y a (π i) : HT fun _ : Fin n => h), ∑ a ∈ s, (HT.tp fun i => y a (π i) : HT fun _ : Fin n => h)⟫_ℂ = ((∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [inner_sum, Finset.sum_eq_single_of_mem a ha]
      · rw [HT.inner_tp, Equiv.prod_comp π fun i => ⟪y a i, y a i⟫_ℂ, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      · intro b hb hba
        obtain ⟨i, hi⟩ := ho a ha b hb hba.symm
        rw [HT.inner_tp]
        exact Finset.prod_eq_zero (Finset.mem_univ (π.symm i)) (by simpa using hi)
    have e2 : ‖∑ a ∈ s, (HT.tp fun i => y a (π i) : HT fun _ : Fin n => h)‖ ^ 2 = ∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K] at e1
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_pow]
      exact e1
    rw [← e2, Real.sqrt_sq (norm_nonneg _)]
  have h2 : ‖∑ a ∈ s, F.prod n (y a)‖ = ‖∑ a ∈ s, symL h n (y a)‖ := by
    have e1 : ⟪∑ a ∈ s, F.prod n (y a), ∑ a ∈ s, F.prod n (y a)⟫_ℂ = ⟪∑ a ∈ s, symL h n (y a), ∑ a ∈ s, symL h n (y a)⟫_ℂ := by
      simp only [sum_inner, inner_sum, F.inner_prod, inner_symL]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e1
    have e2 : ‖∑ a ∈ s, F.prod n (y a)‖ ^ 2 = ‖∑ a ∈ s, symL h n (y a)‖ ^ 2 := by exact_mod_cast e1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e2
  have hfac : (Real.sqrt n.factorial)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast n.factorial_pos))
  rw [h2]
  simp only [symL_apply]
  rw [← Finset.smul_sum, Finset.sum_comm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### Equal velocities -/

/-- On one mass shell no velocity has a positive probability. -/
lemma velocity_atom {μ : ℝ} (hμ : 0 < μ) {x : T.H} (hx : T.E {k | mass k ∈ ({μ} : Set ℝ)} x = x) (v : ℝ × ℝ) : T.spec x {k | velocityOf k = v} = 0 := by
  -- on the shell the velocity determines the momentum
  have key : ∃ p : ℝ × ℝ, ∀ k : Vec3, mass k = μ → (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2) → velocityOf k = v → (k.1, k.2.1) = p := by
    have h1 : ∀ k : Vec3, mass k = μ → (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2) → velocityOf k = v →
        0 < k.2.2 ∧ k.1 = v.1 * k.2.2 ∧ k.2.1 = v.2 * k.2.2 ∧ k.2.2 ^ 2 * (1 - v.1 ^ 2 - v.2 ^ 2) = μ ^ 2 := by
      intro k a1 a2 a3
      have a4 : μ ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by rw [← a1]; exact Real.sq_sqrt (by linarith [a2.2])
      have a5 : 0 < k.2.2 := by
        refine a2.1.lt_of_ne fun h0 => ?_
        rw [← h0] at a4
        nlinarith [sq_nonneg k.1, sq_nonneg k.2.1, pow_pos hμ 2]
      have a6 : k.1 = v.1 * k.2.2 := by rw [← a3]; exact (div_mul_cancel₀ _ a5.ne').symm
      have a7 : k.2.1 = v.2 * k.2.2 := by rw [← a3]; exact (div_mul_cancel₀ _ a5.ne').symm
      refine ⟨a5, a6, a7, ?_⟩
      rw [a4, a6, a7]; ring
    by_cases h : ∃ k : Vec3, mass k = μ ∧ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2) ∧ velocityOf k = v
    · obtain ⟨q, q1, q2, q3⟩ := h
      refine ⟨(q.1, q.2.1), fun k a1 a2 a3 => ?_⟩
      obtain ⟨b1, b2, b3, b4⟩ := h1 k a1 a2 a3
      obtain ⟨c1, c2, c3, c4⟩ := h1 q q1 q2 q3
      have d1 : 1 - v.1 ^ 2 - v.2 ^ 2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at b4
        exact (pow_pos hμ 2).ne b4
      have d2 : k.2.2 ^ 2 = q.2.2 ^ 2 := mul_right_cancel₀ d1 (b4.trans c4.symm)
      have d3 : k.2.2 = q.2.2 := (sq_eq_sq₀ b1.le c1.le).1 d2
      rw [b2, b3, c2, c3, d3]
    · exact ⟨0, fun k a1 a2 a3 => absurd ⟨k, a1, a2, a3⟩ h⟩
  obtain ⟨p, hp⟩ := key
  have h1 : T.spec x {k | mass k ∈ ({μ} : Set ℝ)}ᶜ = 0 := spec_null_of_fix T (measurable_shell μ) hx disjoint_compl_right
  have h2 := T.spec_cone x
  have h3 : T.spec x {k | (k.1, k.2.1) ∈ ({p} : Set (ℝ × ℝ))} = 0 := momentum_null T hμ hx (measurableSet_singleton p) (measure_singleton p)
  refine measure_mono_null (fun k hk => ?_) (measure_union_null h1 (measure_union_null h2 h3))
  by_cases a1 : mass k = μ
  · by_cases a2 : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2
    · exact Or.inr (Or.inr (hp k a1 a2 hk))
    · exact Or.inr (Or.inl a2)
  · exact Or.inl a1

/-- Two of the particles have equal velocities with probability zero. -/
lemma coincide_null {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {y : Fin n → T.H} (hy : ∀ i, T.E {k | mass k ∈ ({μ i} : Set ℝ)} (y i) = y i) {i j : Fin n} (hij : i ≠ j) :
    Measure.pi (fun i => T.spec (y i)) {k | velocityOf (k i) = velocityOf (k j)} = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hij.symm
    have hmp := measurePreserving_piFinSuccAbove (fun i => T.spec (y i)) i
    let B : Set (Vec3 × (Fin m → Vec3)) := {p | velocityOf p.1 = velocityOf (p.2 z)}
    have hB : MeasurableSet B := measurableSet_eq_fun (measurable_velocityOf.comp measurable_fst) (measurable_velocityOf.comp ((measurable_pi_apply z).comp measurable_snd))
    have h1 : (Measure.pi fun l : Fin m => T.spec (y (i.succAbove l))).prod (T.spec (y i)) (Prod.swap ⁻¹' B) = 0 := by
      rw [Measure.measure_prod_null (measurable_swap hB)]
      exact Eventually.of_forall fun r => velocity_atom (hμ i) (hy i) (velocityOf (r z))
    rw [Measure.measurePreserving_swap.measure_preimage hB.nullMeasurableSet] at h1
    have h2 : {k : Fin (m + 1) → Vec3 | velocityOf (k i) = velocityOf (k j)} = (MeasurableEquiv.piFinSuccAbove (fun _ => Vec3) i) ⁻¹' B := by
      ext k
      change velocityOf (k i) = velocityOf (k j) ↔ velocityOf (k i) = velocityOf (k (i.succAbove z))
      rw [hz]
    rw [h2, hmp.measure_preimage hB.nullMeasurableSet]
    exact h1

/-- Two of the velocities have at most the distance `r`. -/
def nearSet (n : ℕ) (r : ℝ) : Set (Fin n → Vec3) := {k | ∃ i j, i ≠ j ∧ dist (velocityOf (k i)) (velocityOf (k j)) ≤ r}

lemma measurable_pair {n : ℕ} (i j : Fin n) (r : ℝ) : MeasurableSet {k : Fin n → Vec3 | dist (velocityOf (k i)) (velocityOf (k j)) ≤ r} :=
  measurableSet_le ((measurable_velocityOf.comp (measurable_pi_apply i)).dist (measurable_velocityOf.comp (measurable_pi_apply j))) measurable_const

/-- Velocities at a small distance have a small probability. -/
lemma near_tendsto {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {y : Fin n → T.H} (hy : ∀ i, T.E {k | mass k ∈ ({μ i} : Set ℝ)} (y i) = y i) :
    Tendsto (fun N : ℕ => (Measure.pi fun i => T.spec (y i)).real (nearSet n (6 * (1 / ((N : ℝ) + 1))))) atTop (nhds 0) := by
  classical
  let P : Measure (Fin n → Vec3) := Measure.pi fun i => T.spec (y i)
  let r : ℕ → ℝ := fun N => 6 * (1 / ((N : ℝ) + 1))
  have hr : Tendsto r atTop (nhds 0) := by
    have a1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6
    rw [mul_zero] at a1
    exact a1
  have hrm : Antitone r := fun a b hab => mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hab) (by norm_num)
  have h1 : ∀ i j : Fin n, i ≠ j → Tendsto (fun N => P {k | dist (velocityOf (k i)) (velocityOf (k j)) ≤ r N}) atTop (nhds 0) := fun i j hij => by
    have a1 := tendsto_measure_iInter_atTop (μ := P) (s := fun N : ℕ => {k : Fin n → Vec3 | dist (velocityOf (k i)) (velocityOf (k j)) ≤ r N})
      (fun N => (measurable_pair i j (r N)).nullMeasurableSet) (fun a b hab k hk => le_trans hk (hrm hab)) ⟨0, measure_ne_top _ _⟩
    have a2 : P (⋂ N : ℕ, {k : Fin n → Vec3 | dist (velocityOf (k i)) (velocityOf (k j)) ≤ r N}) = 0 := by
      refine measure_mono_null (fun k hk => ?_) (coincide_null hμ hy hij)
      exact dist_le_zero.1 (ge_of_tendsto' hr fun N => Set.mem_iInter.1 hk N)
    rw [a2] at a1
    exact a1
  let I : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  have h2 : Tendsto (fun N => ∑ p ∈ I, P {k | dist (velocityOf (k p.1)) (velocityOf (k p.2)) ≤ r N}) atTop (nhds 0) := by
    have a1 := tendsto_finsetSum I fun p hp => h1 p.1 p.2 (Finset.mem_filter.1 hp).2
    simpa using a1
  have h3 : ∀ N, P (nearSet n (r N)) ≤ ∑ p ∈ I, P {k | dist (velocityOf (k p.1)) (velocityOf (k p.2)) ≤ r N} := fun N => by
    refine (measure_mono fun k hk => ?_).trans (measure_biUnion_finset_le I _)
    obtain ⟨i, j, hij, hk⟩ := hk
    exact Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, hk⟩
  have h4 : Tendsto (fun N => P (nearSet n (r N))) atTop (nhds 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h3
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
  rw [ENNReal.toReal_zero] at h5
  exact h5

/-- A closed subspace that contains all particle states of one mass with bounded energies contains all particle states. -/
lemma particles_induction (M : Submodule ℂ T.particles) (hM : IsClosed (M : Set T.particles))
    (h : ∀ (u : T.particles) (μ : ℝ), 0 < μ → (u : T.H) ∈ T.massSpace {μ} → (∃ y : ℝ, T.spec (u : T.H) {k | y < k.2.2} = 0) → u ∈ M) (x : T.particles) : x ∈ M := by
  have hcl : IsClosed ((M.map T.particles.subtype : Submodule ℂ T.H) : Set T.H) := by
    have h3 : IsClosedMap (Subtype.val : T.particles → T.H) := (Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap
    exact h3 _ hM
  have h1 : T.particles ≤ M.map T.particles.subtype := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) hcl
    refine hcl.mem_of_tendsto (cutoff_tendsto u) (Eventually.of_forall fun n => ?_)
    have hup : u ∈ T.particles := Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hu))
    refine ⟨⟨T.E {k | k.2.2 ≤ n} u, E_particles (measurable_energy_le n) hup⟩, h _ μ hμ ?_ ⟨n, energy_bound n u⟩, rfl⟩
    change T.E {k | k.2.2 ≤ n} u ∈ T.massSpace {μ}
    rw [mem_massSpace T (measurableSet_singleton μ), E_comm T (measurable_shell μ) (measurable_energy_le n), (mem_massSpace T (measurableSet_singleton μ) u).1 hu]
  obtain ⟨z, hz, hzx⟩ := h1 x.2
  have hzx' : z = x := Subtype.ext hzx
  rw [← hzx']
  exact hz

end OutDense

section
open OutDense
variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ} {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H}

/-- Particle states of bounded energy with velocities in a compact set are dense among the particle states. -/
theorem bounded_dense {x : T.H} (hx : x ∈ T.particles) {ε : ℝ} (hε : 0 < ε) : ∃ x' ∈ T.particles, (∃ K, T.VelocityIn x' K) ∧ ‖x - x'‖ ≤ ε := by
  obtain ⟨n, hn⟩ := ((cutoff_tendsto x).eventually (Metric.ball_mem_nhds x hε)).exists
  refine ⟨T.E {k | k.2.2 ≤ n} x, E_particles (measurable_energy_le n) hx, ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, spec_velocity _, n, energy_bound n x⟩, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (Metric.mem_ball.1 hn).le

/-- The products of particle states with velocities in disjoint sets. -/
def adaptedProds (F : BosonFock T.particles) : Set F.space :=
  {v | ∃ (n : ℕ) (D K : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.particles), Adapted T D K (fun i => (x i : T.H)) ∧ v = F.prod n x}

/-- One grid: the terms with cells that are not close to each other are adapted, the other ones have a sum that is bounded by the probability of close velocities. -/
lemma OutDense.grid_step (F : BosonFock T.particles) (x : Fin n → T.particles) (hb : ∀ i, ∃ y : ℝ, T.spec (x i : T.H) {k | y < k.2.2} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ Submodule.span ℂ (adaptedProds F), ‖F.prod n x - v‖ ≤ n.factorial * Real.sqrt ((Measure.pi fun i => T.spec (x i : T.H)).real (nearSet n (6 * ε))) := by
  classical
  obtain ⟨t, ht⟩ := exists_grid hε
  have hg : Measurable fun k : Vec3 => cell ε (velocityOf k) := (measurable_cell ε).comp measurable_velocityOf
  let Q : ℝ × ℝ → Set Vec3 := fun c => {k | cell ε (velocityOf k) = c}
  have hQ : ∀ c, MeasurableSet (Q c) := fun c => hg (measurableSet_singleton c)
  have hQd : ∀ c c', c ≠ c' → Disjoint (Q c) (Q c') := fun c c' hc => Set.disjoint_left.2 fun k (hk : _ = c) (hk' : _ = c') => hc (hk.symm.trans hk')
  let P : Fin n → ℝ × ℝ → T.particles := fun i c => ⟨T.E (Q c) (x i), E_particles (hQ c) (x i).2⟩
  have hsum : ∀ i, x i = ∑ c ∈ t, P i c := fun i => by
    refine Subtype.ext ?_
    have h1 : (((∑ c ∈ t, P i c : T.particles)) : T.H) = ∑ c ∈ t, T.E (Q c) (x i) := by
      rw [Submodule.coe_sum]
    rw [h1, sum_cells hg]
    have h2 : MeasurableSet {k : Vec3 | cell ε (velocityOf k) ∈ t} := hg t.measurableSet
    have h3 : {k : Vec3 | cell ε (velocityOf k) ∈ t}ᶜ ⊆ {k | velocityOf k ∉ Metric.closedBall (0 : ℝ × ℝ) 1} := fun k hk hk' => hk (ht _ hk')
    exact (HR.E_fix T h2 (measure_mono_null h3 (spec_velocity (x i : T.H)))).symm
  let J : Finset (Fin n → ℝ × ℝ) := Fintype.piFinset fun _ => t
  have hexp : F.prod n x = ∑ a ∈ J, F.prod n fun i => P i (a i) := by
    conv_lhs => rw [show x = fun i => ∑ c ∈ t, P i c from funext hsum]
    exact (F.prod n).map_sum_finset (fun i c => P i c) fun _ => t
  let good : (Fin n → ℝ × ℝ) → Prop := fun a => ∀ i j, i ≠ j → 4 * ε < dist (a i) (a j)
  refine ⟨∑ a ∈ J.filter good, F.prod n fun i => P i (a i), Submodule.sum_mem _ fun a ha => Submodule.subset_span ?_, ?_⟩
  · -- the terms with cells that are not close
    have hga : good a := (Finset.mem_filter.1 ha).2
    refine ⟨n, fun i => Metric.ball (a i) (2 * ε), fun i => Metric.closedBall (a i) ε, fun i => P i (a i), ⟨fun i => (P i (a i)).2, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩, rfl⟩
    · exact ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.closedBall_subset_ball (by linarith)⟩
    · exact (Metric.closedBall_disjoint_closedBall (by linarith [hga i j hij])).mono Metric.closure_ball_subset_closedBall Metric.closure_ball_subset_closedBall
    · obtain ⟨y, hy⟩ := hb i
      refine ⟨isCompact_closedBall _ _, ?_, y, spec_E_null (hQ _) (measurable_energy_lt y) hy⟩
      have h1 : MeasurableSet {k | velocityOf k ∉ Metric.closedBall (a i) ε} := (measurable_velocityOf Metric.isClosed_closedBall.measurableSet).compl
      change T.spec (T.E (Q (a i)) (x i)) _ = 0
      rw [HR.spec_E_apply T (hQ _) h1]
      refine measure_mono_null (t := ∅) (fun k hk => ?_) measure_empty
      have h2 : cell ε (velocityOf k) = a i := hk.2
      refine hk.1 (Metric.mem_closedBall.2 ?_)
      rw [← h2]
      exact dist_cell hε _
  · -- the other terms
    have h1 : F.prod n x - ∑ a ∈ J.filter good, F.prod n (fun i => P i (a i)) = ∑ a ∈ J.filter (fun a => ¬ good a), F.prod n fun i => P i (a i) := by
      rw [hexp, ← Finset.sum_filter_add_sum_filter_not J good, add_sub_cancel_left]
    rw [h1]
    refine (norm_sum_prod_le F n (α := Fin n → ℝ × ℝ) _ (fun a i => P i (a i)) fun a _ b _ hab => ?_).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      exact ⟨i, HR.E_orth T (hQ _) (hQ _) (hQd _ _ hi) _ _⟩
    · have h2 : ∀ a : Fin n → ℝ × ℝ, ∏ i, ‖P i (a i)‖ ^ 2 = (Measure.pi fun i => T.spec (x i : T.H)).real (Set.univ.pi fun i => Q (a i)) := fun a => by
        rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ => HR.norm_E_sq T (hQ _) _
      simp only [h2]
      rw [← measureReal_biUnion_finset]
      · refine measureReal_mono (Set.iUnion₂_subset fun a ha k hk => ?_)
        have h3 : ¬ good a := (Finset.mem_filter.1 ha).2
        simp only [good, not_forall, not_lt] at h3
        obtain ⟨i, j, hij, h4⟩ := h3
        refine ⟨i, j, hij, ?_⟩
        have h5 : cell ε (velocityOf (k i)) = a i := hk i trivial
        have h6 : cell ε (velocityOf (k j)) = a j := hk j trivial
        have h7 := dist_cell hε (velocityOf (k i))
        have h8 := dist_cell hε (velocityOf (k j))
        rw [h5] at h7
        rw [h6, dist_comm] at h8
        linarith [dist_triangle4 (velocityOf (k i)) (a i) (a j) (velocityOf (k j))]
      · intro a _ b _ hab
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
        exact Set.disjoint_left.2 fun k hk hk' => Set.disjoint_left.1 (hQd _ _ hi) (hk i trivial) (hk' i trivial)
      · exact fun a _ => MeasurableSet.univ_pi fun i => hQ _

/-- Products of particles with fixed masses and bounded energies. -/
lemma OutDense.shell_mem (F : BosonFock T.particles) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (x : Fin n → T.particles) (hx : ∀ i, (x i : T.H) ∈ T.massSpace {μ i})
    (hb : ∀ i, ∃ y : ℝ, T.spec (x i : T.H) {k | y < k.2.2} = 0) : F.prod n x ∈ (Submodule.span ℂ (adaptedProds F)).topologicalClosure := by
  choose v hv hle using fun N : ℕ => grid_step F x hb (ε := 1 / ((N : ℝ) + 1)) (by positivity)
  have h1 := near_tendsto hμ fun i => (HR.mem_massSpace T (measurableSet_singleton (μ i)) (x i : T.H)).1 (hx i)
  have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (n.factorial : ℝ)
  rw [Real.sqrt_zero, mul_zero] at h2
  have h3 : Tendsto v atTop (nhds (F.prod n x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun N => by rw [norm_sub_rev]; exact hle N) h2
  exact mem_closure_of_tendsto h3 (Eventually.of_forall hv)

/-- They span a dense subspace, because two particles have equal velocities with probability zero. -/
theorem adapted_dense (F : BosonFock T.particles) : (Submodule.span ℂ (adaptedProds F)).topologicalClosure = ⊤ := by
  classical
  let V := (Submodule.span ℂ (adaptedProds F)).topologicalClosure
  have hV : IsClosed (V : Set F.space) := Submodule.isClosed_topologicalClosure _
  -- replace the factors one by one
  have key : ∀ (n : ℕ) (s : Finset (Fin n)) (x : Fin n → T.particles),
      (∀ i ∉ s, ∃ μ : ℝ, 0 < μ ∧ (x i : T.H) ∈ T.massSpace {μ} ∧ ∃ y : ℝ, T.spec (x i : T.H) {k | y < k.2.2} = 0) → F.prod n x ∈ V := by
    intro n s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose μ hμ hxμ hxb using fun i => hx i (Finset.notMem_empty i)
      exact shell_mem F hμ x hxμ hxb
    | insert i s hi ih =>
      intro x hx
      let L : T.particles →ₗ[ℂ] F.space := (F.prod n).toLinearMap x i
      have hLc : Continuous L := by
        refine AddMonoidHomClass.continuous_of_bound L (n.factorial * ∏ j ∈ Finset.univ.erase i, ‖x j‖) fun z => ?_
        change ‖F.prod n (Function.update x i z)‖ ≤ _
        refine (norm_prod_le F n _).trans (le_of_eq ?_)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
        congr 1
        rw [mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have h1 : x i ∈ V.comap L := by
        refine particles_induction (V.comap L) (hV.preimage hLc) (fun u μ hμ hu hy => ?_) (x i)
        change F.prod n (Function.update x i u) ∈ V
        refine ih _ fun j hj => ?_
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          exact ⟨μ, hμ, hu, hy⟩
        · rw [Function.update_of_ne hji]
          exact hx j fun h => (Finset.mem_insert.1 h).elim hji hj
      have h2 : F.prod n (Function.update x i (x i)) ∈ V := h1
      rwa [Function.update_eq_self] at h2
  rw [eq_top_iff, ← F.dense]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hV
  rintro _ ⟨n, x, rfl⟩
  exact key n Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

end

end IsingCompleteness.VelMain
