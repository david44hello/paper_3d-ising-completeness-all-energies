-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainDefs
public import IsingCompleteness.Velocity.OutDense

/-!
# Products of outgoing states with velocities in disjoint sets are dense

The grid argument of `OutDense.lean` for the product over the factors `i` of the outgoing states of the particles `e ⟨i, j⟩`. The cells of the velocities are also separated from the circles about the points `d i` with the radius `r`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter HR OutDense

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S}

/-! ### The products as a multilinear map -/

section multi
variable (F : BosonFock T.particles) (W : F.space →ₗᵢ[ℂ] T.H) {k N : ℕ} {n : Fin k → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N)

/-- The product over `i` of the scattering states of the particles `e ⟨i, j⟩`. -/
noncomputable def outProd : MultilinearMap ℂ (fun _ : Fin N => T.particles) (T.HH (Fin k)) where
  toFun x := HT.tp fun i => W (F.prod (n i) fun j => x (e ⟨i, j⟩))
  map_update_add' := by
    intro inst x p a b
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
    have key : ∀ z : T.particles, (fun i' => W (F.prod (n i') fun j' => Function.update x (e ⟨i, j⟩) z (e ⟨i', j'⟩))) =
        Function.update (fun i' => W (F.prod (n i') fun j' => x (e ⟨i', j'⟩))) i (W (F.prod (n i) (Function.update (fun j' => x (e ⟨i, j'⟩)) j z))) := fun z => by
      funext i'
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self]
        congr 2
        funext j'
        by_cases hj : j' = j
        · subst hj; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (eq_of_heq (Sigma.mk.inj (e.injective h)).2)]
      · rw [Function.update_of_ne hi]
        congr 2
        funext j'
        rw [Function.update_of_ne fun h => hi (Sigma.mk.inj (e.injective h)).1]
    simp only [key]
    rw [(F.prod (n i)).map_update_add, map_add, HT.tp_update_add]
  map_update_smul' := by
    intro inst x p c a
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
    have key : ∀ z : T.particles, (fun i' => W (F.prod (n i') fun j' => Function.update x (e ⟨i, j⟩) z (e ⟨i', j'⟩))) =
        Function.update (fun i' => W (F.prod (n i') fun j' => x (e ⟨i', j'⟩))) i (W (F.prod (n i) (Function.update (fun j' => x (e ⟨i, j'⟩)) j z))) := fun z => by
      funext i'
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self]
        congr 2
        funext j'
        by_cases hj : j' = j
        · subst hj; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (eq_of_heq (Sigma.mk.inj (e.injective h)).2)]
      · rw [Function.update_of_ne hi]
        congr 2
        funext j'
        rw [Function.update_of_ne fun h => hi (Sigma.mk.inj (e.injective h)).1]
    simp only [key]
    rw [(F.prod (n i)).map_update_smul, map_smul, HT.tp_update_smul]

lemma outProd_apply (x : Fin N → T.particles) : outProd F W e x = HT.tp fun i => W (F.prod (n i) fun j => x (e ⟨i, j⟩)) := rfl

/-- The permutation of all particles by permutations inside of the factors. -/
def innerPerm (π : ∀ i, Equiv.Perm (Fin (n i))) : Equiv.Perm (Fin N) := (e.symm.trans (Equiv.sigmaCongrRight π)).trans e

lemma innerPerm_apply (π : ∀ i, Equiv.Perm (Fin (n i))) (i : Fin k) (j : Fin (n i)) : innerPerm e π (e ⟨i, j⟩) = e ⟨i, π i j⟩ := by
  simp [innerPerm]

/-- The scalar products are sums over the permutations inside of the factors. -/
lemma inner_outProd (x y : Fin N → T.particles) : ⟪outProd F W e x, outProd F W e y⟫_ℂ = ∑ π : ∀ i, Equiv.Perm (Fin (n i)), ∏ p, ⟪x p, y (innerPerm e π p)⟫_ℂ := by
  classical
  rw [outProd_apply, outProd_apply, HT.inner_tp]
  simp only [W.inner_map_map, F.inner_prod]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [innerPerm_apply]

/-- The norm of a sum of product vectors whose tensors are orthogonal to each other. -/
lemma norm_sum_tp {h : Type} [NormedAddCommGroup h] [InnerProductSpace ℂ h] {α : Type} (s : Finset α) (y : α → Fin N → h) (ho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i, ⟪y a i, y b i⟫_ℂ = 0) (π : Equiv.Perm (Fin N)) :
    ‖∑ a ∈ s, (HT.tp fun i => y a (π i) : HT fun _ : Fin N => h)‖ ^ 2 = ∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2 := by
  have e1 : ⟪∑ a ∈ s, (HT.tp fun i => y a (π i) : HT fun _ : Fin N => h), ∑ a ∈ s, (HT.tp fun i => y a (π i) : HT fun _ : Fin N => h)⟫_ℂ = ((∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2 : ℝ) : ℂ) := by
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
  rw [inner_self_eq_norm_sq_to_K] at e1
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  exact e1

/-- The same for the products of scattering states. -/
lemma norm_sum_outProd_le {α : Type} (s : Finset α) (y : α → Fin N → T.particles) (ho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i, ⟪y a i, y b i⟫_ℂ = 0) :
    ‖∑ a ∈ s, outProd F W e (y a)‖ ^ 2 ≤ Fintype.card (∀ i, Equiv.Perm (Fin (n i))) * ∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2 := by
  classical
  set Q := ∑ a ∈ s, ∏ i, ‖y a i‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => Finset.prod_nonneg fun i _ => sq_nonneg _
  let v : Equiv.Perm (Fin N) → HT fun _ : Fin N => T.particles := fun π => ∑ a ∈ s, HT.tp fun i => y a (π i)
  have hv : ∀ π, ‖v π‖ ^ 2 = Q := fun π => norm_sum_tp s y ho π
  have h1 : ⟪∑ a ∈ s, outProd F W e (y a), ∑ a ∈ s, outProd F W e (y a)⟫_ℂ = ∑ π : ∀ i, Equiv.Perm (Fin (n i)), ⟪v (Equiv.refl _), v (innerPerm e π)⟫_ℂ := by
    calc ⟪∑ a ∈ s, outProd F W e (y a), ∑ a ∈ s, outProd F W e (y a)⟫_ℂ = ∑ a ∈ s, ∑ b ∈ s, ∑ π : ∀ i, Equiv.Perm (Fin (n i)), ∏ p, ⟪y a p, y b (innerPerm e π p)⟫_ℂ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [inner_sum]
          exact Finset.sum_congr rfl fun b _ => inner_outProd F W e (y a) (y b)
      _ = ∑ a ∈ s, ∑ π : ∀ i, Equiv.Perm (Fin (n i)), ∑ b ∈ s, ∏ p, ⟪y a p, y b (innerPerm e π p)⟫_ℂ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ π : ∀ i, Equiv.Perm (Fin (n i)), ∑ a ∈ s, ∑ b ∈ s, ∏ p, ⟪y a p, y b (innerPerm e π p)⟫_ℂ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun π _ => ?_
          change _ = ⟪∑ a ∈ s, HT.tp fun i => y a (Equiv.refl _ i), ∑ a ∈ s, HT.tp fun i => y a (innerPerm e π i)⟫_ℂ
          rw [sum_inner]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [HT.inner_tp]
          rfl
  have h2 : ((‖∑ a ∈ s, outProd F W e (y a)‖ ^ 2 : ℝ) : ℂ) = ∑ π : ∀ i, Equiv.Perm (Fin (n i)), ⟪v (Equiv.refl _), v (innerPerm e π)⟫_ℂ := by
    rw [← h1, inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 := congrArg norm h2
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h3
  rw [h3]
  refine (norm_sum_le _ _).trans ?_
  have h4 : ∀ π : ∀ i, Equiv.Perm (Fin (n i)), ‖⟪v (Equiv.refl _), v (innerPerm e π)⟫_ℂ‖ ≤ Q := fun π => by
    refine (norm_inner_le_norm _ _).trans ?_
    have h5 := two_mul_le_add_sq ‖v (Equiv.refl _)‖ ‖v (innerPerm e π)‖
    rw [hv, hv] at h5
    linarith
  refine (Finset.sum_le_sum fun π _ => h4 π).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end multi

/-! ### Velocities near the circles -/

section circles
variable {N : ℕ}

/-- Some velocity lies near the circle about `c i` with the radius `r`. -/
def rimSet (c : Fin N → ℝ × ℝ) (r δ : ℝ) : Set (Fin N → Vec3) := {k | ∃ i, |dist (velocityOf (k i)) (c i) - r| ≤ δ}

lemma measurable_rim (c : ℝ × ℝ) (r δ : ℝ) : MeasurableSet {k : Vec3 | |dist (velocityOf k) c - r| ≤ δ} := by
  refine measurableSet_le ?_ measurable_const
  exact ((measurable_velocityOf.dist measurable_const).sub_const r).abs

/-- If no velocity lies on the circles, velocities near the circles have a small probability. -/
lemma rim_tendsto {y : Fin N → T.H} {c : Fin N → ℝ × ℝ} {r : ℝ} (h : ∀ i, T.spec (y i) {k | dist (velocityOf k) (c i) = r} = 0) :
    Tendsto (fun M : ℕ => (Measure.pi fun i => T.spec (y i)).real (rimSet c r (2 * (1 / ((M : ℝ) + 1))))) atTop (nhds 0) := by
  classical
  let P : Measure (Fin N → Vec3) := Measure.pi fun i => T.spec (y i)
  let δ : ℕ → ℝ := fun M => 2 * (1 / ((M : ℝ) + 1))
  have hδ : Tendsto δ atTop (nhds 0) := by
    have a1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at a1
    exact a1
  have hδm : Antitone δ := fun a b hab => mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hab) (by norm_num)
  have h1 : ∀ i, Tendsto (fun M => P {k | |dist (velocityOf (k i)) (c i) - r| ≤ δ M}) atTop (nhds 0) := fun i => by
    have a1 := tendsto_measure_iInter_atTop (μ := P) (s := fun M : ℕ => {k : Fin N → Vec3 | |dist (velocityOf (k i)) (c i) - r| ≤ δ M})
      (fun M => ((measurable_rim (c i) r (δ M)).preimage (measurable_pi_apply i)).nullMeasurableSet) (fun a b hab k hk => le_trans hk (hδm hab)) ⟨0, measure_ne_top _ _⟩
    have a2 : P (⋂ M : ℕ, {k : Fin N → Vec3 | |dist (velocityOf (k i)) (c i) - r| ≤ δ M}) = 0 := by
      refine measure_mono_null (fun k hk => ?_) (Measure.pi_eval_preimage_null (fun i => T.spec (y i)) (h i))
      have a3 : |dist (velocityOf (k i)) (c i) - r| ≤ 0 := ge_of_tendsto' hδ fun M => Set.mem_iInter.1 hk M
      exact sub_eq_zero.1 (abs_nonpos_iff.1 a3)
    rw [a2] at a1
    exact a1
  have h2 : Tendsto (fun M => ∑ i, P {k | |dist (velocityOf (k i)) (c i) - r| ≤ δ M}) atTop (nhds 0) := by
    have a1 := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ => h1 i
    simpa using a1
  have h3 : ∀ M, P (rimSet c r (δ M)) ≤ ∑ i, P {k | |dist (velocityOf (k i)) (c i) - r| ≤ δ M} := fun M => by
    refine (measure_mono fun k hk => ?_).trans (measure_biUnion_finset_le Finset.univ _)
    obtain ⟨i, hk⟩ := hk
    exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ _, hk⟩
  have h4 : Tendsto (fun M => P (rimSet c r (δ M))) atTop (nhds 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h3
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
  rw [ENNReal.toReal_zero] at h5
  exact h5

/-- All circles but countably many have probability zero. -/
lemma rim_countable (y : Fin N → T.H) (c : Fin N → ℝ × ℝ) : ∃ C : Set ℝ, C.Countable ∧ ∀ r ∉ C, ∀ i, T.spec (y i) {k | dist (velocityOf k) (c i) = r} = 0 := by
  have h1 : ∀ i, {r : ℝ | 0 < T.spec (y i) {k | dist (velocityOf k) (c i) = r}}.Countable := fun i =>
    Measure.countable_meas_pos_of_disjoint_iUnion (fun r => (measurable_velocityOf.dist measurable_const) (measurableSet_singleton r))
      fun r r' hne => Set.disjoint_left.2 fun k (hk : _ = r) (hk' : _ = r') => hne (hk.symm.trans hk')
  refine ⟨⋃ i, {r : ℝ | 0 < T.spec (y i) {k | dist (velocityOf k) (c i) = r}}, Set.countable_iUnion h1, fun r hr i => ?_⟩
  by_contra h0
  exact hr (Set.mem_iUnion.2 ⟨i, pos_iff_ne_zero.2 h0⟩)

end circles

/-! ### The grid -/

section grid
variable (F : BosonFock T.particles) (W : F.space →ₗᵢ[ℂ] T.H) {k N : ℕ} {n : Fin k → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N) {d : Fin k → ℝ × ℝ} {r y : ℝ} {N₀ : ℕ}

/-- **One grid**: the terms with cells that are not close to each other and to the circles are products of the wanted form, the other ones have a small sum. -/
lemma nice_grid (hn0 : ∀ i, 0 < n i) (hnN : ∀ i, n i ≤ N₀) (x : Fin N → T.particles) (hx : ∀ p, T.spec (x p : T.H) {k | y < k.2.2} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ Submodule.span ℂ (Set.range fun X : Nice T (fun i => Metric.ball (d i) r) y N₀ => X.vec F W),
      ‖outProd F W e x - v‖ ^ 2 ≤ Fintype.card (∀ i, Equiv.Perm (Fin (n i))) * ((Measure.pi fun i => T.spec (x i : T.H)).real (nearSet N (6 * ε)) + (Measure.pi fun i => T.spec (x i : T.H)).real (rimSet (fun p => d (e.symm p).1) r (2 * ε))) := by
  classical
  obtain ⟨t, ht⟩ := exists_grid hε
  have hg : Measurable fun k : Vec3 => cell ε (velocityOf k) := (measurable_cell ε).comp measurable_velocityOf
  let Q : ℝ × ℝ → Set Vec3 := fun c => {k | cell ε (velocityOf k) = c}
  have hQ : ∀ c, MeasurableSet (Q c) := fun c => hg (measurableSet_singleton c)
  have hQd : ∀ c c', c ≠ c' → Disjoint (Q c) (Q c') := fun c c' hc => Set.disjoint_left.2 fun k (hk : _ = c) (hk' : _ = c') => hc (hk.symm.trans hk')
  let P : Fin N → ℝ × ℝ → T.particles := fun i c => ⟨T.E (Q c) (x i), E_particles (hQ c) (x i).2⟩
  have hsum : ∀ i, x i = ∑ c ∈ t, P i c := fun i => by
    refine Subtype.ext ?_
    have h1 : (((∑ c ∈ t, P i c : T.particles)) : T.H) = ∑ c ∈ t, T.E (Q c) (x i) := by
      rw [Submodule.coe_sum]
    rw [h1, sum_cells hg]
    have h2 : MeasurableSet {k : Vec3 | cell ε (velocityOf k) ∈ t} := hg t.measurableSet
    have h3 : {k : Vec3 | cell ε (velocityOf k) ∈ t}ᶜ ⊆ {k | velocityOf k ∉ Metric.closedBall (0 : ℝ × ℝ) 1} := fun k hk hk' => hk (ht _ hk')
    exact (HR.E_fix T h2 (measure_mono_null h3 (spec_velocity (x i : T.H)))).symm
  let J : Finset (Fin N → ℝ × ℝ) := Fintype.piFinset fun _ => t
  have hexp : outProd F W e x = ∑ a ∈ J, outProd F W e fun i => P i (a i) := by
    conv_lhs => rw [show x = fun i => ∑ c ∈ t, P i c from funext hsum]
    exact (outProd F W e).map_sum_finset (fun i c => P i c) fun _ => t
  let c : Fin N → ℝ × ℝ := fun p => d (e.symm p).1
  let good : (Fin N → ℝ × ℝ) → Prop := fun a => (∀ i j, i ≠ j → 4 * ε < dist (a i) (a j)) ∧ ∀ i, ε < |dist (a i) (c i) - r|
  refine ⟨∑ a ∈ J.filter good, outProd F W e fun i => P i (a i), Submodule.sum_mem _ fun a ha => Submodule.subset_span ?_, ?_⟩
  · -- the terms with good cells
    obtain ⟨hga, hgr⟩ : good a := (Finset.mem_filter.1 ha).2
    refine ⟨{ N := N, n := n, e := e, x := fun i => P i (a i), K := fun i => Metric.closedBall (a i) ε, n_pos := hn0, n_le := hnN, vel := fun i => ?_, energy := fun i => ?_, disjoint := fun i j hij => ?_, side := fun p => ?_ }, rfl⟩
    · refine ⟨isCompact_closedBall _ _, ?_, y, spec_E_null (hQ _) (measurable_energy_lt y) (hx i)⟩
      have h1 : MeasurableSet {k | velocityOf k ∉ Metric.closedBall (a i) ε} := (measurable_velocityOf Metric.isClosed_closedBall.measurableSet).compl
      change T.spec (T.E (Q (a i)) (x i)) _ = 0
      rw [HR.spec_E_apply T (hQ _) h1]
      refine measure_mono_null (t := ∅) (fun k hk => ?_) measure_empty
      have h2 : cell ε (velocityOf k) = a i := hk.2
      refine hk.1 (Metric.mem_closedBall.2 ?_)
      rw [← h2]
      exact dist_cell hε _
    · exact spec_E_null (hQ _) (measurable_energy_lt y) (hx i)
    · exact Metric.closedBall_disjoint_closedBall (by linarith [hga i j hij])
    · have h1 := hgr (e p)
      have h2 : c (e p) = d p.1 := by change d (e.symm (e p)).1 = _; rw [Equiv.symm_apply_apply]
      rw [h2] at h1
      have h3 : ∀ w ∈ Metric.closedBall (a (e p)) ε, |dist w (d p.1) - dist (a (e p)) (d p.1)| ≤ ε := fun w hw => (abs_dist_sub_le _ _ _).trans (Metric.mem_closedBall.1 hw)
      rcases lt_abs.1 h1 with h4 | h4
      · right
        refine Set.disjoint_left.2 fun w hw hw' => ?_
        have h5 := Metric.mem_closedBall.1 (Metric.closure_ball_subset_closedBall hw')
        have h6 := (abs_le.1 (h3 w hw)).1
        linarith
      · left
        rw [Metric.isOpen_ball.interior_eq]
        intro w hw
        have h6 := (abs_le.1 (h3 w hw)).2
        refine Metric.mem_ball.2 ?_
        linarith
  · -- the other terms
    have h1 : outProd F W e x - ∑ a ∈ J.filter good, outProd F W e (fun i => P i (a i)) = ∑ a ∈ J.filter (fun a => ¬ good a), outProd F W e fun i => P i (a i) := by
      rw [hexp, ← Finset.sum_filter_add_sum_filter_not J good, add_sub_cancel_left]
    rw [h1]
    refine (norm_sum_outProd_le F W e (α := Fin N → ℝ × ℝ) _ (fun a i => P i (a i)) fun a _ b _ hab => ?_).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      exact ⟨i, HR.E_orth T (hQ _) (hQ _) (hQd _ _ hi) _ _⟩
    · have h2 : ∀ a : Fin N → ℝ × ℝ, ∏ i, ‖P i (a i)‖ ^ 2 = (Measure.pi fun i => T.spec (x i : T.H)).real (Set.univ.pi fun i => Q (a i)) := fun a => by
        rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ => HR.norm_E_sq T (hQ _) _
      simp only [h2]
      refine le_trans ?_ (measureReal_union_le _ _)
      rw [← measureReal_biUnion_finset]
      · refine measureReal_mono (Set.iUnion₂_subset fun a ha k hk => ?_)
        have h3 : ¬ good a := (Finset.mem_filter.1 ha).2
        have h5 : ∀ i, dist (velocityOf (k i)) (a i) ≤ ε := fun i => by
          have h6 : cell ε (velocityOf (k i)) = a i := hk i trivial
          rw [← h6]; exact dist_cell hε _
        by_cases h4 : ∀ i j, i ≠ j → 4 * ε < dist (a i) (a j)
        · right
          have h6 : ¬ ∀ i, ε < |dist (a i) (c i) - r| := fun h => h3 ⟨h4, h⟩
          push Not at h6
          obtain ⟨i, hi⟩ := h6
          refine ⟨i, ?_⟩
          have h7 := (abs_dist_sub_le (velocityOf (k i)) (a i) (c i)).trans (h5 i)
          have h8 := abs_sub_le (dist (velocityOf (k i)) (c i)) (dist (a i) (c i)) r
          change |dist (velocityOf (k i)) (c i) - r| ≤ 2 * ε
          linarith
        · left
          push Not at h4
          obtain ⟨i, j, hij, h4⟩ := h4
          refine ⟨i, j, hij, ?_⟩
          have h7 := h5 i
          have h8 := h5 j
          rw [dist_comm] at h8
          linarith [dist_triangle4 (velocityOf (k i)) (a i) (a j) (velocityOf (k j))]
      · intro a _ b _ hab
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
        exact Set.disjoint_left.2 fun k hk hk' => Set.disjoint_left.1 (hQd _ _ hi) (hk i trivial) (hk' i trivial)
      · exact fun a _ => MeasurableSet.univ_pi fun i => hQ _

/-- **Products of scattering states** of particles with fixed masses are limits of sums of products of the wanted form, if no velocity lies on the circles. -/
theorem nice_mem (hn0 : ∀ i, 0 < n i) (hnN : ∀ i, n i ≤ N₀) (x : Fin N → T.particles) (hμ : ∀ p, ∃ μ : ℝ, 0 < μ ∧ (x p : T.H) ∈ T.massSpace {μ}) (hx : ∀ p, T.spec (x p : T.H) {k | y < k.2.2} = 0)
    (hr : ∀ p, T.spec (x p : T.H) {k | dist (velocityOf k) (d (e.symm p).1) = r} = 0) :
    outProd F W e x ∈ (Submodule.span ℂ (Set.range fun X : Nice T (fun i => Metric.ball (d i) r) y N₀ => X.vec F W)).topologicalClosure := by
  choose μ hμ0 hμx using hμ
  choose v hv hle using fun M : ℕ => nice_grid F W e (d := d) (r := r) hn0 hnN x hx (ε := 1 / ((M : ℝ) + 1)) (by positivity)
  have h1 := near_tendsto hμ0 fun i => (HR.mem_massSpace T (measurableSet_singleton (μ i)) (x i : T.H)).1 (hμx i)
  have h2 := rim_tendsto (y := fun i => (x i : T.H)) (c := fun p => d (e.symm p).1) hr
  have h3 := (h1.add h2).const_mul ((Fintype.card (∀ i, Equiv.Perm (Fin (n i))) : ℕ) : ℝ)
  rw [add_zero, mul_zero] at h3
  have h4 : Tendsto (fun M => ‖outProd F W e x - v M‖ ^ 2) atTop (nhds 0) := squeeze_zero (fun _ => sq_nonneg _) hle h3
  have h5 : Tendsto (fun M => ‖v M - outProd F W e x‖) atTop (nhds 0) := by
    have h6 := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at h6
    refine h6.congr fun M => ?_
    change Real.sqrt (‖outProd F W e x - v M‖ ^ 2) = _
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  exact mem_closure_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2 h5) (Eventually.of_forall hv)

end grid

end IsingCompleteness.VelMain
