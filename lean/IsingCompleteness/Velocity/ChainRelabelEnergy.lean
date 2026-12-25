-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainInduct
public import IsingCompleteness.Velocity.OutDense

/-!
# Scattering states of bounded energy

1. The energies of the outgoing state of some particles are at least the sum of lower bounds of the energies of the particles.
2. A scattering state with energies at most `y₂ ≤ y` that is orthogonal to the vacuum is a limit of sums of scattering states of at least one and at most `y / m` particles with energies at most `y` and with fixed masses.
3. The same for vectors of the tensor product that are fixed by a product of operators with such values.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter HR OutDense

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} {l : Filter ℝ}

/-! ### Lower bounds of the energies -/

/-- The energies of a scattering state are at least the sum of the lower bounds for the particles. -/
lemma scatter_energy_ge (hW : ScalingLimit.IsScattering F l W) {n : ℕ} (x : Fin n → T.particles) {a : Fin n → ℝ} (ha : ∀ i, T.spec ((x i : T.particles) : T.H) {k | k.2.2 < a i} = 0) :
    T.spec (W (F.prod n x)) {k | k.2.2 < ∑ i, a i} = 0 := by
  have hA : MeasurableSet {k : Vec3 | k.2.2 < ∑ i, a i} := measurableSet_lt (by fun_prop) measurable_const
  refine null_of_domination (fun χ hχ hc => scatter_domination hW x χ hχ hc) hA fun π => ?_
  rw [sumSpec, Measure.map_apply (by fun_prop) hA]
  have h1 : ∀ᵐ k ∂(Measure.pi fun i => T.spec ((x (π i) : T.particles) : T.H)), ∀ i, a (π i) ≤ (k i).2.2 := by
    refine ae_all_iff.2 fun i => ?_
    have h2 : ∀ᵐ q ∂(T.spec ((x (π i) : T.particles) : T.H)), a (π i) ≤ q.2.2 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ha (π i))] with q hq
      exact not_lt.1 hq
    exact (Measure.tendsto_eval_ae_ae (μ := fun i => T.spec ((x (π i) : T.particles) : T.H)) (i := i)).eventually h2
  refine measure_mono_null (fun k hk => ?_) (ae_iff.1 h1)
  intro h2
  have h3 : (∑ i, k i).2.2 < ∑ i, a i := hk
  rw [Prod.snd_sum, Prod.snd_sum, ← Equiv.sum_comp π a] at h3
  exact absurd h3 (not_lt.2 (Finset.sum_le_sum fun i _ => h2 i))

/-- Vectors with separated energies are orthogonal. -/
lemma orth_of_energy {p q : T.H} {a y : ℝ} (hp : T.spec p {k | k.2.2 < a} = 0) (hq : T.spec q {k | y < k.2.2} = 0) (h : y < a) : ⟪p, q⟫_ℂ = 0 := by
  have hA : MeasurableSet {k : Vec3 | a ≤ k.2.2} := measurableSet_le measurable_const (by fun_prop)
  have hB : MeasurableSet {k : Vec3 | k.2.2 ≤ y} := measurable_energy_le y
  have h1 : T.E {k | a ≤ k.2.2} p = p := E_fix T hA (measure_mono_null (fun k (hk : ¬ a ≤ k.2.2) => (show k.2.2 < a from not_le.1 hk)) hp)
  have h2 : T.E {k | k.2.2 ≤ y} q = q := E_fix T hB (measure_mono_null (fun k (hk : ¬ k.2.2 ≤ y) => (show y < k.2.2 from not_le.1 hk)) hq)
  rw [← h1, ← h2]
  exact E_orth T hA hB (Set.disjoint_left.2 fun k (hk : a ≤ k.2.2) (hk' : k.2.2 ≤ y) => absurd (hk.trans hk') (not_le.2 h)) p q

/-! ### Products of vectors from a total set -/

/-- A closed subspace that contains all products of vectors with the property `Q` contains all products, if every closed subspace with these vectors contains all particle states. -/
lemma prod_mem_of (F : BosonFock T.particles) {M' : Submodule ℂ F.space} (hM' : IsClosed (M' : Set F.space)) {Q : T.particles → Prop}
    (hQ : ∀ M : Submodule ℂ T.particles, IsClosed (M : Set T.particles) → (∀ u, Q u → u ∈ M) → ∀ x, x ∈ M) {n : ℕ} (h : ∀ x : Fin n → T.particles, (∀ i, Q (x i)) → F.prod n x ∈ M') (x : Fin n → T.particles) : F.prod n x ∈ M' := by
  classical
  have key : ∀ (s : Finset (Fin n)) (x : Fin n → T.particles), (∀ i ∉ s, Q (x i)) → F.prod n x ∈ M' := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x hx => h x fun i => hx i (Finset.notMem_empty i)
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
      have h1 : x i ∈ M'.comap L := by
        refine hQ (M'.comap L) (hM'.preimage hLc) (fun u hu => ?_) (x i)
        change F.prod n (Function.update x i u) ∈ M'
        refine ih _ fun j hj => ?_
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          exact hu
        · rw [Function.update_of_ne hji]
          exact hx j fun h => (Finset.mem_insert.1 h).elim hji hj
      have h2 : F.prod n (Function.update x i (x i)) ∈ M' := h1
      rwa [Function.update_eq_self] at h2
  exact key Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

/-- A state of one mass shell with energies at most `y`, or with energies above some `y' > y`. -/
def Sided (T : ScalingLimit S) (y : ℝ) (u : T.particles) : Prop :=
  (∃ μ : ℝ, 0 < μ ∧ (u : T.H) ∈ T.massSpace {μ}) ∧ (T.spec (u : T.H) {k | y < k.2.2} = 0 ∨ ∃ y' > y, T.spec (u : T.H) {k | k.2.2 < y'} = 0)

lemma shell_E {A : Set Vec3} (hA : MeasurableSet A) {μ : ℝ} {u : T.H} (hu : u ∈ T.massSpace {μ}) : T.E A u ∈ T.massSpace {μ} := by
  rw [mem_massSpace T (measurableSet_singleton μ), E_comm T (measurable_shell μ) hA, (mem_massSpace T (measurableSet_singleton μ) u).1 hu]

lemma sided_total (y : ℝ) (M : Submodule ℂ T.particles) (hM : IsClosed (M : Set T.particles)) (h : ∀ u, Sided T y u → u ∈ M) (x : T.particles) : x ∈ M := by
  refine particles_induction M hM (fun u μ hμ hu _ => ?_) x
  let A : Set Vec3 := {k | k.2.2 ≤ y}
  let B : ℕ → Set Vec3 := fun j => {k | y + 1 / ((j : ℝ) + 1) ≤ k.2.2}
  have hA : MeasurableSet A := measurable_energy_le y
  have hB : ∀ j, MeasurableSet (B j) := fun j => measurableSet_le measurable_const (by fun_prop)
  have hpos : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hAB : ∀ j, Disjoint A (B j) := fun j => Set.disjoint_left.2 fun k (hk : k.2.2 ≤ y) (hk' : y + 1 / ((j : ℝ) + 1) ≤ k.2.2) => by linarith [hpos j]
  have h1 : Tendsto (fun j => T.E (A ∪ B j) (u : T.H)) atTop (nhds (u : T.H)) := by
    refine E_tendsto T (fun j => hA.union (hB j)) (fun a b hab => Set.union_subset_union_right _ fun k (hk : y + 1 / ((a : ℝ) + 1) ≤ k.2.2) => ?_) ?_
    · have h2 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := Nat.one_div_le_one_div hab
      change y + 1 / ((b : ℝ) + 1) ≤ k.2.2
      linarith
    · refine measure_mono_null (t := ∅) (fun k hk => ?_) measure_empty
      refine (hk ?_).elim
      by_cases hky : k.2.2 ≤ y
      · exact Set.mem_iUnion.2 ⟨0, Or.inl hky⟩
      · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hky))
        refine Set.mem_iUnion.2 ⟨j, Or.inr ?_⟩
        change y + 1 / ((j : ℝ) + 1) ≤ k.2.2
        linarith
  have h2 : ∀ j, (⟨T.E (A ∪ B j) (u : T.H), E_particles (hA.union (hB j)) u.2⟩ : T.particles) ∈ M := fun j => by
    have h3 : (⟨T.E (A ∪ B j) (u : T.H), E_particles (hA.union (hB j)) u.2⟩ : T.particles) = ⟨T.E A (u : T.H), E_particles hA u.2⟩ + ⟨T.E (B j) (u : T.H), E_particles (hB j) u.2⟩ :=
      Subtype.ext (E_union T hA (hB j) (hAB j) (u : T.H))
    rw [h3]
    refine M.add_mem (h _ ⟨⟨μ, hμ, shell_E hA hu⟩, Or.inl (energy_bound y _)⟩) (h _ ⟨⟨μ, hμ, shell_E (hB j) hu⟩, Or.inr ⟨y + 1 / ((j : ℝ) + 1), by linarith [hpos j], ?_⟩⟩)
    change T.spec (T.E (B j) (u : T.H)) _ = 0
    rw [spec_E_apply T (hB j) (measurableSet_lt (by fun_prop) measurable_const)]
    refine measure_mono_null (t := ∅) (fun k hk => ?_) measure_empty
    exact (not_le.2 (show k.2.2 < y + 1 / ((j : ℝ) + 1) from hk.1)) hk.2
  exact hM.mem_of_tendsto (tendsto_subtype_rng.2 h1) (Eventually.of_forall h2)

/-! ### Scattering states with bounded energies -/

/-- The scattering states of at least one and at most `N₀` particles with fixed masses and with energies at most `y`. -/
def lowProds (F : BosonFock T.particles) (W : F.space →ₗᵢ[ℂ] T.H) (y : ℝ) (N₀ : ℕ) : Set T.H :=
  {v | ∃ (n : ℕ) (x : Fin n → T.particles), 0 < n ∧ n ≤ N₀ ∧ (∀ i, ∃ μ : ℝ, 0 < μ ∧ ((x i : T.particles) : T.H) ∈ T.massSpace {μ}) ∧ (∀ i, T.spec ((x i : T.particles) : T.H) {k | y < k.2.2} = 0) ∧ v = W (F.prod n x)}

lemma U_lowProds (hW : ScalingLimit.IsScattering F l W) (a : Vec3) {y : ℝ} {N₀ : ℕ} {v : T.H} (hv : v ∈ lowProds F W y N₀) : T.U a v ∈ lowProds F W y N₀ := by
  obtain ⟨n, x, h0, h1, h2, h3, rfl⟩ := hv
  refine ⟨n, fun i => ⟨T.U a (x i), U_particles a (x i).2⟩, h0, h1, fun i => ?_, fun i => ?_, hW.translation a n x _ fun i => rfl⟩
  · obtain ⟨μ, hμ, hx⟩ := h2 i
    refine ⟨μ, hμ, ?_⟩
    change T.U a (x i) ∈ T.massSpace {μ}
    rw [mem_massSpace T (measurableSet_singleton μ), E_U T (measurable_shell μ), (mem_massSpace T (measurableSet_singleton μ) _).1 hx]
  · change T.spec (T.U a (x i)) _ = 0
    rw [spec_U_eq]
    exact h3 i

/-- **Scattering states with energies at most `y₂ ≤ y`** that are orthogonal to the vacuum are limits of sums of scattering states of at most `y / m` particles with energies at most `y`. -/
theorem low_dense (hW : ScalingLimit.IsScattering F l W) {y y₂ : ℝ} (hy₂ : y₂ ≤ y) {b : T.H} (hb0 : ⟪T.vac, b⟫_ℂ = 0) (hb : T.spec b {k | y₂ < k.2.2} = 0) (hf : ∃ f, W f = b) :
    b ∈ (Submodule.span ℂ (lowProds F W y ⌊y / T.m⌋₊)).topologicalClosure := by
  have hm := T.m_pos
  set V := (Submodule.span ℂ (lowProds F W y ⌊y / T.m⌋₊)).topologicalClosure with hVdef
  have hVcl : IsClosed (V : Set T.H) := Submodule.isClosed_topologicalClosure _
  have hVc : CompleteSpace V := hVcl.completeSpace_coe
  have hgen : ∀ v ∈ lowProds F W y ⌊y / T.m⌋₊, v ∈ V := fun v hv => Submodule.le_topologicalClosure _ (Submodule.subset_span hv)
  -- the subspace is invariant under the translations
  have hU : ∀ (a : Vec3), ∀ x ∈ V, T.U a x ∈ V := by
    intro a
    have h1 : V ≤ V.comap (T.U a).toLinearMap := Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun v hv => hgen _ (U_lowProds hW a hv)) (hVcl.preimage (T.U a).continuous)
    exact fun x hx => h1 hx
  -- it is orthogonal to the vacuum and lies in the range of the scattering map
  have hvac : ∀ x ∈ V, ⟪T.vac, x⟫_ℂ = 0 := by
    have h1 : V ≤ (ℂ ∙ T.vac)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_orthogonal _)
      rintro _ ⟨n, x, hn, -, -, -, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      rw [← hW.vacuum fun i => i.elim0, W.inner_map_map]
      exact F.inner_ne 0 n _ _ hn.ne
    exact fun x hx => Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hx)
  have hRcl : IsClosed (LinearMap.range W.toLinearMap : Set T.H) := W.isometry.isClosedEmbedding.isClosed_range
  have hR : V ≤ LinearMap.range W.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hRcl
    rintro _ ⟨n, x, -, -, -, -, rfl⟩
    exact ⟨_, rfl⟩
  -- the part of `b` that is orthogonal to the subspace
  obtain ⟨p, hp, q, hq, hpq⟩ := V.exists_add_mem_mem_orthogonal b
  have hqE : T.spec q {k | y₂ < k.2.2} = 0 := by
    have h1 := congrArg (fun ρ : Measure Vec3 => ρ {k | y₂ < k.2.2}) (spec_orth hU hp hq)
    simp only [Measure.add_apply] at h1
    rw [← hpq, hb] at h1
    exact (add_eq_zero.1 h1.symm).2
  have hq0 : ⟪T.vac, q⟫_ℂ = 0 := by
    have h1 : q = b - p := by rw [hpq, add_sub_cancel_left]
    rw [h1, inner_sub_right, hb0, hvac p hp, sub_zero]
  obtain ⟨g, hg⟩ : ∃ g, W g = q := by
    obtain ⟨f, hf⟩ := hf
    obtain ⟨f', hf'⟩ := hR hp
    refine ⟨f - f', ?_⟩
    have h1 : W f' = p := hf'
    rw [map_sub, hf, h1, hpq, add_sub_cancel_left]
  -- it is orthogonal to all scattering states
  let M' : Submodule ℂ F.space := (ℂ ∙ q)ᗮ.comap W.toLinearMap
  have hM' : IsClosed (M' : Set F.space) := (Submodule.isClosed_orthogonal _).preimage W.continuous
  have hall : ∀ (n : ℕ) (x : Fin n → T.particles), F.prod n x ∈ M' := by
    intro n
    refine prod_mem_of F hM' (sided_total y) fun x hx => ?_
    change W (F.prod n x) ∈ (ℂ ∙ q)ᗮ
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_
    -- every particle has at least the energy `m`
    have hlow : ∀ i, T.spec ((x i : T.particles) : T.H) {k | k.2.2 < T.m} = 0 := fun i => by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ae_gap (particles_vac (x i).2)] with k hk
      exact not_lt.2 hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hW.vacuum]; exact hq0
    by_cases hN : n ≤ ⌊y / T.m⌋₊
    · by_cases hside : ∀ i, T.spec ((x i : T.particles) : T.H) {k | y < k.2.2} = 0
      · exact (Submodule.mem_orthogonal _ _).1 hq _ (hgen _ ⟨n, x, hn, hN, fun i => (hx i).1, hside, rfl⟩)
      · -- one particle has a large energy
        push Not at hside
        obtain ⟨i, hi⟩ := hside
        obtain ⟨y', hy', hE⟩ := (hx i).2.resolve_left hi
        refine orth_of_energy (scatter_energy_ge hW x (a := fun j => if j = i then y' else T.m) fun j => ?_) hqE ?_
        · by_cases hj : j = i
          · subst hj; simp only [if_true]; exact hE
          · simp only [hj, if_false]; exact hlow j
        · by_cases hy0 : 0 ≤ y'
          · have h1 := Finset.single_le_sum (f := fun j => if j = i then y' else T.m) (fun j _ => by
              by_cases hj : j = i
              · simp only [hj, if_true]; exact hy0
              · simp only [hj, if_false]; exact hm.le) (Finset.mem_univ i)
            simp only [if_true] at h1
            linarith
          · -- this case does not occur
            exfalso
            have h1 : y / T.m < 0 := div_neg_of_neg_of_pos (by linarith) hm
            rw [Nat.floor_of_nonpos h1.le] at hN
            omega
    · -- too many particles
      refine orth_of_energy (scatter_energy_ge hW x (a := fun _ => T.m) hlow) hqE ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 := Nat.lt_of_floor_lt (not_le.1 hN)
      rw [div_lt_iff₀ hm] at h1
      linarith
  have htop : (⊤ : Submodule ℂ F.space) ≤ M' := by
    rw [← F.dense]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hM'
    rintro _ ⟨n, x, rfl⟩
    exact hall n x
  have h1 : ⟪W g, q⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (htop (Submodule.mem_top (x := g)))
  rw [hg] at h1
  have h2 : q = 0 := inner_self_eq_zero.1 h1
  rw [hpq, h2, add_zero]
  exact hp

/-- **Vectors of the tensor product** that are fixed by a product of operators with values in the closed span of `G` are limits of sums of products of vectors from `G`. -/
theorem tensor_dense {k : ℕ} {G : Set T.H} {B : T.H →L[ℂ] T.H} (hB : ∀ x, B x ∈ (Submodule.span ℂ G).topologicalClosure) {v : T.HH (Fin k)} (hv : HT.map (fun _ : Fin k => B) v = v) :
    v ∈ (Submodule.span ℂ {w : T.HH (Fin k) | ∃ g : Fin k → T.H, (∀ i, g i ∈ G) ∧ w = HT.tp g}).topologicalClosure := by
  set V := (Submodule.span ℂ {w : T.HH (Fin k) | ∃ g : Fin k → T.H, (∀ i, g i ∈ G) ∧ w = HT.tp g}).topologicalClosure with hVdef
  have hVcl : IsClosed (V : Set (T.HH (Fin k))) := Submodule.isClosed_topologicalClosure _
  have h1 : (⊤ : Submodule ℂ (T.HH (Fin k))) ≤ V.comap (HT.map fun _ : Fin k => B).toLinearMap := by
    rw [← HT.dense_tp]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (hVcl.preimage (HT.map fun _ : Fin k => B).continuous)
    rintro _ ⟨x, rfl⟩
    change HT.map (fun _ : Fin k => B) (HT.tp x) ∈ V
    rw [HT.map_tp]
    have hx : (fun i => B (x i)) ∈ closure (Set.univ.pi fun _ : Fin k => ((Submodule.span ℂ G : Submodule ℂ T.H) : Set T.H)) := by
      rw [closure_pi_set]
      exact fun i _ => hB (x i)
    refine map_mem_closure HT.continuous_tp hx fun z hz => ?_
    exact HTCore.multilinear_mem (HT.tpL fun _ : Fin k => T.H).toMultilinearMap (fun _ => G) (Submodule.span ℂ {w : T.HH (Fin k) | ∃ g : Fin k → T.H, (∀ i, g i ∈ G) ∧ w = HT.tp g}) (fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩) z fun i => hz i trivial
  have h2 : HT.map (fun _ : Fin k => B) v ∈ V := h1 (Submodule.mem_top (x := v))
  rwa [hv] at h2

end IsingCompleteness.VelMain
