-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalFactors

/-!
# The total mass is a sum of masses if all velocities agree

`total_le` compares two functions of the energies and momenta of the factors. `exists_hat` gives the Schwartz function that belongs to a smooth function with compact support. `kinF` is the kinetic
energy of the factors relative to each other. If the masses of the factors lie in a finite set, a function of the total mass that vanishes near their sums is bounded by a multiple of `kinF`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

/-! ### The energies and momenta that occur -/

/-- The energies and momenta of one cluster with the energy at most `Y`. -/
def goodSet (m Y : ℝ) : Set Vec3 := {κ | m ≤ mass κ ∧ 0 ≤ κ.2.2 ∧ κ.2.2 ≤ Y ∧ κ.1 ^ 2 + κ.2.1 ^ 2 ≤ κ.2.2 ^ 2}

theorem goodSet_closed (m Y : ℝ) : IsClosed (goodSet m Y) := by
  have h1 : IsClosed {κ : Vec3 | m ≤ mass κ} := isClosed_le continuous_const HR.continuous_mass
  have h2 : IsClosed {κ : Vec3 | 0 ≤ κ.2.2} := isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {κ : Vec3 | κ.2.2 ≤ Y} := isClosed_le (by fun_prop) continuous_const
  have h4 : IsClosed {κ : Vec3 | κ.1 ^ 2 + κ.2.1 ^ 2 ≤ κ.2.2 ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

theorem goodSet_norm {m Y : ℝ} {κ : Vec3} (h : κ ∈ goodSet m Y) : ‖κ‖ ≤ Y := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have a1 : |κ.1| ≤ κ.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg κ.2.1]) h2
  have a2 : |κ.2.1| ≤ κ.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg κ.1]) h2
  refine max_le (a1.trans h3) (max_le (a2.trans h3) ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg h2]; exact h3

theorem goodSet_compact (m Y : ℝ) : IsCompact (goodSet m Y) :=
  Metric.isCompact_of_isClosed_isBounded (goodSet_closed m Y) ((Metric.isBounded_closedBall (x := (0 : Vec3)) (r := Y)).subset fun κ h => by
    rw [mem_closedBall_zero_iff]; exact goodSet_norm h)

/-- Finitely many small disjoint cells: the first one is the rest, the other ones lie in the set of the energies and momenta that occur, and on each of them the mass is in the finite set `D` or not. -/
theorem exists_cells (m Y : ℝ) (D : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (ℬ : Option (Fin n × Bool) → Set Vec3), (∀ b, MeasurableSet (ℬ b)) ∧ (∀ b b', b ≠ b' → Disjoint (ℬ b) (ℬ b')) ∧
    (⋃ b, ℬ b = Set.univ) ∧ ℬ none = (goodSet m Y)ᶜ ∧ ∀ i β, ℬ (some (i, β)) ⊆ goodSet m Y ∧ (∀ κ ∈ ℬ (some (i, β)), ∀ κ' ∈ ℬ (some (i, β)), ‖κ - κ'‖ ≤ δ) ∧
      (β = true → ∀ κ ∈ ℬ (some (i, β)), mass κ ∈ D) ∧ (β = false → ∀ κ ∈ ℬ (some (i, β)), mass κ ∉ D) := by
  classical
  obtain ⟨s, -, hs⟩ := (goodSet_compact m Y).elim_nhds_subcover (fun κ => Metric.ball κ (δ / 2)) fun κ _ => Metric.ball_mem_nhds κ (half_pos hδ)
  let q : Fin s.card → Vec3 := fun i => (s.equivFin.symm i).1
  let U : Fin s.card → Set Vec3 := fun i => Metric.ball (q i) (δ / 2)
  let A : Fin s.card → Set Vec3 := fun i => U i \ ⋃ j : Fin s.card, ⋃ _ : j < i, U j
  have hUm : ∀ i, MeasurableSet (U i) := fun i => measurableSet_ball
  have hAm : ∀ i, MeasurableSet (A i) := fun i => (hUm i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hUm j)
  have hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    have key : ∀ i j, i < j → Disjoint (A i) (A j) := fun i j hij => Set.disjoint_left.2 fun x hx hy => hy.2 (Set.mem_iUnion₂.2 ⟨i, hij, hx.1⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1
    · exact (key j i h1).symm
  have hAc : goodSet m Y ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (hs hx)
    have hne : (Finset.univ.filter fun i : Fin s.card => x ∈ U i).Nonempty := ⟨s.equivFin ⟨p, hp⟩, by simpa [U, q] using hxp⟩
    refine Set.mem_iUnion.2 ⟨(Finset.univ.filter fun i : Fin s.card => x ∈ U i).min' hne, ?_, ?_⟩
    · exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    · intro hx'
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx'
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxj⟩)) (not_le.2 hj)
  let M : Bool → Set Vec3 := fun β => if β then {κ | mass κ ∈ (D : Set ℝ)} else {κ | mass κ ∈ (D : Set ℝ)ᶜ}
  have hMm : ∀ β, MeasurableSet (M β) := fun β => by
    cases β
    · exact measurable_mass D.measurableSet.compl
    · exact measurable_mass D.measurableSet
  have hG : MeasurableSet (goodSet m Y) := (goodSet_closed m Y).measurableSet
  let ℬ : Option (Fin s.card × Bool) → Set Vec3 := fun b => b.elim (goodSet m Y)ᶜ fun p => goodSet m Y ∩ (A p.1 ∩ M p.2)
  refine ⟨s.card, ℬ, ?_, ?_, ?_, rfl, ?_⟩
  · rintro (_ | ⟨i, β⟩)
    · exact hG.compl
    · exact hG.inter ((hAm i).inter (hMm β))
  · rintro (_ | ⟨i, β⟩) (_ | ⟨j, γ⟩) h
    · exact absurd rfl h
    · exact Set.disjoint_left.2 fun x hx hy => hx hy.1
    · exact Set.disjoint_left.2 fun x hx hy => hy hx.1
    · by_cases hij : i = j
      · subst hij
        have hβ : β ≠ γ := fun h' => h (by rw [h'])
        refine Set.disjoint_left.2 fun x hx hy => ?_
        have h1 := hx.2.2
        have h2 := hy.2.2
        cases β <;> cases γ
        · exact hβ rfl
        · exact h1 h2
        · exact h2 h1
        · exact hβ rfl
      · exact Set.disjoint_left.2 fun x hx hy => Set.disjoint_left.1 (hAd i j hij) hx.2.1 hy.2.1
  · refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ goodSet m Y
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hAc hx)
      by_cases hD : mass x ∈ (D : Set ℝ)
      · exact Set.mem_iUnion.2 ⟨some (i, true), hx, hi, hD⟩
      · exact Set.mem_iUnion.2 ⟨some (i, false), hx, hi, hD⟩
    · exact Set.mem_iUnion.2 ⟨none, hx⟩
  · intro i β
    refine ⟨fun x hx => hx.1, fun κ hκ κ' hκ' => ?_, ?_, ?_⟩
    · have h1 : dist κ (q i) < δ / 2 := hκ.2.1.1
      have h2 : dist κ' (q i) < δ / 2 := hκ'.2.1.1
      rw [← dist_eq_norm]
      linarith [dist_triangle_right κ κ' (q i)]
    · rintro rfl κ hκ; exact Finset.mem_coe.1 hκ.2.2
    · rintro rfl κ hκ h; exact hκ.2.2 (Finset.mem_coe.2 h)

/-! ### Comparison of two functions of the energies and momenta -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- In every factor the energies and momenta are those of a cluster with the energy at most `Y`. -/
def Regular (Y : ℝ) (v : T.HH ι) : Prop := ∀ i, atF i (T.E (goodSet T.m Y)ᶜ) v = 0

theorem cellN_update {β : Type} (ℬ : β → Set Vec3) (c : ι → β) (i : ι) : cellN T ℬ c = HT.map (Function.update (fun j => T.E (ℬ (c j))) i (T.E (ℬ (c i)))) := by
  rw [cellN, Function.update_eq_self]

theorem cellN_atF {β : Type} (ℬ : β → Set Vec3) (c : ι → β) (i : ι) (A : T.H →L[ℂ] T.H) :
    (cellN T ℬ c).comp (atF i A) = HT.map (Function.update (fun j => T.E (ℬ (c j))) i ((T.E (ℬ (c i))).comp A)) := by
  rw [cellN_update ℬ c i, atF, HT.map_comp, update_comp]
  simp only [ContinuousLinearMap.comp_id]

theorem atF_cellN {β : Type} (ℬ : β → Set Vec3) (c : ι → β) (i : ι) (A : T.H →L[ℂ] T.H) :
    (atF i A).comp (cellN T ℬ c) = HT.map (Function.update (fun j => T.E (ℬ (c j))) i (A.comp (T.E (ℬ (c i))))) := by
  rw [cellN_update ℬ c i, atF, HT.map_comp, update_comp]
  simp only [ContinuousLinearMap.id_comp]

theorem E_comp {A B : Set Vec3} (hA : MeasurableSet A) (hB : MeasurableSet B) : (T.E A).comp (T.E B) = T.E (A ∩ B) := by
  ext ψ; rw [ContinuousLinearMap.comp_apply, ← T.E_inter A B hA hB]

theorem cellN_comm_atF {β : Type} {ℬ : β → Set Vec3} (hℬ : ∀ b, MeasurableSet (ℬ b)) (c : ι → β) (i : ι) {B : Set Vec3} (hB : MeasurableSet B) (v : T.HH ι) :
    cellN T ℬ c (atF i (T.E B) v) = atF i (T.E B) (cellN T ℬ c v) := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, cellN_atF, atF_cellN, E_comp (hℬ _) hB, E_comp hB (hℬ _), Set.inter_comm]

/-- **Comparison.** If `hat hG ≤ C hat hκ` where all masses are in `D`, the forms are related in the same way up to the parts of the factors with masses outside of `D`. -/
theorem total_le (hG hK : 𝓢(Fin k → Vec3, ℂ)) (Y : ℝ) (D : Finset ℝ) {C : ℝ} (hC : 0 ≤ C) {δ' : ℝ} (hδ' : 0 < δ')
    (h0 : ∀ κ : Fin k → Vec3, (∀ j, κ j ∈ goodSet T.m Y) → 0 ≤ (hat hK κ).re) (h1 : ∀ κ : Fin k → Vec3, (∀ j, κ j ∈ goodSet T.m Y) → (hat hG κ).re ≤ 1)
    (h2 : ∀ κ : Fin k → Vec3, (∀ j, κ j ∈ goodSet T.m Y) → (∀ j, mass (κ j) ∈ D) → (hat hG κ).re ≤ C * (hat hK κ).re) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin k) (v : T.HH ι), Regular Y v →
      (formF e hG v).re ≤ C * (formF e hK v).re + qf (sumAt ι (offMass T D)) v + δ' * ‖v‖ ^ 2 := by
  classical
  intro ι _ _ e v hv
  set LG := ∫ a : Fin k → Vec3, ‖a‖ ^ 1 * ‖hG a‖ with hLG
  set LK := ∫ a : Fin k → Vec3, ‖a‖ ^ 1 * ‖hK a‖ with hLK
  have hLG0 : 0 ≤ LG := integral_nonneg fun _ => by positivity
  have hLK0 : 0 ≤ LK := integral_nonneg fun _ => by positivity
  let W : ℝ := 3 * k * (LG + C * LK) + 1
  have hW : 0 < W := by positivity
  obtain ⟨n, ℬ, hℬ, hd, hu, hn, hc⟩ := exists_cells T.m Y D (δ := δ' / W) (by positivity)
  have hδ0 : 0 ≤ δ' / W := by positivity
  let x : (ι → Option (Fin n × Bool)) → T.HH ι := fun c => cellN T ℬ c v
  -- the projections to masses outside of `D`
  have hoffm : MeasurableSet {κ : Vec3 | mass κ ∈ (D : Set ℝ)ᶜ} := measurable_off D
  let w : (ι → Option (Fin n × Bool)) → ℝ := fun c => ∑ i, qf (atF i (offMass T D)) (x c)
  have hw0 : ∀ c, 0 ≤ w c := fun c => Finset.sum_nonneg fun i _ => qf_nonneg (atF_pos i (E_isPositive hoffm)) _
  -- cells with a factor that does not occur
  have hzero : ∀ c : ι → Option (Fin n × Bool), (∃ i, ℬ (c i) ⊆ (goodSet T.m Y)ᶜ) → x c = 0 := by
    rintro c ⟨i, hi⟩
    have hG' : MeasurableSet (goodSet T.m Y)ᶜ := (goodSet_closed T.m Y).measurableSet.compl
    have h3 : cellN T ℬ c (atF i (T.E (goodSet T.m Y)ᶜ) v) = x c := by
      rw [← ContinuousLinearMap.comp_apply, cellN_atF, E_comp (hℬ _) hG', Set.inter_eq_left.2 hi, ← cellN_update]
    rw [← h3, hv i, map_zero]
  -- one product of cells
  have hcell : ∀ c, (formF e hG (x c)).re ≤ C * (formF e hK (x c)).re + w c + δ' * ‖x c‖ ^ 2 := by
    intro c
    by_cases hbad : ∃ i, ℬ (c i) ⊆ (goodSet T.m Y)ᶜ
    · have h3 := hzero c hbad
      have h4 : ∀ h : 𝓢(Fin k → Vec3, ℂ), formF e h (0 : T.HH ι) = 0 := fun h => by simp [formF]
      rw [h3, h4, h4]
      have := hw0 c
      simp only [Complex.zero_re, mul_zero, norm_zero]
      norm_num
      exact this
    push Not at hbad
    have hsome : ∀ i, ∃ p, c i = some p := fun i => by
      rcases h3 : c i with _ | p
      · exact absurd (by rw [h3, hn]) (hbad i)
      · exact ⟨p, rfl⟩
    choose p hp using hsome
    have hne : ∀ i, (ℬ (c i)).Nonempty := fun i => by
      by_contra h3
      rw [Set.not_nonempty_iff_eq_empty] at h3
      exact hbad i (by rw [h3]; exact Set.empty_subset _)
    choose b hb using hne
    have hgood : ∀ i, b i ∈ goodSet T.m Y := fun i => by
      have := hb i; rw [hp i] at this; exact (hc (p i).1 (p i).2).1 this
    have hsmall : ∀ i, ∀ κ ∈ ℬ (c i), ‖κ - b i‖ ≤ δ' / W := fun i κ hκ => by
      have h3 := hb i
      rw [hp i] at h3 hκ
      exact (hc (p i).1 (p i).2).2.1 κ hκ (b i) h3
    have eG := formF_on_cell (T := T) hℬ c b hδ0 hsmall e hG v
    have eK := formF_on_cell (T := T) hℬ c b hδ0 hsmall e hK v
    set N := ‖x c‖ ^ 2 with hN
    have hN0 : 0 ≤ N := by positivity
    have rG : (formF e hG (x c)).re ≤ (hat hG fun j => b (e.symm j)).re * N + k * (3 * (δ' / W)) * LG * N := by
      have := (Complex.re_le_norm _).trans eG
      rw [Complex.sub_re, Complex.re_mul_ofReal] at this
      linarith
    have rK : (hat hK fun j => b (e.symm j)).re * N ≤ (formF e hK (x c)).re + k * (3 * (δ' / W)) * LK * N := by
      have := (Complex.re_le_norm _).trans ((norm_sub_rev _ _).trans_le eK)
      rw [Complex.sub_re, Complex.re_mul_ofReal] at this
      linarith
    have hWle : k * (3 * (δ' / W)) * LG * N + C * (k * (3 * (δ' / W)) * LK * N) ≤ δ' * N := by
      have h3 : k * (3 * (δ' / W)) * LG * N + C * (k * (3 * (δ' / W)) * LK * N) = (δ' * N) * ((3 * k * (LG + C * LK)) / W) := by ring
      rw [h3]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one hW]; simp only [W]; linarith
    by_cases hall : ∀ i, (p i).2 = true
    · have hD : ∀ i, mass (b i) ∈ D := fun i => by
        have := hb i; rw [hp i] at this; exact (hc (p i).1 (p i).2).2.2.1 (hall i) _ this
      have h3 := h2 (fun j => b (e.symm j)) (fun j => hgood _) fun j => hD _
      have h4 := mul_le_mul_of_nonneg_right h3 hN0
      have h5 := mul_le_mul_of_nonneg_left rK hC
      have := hw0 c
      nlinarith
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hif : (p i).2 = false := by simpa using hi
      have h3 := mul_le_mul_of_nonneg_right (h1 (fun j => b (e.symm j)) fun j => hgood _) hN0
      have h4 := mul_nonneg (h0 (fun j => b (e.symm j)) fun j => hgood _) hN0
      have h5 := mul_le_mul_of_nonneg_left (h4.trans rK) hC
      have h6 : N ≤ w c := by
        have h7 : atF i (offMass T D) (x c) = x c := by
          have : ℬ (c i) ⊆ {κ : Vec3 | mass κ ∈ (D : Set ℝ)ᶜ} := fun κ hκ => by
            rw [hp i] at hκ; exact fun h => (hc (p i).1 (p i).2).2.2.2 hif κ hκ (Finset.mem_coe.1 h)
          rw [← ContinuousLinearMap.comp_apply, offMass, atF_cellN, E_comp hoffm (hℬ _), Set.inter_eq_right.2 this, ← cellN_update]
        have h8 : qf (atF i (offMass T D)) (x c) = N := by rw [qf, h7, inner_self_cast, Complex.ofReal_re]
        rw [← h8]
        exact Finset.single_le_sum (f := fun i => qf (atF i (offMass T D)) (x c)) (fun i _ => qf_nonneg (atF_pos i (E_isPositive hoffm)) _) (Finset.mem_univ i)
      nlinarith
  -- the sum over the cells
  have hsumw : ∑ c, w c = qf (sumAt ι (offMass T D)) v := by
    rw [qf_sumAt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qf, form_cells hℬ hd hu (atF i (offMass T D)) (fun c v => cellN_comm_atF hℬ c i hoffm v) v, Complex.re_sum]
    rfl
  rw [formF_cells hℬ hd hu e hG v, formF_cells hℬ hd hu e hK v, norm_cells hℬ hd hu v, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← hsumw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hcell c

end

/-! ### Schwartz functions with a given transform -/

section
variable {k : ℕ}

/-- Coordinates of `k` vectors of space-time. -/
noncomputable def coordN (k : ℕ) : EuclideanSpace ℝ (Fin k × Fin 3) ≃L[ℝ] (Fin k → Vec3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v j => (v (j, 0), v (j, 1), v (j, 2))
      invFun := fun p => WithLp.toLp 2 fun x : Fin k × Fin 3 => ![(p x.1).1, (p x.1).2.1, (p x.1).2.2] x.2
      map_add' := fun v w => rfl
      map_smul' := fun r v => rfl
      left_inv := fun v => by ext ⟨j, i⟩; fin_cases i <;> rfl
      right_inv := fun p => rfl }

/-- The coordinates in which the sum of the Minkowski products is `2π` times the Euclidean product. -/
noncomputable def dualN (k : ℕ) : (Fin k → Vec3) ≃L[ℝ] EuclideanSpace ℝ (Fin k × Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun y : Fin k × Fin 3 => ![-(2 * Real.pi)⁻¹ * (x y.1).1, -(2 * Real.pi)⁻¹ * (x y.1).2.1, (2 * Real.pi)⁻¹ * (x y.1).2.2] y.2
      invFun := fun v j => (-(2 * Real.pi) * v (j, 0), -(2 * Real.pi) * v (j, 1), (2 * Real.pi) * v (j, 2))
      map_add' := fun v w => by ext ⟨j, i⟩; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext ⟨j, i⟩; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        have h : (2 * Real.pi) ≠ 0 := by positivity
        funext j
        ext <;> simp <;> field_simp
      right_inv := fun v => by
        have h : (2 * Real.pi) ≠ 0 := by positivity
        ext ⟨j, i⟩; fin_cases i <;> simp <;> field_simp }

theorem inner_dualN (v : EuclideanSpace ℝ (Fin k × Fin 3)) (x : Fin k → Vec3) : 2 * Real.pi * @inner ℝ _ _ v (dualN k x) = ∑ j, mink (coordN k v j) (x j) := by
  have h : (2 * Real.pi) ≠ 0 := by positivity
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_three]
  have h2 : mink (coordN k v j) (x j) = v (j, 2) * (x j).2.2 - v (j, 0) * (x j).1 - v (j, 1) * (x j).2.1 := rfl
  have h3 : ∀ i, @inner ℝ _ _ (v (j, i)) (dualN k x (j, i)) = v (j, i) * dualN k x (j, i) := fun i => by simp [mul_comm]
  have e0 : dualN k x (j, 0) = -(2 * Real.pi)⁻¹ * (x j).1 := rfl
  have e1 : dualN k x (j, 1) = -(2 * Real.pi)⁻¹ * (x j).2.1 := rfl
  have e2 : dualN k x (j, 2) = (2 * Real.pi)⁻¹ * (x j).2.2 := rfl
  rw [h2, h3, h3, h3, e0, e1, e2]
  field_simp
  ring

/-- Every smooth function with compact support of the energies and momenta of `k` clusters belongs to a Schwartz function. -/
theorem exists_hat (F : (Fin k → Vec3) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) : ∃ h : 𝓢(Fin k → Vec3, ℂ), ∀ κ, hat h κ = F κ := by
  obtain ⟨c₂, hc₂, h₂⟩ := HR.integral_comp_equiv (dualN k)
  have hcF : HasCompactSupport (F ∘ coordN k) := hc.comp_homeomorph (coordN k).toHomeomorph
  have hsF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ coordN k) := hF.comp (coordN k).contDiff
  let F' : 𝓢(EuclideanSpace ℝ (Fin k × Fin 3), ℂ) := hcF.toSchwartzMap hsF
  have hF' : ∀ v, F' v = F (coordN k v) := fun v => rfl
  let Fh : 𝓢(EuclideanSpace ℝ (Fin k × Fin 3), ℂ) := FourierTransform.fourier F'
  have hinv : ∀ v, ∫ w, Fh w * ee (2 * Real.pi * @inner ℝ _ _ v w) = F (coordN k v) := by
    intro v
    have h0 : FourierTransformInv.fourierInv Fh = F' := FourierTransform.fourierInv_fourier_eq F'
    have h1 : FourierTransformInv.fourierInv (Fh : EuclideanSpace ℝ (Fin k × Fin 3) → ℂ) v = F (coordN k v) := by
      rw [← SchwartzMap.fourierInv_coe, h0, hF']
    rw [← h1, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul, ee]
    rw [mul_comm, real_inner_comm]
    congr 2
    push_cast; ring
  refine ⟨c₂⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dualN k) Fh, fun κ => ?_⟩
  have h3 : ∀ a : Fin k → Vec3, (c₂⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dualN k) Fh : 𝓢(Fin k → Vec3, ℂ)) a * ee (∑ j, mink (κ j) (a j)) =
      c₂⁻¹ * (Fh (dualN k a) * ee (2 * Real.pi * @inner ℝ _ _ ((coordN k).symm κ) (dualN k a))) := by
    intro a
    rw [inner_dualN, ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc]
    rfl
  rw [hat]
  simp only [h3]
  rw [integral_const_mul, h₂ fun w => Fh w * ee (2 * Real.pi * @inner ℝ _ _ ((coordN k).symm κ) w), hinv, ContinuousLinearEquiv.apply_symm_apply, inv_mul_cancel_left₀ hc₂]

end

end IsingCompleteness.Fin6
