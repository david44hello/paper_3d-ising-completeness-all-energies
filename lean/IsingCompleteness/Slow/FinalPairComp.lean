-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalPairFibers
public import IsingCompleteness.Velocity.ChainCut

/-!
# The sum over the lattice points of all factors, in one component

`pre T φ i` puts the projection to the complement of the vacuum in every factor and a cutoff `φ(H)` in the factor `i`. Occupied vectors with bounded energies do not change under the adjoint of its tensor product (`pre_adj`).
`comp_sum`: the sum over the lattice points of all factors is bounded by the form of one operator in the factor `i`, with one constant for every other factor.
-/

@[expose] public section

namespace IsingCompleteness.FPair
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter VelMain
open Fin6 hiding vec

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-! ### One factor -/

theorem occ₁_adj : ContinuousLinearMap.adjoint (occ₁ T) = occ₁ T := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, occ₁_apply, occ₁_apply, noVac, noVac, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

theorem funOf_adj (φ : ℝ → ℝ) : ContinuousLinearMap.adjoint (funOf φ (T.heat 1)) = funOf φ (T.heat 1) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.1 (cfc_predicate _ _)

/-- The cutoff vanishes on the vacuum. -/
theorem funOf_vac {φ : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) : funOf φ (T.heat 1) T.vac = 0 := by
  have h1 := Fib.norm_cfc_sq (Fib.gevrey_ofEnergy hφ) T.vac
  rw [spec_vac_dirac, integral_dirac] at h1
  have h2 : ofEnergy φ (Real.exp (-(0 : Vec3).2.2)) = 0 := by
    unfold ofEnergy
    rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg]
    exact Fib.gevrey_zero hφ fun h => absurd h.1 (not_le.2 ha)
  rw [h2] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1.trans (by norm_num)))

/-- The cutoff is one on the energies and momenta that occur. -/
theorem funOf_good {φ : ℝ → ℝ} {Λ a b Y : ℝ} (hφ : φ ∈ Gevrey Λ a b) (h1 : ∀ x ∈ Set.Icc T.m Y, φ x = 1) : (funOf φ (T.heat 1)).comp (T.E (goodSet T.m Y)) = T.E (goodSet T.m Y) := by
  have hG : MeasurableSet (goodSet T.m Y) := (goodSet_closed T.m Y).measurableSet
  ext u
  set v := T.E (goodSet T.m Y) u with hv
  change funOf φ (T.heat 1) v = v
  have hc := Fib.gevrey_ofEnergy hφ
  have hg : Continuous fun x => ofEnergy φ x - 1 := hc.sub continuous_const
  have e1 : cfc (fun x => ofEnergy φ x - 1) (T.heat 1) = funOf φ (T.heat 1) - 1 := by
    rw [cfc_sub (ofEnergy φ) (fun _ => 1) (T.heat 1) hc.continuousOn continuous_const.continuousOn, cfc_const_one ℝ (T.heat 1) (Fib.heat_selfAdjoint T)]
    rfl
  have h2 := Fib.norm_cfc_sq hg v
  have h3 : ∫ k, (ofEnergy φ (Real.exp (-k.2.2)) - 1) ^ 2 ∂(T.spec v) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have h4 : ∀ᵐ k ∂(T.spec v), k ∈ goodSet T.m Y := by
      rw [ae_iff]
      change T.spec v (goodSet T.m Y)ᶜ = 0
      rw [hv, HR.spec_E_apply T hG hG.compl, Set.compl_inter_self, measure_empty]
    filter_upwards [h4] with k hk
    obtain ⟨a1, a2, a3, -⟩ := hk
    have a4 : T.m ≤ k.2.2 := by
      refine a1.trans ?_
      unfold mass
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1])).trans (Real.sqrt_sq a2).le
    have h7 : ofEnergy φ (Real.exp (-k.2.2)) = 1 := by
      unfold ofEnergy
      rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg, h1 _ ⟨a4, a3⟩]
    rw [h7]; simp
  rw [h3, e1] at h2
  have h4 : funOf φ (T.heat 1) v - v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  exact sub_eq_zero.1 h4

theorem E_add_compl {A : Set Vec3} (hA : MeasurableSet A) : T.E A + T.E Aᶜ = ContinuousLinearMap.id ℂ T.H := form_ext fun ψ => by
  haveI := T.spec_finite ψ
  have h : ∀ B, MeasurableSet B → ⟪ψ, T.E B ψ⟫_ℂ = (((T.spec ψ).real B : ℝ) : ℂ) := fun B hB => by
    rw [← HR.norm_E_sq T hB, ← inner_self_cast]
    have h1 : T.E B (T.E B ψ) = T.E B ψ := by rw [← T.E_inter B B hB hB, Set.inter_self]
    rw [T.E_symm B hB, h1]
  have h2 : (T.spec ψ).real Set.univ = ‖ψ‖ ^ 2 := by rw [← HR.norm_E_sq T MeasurableSet.univ, HR.E_univ]
  rw [_root_.add_apply, inner_add_right, h A hA, h Aᶜ hA.compl, ← Complex.ofReal_add, measureReal_add_measureReal_compl hA, h2, ContinuousLinearMap.id_apply, inner_self_cast]

/-! ### All factors -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The projection to the complement of the vacuum in every factor, and the cutoff in the factor `i`. -/
noncomputable def pre (T : ScalingLimit S) (φ : ℝ → ℝ) (i : ι) : ι → T.H →L[ℂ] T.H := Function.update (fun _ => occ₁ T) i ((funOf φ (T.heat 1)).comp (occ₁ T))

theorem pre_norm {φ : ℝ → ℝ} (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (i j : ι) (u : T.H) : ‖pre T φ i j u‖ ≤ ‖u‖ := by
  have h1 : ‖occ₁ T u‖ ≤ ‖u‖ := by rw [occ₁_apply]; exact norm_noVac_le u
  unfold pre
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, ContinuousLinearMap.comp_apply]
    refine ((funOf φ (T.heat 1)).le_of_opNorm_le (norm_funOf_le _ h01) _).trans ?_
    rwa [one_mul]
  · rw [Function.update_of_ne hj]; exact h1

theorem pre_vac {φ : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) (i j : ι) (u : T.H) : ⟪T.vac, pre T φ i j u⟫_ℂ = 0 := by
  unfold pre
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, ContinuousLinearMap.comp_apply, ← funOf_adj, ContinuousLinearMap.adjoint_inner_right, funOf_vac ha hφ, inner_zero_left]
  · rw [Function.update_of_ne hj, occ₁_apply, noVac_vac]

/-- Occupied vectors with bounded energies do not change. -/
theorem pre_adj {φ : ℝ → ℝ} {Λ a b Y : ℝ} (hφ : φ ∈ Gevrey Λ a b) (h1 : ∀ x ∈ Set.Icc T.m (Y + 1), φ x = 1) (i : ι) {v : T.HH ι} (hocc : T.Occupied v) (hE : EnergiesIn (T.stepH ι) (Set.Iic Y) v) :
    ContinuousLinearMap.adjoint (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (pre T φ i)) v = v := by
  have hG : MeasurableSet (goodSet T.m (Y + 1)) := (goodSet_closed T.m _).measurableSet
  have hreg := regular_of_state (lt_add_one Y) hocc hE i
  -- the cutoff in the factor `i`
  have h2 : atF i (T.E (goodSet T.m (Y + 1))) v = v := by
    have h3 : atF i (T.E (goodSet T.m (Y + 1)) + T.E (goodSet T.m (Y + 1))ᶜ) v = v := by rw [E_add_compl hG, atF_id]; rfl
    rwa [atF_add, _root_.add_apply, hreg, add_zero] at h3
  have h3 : atF i (funOf φ (T.heat 1)) v = v := by
    conv_lhs => rw [← h2]
    rw [← ContinuousLinearMap.comp_apply, atF_comp, funOf_good hφ h1, h2]
  -- the adjoint is the product of the projection and the cutoff
  have h4 : ContinuousLinearMap.adjoint (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (pre T φ i)) = (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (atF i (funOf φ (T.heat 1))) := by
    have e1 : (T.occ : T.HH ι →L[ℂ] T.HH ι) = HT.map (Function.update (fun _ : ι => occ₁ T) i (occ₁ T)) := by rw [Function.update_eq_self]; rfl
    rw [HT.adjoint_map, e1, atF, HT.map_comp, update_comp]
    congr 1
    funext j
    unfold pre
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, ContinuousLinearMap.adjoint_comp, funOf_adj, occ₁_adj]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, occ₁_adj, ContinuousLinearMap.comp_id]
  rw [h4, ContinuousLinearMap.comp_apply, h3]
  exact hocc

/-! ### The sum over the lattice points -/

variable (Em : T.Embedding ω)

/-- Vectors orthogonal to the vacuum are orthogonal to the constants. -/
theorem emb_mean {u : T.H} (hu : ⟪T.vac, u⟫_ℂ = 0) : S.KE ω ∅ (Em.emb Unit (up T u)) = 0 := by
  refine KE_empty_zero _ ?_
  rw [← Em.emb_vac Unit, LinearIsometry.inner_map_map, up_eq]
  change ⟪HT.tp (fun _ : Unit => T.vac), HT.tp fun _ : Unit => u⟫_ℂ = 0
  rw [HT.inner_tp, Fintype.prod_unique, hu]

theorem qf_const (c : ℝ) (u : T.H) : qf ((c : ℂ) • ContinuousLinearMap.id ℂ T.H) u = c * ‖u‖ ^ 2 := by rw [qf_smul, qf_id]

theorem const_pos {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • ContinuousLinearMap.id ℂ T.H).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun x => ?_
  have e : ⟪((c : ℂ) • ContinuousLinearMap.id ℂ T.H) x, x⟫_ℂ = ((c * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [_root_.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, Complex.conj_ofReal, inner_self_cast]; push_cast; ring
  have h := mul_nonneg hc (sq_nonneg ‖x‖)
  rw [e]
  generalize c * ‖x‖ ^ 2 = q at h ⊢
  exact ⟨by simp, by simpa using h⟩

/-- **The sum over the lattice points of all factors.** In every factor there is Bessel's inequality with the constant `c`, and in the factor `i` the sum is bounded by the operator `A`. -/
theorem comp_sum (hω : (ω : Filter ℕ) ≤ atTop) {φ : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {σ r c : ℝ} (hc : 1 ≤ c)
    (hB : ∀ (G : Finset (ℤ × ℤ)) (f : S.KK ω Unit), S.KE ω ∅ f = 0 → ∑ z ∈ G, ‖S.KE ω (prodReg fun _ : Unit => bal σ z r) f‖ ^ 2 ≤ c * ‖f‖ ^ 2)
    (i : ι) {A : T.H →L[ℂ] T.H} (hA : A.IsPositive) (hF : ∀ (G : Finset (ℤ × ℤ)) (u : T.H), ∑ z ∈ G, ‖look Em (bal σ z r) (pre T φ i i u)‖ ^ 2 ≤ qf A u) (v : T.HH ι) (G : Finset (ι → ℤ × ℤ)) :
    ∑ z ∈ G, ‖S.KE ω (prodReg fun j => bal σ (z j) r) (Em.emb ι (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (pre T φ i) v))‖ ^ 2 ≤ c ^ Fintype.card ι * qf (atF i A) v := by
  classical
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  let K : ι → ℤ × ℤ → T.H →L[ℂ] T.H := fun j g => (ContinuousLinearMap.adjoint (pre T φ i j)).comp ((cell Em (bal σ g r)).comp (pre T φ i j))
  have hKq : ∀ j g u, qf (K j g) u = ‖look Em (bal σ g r) (pre T φ i j u)‖ ^ 2 := fun j g u => by
    rw [← qf_cell, qf, qf]
    simp only [K, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hKp : ∀ j g, (K j g).IsPositive := fun j g => by
    have e : K j g = (ContinuousLinearMap.adjoint ((look Em (bal σ g r)).comp (pre T φ i j))).comp ((look Em (bal σ g r)).comp (pre T φ i j)) := by
      simp only [K, cell, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
    rw [e]; exact ContinuousLinearMap.isPositive_adjoint_comp_self _
  -- one choice of lattice points
  have h1 : ∀ z : ι → ℤ × ℤ, ‖S.KE ω (prodReg fun j => bal σ (z j) r) (Em.emb ι (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (pre T φ i) v))‖ ^ 2 =
      qf (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) fun j => K j (z j)) v := fun z => by
    rw [norm_KE_map Em hω]
    have e : HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (fun j => K j (z j)) = (ContinuousLinearMap.adjoint (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (pre T φ i))).comp
        ((HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) fun j => cell Em (bal σ (z j) r)).comp (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (pre T φ i))) := by
      rw [HT.adjoint_map, HT.map_comp, HT.map_comp]
    rw [e, qf, qf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]
  -- all choices from one finite set
  let G' : Finset (ℤ × ℤ) := G.biUnion fun z => Finset.univ.image z
  have hG' : G ⊆ Fintype.piFinset fun _ : ι => G' := fun z hz => Fintype.mem_piFinset.2 fun j => Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem z (Finset.mem_univ j)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hG' fun z _ _ => sq_nonneg _).trans ?_
  rw [Finset.sum_congr rfl fun z _ => h1 z, ← qf_sum, sum_map_pi (fun _ : ι => G') K]
  -- the sums in the factors
  let d : ι → ℝ := fun j => if j = i then 1 else c
  let Q : ι → T.H →L[ℂ] T.H := Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) i A
  have hd0 : ∀ j, 0 ≤ d j := fun j => by simp only [d]; split_ifs; exacts [zero_le_one, hc0]
  have hdc : ∀ j, d j ≤ c := fun j => by simp only [d]; split_ifs; exacts [hc, le_rfl]
  have hQd : ∀ j, ((d j : ℝ) : ℂ) • Q j = if j = i then A else (c : ℂ) • ContinuousLinearMap.id ℂ T.H := fun j => by
    by_cases hj : j = i
    · subst hj; simp [d, Q]
    · simp [d, Q, hj]
  have hsum : ∀ j u, qf (∑ g ∈ G', K j g) u ≤ qf (((d j : ℝ) : ℂ) • Q j) u := fun j u => by
    rw [qf_sum, hQd]
    simp only [hKq]
    by_cases hj : j = i
    · rw [ite_eq_left hj, hj]; exact hF G' u
    · rw [ite_eq_right hj, qf_const]
      refine (hB G' (Em.emb Unit (up T (pre T φ i j u))) (emb_mean Em (pre_vac ha hφ i j u))).trans ?_
      rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (pre_norm h01 i j u) 2) hc0
  refine (qf_map_mono (fun j => Finset.sum_induction _ (fun P : T.H →L[ℂ] T.H => P.IsPositive) (fun _ _ h h' => h.add h') ContinuousLinearMap.isPositive_zero fun g _ => hKp j g) (fun j => ?_) hsum v).trans ?_
  · rw [hQd]; split_ifs; exacts [hA, const_pos hc0]
  -- the constants
  have e : HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (fun j => ((d j : ℝ) : ℂ) • Q j) = (((∏ j, d j : ℝ)) : ℂ) • atF i A := by
    rw [Complex.ofReal_prod]
    exact (HT.mapMulti (fun _ : ι => T.H) (fun _ : ι => T.H)).map_smul_univ (fun j => ((d j : ℝ) : ℂ)) Q
  rw [e, qf_smul]
  refine mul_le_mul_of_nonneg_right ?_ (qf_nonneg (atF_pos i hA) v)
  exact (Finset.prod_le_prod₀ (fun j _ => hd0 j) fun j _ => hdc j).trans (by rw [Finset.prod_const, Finset.card_univ])

/-- The version without the fibers. -/
theorem comp_sum_norm (hω : (ω : Filter ℕ) ≤ atTop) {φ : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {σ r c : ℝ} (hc : 1 ≤ c)
    (hB : ∀ (G : Finset (ℤ × ℤ)) (f : S.KK ω Unit), S.KE ω ∅ f = 0 → ∑ z ∈ G, ‖S.KE ω (prodReg fun _ : Unit => bal σ z r) f‖ ^ 2 ≤ c * ‖f‖ ^ 2)
    (i : ι) (v : T.HH ι) (G : Finset (ι → ℤ × ℤ)) :
    ∑ z ∈ G, ‖S.KE ω (prodReg fun j => bal σ (z j) r) (Em.emb ι (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (pre T φ i) v))‖ ^ 2 ≤ c ^ (Fintype.card ι + 1) * ‖v‖ ^ 2 := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine (comp_sum Em hω ha hφ h01 hc hB i (const_pos (T := T) hc0) (fun G u => ?_) v G).trans (le_of_eq ?_)
  · rw [qf_const]
    refine (hB G (Em.emb Unit (up T (pre T φ i i u))) (emb_mean Em (pre_vac ha hφ i i u))).trans ?_
    rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (pre_norm h01 i i u) 2) hc0
  · rw [atF_smul, atF_id, qf_smul, qf_id]; ring

end

end IsingCompleteness.FPair
