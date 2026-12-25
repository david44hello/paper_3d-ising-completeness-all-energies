-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesAsmLoc

/-!
# An empty collar, in the ultraproduct

Proposition 3.3 for vectors of the ultraproduct with a cutoff in the energy.
-/

@[expose] public section

namespace IsingCompleteness.ScA
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Functions of the energy in a Hilbert space -/

section hilbert
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) {ψ : ℝ → ℝ}

theorem funOf_energies (hc : Continuous (ofEnergy ψ)) {b : ℝ} (hb : ∀ E, ψ E ≠ 0 → E ≤ b) (x : X) : EnergiesIn A (Set.Iic b) (funOf ψ A x) := by
  intro g hg h0
  unfold funOf
  have h1 : cfc g A (cfc (ofEnergy ψ) A x) = (cfc g A * cfc (ofEnergy ψ) A) x := rfl
  rw [h1, ← cfc_mul g _ _ hg.continuousOn hc.continuousOn]
  have h2 : (fun t => g t * ofEnergy ψ t) = fun _ => 0 := by
    funext t
    unfold ofEnergy
    split_ifs with ht
    · rw [mul_zero]
    · push Not at ht
      by_cases h3 : ψ (-Real.log t) = 0
      · rw [h3, mul_zero]
      · have := h0 _ (hb _ h3)
        rw [neg_neg, Real.exp_log ht] at this
        rw [this, zero_mul]
  rw [h2, cfc_const_zero]; rfl

theorem funOf_inner (x y : X) : ⟪funOf ψ A x, y⟫_ℂ = ⟪x, funOf ψ A y⟫_ℂ := by
  have h : IsSelfAdjoint (funOf ψ A) := cfc_predicate _ _
  conv_lhs => rw [← ContinuousLinearMap.isSelfAdjoint_iff'.1 h]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem funOf_eigen (hA : IsSelfAdjoint A) (hc : Continuous (ofEnergy ψ)) (h1 : ofEnergy ψ 1 = 0) (v : X) (hv : A v = v) (hn : ⟪v, v⟫_ℂ = 1) : funOf ψ A v = 0 := by
  have h2 := Emb.cfc_intertwine ((innerSL ℂ v).smulRight v) (1 : X →L[ℂ] X) A (IsSelfAdjoint.one _) hA (fun z => by simp [hv]) (ofEnergy ψ) hc v
  rw [cfc_apply_one, h1] at h2
  have h3 : v = 0 ∨ cfc (ofEnergy ψ) A v = 0 := by simpa using h2.symm
  rcases h3 with h3 | h3
  · rw [h3, inner_zero_left] at hn; exact absurd hn zero_ne_one
  · exact h3

theorem funOf_ker (hA : IsSelfAdjoint A) (hc : Continuous (ofEnergy ψ)) (Q : X →L[ℂ] X) (hQ : ∀ z, Q (A z) = 0) (x : X) : Q (funOf ψ A x) = 0 := by
  have h2 := Emb.cfc_intertwine Q A 0 hA (IsSelfAdjoint.zero _) (fun z => by rw [hQ]; rfl) (ofEnergy ψ) hc x
  rw [cfc_apply_zero, show ofEnergy ψ 0 = 0 by simp [ofEnergy], map_zero] at h2
  exact h2

end hilbert

section collar
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- `wK` on the lattice. -/
noncomputable def wL (S : ScalingSequence) (k : ℕ) (ι : Type) [Fintype ι] (G : ℕ → Set Plane) : ℕ → S.L2 ι k →L[ℂ] S.L2 ι k
  | 0 => ContinuousLinearMap.id ℂ _
  | j + 1 => (ContinuousLinearMap.id ℂ _ - S.EB k (ov ι (G j))).comp (wL S k ι G j)

theorem wL_bdd (G : ℕ → Set Plane) (j : ℕ) : Ultra.OpBdd fun k => wL S k ι G j := by
  induction j with
  | zero => exact Ultra.opBdd_id
  | succ j ih => exact (Ultra.opBdd_id.sub (Emb.opBdd_EB _)).comp ih

theorem wK_eq_map (G : ℕ → Set Plane) (j : ℕ) : wK S ω ι G j = Ultra.map ω fun k => wL S k ι G j := by
  induction j with
  | zero => exact Ultra.map_id.symm
  | succ j ih =>
    have h1 : wK S ω ι G (j + 1) = (ContinuousLinearMap.id ℂ _ - S.KE ω (ov ι (G j))).comp (wK S ω ι G j) := rfl
    have h2 : (fun k => wL S k ι G (j + 1)) = fun k => (ContinuousLinearMap.id ℂ _ - S.EB k (ov ι (G j))).comp (wL S k ι G j) := rfl
    rw [h1, h2, ih, ← Ultra.map_id]
    unfold ScalingSequence.KE
    rw [← Ultra.map_sub _ _ Ultra.opBdd_id (Emb.opBdd_EB _), Ultra.map_comp _ _ (Ultra.opBdd_id.sub (Emb.opBdd_EB _)) (wL_bdd G j)]

theorem wL_eq_prod (k : ℕ) (G : ℕ → Set Plane) (q : ℕ) : wL S k ι G q = (List.ofFn fun j : Fin q => 1 - S.EB (ι := ι) k (ov ι (G (Fin.rev j)))).prod := by
  induction q with
  | zero => simp [wL]; rfl
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have h1 : (fun j : Fin q => 1 - S.EB (ι := ι) k (ov ι (G (Fin.rev j.succ : Fin (q + 1))))) = fun j : Fin q => 1 - S.EB (ι := ι) k (ov ι (G (Fin.rev j))) := by
      funext j
      have : ((Fin.rev j.succ : Fin (q + 1)) : ℕ) = (Fin.rev j : ℕ) := by simp only [Fin.val_rev, Fin.val_succ]; omega
      rw [this]
    have h2 : ((Fin.rev (0 : Fin (q + 1))) : ℕ) = q := by simp
    rw [h1, ← ih, h2]; rfl

/-- **An empty collar in the ultraproduct.** For `q > 2 n₀` good sets such that every small ball meets the complement of at most two of them, the product of the `1 - E_{G_j}` is small on localized vectors with bounded energies. -/
theorem collars_KK (T : ScalingLimit S) (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (m Y : ℝ) (hm : 0 < m) (hmT : m = T.m) (hY : m ≤ Y) (n₀ n₁ q : ℕ) (hn : 2 * Y / m ≤ n₀) (hq : 2 * n₀ < q) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (ρ r : ℝ) (G : ℕ → Set Plane) (w : ι → Plane) (Λ d e : ℝ) (ψ : ℝ → ℝ) (g : S.KK ω ι), Fintype.card ι ≤ n₁ → ρ₀ ≤ ρ → r ≤ Real.exp (ρ ^ (1 / 4 : ℝ)) →
      (∀ z : Plane, {j : Fin q | ∃ x, x ∉ G j ∧ dist x z ≤ Real.sqrt ρ}.ncard ≤ 2) → IsCut m Y Λ d e ψ →
        ‖wK S ω ι G q (cutK S ω ψ ι g)‖ ≤ C * out {x | dist x.2 (w x.1) ≤ r} (cutK S ω ψ ι g) + Real.exp (-(ρ ^ (1 / 4 : ℝ))) * ‖cutK S ω ψ ι g‖ := by
  have hYm : 21 / 20 * Y < (n₀ + 1) * (3 / 4 * m) := by
    rw [div_le_iff₀ hm] at hn; nlinarith
  obtain ⟨C, ρ₀, k₀, hC, h⟩ := prop_collars T hIn (3 / 4 * m) (21 / 20 * Y) n₀ n₁ q 1 (by linarith) (by linarith) (by linarith) hYm hq
  refine ⟨C, ρ₀, hC, fun ι _ ρ r G w Λ d e ψ g hι hρ hr hthin hψ => ?_⟩
  rcases isEmpty_or_nonempty ι with hem | hne
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [wK_succ, KE_of_empty, sub_self, norm_zero]
    exact add_nonneg (mul_nonneg hC.le (out_nonneg _ _)) (by positivity)
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω g
  have hc := hψ.cont hm
  have hB := opBdd_funOf S ι hc
  rw [cutK_of_nonempty, PhiK_eq T hIn hω ι hc, Ultra.map_mk _ hB x hx, wK_eq_map, Ultra.map_mk _ (wL_bdd G q) _ (hB.apply hx)]
  set y : ∀ k, S.L2 ι k := fun k => funOf ψ (S.step1 ι k) (x k) with hy
  have hyb : Ultra.Bdd y := hB.apply hx
  unfold out ScalingSequence.KE
  rw [Ultra.map_mk _ (Emb.opBdd_EB _) y hyb, ← Ultra.mk_sub _ _ hyb ((Emb.opBdd_EB _).apply hyb)]
  refine le_of_tendsto_of_tendsto (Ultra.norm_mk _ ((wL_bdd G q).apply hyb))
    (((Ultra.norm_mk _ (hyb.sub ((Emb.opBdd_EB _).apply hyb))).const_mul C).add ((Ultra.norm_mk y hyb).const_mul (Real.exp (-(ρ ^ (1 / 4 : ℝ)))))) (hω ?_)
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop (row_facts T hIn).choose] with k hk hk'
  have hf := (row_facts T hIn).choose_spec k hk' ι
  have hE : EnergiesIn (S.step1 ι k) (Set.Iic (21 / 20 * Y)) (y k) :=
    funOf_energies _ hc (fun E hne => (hψ.gevrey.2.1 (subset_tsupport ψ (Function.mem_support.2 hne))).2) (x k)
  have hsa : IsSelfAdjoint (S.step1 ι k) := (hf.heat_pos fun _ : ι => S.R k).isSelfAdjoint
  have hvac : ⟪S.oneN ι k, y k⟫_ℂ = 0 ∧ S.EB k Set.univ (y k) = y k := by
    have hc1 : ofEnergy ψ 1 = 0 := by
      unfold ofEnergy
      rw [ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 0), Real.log_one, neg_zero]
      by_contra h3
      have := (hψ.gevrey.2.1 (subset_tsupport ψ (Function.mem_support.2 h3))).1
      linarith
    constructor
    · rw [hy, ← funOf_inner, funOf_eigen _ hsa hc hc1 _ (hf.heat_one _) (RowsAux.inner_oneN_oneN S k), inner_zero_left]
    · have h2 := funOf_ker (S.step1 ι k) hsa hc (1 - S.EB k Set.univ) (fun z => by
        have h1 : (S.heatN (ι := ι) k fun _ => 0).comp (S.step1 ι k) = S.step1 ι k := by
          rw [ScalingSequence.step1, hf.heat_add]; congr 1; funext i; simp
        have h2 := congrArg (fun E => E z) h1
        rw [hf.heat_zero] at h2
        simp only [ContinuousLinearMap.comp_apply] at h2
        rw [Clus.one_sub_ap, h2, sub_self]) (x k)
      rw [Clus.one_sub_ap] at h2
      exact (sub_eq_zero.1 h2).symm
  have hthin' : ∀ z : ι × Plane, {j : Fin q | ∃ x ∈ (ov ι (G (Fin.rev j)))ᶜ, x.1 = z.1 ∧ dist x.2 z.2 ≤ Real.sqrt ρ}.ncard ≤ 2 := fun z => by
    refine le_trans ?_ (hthin z.2)
    rw [← Set.ncard_image_of_injective _ Fin.rev_injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨j, ⟨x, hx, -, hxz⟩, rfl⟩
    exact ⟨x.2, hx, hxz⟩
  have key := h k hk ι ρ r (fun j => (ov ι (G (Fin.rev j)))ᶜ) w (y k) hι hρ hr hthin' hvac.1 hvac.2 hE
  simp only [compl_compl, one_mul] at key
  rw [← wL_eq_prod] at key
  exact key

end collar

end IsingCompleteness.ScA
