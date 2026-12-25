-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import IsingCompleteness.Rows.BasicHeat

/-!
# Positivity of the heat operators and the gap
-/

@[expose] public section

namespace IsingCompleteness.RowsAux
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Functions of finitely many spins -/

section loc
variable {ι : Type} (ρ : Measure (ι → Spins)) [IsProbabilityMeasure ρ]

/-- The span of the patterns on finite subsets of `A`. -/
noncomputable def patSpan (A : Set (ι × Site)) : Submodule ℂ (Lp ℂ 2 ρ) :=
  Submodule.span ℂ {v | ∃ F : Finset (ι × Site), (F : Set (ι × Site)) ⊆ A ∧ ∃ η, v = pv ρ F η}

lemma patSpan_le (A : Set (ι × Site)) : patSpan ρ A ≤ lpMeas ℂ ℂ (copyAlg A) 2 ρ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨F, hF, η, rfl⟩
  exact pv_mem ρ hF η

lemma patSpan_dense {A : Set (ι × Site)} {p : Lp ℂ 2 ρ → Prop} (hcl : IsClosed {f | p f}) (h : ∀ a ∈ patSpan ρ A, p a)
    {f : Lp ℂ 2 ρ} (hf : f ∈ lpMeas ℂ ℂ (copyAlg A) 2 ρ) : p f := by
  have h1 := dense_pats ρ A hf
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h1
  exact closure_minimal (fun g hg => h g hg) hcl h1

/-- A vector of the span is a bounded function of finitely many spins. -/
lemma patSpan_local {A : Set (ι × Site)} {a : Lp ℂ 2 ρ} (ha : a ∈ patSpan ρ A) :
    ∃ (F : Finset (ι × Site)) (φ : (ι → Spins) → ℂ), (F : Set (ι × Site)) ⊆ A ∧
      (∀ σ τ : ι → Spins, (∀ z ∈ F, σ z.1 z.2 = τ z.1 z.2) → φ σ = φ τ) ∧ Measurable φ ∧ (∃ C : ℝ, ∀ σ, ‖φ σ‖ ≤ C) ∧ a =ᵐ[ρ] φ := by
  classical
  unfold patSpan at ha
  refine Submodule.span_induction (p := fun (a : Lp ℂ 2 ρ) _ => ∃ (F : Finset (ι × Site)) (φ : (ι → Spins) → ℂ), (F : Set (ι × Site)) ⊆ A ∧
      (∀ σ τ : ι → Spins, (∀ z ∈ F, σ z.1 z.2 = τ z.1 z.2) → φ σ = φ τ) ∧ Measurable φ ∧ (∃ C : ℝ, ∀ σ, ‖φ σ‖ ≤ C) ∧ a =ᵐ[ρ] φ) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨F, hF, η, rfl⟩
    refine ⟨F, (pat F η).indicator fun _ => 1, hF, fun σ τ h => ?_, measurable_const.indicator (measurableSet_pat F η), ⟨1, fun σ => ?_⟩, pv_ae ρ F η⟩
    · have hiff : σ ∈ pat F η ↔ τ ∈ pat F η := forall₂_congr fun z hz => by rw [h z hz]
      by_cases hm : σ ∈ pat F η
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.1 hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.2 hm)]
    · exact (norm_indicator_le_norm_self _ _).trans (by simp)
  · exact ⟨∅, fun _ => 0, by simp, fun _ _ _ => rfl, measurable_const, ⟨0, by simp⟩, Lp.coeFn_zero _ _ _⟩
  · rintro a b _ _ ⟨F, φ, h1, h2, h3, ⟨C, h4⟩, h5⟩ ⟨G, ψ, g1, g2, g3, ⟨D, g4⟩, g5⟩
    refine ⟨F ∪ G, fun σ => φ σ + ψ σ, by rw [Finset.coe_union]; exact Set.union_subset h1 g1, fun σ τ h => ?_, h3.add g3,
      ⟨C + D, fun σ => (norm_add_le _ _).trans (add_le_add (h4 σ) (g4 σ))⟩, ?_⟩
    · beta_reduce
      rw [h2 σ τ fun z hz => h z (Finset.mem_union_left _ hz), g2 σ τ fun z hz => h z (Finset.mem_union_right _ hz)]
    · filter_upwards [Lp.coeFn_add a b, h5, g5] with σ e1 e2 e3
      rw [e1, Pi.add_apply, e2, e3]
  · rintro c a _ ⟨F, φ, h1, h2, h3, ⟨C, h4⟩, h5⟩
    refine ⟨F, fun σ => c * φ σ, h1, fun σ τ h => congrArg (c * ·) (h2 σ τ h), h3.const_mul c, ⟨‖c‖ * C, fun σ => ?_⟩, ?_⟩
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h4 σ) (norm_nonneg c)
    · filter_upwards [Lp.coeFn_smul c a, h5] with σ e1 e2
      rw [e1, Pi.smul_apply, e2, smul_eq_mul]

end loc

/-! ### Positivity -/

section pos
variable {S : ScalingSequence} {k : ℕ} {ι : Type} [Fintype ι]

/-- One copy is drawn again. -/
lemma mp_update [DecidableEq ι] (i : ι) : MeasurePreserving (fun q : Spins × (ι → Spins) => Function.update q.2 i q.1)
    ((S.μ k).prod (S.lawN ι k)) (S.lawN ι k) := by
  have hm : Measurable (fun q : Spins × (ι → Spins) => Function.update q.2 i q.1) := measurable_update'.comp measurable_swap
  refine ⟨hm, ?_⟩
  symm
  unfold ScalingSequence.lawN
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun q : Spins × (ι → Spins) => Function.update q.2 i q.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h0, h⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h0
      · simpa [hj] using h j
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ (fun j => S.μ k (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => S.μ k (Function.update s i Set.univ j)) (Finset.mem_univ i)]
  rw [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The heat operator of one copy is positive. -/
lemma single_pos [DecidableEq ι] (hrp : ∀ F : Spins → ℂ, Localtrace.Loc F → ∀ n : ℕ, 0 ≤ (Localtrace.os (S.μ k) F (Localtrace.tsh n F)).re)
    (i : ι) (n : ℕ) {a : S.L2 ι k} (ha : a ∈ lpMeas ℂ ℂ (copyAlg (rowS ι)) 2 (S.lawN ι k)) :
    0 ≤ (⟪a, S.compL2 k (shiftTime (Pi.single i n)) a⟫_ℂ).re := by
  refine patSpan_dense (S.lawN ι k) (p := fun a => 0 ≤ (⟪a, S.compL2 k (shiftTime (Pi.single i n)) a⟫_ℂ).re)
    (isClosed_le continuous_const (by fun_prop)) (fun a ha => ?_) ha
  obtain ⟨F, φ, h1, h2, h3, ⟨C, h4⟩, h5⟩ := patSpan_local _ ha
  have hmp := mp_time S k (Pi.single i n : ι → ℕ)
  let G : (ι → Spins) → ℂ := fun σ => star (φ σ) * φ (shiftTime (Pi.single i n) σ)
  have hGm : Measurable G := (continuous_star.measurable.comp h3).mul (h3.comp hmp.measurable)
  have hGb : ∀ σ, ‖G σ‖ ≤ C * C := fun σ => by
    simp only [G]
    rw [norm_mul, norm_star]
    exact mul_le_mul (h4 _) (h4 _) (norm_nonneg _) ((norm_nonneg _).trans (h4 σ))
  have hint : ⟪a, S.compL2 k (shiftTime (Pi.single i n)) a⟫_ℂ = ∫ σ, G σ ∂(S.lawN ι k) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h5, compL2_ae hmp a, hmp.quasiMeasurePreserving.ae h5] with σ e1 e2 e3
    rw [e2, Function.comp_apply, e3, e1, RCLike.inner_apply, mul_comm]
    rfl
  have hGi : Integrable G (S.lawN ι k) := Integrable.of_bound hGm.aestronglyMeasurable (C * C) (ae_of_all _ hGb)
  have hre : (∫ σ, G σ ∂(S.lawN ι k)).re = ∫ σ, (G σ).re ∂(S.lawN ι k) := (integral_re hGi).symm
  have hup := mp_update (S := S) (k := k) i
  have hgi : Integrable (fun σ => (G σ).re) (S.lawN ι k) := hGi.re
  rw [hint, hre, ← hup.map_eq, integral_map hup.measurable.aemeasurable (by rw [hup.map_eq]; exact hgi.aestronglyMeasurable),
    integral_prod_symm (fun q : Spins × (ι → Spins) => (G (Function.update q.2 i q.1)).re) (hup.integrable_comp_of_integrable hgi)]
  refine integral_nonneg fun σ => ?_
  -- the other copies are fixed
  let Φ : Spins → ℂ := fun x => φ (Function.update σ i x)
  have hΦA : ∀ x y : Spins, AgreeOn (slice i F) x y → Φ x = Φ y := fun x y hxy => h2 _ _ fun z hz => by
    by_cases hzi : z.1 = i
    · obtain ⟨j, z⟩ := z
      simp only at hzi
      subst hzi
      simpa using hxy z (mem_slice.2 hz)
    · rw [Function.update_of_ne hzi, Function.update_of_ne hzi]
  have ht : ∀ x ∈ slice i F, x.2.2 = 0 := fun x hx => h1 (Finset.mem_coe.2 (mem_slice.1 hx))
  have hloc : Localtrace.Loc Φ := ⟨slice i F, fun x hx => (ht x hx).ge, hΦA⟩
  have hG : ∀ x : Spins, G (Function.update σ i x) = star (Φ (Localtrace.reflS x)) * Localtrace.tsh n Φ x := fun x => by
    have e1 : Φ (Localtrace.reflS x) = Φ x := hΦA _ _ fun y hy => by
      have : (y.1, y.2.1, -y.2.2) = y := Prod.ext rfl (Prod.ext rfl (by simp [ht y hy]))
      simp only [Localtrace.reflS, this]
    have e2 : shiftTime (Pi.single i n) (Function.update σ i x) = Function.update σ i (Localtrace.shiftS (0, 0, (n : ℤ)) x) := by
      funext j y
      by_cases hj : j = i
      · subst hj
        simp only [shiftTime, Function.update_self, Pi.single_eq_same, Localtrace.shiftS]
        exact congrArg x (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
      · simp [shiftTime, hj]
    rw [e1]
    simp only [G, e2, Localtrace.tsh, Φ]
  have hinner := hrp Φ hloc n
  have hfin : ∫ x, G (Function.update σ i x) ∂(S.μ k) = Localtrace.os (S.μ k) Φ (Localtrace.tsh n Φ) := by
    unfold Localtrace.os
    exact integral_congr_ae (ae_of_all _ hG)
  have hu : Measurable fun x : Spins => Function.update σ i x := measurable_update σ
  have hi2 : Integrable (fun x => G (Function.update σ i x)) (S.μ k) :=
    Integrable.of_bound (hGm.comp hu).aestronglyMeasurable (C * C) (ae_of_all _ fun x => hGb _)
  have hr2 : (∫ x, G (Function.update σ i x) ∂(S.μ k)).re = ∫ x, (G (Function.update σ i x)).re ∂(S.μ k) := (integral_re hi2).symm
  rw [hfin] at hr2
  change 0 ≤ ∫ x, (G (Function.update σ i x)).re ∂(S.μ k)
  rw [← hr2]
  exact hinner

/-- Products of commuting positive operators are positive. -/
lemma mul_nonneg_of_commute {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A B : X →L[ℂ] X}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : Commute A B) : 0 ≤ A * B := Commute.mul_nonneg hA hB h

/-- **Positivity** of the heat operators. -/
lemma heatN_pos (hrp : ∀ F : Spins → ℂ, Localtrace.Loc F → ∀ n : ℕ, 0 ≤ (Localtrace.os (S.μ k) F (Localtrace.tsh n F)).re)
    (hadd : ∀ s t : ι → ℕ, (S.heatN k s).comp (S.heatN k t) = S.heatN k (s + t)) (s : ι → ℕ) : (S.heatN k s).IsPositive := by
  classical
  have h0 : ∀ i n, 0 ≤ S.heatN k (Pi.single i n : ι → ℕ) := fun i n => by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨fun f g => heatN_symm _ f g, fun f => ?_⟩
    have h1 := single_pos hrp i n (cE_mem (copyAlg_le (rowS ι)) f)
    have h2 : ⟪S.heatN k (Pi.single i n) f, f⟫_ℂ = ⟪cE (S.lawN ι k) (copyAlg_le (rowS ι)) f,
        S.compL2 k (shiftTime (Pi.single i n)) (cE (S.lawN ι k) (copyAlg_le (rowS ι)) f)⟫_ℂ := by
      rw [heatN_symm, heatN_apply, ← cE_inner]
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, h2]
    exact h1
  have h1 : ∀ I : Finset ι, 0 ≤ S.heatN k (∑ i ∈ I, Pi.single i (s i) : ι → ℕ) := fun I => by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, show (0 : ι → ℕ) = fun _ => 0 from rfl]
      have h2 : S.heatN k (fun _ : ι => 0) = star (S.heatN k (fun _ : ι => 0)) * S.heatN k (fun _ : ι => 0) := by
        have h3 : IsSelfAdjoint (S.heatN k (fun _ : ι => 0)) := by
          rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
          exact fun f g => heatN_symm _ f g
        have h4 := hadd (fun _ => 0) (fun _ => 0)
        rw [show ((fun _ => 0 : ι → ℕ) + fun _ => 0) = fun _ => 0 from rfl] at h4
        rw [h3.star_eq]
        exact h4.symm
      rw [h2]
      exact star_mul_self_nonneg _
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, ← hadd]
      have hc : Commute (S.heatN k (Pi.single i (s i) : ι → ℕ)) (S.heatN k (∑ i ∈ I, Pi.single i (s i) : ι → ℕ)) := by
        change (S.heatN k _).comp (S.heatN k _) = (S.heatN k _).comp (S.heatN k _)
        rw [hadd, hadd, add_comm]
      exact mul_nonneg_of_commute (h0 i (s i)) ih hc
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, ← Finset.univ_sum_single s]
  exact h1 Finset.univ

end pos

/-! ### The gap -/

section gap

/-- Log-convexity gives the decay rate without a constant. -/
lemma gap_real {r : ℕ → ℝ} {A Q K : ℝ} (hA : 0 < A) (hQ : 0 < Q) (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l ^ 2 ≤ A * r (l + 1))
    (h2 : ∃ l₀, ∀ l ≥ l₀, r l ^ 2 ≤ K * (Q ^ 2 ^ l) ^ 2) : r 0 ≤ Q * A := by
  by_contra hc
  push Not at hc
  set x := r 0 / (Q * A) with hx
  have hx1 : 1 < x := by rw [hx, one_lt_div (by positivity)]; exact hc
  have key : ∀ l : ℕ, x ^ 2 ^ l * (Q ^ 2 ^ l * A) ≤ r l := by
    intro l
    induction l with
    | zero => simp only [pow_zero, pow_one]; rw [hx, div_mul_cancel₀ _ (by positivity)]
    | succ l ih =>
      have h3 : (x ^ 2 ^ l * (Q ^ 2 ^ l * A)) ^ 2 ≤ r l ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      have h4 := h3.trans (h1 l)
      have h5 : (x ^ 2 ^ l * (Q ^ 2 ^ l * A)) ^ 2 = A * (x ^ 2 ^ (l + 1) * (Q ^ 2 ^ (l + 1) * A)) := by
        rw [pow_succ 2 l, pow_mul, pow_mul]; ring
      rw [h5] at h4
      exact le_of_mul_le_mul_left h4 hA
  obtain ⟨l₀, hl₀⟩ := h2
  have hb : ∀ l ≥ l₀, (x ^ 2 ^ l) ^ 2 ≤ K / A ^ 2 := fun l hl => by
    have h3 := (pow_le_pow_left₀ (by positivity) (key l) 2).trans (hl₀ l hl)
    have h4 : 0 < (Q ^ 2 ^ l) ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ h4
    calc _ = (x ^ 2 ^ l * (Q ^ 2 ^ l * A)) ^ 2 := by ring
      _ ≤ _ := h3
  have ht : Tendsto (fun l : ℕ => x ^ 2 ^ l) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hx1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨l, hl1, hl2⟩ := ((ht.eventually_gt_atTop (max 1 (K / A ^ 2))).and (eventually_ge_atTop l₀)).exists
  have h5 := hb l hl2
  have h6 : 1 < x ^ 2 ^ l := (le_max_left _ _).trans_lt hl1
  have h7 : K / A ^ 2 < x ^ 2 ^ l := (le_max_right _ _).trans_lt hl1
  nlinarith

variable {S : ScalingSequence} {k : ℕ} {ι : Type} [Fintype ι]

/-- The decay of the correlations of two patterns. -/
lemma pats_decay {C ν d₀ : ℝ} (hC : 0 < C) (hν : 0 < ν) (hR : 0 < S.R k) (hd₀ : 1 ≤ d₀) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν)
    (F G : Finset (ι × Site)) (hF : (F : Set (ι × Site)) ⊆ rowS ι) (hG : (G : Set (ι × Site)) ⊆ rowS ι) (η ξ : ι → Spins) :
    ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖⟪pv (S.lawN ι k) F η, S.compL2 k (shiftTime fun _ => j) (pv (S.lawN ι k) G ξ)⟫_ℂ -
      ⟪pv (S.lawN ι k) F η, S.oneN ι k⟫_ℂ * ⟪S.oneN ι k, pv (S.lawN ι k) G ξ⟫_ℂ‖ ≤ K * Real.exp (-(ν / S.R k)) ^ j := by
  classical
  have hR' : (0 : ℝ) < S.R k := Nat.cast_pos.2 hR
  refine ⟨C * G.card * Real.exp (C * G.card), ⌈d₀ * S.R k⌉₊, fun j hj => ?_⟩
  have hjd : d₀ ≤ j / S.R k := by
    rw [le_div_iff₀ hR']; exact (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hmp := mp_time S k (fun _ : ι => j)
  set P := (S.lawN ι k) with hP
  set A : Set (ι → Spins) := shiftTime (fun _ => j) ⁻¹' pat G ξ with hA
  let U : Set (ι × Site) := (fun z : ι × Site => (z.1, (z.2.1, z.2.2.1, z.2.2.2 + (j : ℤ)))) '' G
  have hAm : MeasurableSet[copyAlg U] A := by
    have h1 : (copyAlg (G : Set (ι × Site))).comap (shiftTime fun _ => j) ≤ copyAlg U := by
      rw [shiftTime_eq]
      refine comap_act_le _ fun z hz => ⟨z, hz, ?_⟩
      exact Prod.ext rfl (Prod.ext (by simp [Localtrace.shiftSite]) (Prod.ext (by simp [Localtrace.shiftSite]) (by simp [Localtrace.shiftSite])))
    exact h1 _ ⟨_, measurableSet_pat_copy _ G (Set.Subset.refl _) ξ, rfl⟩
  have hAm' : MeasurableSet A := copyAlg_le _ _ hAm
  have hBm := measurableSet_pat F η
  -- the three numbers
  have e1 : ⟪pv P F η, S.compL2 k (shiftTime fun _ => j) (pv P G ξ)⟫_ℂ = (P.real (A ∩ pat F η) : ℂ) := by
    rw [inner_pv_left, setIntegral_congr_ae (g := A.indicator fun _ => (1 : ℂ)) hBm, integral_indicator_const _ hAm', measureReal_restrict_apply hAm']
    · simp
    · filter_upwards [compL2_ae hmp (pv P G ξ), hmp.quasiMeasurePreserving.ae (pv_ae P G ξ)] with σ a1 a2 _
      rw [a1, Function.comp_apply, a2]
      rfl
  have e2 : ⟪pv P F η, S.oneN ι k⟫_ℂ = (P.real (pat F η) : ℂ) := by
    rw [oneN_eq_pv, inner_pv_pv, pat_empty, Set.inter_univ]
  have e3 : ⟪S.oneN ι k, pv P G ξ⟫_ℂ = (P.real A : ℂ) := by
    rw [oneN_eq_pv, inner_pv_pv, pat_empty, Set.univ_inter]
    congr 1
    exact (hmp.measureReal_preimage (measurableSet_pat G ξ).nullMeasurableSet).symm
  rw [e1, e2, e3, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- the pins without pinned spins
  have h01 : ∀ (s : Set (ι → Spins)) (σ : ι → Spins), 0 ≤ s.indicator (fun _ => (1 : ℝ)) σ ∧ s.indicator (fun _ => (1 : ℝ)) σ ≤ 1 := fun s σ => by
    by_cases h : σ ∈ s <;> simp [h]
  have hbot : copyAlg (∅ : Set (ι × Site)) = ⊥ := by simp [copyAlg]
  have hpin := pinsN_core hR hC (hd₀.trans hjd) (hB _ hjd) ι G.card U (F : Set (ι × Site)) ∅ (G.finite_toSet.image _) ?_ ?_
    (A.indicator fun _ => 1) ((pat F η).indicator fun _ => 1) (measurable_const.indicator hAm)
    (measurable_const.indicator (measurableSet_pat_copy _ F (Set.Subset.refl _) η)) (h01 A) (h01 _)
  · rw [hbot] at hpin
    simp only [condExp_bot] at hpin
    have i1 : ∫ σ, A.indicator (fun _ => (1 : ℝ)) σ * (pat F η).indicator (fun _ => (1 : ℝ)) σ ∂P = P.real (A ∩ pat F η) := by
      have : (fun σ => A.indicator (fun _ => (1 : ℝ)) σ * (pat F η).indicator (fun _ => (1 : ℝ)) σ) = (A ∩ pat F η).indicator fun _ => (1 : ℝ) := by
        funext σ
        by_cases a1 : σ ∈ A <;> by_cases a2 : σ ∈ pat F η <;> simp [a1, a2]
      rw [this, integral_indicator_const _ (hAm'.inter hBm)]; simp
    have i2 : ∀ s : Set (ι → Spins), MeasurableSet s → ∫ σ, s.indicator (fun _ => (1 : ℝ)) σ ∂P = P.real s := fun s hs => by
      rw [integral_indicator_const _ hs]; simp
    rw [i1, i2 _ hAm', i2 _ hBm] at hpin
    obtain ⟨σ, hσ1, hσ2⟩ := (hpin.1.and hpin.2).exists
    set δ := C * (G.card : ℝ) * Real.exp (-(ν * (j / S.R k))) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hle : Real.exp (-(ν * (j / S.R k))) ≤ 1 := Real.exp_le_one_iff.2 (by have := hν.le; exact neg_nonpos.2 (by positivity))
    have hδ1 : δ ≤ C * G.card := mul_le_of_le_one_right (by positivity) hle
    have hpq : Real.exp (-(ν * (j / S.R k))) = Real.exp (-(ν / S.R k)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hy0 : 0 ≤ P.real A * P.real (pat F η) := by positivity
    have hy1 : P.real A * P.real (pat F η) ≤ 1 := mul_le_one₀ measureReal_le_one measureReal_nonneg measureReal_le_one
    have hexp : Real.exp δ - 1 ≤ δ * Real.exp (C * G.card) := by
      have a1 : Real.exp δ * (1 - δ) ≤ 1 := by
        calc _ ≤ Real.exp δ * Real.exp (-δ) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-δ)]) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      have a2 : δ * Real.exp δ ≤ δ * Real.exp (C * G.card) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hδ1) hδ0
      nlinarith
    have hexp2 : 2 ≤ Real.exp δ + Real.exp (-δ) := by linarith [Real.add_one_le_exp δ, Real.add_one_le_exp (-δ)]
    have hfin : |P.real (A ∩ pat F η) - P.real (pat F η) * P.real A| ≤ Real.exp δ - 1 := by
      have b1 : 0 ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
      rw [mul_comm (P.real (pat F η)), abs_le]
      constructor <;> nlinarith
    refine hfin.trans (hexp.trans (le_of_eq ?_))
    rw [hδ, hpq]; ring
  · let e := G.equivFin
    refine ⟨fun l => ((e.symm l).1.1, ((e.symm l).1.2.1, (e.symm l).1.2.2.1, (e.symm l).1.2.2.2 + (j : ℤ))), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e ⟨z, hz⟩, by simp, ?_⟩
    simp [siteDist]
  · rintro _ ⟨z, hz, rfl⟩ y hy _
    have h1 : z.2.2.2 = 0 := hG hz
    have h2 : y.2.2.2 = 0 := hF hy
    rw [div_mul_cancel₀ _ hR'.ne']
    have h3 : (j : ℤ) ≤ siteDist (z.2.1, z.2.2.1, z.2.2.2 + (j : ℤ)) y.2 := by
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      simp [h1, h2]
    exact_mod_cast h3

/-- The decay for vectors of the span. -/
lemma span_decay {C ν d₀ : ℝ} (hC : 0 < C) (hν : 0 < ν) (hR : 0 < S.R k) (hd₀ : 1 ≤ d₀) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν)
    {a b : S.L2 ι k} (ha : a ∈ patSpan (S.lawN ι k) (rowS ι)) (hb : b ∈ patSpan (S.lawN ι k) (rowS ι)) :
    ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖⟪a, S.compL2 k (shiftTime fun _ => j) b⟫_ℂ - ⟪a, S.oneN ι k⟫_ℂ * ⟪S.oneN ι k, b⟫_ℂ‖ ≤
      K * Real.exp (-(ν / S.R k)) ^ j := by
  set q := Real.exp (-(ν / S.R k)) with hq
  let D : ℕ → S.L2 ι k → S.L2 ι k → ℂ := fun j a b => ⟪a, S.compL2 k (shiftTime fun _ => j) b⟫_ℂ - ⟪a, S.oneN ι k⟫_ℂ * ⟪S.oneN ι k, b⟫_ℂ
  change ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖D j a b‖ ≤ K * q ^ j
  have comb : ∀ {u v w : ℕ → ℂ}, (∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖u j‖ ≤ K * q ^ j) → (∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖v j‖ ≤ K * q ^ j) →
      (∀ j, w j = u j + v j) → ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖w j‖ ≤ K * q ^ j := by
    rintro u v w ⟨K, j₀, h⟩ ⟨K', j₀', h'⟩ hw
    refine ⟨K + K', max j₀ j₀', fun j hj => ?_⟩
    rw [hw, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h j ((le_max_left _ _).trans hj)) (h' j ((le_max_right _ _).trans hj)))
  have scal : ∀ (c : ℂ) {u w : ℕ → ℂ}, (∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖u j‖ ≤ K * q ^ j) → (∀ j, w j = c * u j) →
      ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖w j‖ ≤ K * q ^ j := by
    rintro c u w ⟨K, j₀, h⟩ hw
    refine ⟨‖c‖ * K, j₀, fun j hj => ?_⟩
    rw [hw, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg c)
  have zero : ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖(0 : ℂ)‖ ≤ K * q ^ j := ⟨0, 0, fun j _ => by simp⟩
  unfold patSpan at ha hb
  refine Submodule.span_induction (p := fun a _ => ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖D j a b‖ ≤ K * q ^ j) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨F, hF, η, rfl⟩
    refine Submodule.span_induction (p := fun b _ => ∃ (K : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ‖D j (pv (S.lawN ι k) F η) b‖ ≤ K * q ^ j) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨G, hG, ξ, rfl⟩
      exact pats_decay hC hν hR hd₀ hB F G hF hG η ξ
    · simpa [D] using zero
    · intro x y _ _ hx hy
      refine comb hx hy fun j => ?_
      simp only [D, map_add, inner_add_right]; ring
    · intro c x _ hx
      refine scal c hx fun j => ?_
      simp only [D, map_smul, inner_smul_right]; ring
  · simpa [D] using zero
  · intro x y _ _ hx hy
    refine comb hx hy fun j => ?_
    simp only [D, inner_add_left]; ring
  · intro c x _ hx
    refine scal (star c) hx fun j => ?_
    simp only [D, inner_smul_left, Complex.star_def]; ring

/-- **The gap** for equal times in all copies. -/
lemma gap_const {C ν d₀ : ℝ} (hC : 0 < C) (hν : 0 < ν) (hR : 0 < S.R k) (hd₀ : 1 ≤ d₀) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν)
    (n : ℕ) (hn : 0 < n) {f : S.L2 ι k} (hf : f ∈ lpMeas ℂ ℂ (copyAlg (rowS ι)) 2 (S.lawN ι k)) (h0 : ⟪S.oneN ι k, f⟫_ℂ = 0) :
    ‖S.heatN k (fun _ => n) f‖ ≤ Real.exp (-(ν / S.R k)) ^ n * ‖f‖ := by
  set q := Real.exp (-(ν / S.R k)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hadd := fun s t : ι → ℕ => heatN_add hν hR hB (S := S) (k := k) s t
  have one_mem : S.oneN ι k ∈ patSpan (S.lawN ι k) (rowS ι) := Submodule.subset_span ⟨∅, by simp, fun _ _ => true, oneN_eq_pv S k⟩
  -- vectors of the span
  have hspan : ∀ a ∈ patSpan (S.lawN ι k) (rowS ι), ⟪S.oneN ι k, a⟫_ℂ = 0 → ‖S.heatN k (fun _ => n) a‖ ≤ q ^ n * ‖a‖ := by
    intro a ha ha0
    by_cases hz : a = 0
    · rw [hz]; simp
    have ham := patSpan_le _ _ ha
    have haE : cE (S.lawN ι k) (copyAlg_le (rowS ι)) a = a := (cE_eq_iff _ _).2 ham
    obtain ⟨K, j₀, hK⟩ := span_decay hC hν hR hd₀ hB ha ha
    have hsq : ∀ m : ℕ, ((‖S.heatN k (fun _ : ι => m) a‖ ^ 2 : ℝ) : ℂ) = ⟪a, S.heatN k (fun _ : ι => m + m) a⟫_ℂ := fun m => by
      have h1 : S.heatN k (fun _ : ι => m + m) a = S.heatN k (fun _ : ι => m) (S.heatN k (fun _ : ι => m) a) :=
        (congrArg (fun A : S.L2 ι k →L[ℂ] S.L2 ι k => A a) (hadd (fun _ => m) (fun _ => m))).symm
      rw [h1, ← heatN_symm, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have hg := gap_real (r := fun l => ‖S.heatN k (fun _ : ι => n * 2 ^ l) a‖) (K := K) (norm_pos_iff.2 hz) (pow_pos hq0 n) (fun l => norm_nonneg _)
      (fun l => ?_) ⟨j₀, fun l hl => ?_⟩
    · simpa using hg
    · have h1 := congrArg norm (hsq (n * 2 ^ l))
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      rw [h1, show n * 2 ^ l + n * 2 ^ l = n * 2 ^ (l + 1) by ring]
      exact norm_inner_le_norm _ _
    · have h1 := congrArg norm (hsq (n * 2 ^ l))
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      have h2 : j₀ ≤ n * 2 ^ l + n * 2 ^ l := by
        have h3 : l < 2 ^ l := Nat.lt_two_pow_self
        have h4 : 2 ^ l ≤ n * 2 ^ l := Nat.le_mul_of_pos_left _ hn
        omega
      have h3 := hK _ h2
      rw [ha0, mul_zero, sub_zero] at h3
      have h4 : ⟪a, S.heatN k (fun _ : ι => n * 2 ^ l + n * 2 ^ l) a⟫_ℂ = ⟪a, S.compL2 k (shiftTime fun _ => n * 2 ^ l + n * 2 ^ l) a⟫_ℂ := by
        rw [heatN_apply, ← cE_inner, haE]
      rw [h1, h4]
      refine h3.trans (le_of_eq ?_)
      ring
  -- all vectors
  let pj : S.L2 ι k → S.L2 ι k := fun u => u - ⟪S.oneN ι k, u⟫_ℂ • S.oneN ι k
  have hpj : pj f = f := by simp [pj, h0]
  have hmain := patSpan_dense (S.lawN ι k) (A := rowS ι) (p := fun u => ‖S.heatN k (fun _ => n) (pj u)‖ ≤ q ^ n * ‖pj u‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun a ha => hspan _ (Submodule.sub_mem _ ha (Submodule.smul_mem _ _ one_mem)) ?_) hf
  · simp only [hpj] at hmain
    exact hmain
  · rw [inner_sub_right, inner_smul_right, inner_oneN_oneN, mul_one, sub_self]

/-- **The gap.** -/
lemma gap_all {C ν d₀ : ℝ} (hC : 0 < C) (hν : 0 < ν) (hR : 0 < S.R k) (hd₀ : 1 ≤ d₀) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν)
    (s : ι → ℕ) (n : ℕ) (f : S.L2 ι k) (hs : ∀ i, n ≤ s i) (h0 : ⟪S.oneN ι k, f⟫_ℂ = 0) :
    ‖S.heatN k s f‖ ≤ Real.exp (-(ν * (n / S.R k))) * ‖f‖ := by
  have hle : ∀ (t : ι → ℕ) (u : S.L2 ι k), ‖S.heatN k t u‖ ≤ ‖u‖ := fun t u =>
    (ContinuousLinearMap.le_of_opNorm_le _ (heatN_norm t) u).trans (by rw [one_mul])
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hle s f
  have h1 : S.heatN k s f = S.heatN k (s - fun _ => n) (S.heatN k (fun _ => n) f) := by
    rw [← ContinuousLinearMap.comp_apply, heatN_add hν hR hB]
    congr 2
    funext i
    simp [hs i]
  set E := cE (S.lawN ι k) (copyAlg_le (rowS ι)) with hE
  have h2 : S.heatN k (fun _ => n) f = S.heatN k (fun _ => n) (E f) := by
    rw [heatN_apply, heatN_apply, ← hE, show E (E f) = E f from (cE_eq_iff _ _).2 (cE_mem _ _)]
  have hone : E (S.oneN ι k) = S.oneN ι k := (cE_eq_iff _ _).2 (by rw [oneN_eq_pv]; exact pv_mem _ (by simp) _)
  have h3 : ⟪S.oneN ι k, E f⟫_ℂ = 0 := by rw [← cE_inner, ← hE, hone, h0]
  have h4 : ‖E f‖ ≤ ‖f‖ := (ContinuousLinearMap.le_of_opNorm_le _ (cE_norm _) f).trans (by rw [one_mul])
  have hpq : Real.exp (-(ν * (n / S.R k))) = Real.exp (-(ν / S.R k)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1, h2, hpq]
  exact (hle _ _).trans ((gap_const hC hν hR hd₀ hB n hn (cE_mem _ _) h3).trans (mul_le_mul_of_nonneg_left h4 (by positivity)))

end gap

end IsingCompleteness.RowsAux
