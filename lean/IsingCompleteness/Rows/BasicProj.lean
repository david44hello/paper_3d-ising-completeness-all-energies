-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.BasicMarkov

/-!
# The Markov property as a statement about projections
-/

@[expose] public section

namespace IsingCompleteness.RowsAux
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The atoms of finitely many spins -/

section atoms
variable {ι : Type} (ρ : Measure (ι → Spins)) [IsProbabilityMeasure ρ]

/-- The configuration `w` on `W`, and `false` elsewhere. -/
noncomputable def wx (W : Finset (ι × Site)) (w : W → Bool) : ι → Spins := by
  classical exact fun i x => if h : (i, x) ∈ W then w ⟨(i, x), h⟩ else false

lemma wx_mem {W : Finset (ι × Site)} (w : W → Bool) {z : ι × Site} (hz : z ∈ W) : wx W w z.1 z.2 = w ⟨z, hz⟩ := by
  unfold wx
  rw [dif_pos (show (z.1, z.2) ∈ W from hz)]

lemma mem_atom {W : Finset (ι × Site)} (w : W → Bool) (σ : ι → Spins) : σ ∈ pat W (wx W w) ↔ w = fun z => σ z.1.1 z.1.2 := by
  constructor
  · intro h
    funext z
    rw [h z.1 z.2, wx_mem w z.2]
  · rintro rfl z hz
    rw [wx_mem _ hz]

variable [DecidableEq ι]

omit [DecidableEq ι] in
lemma pat_congr {F : Finset (ι × Site)} {η ξ : ι → Spins} (h : ∀ z ∈ F, η z.1 z.2 = ξ z.1 z.2) : pat F η = pat F ξ := by
  ext σ
  exact forall₂_congr fun z hz => by rw [h z hz]

lemma pat_inter {F G : Finset (ι × Site)} {η ξ ζ : ι → Spins} (h1 : ∀ z ∈ F, η z.1 z.2 = ζ z.1 z.2) (h2 : ∀ z ∈ G, ξ z.1 z.2 = ζ z.1 z.2) :
    pat F η ∩ pat G ξ = pat (F ∪ G) ζ := by
  ext σ
  constructor
  · rintro ⟨a, b⟩ z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · rw [a z hz, h1 z hz]
    · rw [b z hz, h2 z hz]
  · intro a
    exact ⟨fun z hz => by rw [a z (Finset.mem_union_left _ hz), h1 z hz], fun z hz => by rw [a z (Finset.mem_union_right _ hz), h2 z hz]⟩

/-- An integral is the sum over the atoms. -/
lemma integral_atoms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Finset (ι × Site)) {h : (ι → Spins) → E} (hh : Integrable h ρ) :
    ∫ σ, h σ ∂ρ = ∑ w : W → Bool, ∫ σ in pat W (wx W w), h σ ∂ρ := by
  classical
  rw [← integral_iUnion_fintype (fun w => measurableSet_pat _ _) ?_ fun w => hh.integrableOn]
  · have : ⋃ w : W → Bool, pat W (wx W w) = Set.univ := by
      refine Set.eq_univ_of_forall fun σ => Set.mem_iUnion.2 ⟨fun z => σ z.1.1 z.1.2, (mem_atom _ _).2 rfl⟩
    rw [this, setIntegral_univ]
  · intro w w' hw
    refine Set.disjoint_left.2 fun σ h1 h2 => hw ?_
    rw [(mem_atom _ _).1 h1, (mem_atom _ _).1 h2]

lemma real_atoms (W : Finset (ι × Site)) {s : Set (ι → Spins)} (hs : MeasurableSet s) :
    ρ.real s = ∑ w : W → Bool, ρ.real (s ∩ pat W (wx W w)) := by
  have h1 := integral_atoms ρ W (h := s.indicator fun _ => (1 : ℝ)) ((integrable_const _).indicator hs)
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one, measureReal_restrict_apply hs]

/-- The conditional expectation given finitely many spins. -/
lemma cE_atoms (W : Finset (ι × Site)) (hpos : ∀ w : W → Bool, 0 < ρ.real (pat W (wx W w))) (f : Lp ℂ 2 ρ) :
    cE ρ (copyAlg_le (W : Set (ι × Site))) f =
      ∑ w : W → Bool, (⟪pv ρ W (wx W w), f⟫_ℂ / (ρ.real (pat W (wx W w)) : ℂ)) • pv ρ W (wx W w) := by
  classical
  set v := ∑ w : W → Bool, (⟪pv ρ W (wx W w), f⟫_ℂ / (ρ.real (pat W (wx W w)) : ℂ)) • pv ρ W (wx W w) with hv
  have hdisj : ∀ w w' : W → Bool, w ≠ w' → pat W (wx W w) ∩ pat W (wx W w') = ∅ := fun w w' hw => by
    refine Set.eq_empty_of_forall_notMem fun σ hσ => hw ?_
    rw [(mem_atom _ _).1 hσ.1, (mem_atom _ _).1 hσ.2]
  have hat : ∀ w : W → Bool, ⟪pv ρ W (wx W w), f - v⟫_ℂ = 0 := fun w => by
    rw [inner_sub_right, hv, inner_sum, Finset.sum_eq_single w]
    · rw [inner_smul_right, inner_pv_pv, Set.inter_self, div_mul_cancel₀, sub_self]
      exact_mod_cast (hpos w).ne'
    · intro w' _ hw'
      rw [inner_smul_right, inner_pv_pv, hdisj w w' hw'.symm]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  refine cE_unique _ (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (pv_mem ρ (Set.Subset.refl _) _)) fun u hu => ?_
  refine pats_induction ρ (p := fun u => ⟪f - v, u⟫_ℂ = 0) (isClosed_eq (by fun_prop) continuous_const) (inner_zero_right _)
    (fun a b ha hb => by rw [inner_add_right, ha, hb, add_zero]) (fun c a ha => by rw [inner_smul_right, ha, mul_zero]) (fun F hF η => ?_) hu
  rw [← inner_conj_symm, inner_pv_left]
  have hint : Integrable (f - v : Lp ℂ 2 ρ) ρ := (Lp.memLp _).integrable one_le_two
  have h1 := integral_atoms ρ W (h := (pat F η).indicator fun σ => (f - v : Lp ℂ 2 ρ) σ) (hint.indicator (measurableSet_pat F η))
  rw [integral_indicator (measurableSet_pat F η)] at h1
  rw [h1, Finset.sum_eq_zero, map_zero]
  intro w _
  by_cases hc : ∀ z ∈ F, wx W w z.1 z.2 = η z.1 z.2
  · rw [← hat w, inner_pv_left]
    refine setIntegral_congr_fun (measurableSet_pat _ _) fun σ hσ => ?_
    have hm : σ ∈ pat F η := fun z hz => by rw [hσ z (Finset.mem_coe.1 (hF (Finset.mem_coe.2 hz))), hc z hz]
    exact Set.indicator_of_mem hm _
  · rw [← integral_zero (ι → Spins) ℂ (μ := ρ.restrict (pat W (wx W w)))]
    refine setIntegral_congr_fun (measurableSet_pat _ _) fun σ hσ => ?_
    refine Set.indicator_of_notMem (fun h => hc fun z hz => ?_) _
    rw [← h z hz, hσ z (Finset.mem_coe.1 (hF (Finset.mem_coe.2 hz)))]

lemma ratio_close {a b c d δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : |Real.log (a * b / (c * d))| ≤ δ) :
    |c / b * d - a| ≤ (Real.exp δ - 1) * a := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  set r := a * b / (c * d) with hr
  have hr0 : 0 < r := by positivity
  have h1 : c / b * d = a * r⁻¹ := by rw [hr]; field_simp
  have h2 : r⁻¹ ≤ Real.exp δ := by
    rw [← Real.exp_log (inv_pos.2 hr0), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).1])
  have h3 : Real.exp (-δ) ≤ r⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 hr0), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).2])
  have h4 : 2 ≤ Real.exp δ + Real.exp (-δ) := by linarith [Real.add_one_le_exp δ, Real.add_one_le_exp (-δ)]
  rw [h1, show a * r⁻¹ - a = (r⁻¹ - 1) * a by ring, abs_mul, abs_of_pos ha]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) ha.le <;> linarith

/-- If the spins on `U` and `V` are almost independent given those on `W`, the projection to the functions of `W` between two patterns is almost
the scalar product. -/
lemma atoms_bound (hpos : ∀ (F : Finset (ι × Site)) (ζ : ι → Spins), 0 < ρ.real (pat F ζ)) (U V W : Finset (ι × Site)) (η ξ : ι → Spins)
    (hUV : ∀ z ∈ U, z ∈ V → z ∈ W) (δ : ℝ)
    (h : ∀ ζ : ι → Spins, |Real.log (ρ.real (pat (U ∪ V ∪ W) ζ) * ρ.real (pat W ζ) / (ρ.real (pat (U ∪ W) ζ) * ρ.real (pat (V ∪ W) ζ)))| ≤ δ) :
    ‖⟪pv ρ V ξ, cE ρ (copyAlg_le (W : Set (ι × Site))) (pv ρ U η)⟫_ℂ - ⟪pv ρ V ξ, pv ρ U η⟫_ℂ‖ ≤ Real.exp δ - 1 := by
  classical
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h fun _ _ => true)
  have hmV := measurableSet_pat V ξ
  have hmU := measurableSet_pat U η
  have e1 : ⟪pv ρ V ξ, cE ρ (copyAlg_le (W : Set (ι × Site))) (pv ρ U η)⟫_ℂ =
      ((∑ w : W → Bool, ρ.real (pat U η ∩ pat W (wx W w)) / ρ.real (pat W (wx W w)) * ρ.real (pat V ξ ∩ pat W (wx W w)) : ℝ) : ℂ) := by
    rw [cE_atoms ρ W (fun w => hpos _ _), inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [inner_smul_right, inner_pv_pv, inner_pv_pv, Set.inter_comm (pat W _) (pat U η)]
  have e2 : ⟪pv ρ V ξ, pv ρ U η⟫_ℂ = ((∑ w : W → Bool, ρ.real (pat U η ∩ pat V ξ ∩ pat W (wx W w)) : ℝ) : ℂ) := by
    rw [inner_pv_pv, Set.inter_comm, real_atoms ρ W (hmU.inter hmV)]
  rw [e1, e2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  have key : ∀ w : W → Bool, |ρ.real (pat U η ∩ pat W (wx W w)) / ρ.real (pat W (wx W w)) * ρ.real (pat V ξ ∩ pat W (wx W w)) -
      ρ.real (pat U η ∩ pat V ξ ∩ pat W (wx W w))| ≤ (Real.exp δ - 1) * ρ.real (pat U η ∩ pat V ξ ∩ pat W (wx W w)) := by
    intro w
    by_cases c1 : ∀ z ∈ U, z ∈ W → η z.1 z.2 = wx W w z.1 z.2
    · by_cases c2 : ∀ z ∈ V, z ∈ W → ξ z.1 z.2 = wx W w z.1 z.2
      · let ζ : ι → Spins := fun i x => if (i, x) ∈ W then wx W w i x else if (i, x) ∈ U then η i x else ξ i x
        have z1 : ∀ z ∈ W, wx W w z.1 z.2 = ζ z.1 z.2 := fun z hz => by
          simp only [ζ]; rw [if_pos (show (z.1, z.2) ∈ W from hz)]
        have z2 : ∀ z ∈ U, η z.1 z.2 = ζ z.1 z.2 := fun z hz => by
          by_cases hW : z ∈ W
          · rw [c1 z hz hW, z1 z hW]
          · simp only [ζ]
            rw [if_neg (show ¬ (z.1, z.2) ∈ W from hW), if_pos (show (z.1, z.2) ∈ U from hz)]
        have z3 : ∀ z ∈ V, ξ z.1 z.2 = ζ z.1 z.2 := fun z hz => by
          by_cases hW : z ∈ W
          · rw [c2 z hz hW, z1 z hW]
          · simp only [ζ]
            rw [if_neg (show ¬ (z.1, z.2) ∈ W from hW), if_neg (show ¬ (z.1, z.2) ∈ U from fun hU => hW (hUV z hU hz))]
        have s1 : pat U η ∩ pat W (wx W w) = pat (U ∪ W) ζ := pat_inter z2 z1
        have s2 : pat V ξ ∩ pat W (wx W w) = pat (V ∪ W) ζ := pat_inter z3 z1
        have s3 : pat U η ∩ pat V ξ ∩ pat W (wx W w) = pat (U ∪ V ∪ W) ζ := by
          rw [pat_inter z2 z3, pat_inter (fun _ _ => rfl) z1]
        have s4 : pat W (wx W w) = pat W ζ := pat_congr z1
        rw [s3, s1, s2, s4]
        exact ratio_close (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _) (h ζ)
      · push Not at c2
        obtain ⟨z, hz, hW, hne⟩ := c2
        have : pat V ξ ∩ pat W (wx W w) = ∅ := Set.eq_empty_of_forall_notMem fun σ hσ => hne (by rw [← hσ.1 z hz, hσ.2 z hW])
        rw [Set.inter_assoc, this]
        simp
    · push Not at c1
      obtain ⟨z, hz, hW, hne⟩ := c1
      have : pat U η ∩ pat W (wx W w) = ∅ := Set.eq_empty_of_forall_notMem fun σ hσ => hne (by rw [← hσ.1 z hz, hσ.2 z hW])
      rw [Set.inter_right_comm, this]
      simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ => key w).trans ?_)
  rw [← Finset.mul_sum, ← real_atoms ρ W (hmU.inter hmV)]
  exact mul_le_of_le_one_right (by linarith [Real.add_one_le_exp δ]) measureReal_le_one

/-- The projections to more and more spins converge. -/
lemma cE_tendsto (A : ℕ → Set (ι × Site)) (hA : Monotone A) (f : Lp ℂ 2 ρ) :
    Tendsto (fun n => cE ρ (copyAlg_le (A n)) f) atTop (nhds (cE ρ (copyAlg_le (⋃ n, A n)) f)) := by
  have : ∀ B : Set (ι × Site), Fact (copyAlg B ≤ (inferInstance : MeasurableSpace (ι → Spins))) := fun B => ⟨copyAlg_le B⟩
  let M : ℕ → Submodule ℂ (Lp ℂ 2 ρ) := fun n => lpMeas ℂ ℂ (copyAlg (A n)) 2 ρ
  have hM : Monotone M := fun i j hij => lpMeas_mono (copyAlg_mono (hA hij))
  have hcl : (⨆ n, M n).topologicalClosure = lpMeas ℂ ℂ (copyAlg (⋃ n, A n)) 2 ρ := by
    refine le_antisymm (Submodule.topologicalClosure_minimal _ (iSup_le fun n => lpMeas_mono (copyAlg_mono (Set.subset_iUnion A n))) ?_) ?_
    · have h1 : ((lpMeas ℂ ℂ (copyAlg (⋃ n, A n)) 2 ρ : Submodule ℂ (Lp ℂ 2 ρ)) : Set (Lp ℂ 2 ρ)) =
          {f : Lp ℂ 2 ρ | AEStronglyMeasurable[copyAlg (⋃ n, A n)] f ρ} := by
        ext f; exact mem_lpMeas_iff_aestronglyMeasurable
      rw [h1]
      exact isClosed_aestronglyMeasurable (copyAlg_le _)
    · refine (dense_pats ρ _).trans (Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_))
      rintro _ ⟨F, hF, η, rfl⟩
      have h1 : ∀ z : ι × Site, ∃ n, z ∈ F → z ∈ A n := fun z => by
        by_cases hz : z ∈ F
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hF (Finset.mem_coe.2 hz))
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun h => absurd h hz⟩
      choose n hn using h1
      exact (le_iSup M (F.sup n)) (pv_mem ρ (fun z hz => hA (Finset.le_sup (f := n) (Finset.mem_coe.1 hz)) (hn z (Finset.mem_coe.1 hz))) η)
  have hC : (⨆ n, M n).topologicalClosure.HasOrthogonalProjection := by rw [hcl]; infer_instance
  have h2 := Submodule.starProjection_tendsto_closure_iSup M hM f
  have h3 : (⨆ n, M n).topologicalClosure.starProjection f = cE ρ (copyAlg_le (⋃ n, A n)) f := by
    refine (cE_unique (copyAlg_le _) (by rw [← hcl]; exact Submodule.starProjection_apply_mem _ _) fun w hw => ?_).symm
    exact Submodule.starProjection_inner_eq_zero (K := (⨆ n, M n).topologicalClosure) f w (by rw [hcl]; exact hw)
  rw [h3] at h2
  exact h2

end atoms

/-! ### The Markov property -/

/-- The row at time zero, in all copies. -/
def rowS (ι : Type) : Set (ι × Site) := {z | z.2.2.2 = 0}

section markov
variable {S : ScalingSequence} {k : ℕ}

/-- **The Markov property**: given the row at time zero, functions of the past and of the future are independent. -/
theorem markov_inner {C ν d₀ : ℝ} (hν : 0 < ν) (hR : 0 < S.R k) (hB : ∀ d : ℝ, d₀ ≤ d → S.PinsBulk k d C ν) {ι : Type} [Fintype ι]
    {a b : S.L2 ι k} (ha : a ∈ lpMeas ℂ ℂ (copyAlg {z : ι × Site | z.2.2.2 ≤ 0}) 2 (S.lawN ι k))
    (hb : b ∈ lpMeas ℂ ℂ (copyAlg {z : ι × Site | 0 ≤ z.2.2.2}) 2 (S.lawN ι k)) :
    ⟪a, cE (S.lawN ι k) (copyAlg_le (rowS ι)) b⟫_ℂ = ⟪a, b⟫_ℂ := by
  classical
  refine pats_induction (S.lawN ι k) (p := fun a => ⟪a, cE (S.lawN ι k) (copyAlg_le (rowS ι)) b⟫_ℂ = ⟪a, b⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) (fun u v hu hv => by rw [inner_add_left, inner_add_left, hu, hv])
    (fun c u hu => by rw [inner_smul_left, inner_smul_left, hu]) (fun V hV ξ => ?_) ha
  refine pats_induction (S.lawN ι k) (p := fun b => ⟪pv (S.lawN ι k) V ξ, cE (S.lawN ι k) (copyAlg_le (rowS ι)) b⟫_ℂ = ⟪pv (S.lawN ι k) V ξ, b⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) (fun u v hu hv => by rw [map_add, inner_add_right, inner_add_right, hu, hv])
    (fun c u hu => by rw [map_smul, inner_smul_right, inner_smul_right, hu]) (fun U hU η => ?_) hb
  let W : ℕ → Finset (ι × Site) := fun n => Finset.univ ×ˢ rowCube n
  have hW : ∀ n z, z ∈ W n ↔ z.2 ∈ cube (n + 1) ∧ z.2.2.2 = 0 := fun n z => by simp [W, rowCube]
  have hWm : Monotone fun n => (W n : Set (ι × Site)) := fun i j hij z hz => by
    have hz' := (hW i z).1 (Finset.mem_coe.1 hz)
    exact Finset.mem_coe.2 ((hW j z).2 ⟨PairTorus.cube_mono (Nat.succ_le_succ hij) hz'.1, hz'.2⟩)
  have hbig : ∀ z : ι × Site, ∃ n : ℕ, ∀ m, n ≤ m → z.2 ∈ cube (m + 1) := fun z => by
    refine ⟨z.2.1.natAbs + z.2.2.1.natAbs + z.2.2.2.natAbs, fun m hm => ?_⟩
    rw [PairTorus.mem_cube]
    push_cast
    omega
  have hWu : (⋃ n, (W n : Set (ι × Site))) = rowS ι := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_coe, hW]
    constructor
    · rintro ⟨n, hn⟩; exact hn.2
    · intro hz
      obtain ⟨n, hn⟩ := hbig z
      exact ⟨n, hn n le_rfl, hz⟩
  have hlim := cE_tendsto (S.lawN ι k) (fun n => (W n : Set (ι × Site))) hWm (pv (S.lawN ι k) U η)
  rw [show cE (S.lawN ι k) (copyAlg_le (⋃ n, (W n : Set (ι × Site)))) = cE (S.lawN ι k) (copyAlg_le (rowS ι)) from
    congrArg (fun A => cE (S.lawN ι k) (copyAlg_le A)) hWu] at hlim
  have hlim2 : Tendsto (fun n => ⟪pv (S.lawN ι k) V ξ, cE (S.lawN ι k) (copyAlg_le (W n : Set (ι × Site))) (pv (S.lawN ι k) U η)⟫_ℂ) atTop
      (nhds ⟪pv (S.lawN ι k) V ξ, cE (S.lawN ι k) (copyAlg_le (rowS ι)) (pv (S.lawN ι k) U η)⟫_ℂ) := tendsto_const_nhds.inner hlim
  refine tendsto_nhds_unique hlim2 ?_
  -- the finite bound
  let U' := U.filter fun z => 0 < z.2.2.2
  let V' := V.filter fun z => z.2.2.2 < 0
  have hU' : ∀ i, ∀ x ∈ slice i U', 0 < x.2.2 := fun i x hx => (Finset.mem_filter.1 (mem_slice.1 hx)).2
  have hV' : ∀ i, ∀ x ∈ slice i V', x.2.2 < 0 := fun i x hx => (Finset.mem_filter.1 (mem_slice.1 hx)).2
  choose nz hnz using hbig
  have key : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ‖⟪pv (S.lawN ι k) V ξ, cE (S.lawN ι k) (copyAlg_le (W n : Set (ι × Site))) (pv (S.lawN ι k) U η)⟫_ℂ -
      ⟪pv (S.lawN ι k) V ξ, pv (S.lawN ι k) U η⟫_ℂ‖ ≤ Real.exp δ - 1 := by
    intro δ hδ
    have hε : 0 < δ / (Fintype.card ι + 1) := by positivity
    choose m₀ hm₀ using fun i => bulk_markov hν hR hB (slice i U') (slice i V') (hU' i) (hV' i) _ hε
    filter_upwards [eventually_ge_atTop (Finset.univ.sup m₀), eventually_ge_atTop ((U ∪ V).sup nz)] with n h1 h2
    have hin : ∀ z ∈ U ∪ V, z.2.2.2 = 0 → z ∈ W n := fun z hz h0 => (hW n z).2 ⟨hnz z n ((Finset.le_sup hz).trans h2), h0⟩
    have u1 : U ∪ W n = U' ∪ W n := by
      ext z
      simp only [U', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · have h3 : 0 ≤ z.2.2.2 := hU (Finset.mem_coe.2 h)
          rcases h3.lt_or_eq with h4 | h4
          · exact Or.inl ⟨h, h4⟩
          · exact Or.inr (hin z (Finset.mem_union_left _ h) h4.symm)
        · exact Or.inr h
      · tauto
    have u2 : V ∪ W n = V' ∪ W n := by
      ext z
      simp only [V', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · have h3 : z.2.2.2 ≤ 0 := hV (Finset.mem_coe.2 h)
          rcases h3.lt_or_eq with h4 | h4
          · exact Or.inl ⟨h, h4⟩
          · exact Or.inr (hin z (Finset.mem_union_right _ h) h4)
        · exact Or.inr h
      · tauto
    have u3 : U ∪ V ∪ W n = U' ∪ V' ∪ W n := by
      rw [Finset.union_assoc, u2, Finset.union_left_comm, u1, Finset.union_left_comm, Finset.union_assoc]
    refine atoms_bound _ (real_pat_pos S k) U V (W n) η ξ (fun z hz hz' => ?_) δ fun ζ => ?_
    · have h3 : 0 ≤ z.2.2.2 := hU (Finset.mem_coe.2 hz)
      have h4 : z.2.2.2 ≤ 0 := hV (Finset.mem_coe.2 hz')
      exact hin z (Finset.mem_union_left _ hz) (le_antisymm h4 h3)
    · rw [u1, u2, u3]
      have hsl : ∀ i, slice i (W n) = rowCube n := fun i => by
        ext x; rw [mem_slice]; simp [W]
      refine (logratio_prod S k U' V' (W n) ζ (fun _ => δ / (Fintype.card ι + 1)) fun i => ?_).trans ?_
      · rw [hsl]
        exact hm₀ i n ((Finset.le_sup (Finset.mem_univ i)).trans h1) (ζ i)
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h1 : 0 < Real.log (1 + ε / 2) := Real.log_pos (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (key _ h1)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (hN n hn.le).trans_lt ?_
  rw [Real.exp_log (by linarith)]
  linarith

end markov

end IsingCompleteness.RowsAux
