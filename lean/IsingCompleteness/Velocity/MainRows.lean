-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.Basic

/-!
# The conditional mean of a local function given the row depends on the row near the function

1. For finite sets: if the spins on `U` are almost independent of those on `W \ N` given those on `N`, the conditional means of a function of `U` given `W` and given `N` are close, uniformly.
2. The limit for infinite sets.
3. The bound from the pins, for independent copies.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

/-! ### Finite sets -/

section atoms
variable {ι : Type} (ρ : Measure (ι → Spins)) [IsProbabilityMeasure ρ]

/-- The value of the conditional mean given finitely many spins. -/
lemma cE_value (hpos : ∀ (F : Finset (ι × Site)) (ζ : ι → Spins), 0 < ρ.real (pat F ζ)) (W : Finset (ι × Site)) (g : Lp ℂ 2 ρ) :
    ∀ᵐ σ ∂ρ, (cE ρ (copyAlg_le (W : Set (ι × Site))) g : Lp ℂ 2 ρ) σ = (∫ τ in pat W σ, g τ ∂ρ) / (ρ.real (pat W σ) : ℂ) := by
  classical
  have h1 : ∀ (s : Finset (W → Bool)) (c : (W → Bool) → ℂ), ((∑ w ∈ s, c w • pv ρ W (wx W w) : Lp ℂ 2 ρ) : (ι → Spins) → ℂ) =ᵐ[ρ]
      fun σ => ∑ w ∈ s, c w * (pat W (wx W w)).indicator (fun _ => (1 : ℂ)) σ := fun s c => by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | insert w s hw ih =>
      simp only [Finset.sum_insert hw]
      filter_upwards [Lp.coeFn_add (c w • pv ρ W (wx W w)) (∑ w ∈ s, c w • pv ρ W (wx W w)), ih, Lp.coeFn_smul (c w) (pv ρ W (wx W w)), pv_ae ρ W (wx W w)] with σ a1 a2 a3 a4
      rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, a4, smul_eq_mul]
  rw [cE_atoms ρ W (fun w => hpos _ _) g]
  filter_upwards [h1 Finset.univ fun w => ⟪pv ρ W (wx W w), g⟫_ℂ / (ρ.real (pat W (wx W w)) : ℂ)] with σ hσ
  rw [hσ]
  have hp : pat W (wx W fun z => σ z.1.1 z.1.2) = pat W σ := pat_congr fun z hz => wx_mem _ hz
  rw [Finset.sum_eq_single (fun z : W => σ z.1.1 z.1.2)]
  · rw [inner_pv_left, hp, Set.indicator_of_mem (show σ ∈ pat W σ from fun _ _ => rfl), mul_one]
  · intro w _ hw
    rw [Set.indicator_of_notMem (fun h => hw ((mem_atom w σ).1 h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

variable [DecidableEq ι]

/-- The integral of a function of the spins on `U` over a pattern. -/
lemma setIntegral_local {G : (ι → Spins) → ℂ} (U W : Finset (ι × Site)) (hG : ∀ σ τ : ι → Spins, (∀ z ∈ U, σ z.1 z.2 = τ z.1 z.2) → G σ = G τ)
    (hi : Integrable G ρ) (σ : ι → Spins) : ∫ τ in pat W σ, G τ ∂ρ = ∑ u : U → Bool, G (wx U u) * (ρ.real (pat W σ ∩ pat U (wx U u)) : ℂ) := by
  classical
  have hm := measurableSet_pat W σ
  rw [← integral_indicator hm, integral_atoms ρ U (hi.indicator hm)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ∫ τ in pat U (wx U u), (pat W σ).indicator G τ ∂ρ = ∫ τ in pat U (wx U u), (pat W σ).indicator (fun _ => G (wx U u)) τ ∂ρ := by
    refine setIntegral_congr_fun (measurableSet_pat _ _) fun τ hτ => ?_
    by_cases h : τ ∈ pat W σ
    · simp only [Set.indicator_of_mem h]
      exact hG _ _ fun z hz => hτ z hz
    · simp only [Set.indicator_of_notMem h]
  rw [h1, integral_indicator_const _ hm, measureReal_restrict_apply hm, Complex.real_smul, mul_comm]

/-- **Locality of conditional means, finite sets.** -/
lemma cE_diff_le (hpos : ∀ (F : Finset (ι × Site)) (ζ : ι → Spins), 0 < ρ.real (pat F ζ)) (U W N : Finset (ι × Site)) (hNW : N ⊆ W) (hUW : ∀ z ∈ U, z ∈ W → z ∈ N)
    {G : (ι → Spins) → ℂ} {M : ℝ} (hM : ∀ σ, ‖G σ‖ ≤ M) (hG : ∀ σ τ : ι → Spins, (∀ z ∈ U, σ z.1 z.2 = τ z.1 z.2) → G σ = G τ) (hi : Integrable G ρ)
    (g : Lp ℂ 2 ρ) (hg : g =ᵐ[ρ] G) {δ : ℝ}
    (h : ∀ ζ : ι → Spins, |Real.log (ρ.real (pat (U ∪ W) ζ) * ρ.real (pat N ζ) / (ρ.real (pat (U ∪ N) ζ) * ρ.real (pat W ζ)))| ≤ δ) :
    ‖cE ρ (copyAlg_le (W : Set (ι × Site))) g - cE ρ (copyAlg_le (N : Set (ι × Site))) g‖ ≤ (Real.exp δ - 1) * M := by
  classical
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h fun _ _ => true)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM fun _ _ => true)
  have he : 0 ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hc : 0 ≤ (Real.exp δ - 1) * M := mul_nonneg he hM0
  have key : ∀ᵐ σ ∂ρ, ‖(cE ρ (copyAlg_le (W : Set (ι × Site))) g - cE ρ (copyAlg_le (N : Set (ι × Site))) g : Lp ℂ 2 ρ) σ‖ ≤ (Real.exp δ - 1) * M := by
    filter_upwards [Lp.coeFn_sub (cE ρ (copyAlg_le (W : Set (ι × Site))) g) (cE ρ (copyAlg_le (N : Set (ι × Site))) g), cE_value ρ hpos W g, cE_value ρ hpos N g] with σ a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3]
    have b1 : ∀ F : Finset (ι × Site), ∫ τ in pat F σ, g τ ∂ρ = ∑ u : U → Bool, G (wx U u) * (ρ.real (pat F σ ∩ pat U (wx U u)) : ℂ) := fun F => by
      rw [← setIntegral_local ρ U F hG hi σ]
      exact integral_congr_ae (ae_restrict_of_ae hg)
    rw [b1, b1, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hA := hpos W σ
    have hB := hpos N σ
    have b2 : ∀ u : U → Bool, ‖G (wx U u) * (ρ.real (pat W σ ∩ pat U (wx U u)) : ℂ) / (ρ.real (pat W σ) : ℂ) - G (wx U u) * (ρ.real (pat N σ ∩ pat U (wx U u)) : ℂ) / (ρ.real (pat N σ) : ℂ)‖ ≤
        (Real.exp δ - 1) * M * (ρ.real (pat W σ ∩ pat U (wx U u)) / ρ.real (pat W σ)) := by
      intro u
      have e1 : G (wx U u) * (ρ.real (pat W σ ∩ pat U (wx U u)) : ℂ) / (ρ.real (pat W σ) : ℂ) - G (wx U u) * (ρ.real (pat N σ ∩ pat U (wx U u)) : ℂ) / (ρ.real (pat N σ) : ℂ) =
          G (wx U u) * ((ρ.real (pat W σ ∩ pat U (wx U u)) / ρ.real (pat W σ) - ρ.real (pat N σ ∩ pat U (wx U u)) / ρ.real (pat N σ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (Real.exp δ - 1) M, mul_assoc]
      refine mul_le_mul (hM _) ?_ (abs_nonneg _) hM0
      by_cases c1 : ∀ z ∈ U, z ∈ W → wx U u z.1 z.2 = σ z.1 z.2
      · let ζ : ι → Spins := fun i x => if (i, x) ∈ U then wx U u i x else σ i x
        have z1 : ∀ z ∈ U, wx U u z.1 z.2 = ζ z.1 z.2 := fun z hz => by
          simp only [ζ]; rw [if_pos (show (z.1, z.2) ∈ U from hz)]
        have z2 : ∀ z ∈ W, σ z.1 z.2 = ζ z.1 z.2 := fun z hz => by
          by_cases hU : z ∈ U
          · rw [← z1 z hU, c1 z hU hz]
          · simp only [ζ]; rw [if_neg (show ¬ (z.1, z.2) ∈ U from hU)]
        have z3 : ∀ z ∈ N, σ z.1 z.2 = ζ z.1 z.2 := fun z hz => z2 z (hNW hz)
        have s1 : pat W σ ∩ pat U (wx U u) = pat (U ∪ W) ζ := by rw [Set.inter_comm]; exact pat_inter z1 z2
        have s2 : pat N σ ∩ pat U (wx U u) = pat (U ∪ N) ζ := by rw [Set.inter_comm]; exact pat_inter z1 z3
        have r := ratio_close (hpos (U ∪ W) ζ) (hpos N ζ) (hpos (U ∪ N) ζ) (hpos W ζ) (h ζ)
        rw [s1, s2, pat_congr z2, pat_congr z3]
        have hA' := hpos W ζ
        have e2 : ρ.real (pat (U ∪ W) ζ) / ρ.real (pat W ζ) - ρ.real (pat (U ∪ N) ζ) / ρ.real (pat N ζ) =
            -((ρ.real (pat (U ∪ N) ζ) / ρ.real (pat N ζ) * ρ.real (pat W ζ) - ρ.real (pat (U ∪ W) ζ)) / ρ.real (pat W ζ)) := by
          field_simp
          ring
        rw [e2, abs_neg, abs_div, abs_of_pos hA', ← mul_div_assoc]
        gcongr
      · push Not at c1
        obtain ⟨z, hz, hW, hne⟩ := c1
        have t : ∀ F : Finset (ι × Site), z ∈ F → pat F σ ∩ pat U (wx U u) = ∅ := fun F hF =>
          Set.eq_empty_of_forall_notMem fun τ hτ => hne (by rw [← hτ.2 z hz, hτ.1 z hF])
        rw [t W hW, t N (hUW z hz hW)]
        simp
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => b2 u).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, ← Finset.sum_div, ← real_atoms ρ U (measurableSet_pat W σ), div_self hA.ne', mul_one]
  have := Lp.norm_le_of_ae_bound hc key
  simpa [measureUnivNNReal] using this

end atoms

/-! ### Infinite sets -/

section infinite
variable {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Measure (ι → Spins)) [IsProbabilityMeasure ρ]

/-- The part of a set in a large cube. -/
noncomputable def cutTo (W : Set (ι × Site)) (n : ℕ) : Finset (ι × Site) := by
  classical exact (exh ι n).filter (· ∈ W)

lemma mem_cutTo {W : Set (ι × Site)} {n : ℕ} {z : ι × Site} : z ∈ cutTo W n ↔ z ∈ exh ι n ∧ z ∈ W := by
  classical exact Finset.mem_filter

lemma cutTo_tendsto (W : Set (ι × Site)) (g : Lp ℂ 2 ρ) :
    Tendsto (fun n => cE ρ (copyAlg_le (cutTo W n : Set (ι × Site))) g) atTop (nhds (cE ρ (copyAlg_le W) g)) := by
  have h1 := cE_tendsto ρ (fun n => (cutTo W n : Set (ι × Site))) (fun i j hij z hz => by
    have hz' := mem_cutTo.1 (Finset.mem_coe.1 hz)
    exact Finset.mem_coe.2 (mem_cutTo.2 ⟨exh_mono ι hij hz'.1, hz'.2⟩)) g
  have h2 : (⋃ n, (cutTo W n : Set (ι × Site))) = W := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_coe, mem_cutTo]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => (exh_all ι z).imp fun _ hn => ⟨hn, h⟩⟩
  rwa [show cE ρ (copyAlg_le (⋃ n, (cutTo W n : Set (ι × Site)))) = cE ρ (copyAlg_le W) from congrArg (fun A => cE ρ (copyAlg_le A)) h2] at h1

/-- **Locality of conditional means.** -/
lemma cE_diff_le_inf (hpos : ∀ (F : Finset (ι × Site)) (ζ : ι → Spins), 0 < ρ.real (pat F ζ)) (U : Finset (ι × Site)) (W N : Set (ι × Site)) (hNW : N ⊆ W)
    (hUW : ∀ z ∈ U, z ∈ W → z ∈ N) {G : (ι → Spins) → ℂ} {M : ℝ} (hM : ∀ σ, ‖G σ‖ ≤ M) (hG : ∀ σ τ : ι → Spins, (∀ z ∈ U, σ z.1 z.2 = τ z.1 z.2) → G σ = G τ)
    (hi : Integrable G ρ) (g : Lp ℂ 2 ρ) (hg : g =ᵐ[ρ] G) {δ : ℝ}
    (h : ∀ (n : ℕ) (ζ : ι → Spins), |Real.log (ρ.real (pat (U ∪ cutTo W n) ζ) * ρ.real (pat (cutTo N n) ζ) / (ρ.real (pat (U ∪ cutTo N n) ζ) * ρ.real (pat (cutTo W n) ζ)))| ≤ δ) :
    ‖cE ρ (copyAlg_le W) g - cE ρ (copyAlg_le N) g‖ ≤ (Real.exp δ - 1) * M := by
  refine le_of_tendsto ((cutTo_tendsto ρ W g).sub (cutTo_tendsto ρ N g)).norm (Eventually.of_forall fun n => ?_)
  refine cE_diff_le ρ hpos U _ _ (fun z hz => ?_) (fun z hz hW => ?_) hM hG hi g hg (h n)
  · exact mem_cutTo.2 ⟨(mem_cutTo.1 hz).1, hNW (mem_cutTo.1 hz).2⟩
  · exact mem_cutTo.2 ⟨(mem_cutTo.1 hW).1, hUW z hz (mem_cutTo.1 hW).2⟩

end infinite

/-! ### The pins -/

section pins
variable {S : ScalingSequence} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- **The conditional mean given the row depends on the row near the function**, for independent copies. -/
theorem cE_local {C ν d : ℝ} (hB : S.PinsBulk k d C ν) (p : ℕ) (U : Finset (ι × Site)) (W N : Set (ι × Site)) (hNW : N ⊆ W) (hUW : ∀ z ∈ U, z ∈ W → z ∈ N)
    (hcov : ∀ i, CoveredBy (S.R k) p {x | (i, x) ∈ U}) (hdist : ∀ i x y, (i, x) ∈ U → (i, y) ∈ W → (i, y) ∉ N → d * S.R k ≤ (siteDist x y : ℝ))
    {G : (ι → Spins) → ℂ} {M : ℝ} (hM : ∀ σ, ‖G σ‖ ≤ M) (hG : ∀ σ τ : ι → Spins, (∀ z ∈ U, σ z.1 z.2 = τ z.1 z.2) → G σ = G τ)
    (hi : Integrable G (S.lawN ι k)) (g : S.L2 ι k) (hg : g =ᵐ[S.lawN ι k] G) :
    ‖cE (S.lawN ι k) (copyAlg_le W) g - cE (S.lawN ι k) (copyAlg_le N) g‖ ≤ (Real.exp (Fintype.card ι * (C * p * Real.exp (-(ν * d)))) - 1) * M := by
  classical
  refine cE_diff_le_inf (S.lawN ι k) (real_pat_pos S k) U W N hNW hUW hM hG hi g hg fun n ζ => ?_
  set W' := cutTo W n with hW'
  set N' := cutTo N n with hN'
  have hN : N' ⊆ W' := fun z hz => mem_cutTo.2 ⟨(mem_cutTo.1 hz).1, hNW (mem_cutTo.1 hz).2⟩
  have u1 : (U \ N') ∪ (W' \ N') ∪ N' = U ∪ W' := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have := @hN z
    tauto
  have u2 : (U \ N') ∪ N' = U ∪ N' := by ext z; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have u3 : (W' \ N') ∪ N' = W' := Finset.sdiff_union_of_subset hN
  have h1 := logratio_prod S k (U \ N') (W' \ N') N' ζ (fun _ => C * p * Real.exp (-(ν * d))) fun i => ?_
  · rw [u1, u2, u3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  · refine hB p _ _ _ ?_ ?_ ?_ ?_ ?_ (ζ i)
    · refine Finset.disjoint_left.2 fun x hx hy => ?_
      have hx' := Finset.mem_sdiff.1 (mem_slice.1 hx)
      have hy' := Finset.mem_sdiff.1 (mem_slice.1 hy)
      exact hy'.2 (mem_cutTo.2 ⟨(mem_cutTo.1 hy'.1).1, hUW _ hx'.1 (mem_cutTo.1 hy'.1).2⟩)
    · exact Finset.disjoint_left.2 fun x hx hy => (Finset.mem_sdiff.1 (mem_slice.1 hx)).2 (mem_slice.1 hy)
    · exact Finset.disjoint_left.2 fun x hx hy => (Finset.mem_sdiff.1 (mem_slice.1 hx)).2 (mem_slice.1 hy)
    · obtain ⟨z, hz⟩ := hcov i
      exact ⟨z, fun x hx => hz x (Finset.mem_sdiff.1 (mem_slice.1 (Finset.mem_coe.1 hx))).1⟩
    · intro x hx y hy
      have hy' := Finset.mem_sdiff.1 (mem_slice.1 hy)
      have hy'' := mem_cutTo.1 hy'.1
      exact hdist i x y (Finset.mem_sdiff.1 (mem_slice.1 hx)).1 hy''.2 fun h => hy'.2 (mem_cutTo.2 ⟨hy''.1, h⟩)

end pins

/-! ### Cubes -/

/-- The cube of radius `m R` is covered by `(2 m + 1)³` patches. -/
lemma cube_covered (R m : ℕ) (hR : 0 < R) : ∃ p : ℕ, p = (2 * m + 1) ^ 3 ∧ CoveredBy R p (cube (m * R) : Set Site) := by
  classical
  let I := Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)
  have hc : Fintype.card I = (2 * m + 1) ^ 3 := by simp [I]; ring
  let e : Fin ((2 * m + 1) ^ 3) ≃ I := (finCongr hc.symm).trans (Fintype.equivFin I).symm
  let c : Fin (2 * m + 1) → ℤ := fun a => R * ((a : ℤ) - m)
  refine ⟨_, rfl, fun j => (c (e j).1, c (e j).2.1, c (e j).2.2), fun x hx => ?_⟩
  have key : ∀ n : ℤ, -((m * R : ℕ) : ℤ) ≤ n → n ≤ ((m * R : ℕ) : ℤ) → ∃ a : Fin (2 * m + 1), |n - c a| ≤ R := by
    intro n h1 h2
    have hR' : (0 : ℤ) < R := by exact_mod_cast hR
    push_cast at h1 h2
    have q1 : -(m : ℤ) ≤ n / R := by
      rw [Int.le_ediv_iff_mul_le hR']; linarith
    have q2 : n / R ≤ m := by
      have := Int.ediv_le_ediv hR' h2
      rwa [Int.mul_ediv_cancel _ hR'.ne'] at this
    refine ⟨⟨(n / R + m).toNat, by omega⟩, ?_⟩
    have q3 : (((n / R + m).toNat : ℕ) : ℤ) = n / R + m := Int.toNat_of_nonneg (by linarith)
    have q4 : n - R * (n / R) = n % R := by rw [Int.emod_def]
    simp only [c]
    rw [q3, add_sub_cancel_right, q4, abs_of_nonneg (Int.emod_nonneg _ hR'.ne')]
    exact (Int.emod_lt_of_pos _ hR').le
  have hx' := Finset.mem_coe.1 hx
  simp only [cube, Finset.mem_product, Finset.mem_Icc] at hx'
  obtain ⟨a, ha⟩ := key x.1 hx'.1.1 hx'.1.2
  obtain ⟨b, hb⟩ := key x.2.1 hx'.2.1.1 hx'.2.1.2
  obtain ⟨d, hd⟩ := key x.2.2 hx'.2.2.1 hx'.2.2.2
  refine ⟨e.symm (a, b, d), ?_⟩
  simp only [Equiv.apply_symm_apply]
  exact max_le ha (max_le hb hd)

end IsingCompleteness.VelMain
