-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersNex

/-!
# Clusters: matrix elements of the time evolution between localized vectors
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory Filter

namespace Clus

section mat
variable {ι : Type}

/-- A configuration on `W`, continued by plus spins. -/
noncomputable def ex (W : Set (ι × Site)) (u : W → Bool) : ι → Spins := by
  classical exact fun i x => if hx : (i, x) ∈ W then u ⟨(i, x), hx⟩ else true

theorem restr_ex (W : Set (ι × Site)) (u : W → Bool) : restr W (ex W u) = u := by
  funext z; simp [restr, ex]

theorem ex_restr (W : Set (ι × Site)) (σ : ι → Spins) : ∀ z ∈ W, ex W (restr W σ) z.1 z.2 = σ z.1 z.2 := by
  intro z hz; simp [restr, ex, hz]

variable {S : ScalingSequence} {k : ℕ} [Fintype ι]

/-- An expectation of a function of finitely many spins is a finite sum. -/
theorem expect_one {W : Set (ι × Site)} (hW : W.Finite) [Fintype (W → Bool)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : (W → Bool) → E) : ∫ ω, F (restr W ω) ∂(S.lawN ι k) = ∑ u, qq S k W (ex W u) • F u := by
  have := hW.to_subtype
  have hm : Measurable (restr W : (ι → Spins) → W → Bool) := (measurable_restr W).mono (copyAlg_le W) le_rfl
  have hF : StronglyMeasurable F := StronglyMeasurable.of_discrete
  have hp : IsProbabilityMeasure ((S.lawN ι k).map (restr W)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [← integral_map_of_stronglyMeasurable hm hF, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [qq, cyl_eq, restr_ex, map_measureReal_apply hm (measurableSet_singleton u)]

theorem expect_two {W : Set (ι × Site)} (hW : W.Finite) (rW : IsRow W) {t : ℕ} (ht : 0 < t) [Fintype (W → Bool)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : (W → Bool) → (W → Bool) → E) : ∫ ω, F (restr W ω) (restr W (shiftTime (fun _ => t) ω)) ∂(S.lawN ι k) =
      ∑ u', ∑ u, qq S k (two t W) (gl t (ex W u) (ex W u')) • F u u' := by
  have := hW.to_subtype
  have hs : Measurable (shiftTime (fun _ : ι => t)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun x => (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hm0 : Measurable (restr W : (ι → Spins) → W → Bool) := (measurable_restr W).mono (copyAlg_le W) le_rfl
  have hm : Measurable fun ω : ι → Spins => (restr W ω, restr W (shiftTime (fun _ => t) ω)) := hm0.prodMk (hm0.comp hs)
  have hF : StronglyMeasurable fun x : (W → Bool) × (W → Bool) => F x.1 x.2 := StronglyMeasurable.of_discrete
  have hp : IsProbabilityMeasure ((S.lawN ι k).map fun ω => (restr W ω, restr W (shiftTime (fun _ => t) ω))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h1 := integral_map_of_stronglyMeasurable (μ := S.lawN ι k) hm hF
  simp only at h1
  rw [← h1, integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [map_measureReal_apply hm (measurableSet_singleton _), qq, cyl_two ht rW, cyl_eq, cyl_eq, restr_ex, restr_ex]
  congr 1
  ext ω
  simp [Prod.ext_iff]

theorem exists_rep {W : Set (ι × Site)} {v : S.L2 ι k} (hv : SE S k W v = v) : ∃ V : (W → Bool) → ℂ, v =ᵐ[S.lawN ι k] fun ω => V (restr W ω) := by
  have h0 := (SE_eq_self_iff S k W v).1 hv
  have h1 : StronglyMeasurable[MeasurableSpace.comap (restr W) MeasurableSpace.pi] (h0.mk v) := by
    rw [← copyAlg_eq_comap]; exact h0.stronglyMeasurable_mk
  obtain ⟨V, -, hV⟩ := @StronglyMeasurable.exists_eq_measurable_comp (ι → Spins) (W → Bool) ℂ MeasurableSpace.pi (restr W) (h0.mk v) _ _ _ h1
  refine ⟨V, h0.ae_eq_mk.trans (Eventually.of_forall fun ω => ?_)⟩
  rw [hV]; rfl

/-- The bilinear form with the kernel `Φ` relative to independent rows. -/
noncomputable def bil (S : ScalingSequence) (k : ℕ) (W : Set (ι × Site)) [Fintype (W → Bool)] (V : (W → Bool) → ℂ)
    (Φ : (ι → Spins) → (ι → Spins) → ℝ) : ℂ :=
  ∑ u', ∑ u, (qq S k W (ex W u) * qq S k W (ex W u') * Φ (ex W u) (ex W u')) • (conj (V u) * V u')

theorem bil_add (W : Set (ι × Site)) [Fintype (W → Bool)] (V : (W → Bool) → ℂ) (Φ Ψ : (ι → Spins) → (ι → Spins) → ℝ) :
    bil S k W V (fun σ σ' => Φ σ σ' + Ψ σ σ') = bil S k W V Φ + bil S k W V Ψ := by
  unfold bil
  simp only [mul_add, add_smul, Finset.sum_add_distrib]

theorem bil_sum (W : Set (ι × Site)) [Fintype (W → Bool)] (V : (W → Bool) → ℂ) {J : Type*} (s : Finset J) (Φ : J → (ι → Spins) → (ι → Spins) → ℝ) :
    bil S k W V (fun σ σ' => ∑ j ∈ s, Φ j σ σ') = ∑ j ∈ s, bil S k W V (Φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil]
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [bil_add, ih]

theorem integral_norm_le (v : S.L2 ι k) : ∫ ω, ‖v ω‖ ∂(S.lawN ι k) ≤ ‖v‖ := by
  have h1 : MemLp (fun ω => ‖v ω‖) 2 (S.lawN ι k) := (Lp.memLp v).norm
  have h2 : MemLp (fun _ : ι → Spins => (1 : ℝ)) 2 (S.lawN ι k) := memLp_const 1
  have h3 := (le_abs_self _).trans (abs_integral_mul_le h1 h2)
  have h4 : n2 (S.lawN ι k) (fun _ => (1 : ℝ)) = 1 := by
    unfold n2; rw [eLpNorm_const (1 : ℝ) two_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp
  have h5 : n2 (S.lawN ι k) (fun ω => ‖v ω‖) = ‖v‖ := by
    unfold n2; rw [eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  rw [h4, h5, mul_one] at h3
  simpa using h3

/-- A bounded kernel that depends on the first row through its spins on `Y`. -/
theorem bil_le {W Y : Set (ι × Site)} (hW : W.Finite) (hY : Y ⊆ W) [Fintype (W → Bool)] {v : S.L2 ι k} {V : (W → Bool) → ℂ}
    (hV : v =ᵐ[S.lawN ι k] fun ω => V (restr W ω)) {Φ : (ι → Spins) → (ι → Spins) → ℝ} {M : ℝ}
    (hdep : ∀ σ τ σ' : ι → Spins, (∀ z ∈ Y, σ z.1 z.2 = τ z.1 z.2) → Φ σ σ' = Φ τ σ') (hM : ∀ σ σ', |Φ σ σ'| ≤ M) :
    ‖bil S k W V Φ‖ ≤ M * (‖SE S k Y v‖ * ‖v‖) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ _ => true) fun _ _ => true)
  have inner_le : ∀ u' : W → Bool, ‖∑ u, qq S k W (ex W u) • (conj (V u) * (Φ (ex W u) (ex W u') : ℂ))‖ ≤ ‖SE S k Y v‖ * M := by
    intro u'
    have hm : Measurable[copyAlg Y] fun ω => ((Φ ω (ex W u') : ℝ) : ℂ) := measurable_of_dep (hW.subset hY) fun σ τ h => by rw [hdep σ τ _ h]
    have hsm : StronglyMeasurable[copyAlg Y] fun ω => ((Φ ω (ex W u') : ℝ) : ℂ) := hm.stronglyMeasurable
    have hb : ∀ᵐ ω ∂(S.lawN ι k), ‖((Φ ω (ex W u') : ℝ) : ℂ)‖ ≤ M := Eventually.of_forall fun ω => by
      rw [Complex.norm_real]; exact hM _ _
    have hL : MemLp (fun ω => ((Φ ω (ex W u') : ℝ) : ℂ)) 2 (S.lawN ι k) :=
      MemLp.of_bound (hsm.mono (copyAlg_le Y)).aestronglyMeasurable M hb
    set φ : S.L2 ι k := hL.toLp _ with hφ
    have hφY : SE S k Y φ = φ := (SE_eq_self_iff S k Y φ).2 (hsm.aestronglyMeasurable.congr hL.coeFn_toLp.symm)
    have hφn : ‖φ‖ ≤ M := by
      have := Lp.norm_le_of_ae_bound (f := φ) hM0 (by filter_upwards [hL.coeFn_toLp, hb] with ω h1 h2; rw [h1]; exact h2)
      have hmu : measureUnivNNReal (S.lawN ι k) = 1 := ENNReal.coe_injective (by rw [coe_measureUnivNNReal]; simp)
      rw [hmu] at this
      simpa using this
    have e : ∑ u, qq S k W (ex W u) • (conj (V u) * (Φ (ex W u) (ex W u') : ℂ)) = ⟪v, φ⟫_ℂ := by
      rw [← expect_one hW fun u => conj (V u) * (Φ (ex W u) (ex W u') : ℂ), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hV, hL.coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, hdep (ex W (restr W ω)) ω _ fun z hz => ex_restr W ω z (hY hz), mul_comm]
    rw [e, ← hφY, ← SE_inner]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hφn (norm_nonneg _))
  have e2 : bil S k W V Φ = ∑ u', (qq S k W (ex W u') • V u') * ∑ u, qq S k W (ex W u) • (conj (V u) * (Φ (ex W u) (ex W u') : ℂ)) := by
    unfold bil
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Complex.real_smul]; push_cast; ring
  rw [e2]
  have h3 : ∑ u', qq S k W (ex W u') * ‖V u'‖ ≤ ‖v‖ := by
    have := expect_one (S := S) (k := k) hW fun u => ‖V u‖
    simp only [smul_eq_mul] at this
    rw [← this]
    refine le_trans (le_of_eq ?_) (integral_norm_le v)
    exact integral_congr_ae (by filter_upwards [hV] with ω h; rw [h])
  calc _ ≤ ∑ u', (qq S k W (ex W u') * ‖V u'‖) * (‖SE S k Y v‖ * M) := by
        refine norm_sum_le_of_le _ fun u' _ => ?_
        rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (qq_pos S k hW _)]
        exact mul_le_mul_of_nonneg_left (inner_le u') (mul_nonneg (qq_pos S k hW _).le (norm_nonneg _))
    _ = (∑ u', qq S k W (ex W u') * ‖V u'‖) * (‖SE S k Y v‖ * M) := by rw [Finset.sum_mul]
    _ ≤ ‖v‖ * (‖SE S k Y v‖ * M) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- The matrix element of the time evolution. -/
theorem inner_shift_eq {W : Set (ι × Site)} (hW : W.Finite) (rW : IsRow W) {t : ℕ} (ht : 0 < t)
    (hθ : MeasurePreserving (shiftTime fun _ => t) (S.lawN ι k) (S.lawN ι k)) [Fintype (W → Bool)] {v : S.L2 ι k} {V : (W → Bool) → ℂ}
    (hV : v =ᵐ[S.lawN ι k] fun ω => V (restr W ω)) :
    ⟪v, S.compL2 k (shiftTime fun _ => t) v⟫_ℂ = bil S k W V (gg S k t W) := by
  have h1 : ⟪v, S.compL2 k (shiftTime fun _ => t) v⟫_ℂ =
      ∫ ω, conj (V (restr W ω)) * V (restr W (shiftTime (fun _ => t) ω)) ∂(S.lawN ι k) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hV, compL2_ae S k hθ v, hθ.quasiMeasurePreserving.ae_eq_comp hV] with ω h1 h2 h3
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    exact congrArg _ h3
  rw [h1, expect_two hW rW ht fun u u' => conj (V u) * V u']
  unfold bil
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1
  unfold gg
  have h2 := (qq_pos S k hW (ex W u)).ne'
  have h3 := (qq_pos S k hW (ex W u')).ne'
  field_simp

/-- **Several separated excitations.** -/
theorem nex {C d₀ ν : ℝ} (hM : MixAt S k C d₀ ν) (hC : 0 ≤ C) (hR : 0 < S.R k) {n p : ℕ} (hn : 0 < n) (hdn : d₀ ≤ n)
    (hθ : MeasurePreserving (shiftTime fun _ => n * S.R k) (S.lawN ι k) (S.lawN ι k)) {J : Type} [DecidableEq J] {K : Finset J} {a : J → Set (ι × Site)}
    {W : Set (ι × Site)} (rW : IsRow W) (hp : Patched (S.R k) p W) (haW : ∀ i ∈ K, a i ⊆ W) {d : ℝ} (hd : d₀ ≤ d) (hd0 : 0 < d)
    (hsep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ∀ x ∈ a i, ∀ y ∈ a j, x.1 = y.1 → d ≤ dist (pos (S.R k) x.2) (pos (S.R k) y.2))
    {δT δd : ℝ} (hδT : C * p * Real.exp (-(ν * n)) ≤ δT) (hδd : C * (p + p : ℕ) * Real.exp (-(ν * d)) ≤ δd)
    (h1 : 4 * δT ≤ 1) (h2 : 3 * K.card * δd ≤ 1) {v : S.L2 ι k} (hv : SE S k W v = v) {τ : ℝ} (hτ : ∀ i ∈ K, ‖SE S k (W \ a i) v‖ ≤ τ) (hτ0 : 0 ≤ τ) :
    ‖⟪v, S.compL2 k (shiftTime fun _ => n * S.R k) v⟫_ℂ‖ ≤
      (2 * (4 * δT) ^ K.card + 2 * 2 ^ K.card * (6 * K.card * δd)) * ‖v‖ ^ 2 + 2 ^ K.card * (2 * (τ * ‖v‖)) := by
  classical
  set t := n * S.R k with ht
  have ht0 : 0 < t := Nat.mul_pos hn hR
  have hW := hp.finite
  have := hW.to_subtype
  letI : Fintype (W → Bool) := Fintype.ofFinite _
  obtain ⟨V, hV⟩ := exists_rep hv
  have hδT0 : 0 ≤ δT := le_trans (by positivity) hδT
  have hδd0 : 0 ≤ δd := le_trans (by positivity) hδd
  have hKc : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  set b := W \ ⋃ i ∈ K, a i with hb
  have hbW : b ⊆ W := Set.sdiff_subset
  have hUW : (⋃ i ∈ K, a i) ∪ b = W := Set.union_sdiff_cancel (Set.iUnion₂_subset haW)
  set c := Real.exp δT with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : 1 ≤ c := Real.one_le_exp hδT0
  have near : ∀ {A : Set (ι × Site)}, A ⊆ W → ∀ σ σ', gg S k t A σ σ' ≤ c ∧ 1 ≤ c * gg S k t A σ σ' := by
    intro A hA σ σ'
    obtain ⟨k1, k2⟩ := gg_near_one hM hn hR hdn hθ (rW.mono hA) (hp.mono hA) σ σ'
    have hle := Real.exp_le_exp.2 hδT
    exact ⟨k1.trans hle, k2.trans (mul_le_mul_of_nonneg_right hle (gg_pos (hW.subset hA) σ σ').le)⟩
  have hc2 : c ^ 2 - 1 ≤ 4 * δT := by
    have := exp_sub_one_le (δ := 2 * δT) (by linarith) (by linarith)
    rw [show (2 : ℝ) * δT = δT + δT by ring, Real.exp_add] at this
    rw [sq]; linarith
  have hc3 : c ≤ 2 := by
    have := exp_sub_one_le hδT0 (by linarith); linarith
  have aib : ∀ i ∈ K, a i ∪ b ⊆ W := fun i hi => Set.union_subset (haW i hi) hbW
  set w : J → (ι → Spins) → (ι → Spins) → ℝ := fun i σ σ' => gg S k t (a i ∪ b) σ σ' / gg S k t b σ σ' with hw
  have wb : ∀ i ∈ K, ∀ σ σ', |w i σ σ' - 1| ≤ 4 * δT ∧ 0 < w i σ σ' ∧ w i σ σ' ≤ 2 := by
    intro i hi σ σ'
    obtain ⟨u1, u2⟩ := near (aib i hi) σ σ'
    obtain ⟨b1, b2⟩ := near hbW σ σ'
    have gu := gg_pos (S := S) (k := k) (t := t) (hW.subset (aib i hi)) σ σ'
    have g0 := gg_pos (S := S) (k := k) (t := t) (hW.subset hbW) σ σ'
    have up : w i σ σ' ≤ c ^ 2 := by
      simp only [hw]; rw [div_le_iff₀ g0]; nlinarith
    have lo : 1 ≤ c ^ 2 * w i σ σ' := by
      simp only [hw]; rw [← mul_div_assoc, le_div_iff₀ g0]; nlinarith
    have wp : 0 < w i σ σ' := div_pos gu g0
    refine ⟨abs_le.2 ⟨?_, by linarith⟩, wp, by linarith⟩
    have h5 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
    nlinarith [sq_nonneg (c ^ 2 - 1)]
  -- the expansion
  let Φ : Finset J → (ι → Spins) → (ι → Spins) → ℝ := fun I σ σ' => gg S k t b σ σ' * ∏ i ∈ I, (w i σ σ' - 1)
  let Er : (ι → Spins) → (ι → Spins) → ℝ := fun σ σ' => gg S k t W σ σ' - gg S k t b σ σ' * ∏ i ∈ K, w i σ σ'
  have expn : gg S k t W = fun σ σ' => Er σ σ' + ∑ I ∈ K.powerset, Φ I σ σ' := by
    funext σ σ'
    simp only [Er, Φ]
    rw [← Finset.mul_sum, ← Finset.prod_one_add]
    simp only [add_sub_cancel]
    ring
  have g0b : ∀ σ σ', 0 < gg S k t b σ σ' ∧ gg S k t b σ σ' ≤ 2 := fun σ σ' => ⟨gg_pos (hW.subset hbW) σ σ', ((near hbW σ σ').1).trans hc3⟩
  have Φb : ∀ I ⊆ K, ∀ σ σ', |Φ I σ σ'| ≤ 2 * (4 * δT) ^ I.card := by
    intro I hI σ σ'
    simp only [Φ]
    rw [abs_mul, abs_of_pos (g0b σ σ').1, Finset.abs_prod]
    refine mul_le_mul (g0b σ σ').2 ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => (wb i (hI hi) σ σ').1
  have Eb : ∀ σ σ', |Er σ σ'| ≤ 2 * 2 ^ K.card * (6 * K.card * δd) := by
    intro σ σ'
    have key := gg_prod hM hR K a b hd hC (fun i hi => hp.mono (haW i hi)) (hW.subset hbW) (fun i hi => rW.mono (haW i hi)) (rW.mono hbW) hsep ht0
      σ σ' K (le_refl _)
    rw [hUW] at key
    set Cd := (Real.exp (C * (p + p : ℕ) * Real.exp (-(ν * d))) ^ 3) ^ K.card with hCd
    have hCd1 : 1 ≤ Cd := one_le_pow₀ (one_le_pow₀ (Real.one_le_exp (by positivity)))
    have hCd2 : Cd - 1 ≤ 6 * K.card * δd := by
      have e1 : Cd = Real.exp (K.card * (3 * (C * (p + p : ℕ) * Real.exp (-(ν * d))))) := by
        rw [hCd, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have e2 : Cd ≤ Real.exp (3 * K.card * δd) := by
        rw [e1]
        refine Real.exp_le_exp.2 ?_
        have : (K.card : ℝ) * (3 * (C * (p + p : ℕ) * Real.exp (-(ν * d)))) ≤ K.card * (3 * δd) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδd (by norm_num)) hKc
        linarith
      have := exp_sub_one_le (δ := 3 * K.card * δd) (mul_nonneg (mul_nonneg (by norm_num) hKc) hδd0) h2
      linarith
    have g0 := (g0b σ σ').1
    set g := gg S k t b σ σ' with hg
    set r := gg S k t W σ σ' / g with hr
    set Pw := ∏ i ∈ K, w i σ σ' with hPw
    have hPw0 : 0 ≤ Pw := Finset.prod_nonneg fun i hi => (wb i hi σ σ').2.1.le
    have hPw2 : Pw ≤ 2 ^ K.card := by
      rw [hPw, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i hi => (wb i hi σ σ').2.1.le) fun i hi => (wb i hi σ σ').2.2
    have k1 : r ≤ Cd * Pw := key.1
    have k2 : Pw ≤ Cd * r := key.2
    have hr0 : 0 ≤ r := div_nonneg (gg_pos hW σ σ').le g0.le
    have e3 : Er σ σ' = g * (r - Pw) := by
      simp only [Er]; rw [mul_sub, hr, mul_div_cancel₀ _ g0.ne']
    have e4 : |r - Pw| ≤ (Cd - 1) * Pw := by
      rw [abs_le]; constructor
      · by_cases hrp : Pw ≤ r
        · nlinarith
        · push Not at hrp; nlinarith
      · linarith
    rw [e3, abs_mul, abs_of_pos g0]
    calc g * |r - Pw| ≤ 2 * ((Cd - 1) * Pw) := mul_le_mul (g0b σ σ').2 e4 (abs_nonneg _) (by norm_num)
      _ ≤ 2 * ((6 * K.card * δd) * 2 ^ K.card) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hCd2 hPw2 hPw0 (mul_nonneg (mul_nonneg (by norm_num) hKc) hδd0)) (by norm_num)
      _ = _ := by ring
  -- dependence
  have ggdep : ∀ {A Y : Set (ι × Site)}, A ⊆ Y → A ⊆ W → ∀ σ τ σ' : ι → Spins, (∀ z ∈ Y, σ z.1 z.2 = τ z.1 z.2) → gg S k t A σ σ' = gg S k t A τ σ' :=
    fun hAY hAW σ τ σ' h => gg_congr ht0 (rW.mono hAW) (fun z hz => h z (hAY hz)) fun _ _ => rfl
  have disj : ∀ i ∈ K, ∀ j ∈ K, j ≠ i → a j ∪ b ⊆ W \ a i := by
    intro i hi j hj hji z hz
    refine ⟨aib j hj hz, fun hzi => ?_⟩
    rcases hz with hz | hz
    · have := hsep i hi j hj hji.symm z hzi z hz rfl
      rw [dist_self] at this; linarith
    · exact hz.2 (Set.mem_iUnion₂.2 ⟨i, hi, hzi⟩)
  have bErr : ‖bil S k W V Er‖ ≤ 2 * 2 ^ K.card * (6 * K.card * δd) * ‖v‖ ^ 2 := by
    have := bil_le (Y := W) hW (le_refl _) hV (Φ := Er) (fun σ τ σ' h => by
      simp only [Er, hw]
      rw [ggdep (le_refl _) (le_refl _) σ τ σ' h, ggdep hbW hbW σ τ σ' h]
      congr 2
      exact Finset.prod_congr rfl fun i hi => by rw [ggdep (aib i hi) (aib i hi) σ τ σ' h]) Eb
    rwa [hv, ← sq] at this
  have bTop : ‖bil S k W V (Φ K)‖ ≤ 2 * (4 * δT) ^ K.card * ‖v‖ ^ 2 := by
    have := bil_le (Y := W) hW (le_refl _) hV (Φ := Φ K) (fun σ τ σ' h => by
      simp only [Φ, hw]
      rw [ggdep hbW hbW σ τ σ' h]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [ggdep (aib i hi) (aib i hi) σ τ σ' h]) (Φb K (le_refl _))
    rwa [hv, ← sq] at this
  have bLow : ∀ I ∈ K.powerset.erase K, ‖bil S k W V (Φ I)‖ ≤ 2 * (τ * ‖v‖) := by
    intro I hI
    rw [Finset.mem_erase, Finset.mem_powerset] at hI
    obtain ⟨hne, hIK⟩ := hI
    obtain ⟨i, hiK, hiI⟩ : ∃ i ∈ K, i ∉ I := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.Subset.antisymm hIK hcon)
    have hbi : b ⊆ W \ a i := fun z hz => ⟨hz.1, fun hzi => hz.2 (Set.mem_iUnion₂.2 ⟨i, hiK, hzi⟩)⟩
    have h7 := bil_le (Y := W \ a i) hW Set.sdiff_subset hV (Φ := Φ I) (M := 2) (fun σ τ σ' h => by
      simp only [Φ, hw]
      rw [ggdep hbi hbW σ τ σ' h]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [ggdep (disj i hiK j (hIK hj) fun e => hiI (e ▸ hj)) (aib j (hIK hj)) σ τ σ' h])
      (fun σ σ' => (Φb I hIK σ σ').trans (by
        have : (4 * δT) ^ I.card ≤ 1 := pow_le_one₀ (by linarith) h1
        linarith))
    exact h7.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hτ i hiK) (norm_nonneg _)) (by norm_num))
  rw [inner_shift_eq hW rW ht0 hθ hV, expn, bil_add, bil_sum, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self K)]
  have bS : ‖∑ I ∈ K.powerset.erase K, bil S k W V (Φ I)‖ ≤ 2 ^ K.card * (2 * (τ * ‖v‖)) := by
    refine (norm_sum_le_of_le _ bLow).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (K.powerset.erase K).card ≤ 2 ^ K.card := (Finset.card_erase_le).trans_eq (Finset.card_powerset K)
    exact_mod_cast this
  refine (norm_add_le _ _).trans ((add_le_add bErr ((norm_add_le _ _).trans (add_le_add bTop bS))).trans_eq ?_)
  ring

end mat

end Clus

end IsingCompleteness
