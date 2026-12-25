-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Algebra.MvPolynomial.Eval
public import IsingCompleteness.Limit.EmbeddingRows
public import IsingCompleteness.Proofs.PT.Equi

/-!
# Smeared fields and bounded continuous functions of them, in mean square

The fields depend on finitely many spins, have uniformly bounded moments, and depend continuously on the tests. Bounded continuous functions of finitely many
fields are limits, uniformly in the scale, of finite sums of products of functions of one field.
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Localtrace

/-! ### The fields -/

section field
variable {S : ScalingSequence} {k : ℕ}

theorem isTest_translate {f : Vec3 → ℝ} (hf : IsPosTest f) (a : Vec3) (ha : 0 ≤ a.2.2) : IsPosTest (translate a f) := by
  have hs : tsupport (translate a f) ⊆ (fun x => x - a) ⁻¹' tsupport f := by
    refine closure_minimal (fun x hx => subset_tsupport f hx) ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))
  refine ⟨⟨hf.1.1.comp (contDiff_id.sub contDiff_const), ?_⟩, fun x hx => ?_⟩
  · have := hf.1.2.comp_homeomorph (Homeomorph.subRight a)
    exact this
  · have h1 : 0 < (x - a).2.2 := hf.2 (hs hx)
    change 0 < x.2.2 - a.2.2 at h1
    change 0 < x.2.2
    linarith

/-- The field at a positive test depends on finitely many spins at positive times. -/
theorem field_loc {f : Vec3 → ℝ} (hf : IsPosTest f) (hR : 1 ≤ S.R k) : ∃ Λ : Finset Site, (∀ x ∈ Λ, 0 ≤ x.2.2) ∧ LocalOn Λ (S.field k f) := by
  classical
  have hR0 : (0 : ℝ) < S.R k := by exact_mod_cast hR
  obtain ⟨Λ, hΛ⟩ := PairTorus.exists_sites (S := S) k hR f hf.1.2
  refine ⟨Λ.filter fun x => 0 ≤ x.2.2, fun x hx => (Finset.mem_filter.1 hx).2, fun σ τ h => ?_⟩
  have hv : ∀ i : Site, i ∉ Λ.filter (fun x => 0 ≤ x.2.2) → f ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0 := by
    intro i hi
    by_contra hne
    refine hi (Finset.mem_filter.2 ⟨by_contra fun h => hne (hΛ i h), ?_⟩)
    have h1 : 0 < (i.2.2 : ℝ) / S.R k := hf.2 (subset_tsupport f hne)
    have h2 : (0 : ℝ) < i.2.2 := by by_contra h3; exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) hR0.le))
    exact_mod_cast h2.le
  rw [PairTorus.field_eq_sum k f _ hv σ, PairTorus.field_eq_sum k f _ hv τ]
  exact Finset.sum_congr rfl fun i _ => by rw [h i.1 i.2]

theorem field_measurable {f : Vec3 → ℝ} (hf : IsPosTest f) (hR : 1 ≤ S.R k) : Measurable (S.field k f) := by
  obtain ⟨Λ, -, h⟩ := field_loc (S := S) (k := k) hf hR
  exact ReadingsAux.local_measurable Λ _ h

theorem field_bdd {f : Vec3 → ℝ} (hf : IsPosTest f) (hR : 1 ≤ S.R k) : ∃ M : ℝ, ∀ σ, |S.field k f σ| ≤ M := by
  obtain ⟨Λ, -, h⟩ := field_loc (S := S) (k := k) hf hR
  obtain ⟨M, -, hM⟩ := ReadingsAux.local_bdd Λ _ h
  exact ⟨M, hM⟩

/-- The field in the moved configuration. -/
theorem field_shift (f : Vec3 → ℝ) (e : Site) (σ : Spins) :
    S.field k f (shiftS e σ) = S.field k (translate ((e.1 : ℝ) / S.R k, (e.2.1 : ℝ) / S.R k, (e.2.2 : ℝ) / S.R k) f) σ := by
  unfold ScalingSequence.field
  congr 1
  refine finsum_eq_of_bijective (fun i : Site => i + e) (Equiv.addRight e).bijective fun i => ?_
  simp only [translate, shiftS]
  congr 2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (i.1 : ℝ) / S.R k = ((i.1 + e.1 : ℤ) : ℝ) / S.R k - e.1 / S.R k; push_cast; ring
  · change (i.2.1 : ℝ) / S.R k = ((i.2.1 + e.2.1 : ℤ) : ℝ) / S.R k - e.2.1 / S.R k; push_cast; ring
  · change (i.2.2 : ℝ) / S.R k = ((i.2.2 + e.2.2 : ℤ) : ℝ) / S.R k - e.2.2 / S.R k; push_cast; ring

/-- The field in the reflected configuration. -/
theorem field_refl (f : Vec3 → ℝ) (σ : Spins) : S.field k f (reflS σ) = S.field k (fun x => f (reflectTime x)) σ := by
  unfold ScalingSequence.field
  congr 1
  refine finsum_eq_of_bijective (fun i : Site => (i.1, i.2.1, -i.2.2)) reflSite.bijective fun i => ?_
  simp only [reflectTime, reflS]
  congr 3
  push_cast; ring

/-- Fields with dominated tests have dominated second moments. -/
theorem field_dom {g h : Vec3 → ℝ} (hg : IsPosTest g) (hg0 : ∀ x, 0 ≤ g x) (hR : 1 ≤ S.R k) {δ : ℝ} (hδ : 0 ≤ δ) (hh : ∀ x, |h x| ≤ δ * g x) :
    ∫ σ, S.field k h σ ^ 2 ∂(S.μ k) ≤ δ ^ 2 * ∫ σ, S.field k g σ ^ 2 ∂(S.μ k) := by
  classical
  obtain ⟨Λ, hΛ⟩ := PairTorus.exists_sites (S := S) k hR g hg.1.2
  have hv : ∀ i : Site, i ∉ Λ → h ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0 := fun i hi => by
    have := hh ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k)
    rw [hΛ i hi, mul_zero] at this
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  have hs : 0 ≤ (S.fieldScale k)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  let pt : Λ → Vec3 := fun i => ((i.1.1 : ℝ) / S.R k, (i.1.2.1 : ℝ) / S.R k, (i.1.2.2 : ℝ) / S.R k)
  have key := PairTorus.second_moment_dom (S.β_mem k).1.le (S.bulk k) Λ 1 (fun I => (S.fieldScale k)⁻¹ * h (pt (I 0))) (fun I => (S.fieldScale k)⁻¹ * g (pt (I 0))) δ
    (fun I => by
      rw [abs_mul, abs_of_nonneg hs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hh _) hs) (fun I => mul_nonneg hs (hg0 _)) hδ
  have e : ∀ u : Vec3 → ℝ, (∀ i : Site, i ∉ Λ → u ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0) → ∀ σ : Spins,
      ∑ I : Fin 1 → Λ, (S.fieldScale k)⁻¹ * u (pt (I 0)) * ∏ l, spin (σ (I l)) = S.field k u σ := by
    intro u hu σ
    rw [PairTorus.field_eq_sum k u Λ hu σ, ← (Equiv.funUnique (Fin 1) Λ).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pt]
  simp only [e h hv, e g hΛ] at key
  exact key

theorem field_sub (f g : Vec3 → ℝ) (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hR : 1 ≤ S.R k) (σ : Spins) :
    S.field k f σ - S.field k g σ = S.field k (fun x => f x - g x) σ := by
  classical
  obtain ⟨Λ₁, h₁⟩ := PairTorus.exists_sites (S := S) k hR f hf
  obtain ⟨Λ₂, h₂⟩ := PairTorus.exists_sites (S := S) k hR g hg
  have a1 : ∀ i ∉ Λ₁ ∪ Λ₂, i ∉ Λ₁ := fun i hi h => hi (Finset.mem_union_left _ h)
  have a2 : ∀ i ∉ Λ₁ ∪ Λ₂, i ∉ Λ₂ := fun i hi h => hi (Finset.mem_union_right _ h)
  rw [PairTorus.field_eq_sum k f (Λ₁ ∪ Λ₂) (fun i hi => h₁ i (a1 i hi)) σ, PairTorus.field_eq_sum k g (Λ₁ ∪ Λ₂) (fun i hi => h₂ i (a2 i hi)) σ,
    PairTorus.field_eq_sum k (fun x => f x - g x) (Λ₁ ∪ Λ₂) (fun i hi => by rw [h₁ i (a1 i hi), h₂ i (a2 i hi), sub_zero]) σ, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The expectations of functions of the fields converge. -/
theorem mean_tendsto (T : ScalingLimit S) (d : ℕ) (f : Fin d → Vec3 → ℝ) (hf : ∀ i, IsPosTest (f i)) (F : (Fin d → ℝ) → ℂ) (hF : PolyGrowth F) :
    Tendsto (fun k => ∫ σ, F (fun i => S.field k (f i) σ) ∂(S.μ k)) atTop (nhds ⟪T.locVec 0 (fun i => i.elim0) (fun _ => 1), T.locVec d f F⟫_ℂ) := by
  have h := T.locVec_inner 0 d (fun i => i.elim0) f (fun _ => 1) F (fun i => i.elim0) hf (PairTorus.polyGrowth_one 0) hF
  simpa only [star_one, one_mul] using h

/-- The second moments of a field are bounded. -/
theorem field_moment (T : ScalingLimit S) {g : Vec3 → ℝ} (hg : IsPosTest g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∫ σ, S.field k g σ ^ 2 ∂(S.μ k) ≤ M := by
  have h := mean_tendsto T 1 (fun _ => g) (fun _ => hg) _ (PairTorus.polyGrowth_prod_pow 1 2)
  refine ⟨‖⟪T.locVec 0 (fun i => i.elim0) (fun _ => 1), T.locVec 1 (fun _ => g) (fun x => ((∏ i, x i ^ 2 : ℝ) : ℂ))⟫_ℂ‖ + 1, by positivity, ?_⟩
  filter_upwards [h.norm.eventually_le_const (lt_add_one _)] with k hk
  refine le_trans ?_ hk
  rw [integral_complex_ofReal, Complex.norm_real]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  exact le_abs_self _

/-- Tests that are moved by nearby vectors. -/
theorem translate_close {f : Vec3 → ℝ} (hf : IsPosTest f) (a : Vec3) : ∃ (g : Vec3 → ℝ) (A : ℝ), IsPosTest g ∧ (∀ x, 0 ≤ g x) ∧ 0 ≤ A ∧
    ∀ a' : Vec3, 0 ≤ a.2.2 → 0 ≤ a'.2.2 → ‖a' - a‖ ≤ 1 → ∀ x, |translate a' f x - translate a f x| ≤ A * ‖a' - a‖ * g x := by
  obtain ⟨r, hr⟩ := hf.1.2.isCompact.isBounded.exists_norm_le
  obtain ⟨t₀, ht₀, hft⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ x ∈ tsupport f, t₀ ≤ x.2.2 := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd hx (by rw [h]; exact Set.notMem_empty x)⟩
    · obtain ⟨x, hx, hmin⟩ := hf.1.2.isCompact.exists_isMinOn h (continuous_snd.comp continuous_snd).continuousOn
      exact ⟨x.2.2, hf.2 hx, fun y hy => hmin hy⟩
  obtain ⟨g, hg, hg0, hg1⟩ := PairTorus.exists_test (|r| + ‖a‖ + 1) t₀ (|r| + ‖a‖ + 1) (by positivity) ht₀
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf.1.2 (hf.1.1.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 f) one_ne_zero
  refine ⟨g, A, hg, hg0, A.2, fun a' ha ha' hd x => ?_⟩
  have hbox : ∀ b : Vec3, 0 ≤ b.2.2 → ‖b‖ ≤ ‖a‖ + 1 → translate b f x ≠ 0 → 1 ≤ g x := by
    intro b hb hbn hne
    have h1 : x - b ∈ tsupport f := subset_tsupport f hne
    have h2 : ‖x‖ ≤ |r| + ‖a‖ + 1 := by
      have := norm_add_le (x - b) b
      rw [sub_add_cancel] at this
      linarith [(hr _ h1).trans (le_abs_self r)]
    have h3 := hft _ h1
    change t₀ ≤ x.2.2 - b.2.2 at h3
    refine hg1 x ?_ ?_ (by linarith) ?_
    · rw [← Real.norm_eq_abs]; exact (norm_fst_le x).trans h2
    · rw [← Real.norm_eq_abs]; exact (norm_fst_le x.2).trans ((norm_snd_le x).trans h2)
    · refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]; exact (norm_snd_le x.2).trans ((norm_snd_le x).trans h2)
  by_cases h0 : translate a' f x = 0 ∧ translate a f x = 0
  · rw [h0.1, h0.2, sub_zero, abs_zero]; exact mul_nonneg (mul_nonneg A.2 (norm_nonneg _)) (hg0 x)
  · have h1 : 1 ≤ g x := by
      rcases not_and_or.1 h0 with h | h
      · refine hbox a' ha' ?_ h
        have := norm_add_le (a' - a) a; rw [sub_add_cancel] at this; linarith
      · exact hbox a ha (by linarith) h
    have h2 := hA.dist_le_mul (x - a') (x - a)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] at h2
    calc _ ≤ A * ‖a' - a‖ * 1 := by rw [mul_one]; exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg A.2 (norm_nonneg _))

/-- The fields of tests that are moved by converging vectors converge in mean square. -/
theorem field_translate_tendsto (T : ScalingLimit S) {f : Vec3 → ℝ} (hf : IsPosTest f) (a : Vec3) (ha : 0 ≤ a.2.2) (b : ℕ → Vec3) (hb0 : ∀ k, 0 ≤ (b k).2.2)
    (hb : Tendsto b atTop (nhds a)) :
    Tendsto (fun k => ∫ σ, (S.field k (translate (b k) f) σ - S.field k (translate a f) σ) ^ 2 ∂(S.μ k)) atTop (nhds 0) := by
  obtain ⟨g, A, hg, hg0, hA, hclose⟩ := translate_close hf a
  obtain ⟨M, hM0, hM⟩ := field_moment T hg
  have h1 : Tendsto (fun k => (A * ‖b k - a‖) ^ 2 * M) atTop (nhds 0) := by
    have := (((tendsto_iff_norm_sub_tendsto_zero.1 hb).const_mul A).pow 2).mul_const M
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun σ => sq_nonneg _) ?_ h1
  filter_upwards [hM, T.R_tendsto.eventually_ge_atTop 1, (tendsto_iff_norm_sub_tendsto_zero.1 hb).eventually_le_const one_pos] with k hk hR hd
  simp only [fun σ => field_sub (S := S) (k := k) _ _ (isTest_translate hf (b k) (hb0 k)).1.2 (isTest_translate hf a ha).1.2 hR σ]
  exact (field_dom hg hg0 hR (mul_nonneg hA (norm_nonneg _)) (hclose (b k) ha (hb0 k) hd)).trans (mul_le_mul_of_nonneg_left hk (sq_nonneg _))

end field

/-! ### Bounded continuous functions in mean square -/

section analysis
variable {d : ℕ}

/-- A bounded continuous function changes little if its arguments change little, outside of a set of small probability. -/
theorem cont_pointwise {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {ε : ℝ} (hε : 0 < ε) (M₀ : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A * M₀ ≤ ε ∧ ∀ y y', ‖F y - F y'‖ ^ 2 ≤ ε + A * ∑ l, y l ^ 2 + B * ∑ l, (y l - y' l) ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ 4 * C ^ 2 / K ^ 2 * M₀ ≤ ε := by
    refine ⟨1 + 4 * C ^ 2 * |M₀| / ε, by have : 0 ≤ 4 * C ^ 2 * |M₀| / ε := by positivity
                                         linarith, ?_⟩
    set u := 4 * C ^ 2 * |M₀| / ε with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 : 4 * C ^ 2 * |M₀| = u * ε := by rw [hu]; field_simp
    have h2 : 4 * C ^ 2 / (1 + u) ^ 2 * M₀ ≤ 4 * C ^ 2 / (1 + u) ^ 2 * |M₀| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, h1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hu0 hε.le, mul_nonneg (mul_nonneg hu0 hu0) hε.le]
  have hcomp : IsCompact (Metric.closedBall (0 : Fin d → ℝ) (K + 1)) := isCompact_closedBall _ _
  obtain ⟨ρ, hρ, hρF⟩ := Metric.uniformContinuousOn_iff.1 (hcomp.uniformContinuousOn_of_continuous hF.continuousOn) (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hK0 : 0 < K := by linarith
  refine ⟨4 * C ^ 2 / K ^ 2, 4 * C ^ 2 / ρ' ^ 2, by positivity, by positivity, hK, fun y y' => ?_⟩
  have hs1 : 0 ≤ ∑ l, y l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hs2 : 0 ≤ ∑ l, (y l - y' l) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hbig : ‖F y - F y'‖ ^ 2 ≤ 4 * C ^ 2 := by
    have := (norm_sub_le (F y) (F y')).trans (add_le_add (hC y) (hC y'))
    nlinarith [norm_nonneg (F y - F y')]
  have hlarge : ∀ (z : Fin d → ℝ) (c : ℝ), 0 < c → ¬ ‖z‖ < c → 4 * C ^ 2 ≤ 4 * C ^ 2 / c ^ 2 * ∑ l, z l ^ 2 := by
    intro z c hc hz
    obtain ⟨l, hl⟩ : ∃ l, c ≤ |z l| := by
      by_contra h
      push Not at h
      exact hz ((pi_norm_lt_iff hc).2 fun l => by rw [Real.norm_eq_abs]; exact h l)
    have h1 : c ^ 2 ≤ ∑ l, z l ^ 2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun l => z l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l))
      rw [← sq_abs (z l)]
      exact pow_le_pow_left₀ hc.le hl 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  by_cases h1 : ‖y‖ < K
  · by_cases h2 : ‖y - y'‖ < ρ'
    · have h3 : y ∈ Metric.closedBall (0 : Fin d → ℝ) (K + 1) := by rw [mem_closedBall_zero_iff]; linarith
      have h4 : y' ∈ Metric.closedBall (0 : Fin d → ℝ) (K + 1) := by
        rw [mem_closedBall_zero_iff]
        have a1 := norm_sub_le y (y - y')
        rw [sub_sub_cancel] at a1
        have a2 := min_le_right ρ 1
        linarith
      have h5 := hρF y h3 y' h4 (by rw [dist_eq_norm]; exact h2.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at h5
      have h6 : ‖F y - F y'‖ ^ 2 ≤ ε := by
        have := pow_le_pow_left₀ (norm_nonneg _) h5.le 2
        rwa [Real.sq_sqrt hε.le] at this
      have h7 : 0 ≤ 4 * C ^ 2 / K ^ 2 * ∑ l, y l ^ 2 := mul_nonneg (by positivity) hs1
      have h8 : 0 ≤ 4 * C ^ 2 / ρ' ^ 2 * ∑ l, (y l - y' l) ^ 2 := mul_nonneg (by positivity) hs2
      linarith
    · have h3 := hlarge (y - y') ρ' hρ'0 h2
      simp only [Pi.sub_apply] at h3
      have h7 : 0 ≤ 4 * C ^ 2 / K ^ 2 * ∑ l, y l ^ 2 := mul_nonneg (by positivity) hs1
      linarith
  · have h3 := hlarge y K hK0 h1
    have h8 : 0 ≤ 4 * C ^ 2 / ρ' ^ 2 * ∑ l, (y l - y' l) ^ 2 := mul_nonneg (by positivity) hs2
    linarith

theorem aeval_apply {X : Type} [TopologicalSpace X] (c : Fin d → C(X, ℝ)) (p : MvPolynomial (Fin d) ℝ) (x : X) :
    (MvPolynomial.aeval c p : C(X, ℝ)) x = MvPolynomial.eval (fun l => c l x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

/-- A real continuous function is close to a polynomial of the cut off arguments. -/
theorem real_poly {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ y : Fin d → ℝ, |F (fun l => clip K (y l)) - MvPolynomial.eval (fun l => clip K (y l)) p| ≤ η := by
  let X := Fin d → Set.Icc (-K) K
  let c : Fin d → C(X, ℝ) := fun l => ⟨fun x => (x l : ℝ), by fun_prop⟩
  let A : Subalgebra ℝ C(X, ℝ) := (MvPolynomial.aeval c).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hxy
    refine ⟨c l, ⟨c l, ⟨MvPolynomial.X l, by simp⟩, rfl⟩, fun h => hl (Subtype.ext h)⟩
  let f : C(X, ℝ) := ⟨fun x => F fun l => (x l : ℝ), by fun_prop⟩
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep f η hη
  refine ⟨p, fun y => ?_⟩
  have hy : ∀ l, clip K (y l) ∈ Set.Icc (-K) K := fun l => abs_le.1 (clip_abs hK (y l))
  have h1 := (ContinuousMap.norm_coe_le_norm _ (fun l => ⟨clip K (y l), hy l⟩ : X)).trans hp.le
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
  have h2 : (MvPolynomial.aeval c p : C(X, ℝ)) (fun l => ⟨clip K (y l), hy l⟩ : X) = MvPolynomial.eval (fun l => clip K (y l)) p := aeval_apply c p _
  rw [← h2]
  exact h1

/-- A product of powers of the cut off arguments. -/
noncomputable def monom (K : ℝ) (m : Fin d →₀ ℕ) (y : Fin d → ℝ) : ℝ := ∏ l, clip K (y l) ^ m l

/-- **Stone-Weierstrass**: a bounded continuous function is close to a finite sum of products of functions of one variable, outside of a set of small probability. -/
theorem product_pointwise {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {ε : ℝ} (hε : 0 < ε) (M₀ : ℝ) :
    ∃ (J : Finset (Fin d →₀ ℕ)) (a : (Fin d →₀ ℕ) → ℂ) (K A : ℝ), 0 ≤ K ∧ 0 ≤ A ∧ A * M₀ ≤ ε ∧
      ∀ y, ‖F y - ∑ m ∈ J, a m * (monom K m y : ℂ)‖ ^ 2 ≤ ε + A * ∑ l, y l ^ 2 := by
  classical
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set η := min 1 (Real.sqrt ε / 2) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  set D := (2 * C + 2) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ D / K ^ 2 * M₀ ≤ ε := by
    refine ⟨1 + D * |M₀| / ε, by have : 0 ≤ D * |M₀| / ε := by positivity
                                 linarith, ?_⟩
    set u := D * |M₀| / ε with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 : D * |M₀| = u * ε := by rw [hu]; field_simp
    have h2 : D / (1 + u) ^ 2 * M₀ ≤ D / (1 + u) ^ 2 * |M₀| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, h1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hu0 hε.le, mul_nonneg (mul_nonneg hu0 hu0) hε.le]
  have hK0 : 0 < K := by linarith
  obtain ⟨p, hp⟩ := real_poly (Complex.continuous_re.comp hF) hK0.le hη0
  obtain ⟨q, hq⟩ := real_poly (Complex.continuous_im.comp hF) hK0.le hη0
  refine ⟨p.support ∪ q.support, fun m => (p.coeff m : ℂ) + q.coeff m * Complex.I, K, D / K ^ 2, hK0.le, by positivity, hK, fun y => ?_⟩
  set z : Fin d → ℝ := fun l => clip K (y l) with hz
  have e : ∀ r : MvPolynomial (Fin d) ℝ, ∀ J : Finset (Fin d →₀ ℕ), r.support ⊆ J → MvPolynomial.eval z r = ∑ m ∈ J, r.coeff m * monom K m y := by
    intro r J hJ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset hJ fun m _ hm => ?_
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]
  have e1 : ∑ m ∈ p.support ∪ q.support, ((p.coeff m : ℂ) + q.coeff m * Complex.I) * (monom K m y : ℂ) =
      ((MvPolynomial.eval z p : ℝ) : ℂ) + (MvPolynomial.eval z q : ℝ) * Complex.I := by
    rw [e p _ Finset.subset_union_left, e q _ Finset.subset_union_right]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e1]
  set P := ((MvPolynomial.eval z p : ℝ) : ℂ) + (MvPolynomial.eval z q : ℝ) * Complex.I with hP
  have h1 : ‖F z - P‖ ≤ 2 * η := by
    have : F z - P = (((F z).re - MvPolynomial.eval z p : ℝ) : ℂ) + (((F z).im - MvPolynomial.eval z q : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (F z)]
      rw [hP]; push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, two_mul]
    exact add_le_add (hp y) (hq y)
  have hs1 : 0 ≤ ∑ l, y l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  by_cases hy : ∀ l, |y l| ≤ K
  · have h2 : z = y := funext fun l => clip_eq (hy l)
    rw [h2] at h1
    have h3 : (2 * η) ^ 2 ≤ ε := by
      have a1 : 2 * η ≤ Real.sqrt ε := by have := min_le_right 1 (Real.sqrt ε / 2); linarith
      have := pow_le_pow_left₀ (by positivity) a1 2
      rwa [Real.sq_sqrt hε.le] at this
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h5 : 0 ≤ D / K ^ 2 * ∑ l, y l ^ 2 := mul_nonneg (by positivity) hs1
    linarith
  · push Not at hy
    obtain ⟨l, hl⟩ := hy
    have h2 : ‖F y - P‖ ≤ 2 * C + 2 := by
      have a1 := norm_sub_le (F y) (F z)
      have a2 := norm_add_le (F y - F z) (F z - P)
      rw [sub_add_sub_cancel] at a2
      have a3 := min_le_left 1 (Real.sqrt ε / 2)
      linarith [hC y, hC z]
    have h3 : ‖F y - P‖ ^ 2 ≤ D := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : K ^ 2 ≤ ∑ l, y l ^ 2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun l => y l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l))
      rw [← sq_abs (y l)]
      exact pow_le_pow_left₀ hK0.le hl.le 2
    have h5 : D ≤ D / K ^ 2 * ∑ l, y l ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h4 hD0.le
    linarith

theorem continuous_clip (K : ℝ) : Continuous (clip K) := continuous_const.max (continuous_const.min continuous_id)

end analysis

end IsingCompleteness.Emb
