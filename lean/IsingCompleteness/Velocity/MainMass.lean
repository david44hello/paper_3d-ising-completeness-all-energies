-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainMomentum
public import IsingCompleteness.Velocity.MainFock

/-!
# The mass distribution of scattering states (Corollary 5.24)

1. The norm of a smeared family of vectors depends on the scalar products only. So the spectral measure of `W (a*(x₁) ⋯ a*(x_n) Ω)` is bounded, on smooth functions, by the ones of the product vectors of the tensor power, and these are images of product measures.
2. For `n ≥ 2` particles with fixed masses the mass avoids every null set.
3. So the spectral projection of a null set of masses maps the range of a scattering map into the closed span of the eigenvectors of the mass.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace SchwartzMap Manifold ContDiff
open MeasureTheory Filter HR

/-! ### Smeared families -/

section gram
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

lemma integrable_family {G : Vec3 → ℂ} (hG : RD G) {w : Vec3 → X} (hw : Continuous w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) : Integrable fun x => G x • w x :=
  hG.integrable_smul hw C 0 fun x => by simpa using hC x

/-- Families with the same scalar products have smeared vectors of the same norm. -/
lemma norm_smear_congr {G : Vec3 → ℂ} {w : Vec3 → X} {w' : Vec3 → Y} (h1 : Integrable fun x => G x • w x) (h2 : Integrable fun x => G x • w' x) (h : ∀ x y, ⟪w x, w y⟫_ℂ = ⟪w' x, w' y⟫_ℂ) :
    ‖∫ x, G x • w x‖ = ‖∫ x, G x • w' x‖ := by
  have e : ⟪∫ x, G x • w x, ∫ x, G x • w x⟫_ℂ = ⟪∫ x, G x • w' x, ∫ x, G x • w' x⟫_ℂ := by
    rw [inner_integral_integral h1 h1, inner_integral_integral h2 h2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [inner_smul_left, inner_smul_right, h]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖∫ x, G x • w x‖ ^ 2 = ‖∫ x, G x • w' x‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e'

/-- The norm of a smeared family whose scalar products are the Fourier transform of a measure. -/
lemma norm_sq_family {τ : Measure Vec3} [IsFiniteMeasure τ] {w : Vec3 → X} (hw : Continuous w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) (h : ∀ x y, ⟪w x, w y⟫_ℂ = ∫ k, ph (mink k (y - x)) ∂τ) {G : Vec3 → ℂ} (hG : RD G) :
    ‖∫ x, G x • w x‖ ^ 2 = ∫ k, ‖∫ x, G x * ph (mink k x)‖ ^ 2 ∂τ := by
  have hint := integrable_family hG hw hC
  have hK : Integrable (Function.uncurry fun (k : Vec3) (z : Vec3 × Vec3) => (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1))) (τ.prod ((volume : Measure Vec3).prod volume)) := by
    have h1 : Integrable (fun p : Vec3 × (Vec3 × Vec3) => (1 : ℂ) * (star (G p.2.1) * G p.2.2)) (τ.prod ((volume : Measure Vec3).prod volume)) :=
      (integrable_const (1 : ℂ)).mul_prod (hG.star.integrable.mul_prod hG.integrable)
    refine h1.mono (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => ?_)
    · have h2 : Continuous fun p : Vec3 × (Vec3 × Vec3) => ph (mink p.1 (p.2.2 - p.2.1)) :=
        continuous_ph.comp (continuous_mink.comp (by fun_prop : Continuous fun p : Vec3 × (Vec3 × Vec3) => ((p.1, p.2.2 - p.2.1) : Vec3 × Vec3)))
      exact ((hG.1.star.comp (continuous_fst.comp continuous_snd)).mul (hG.1.comp (continuous_snd.comp continuous_snd))).mul h2
    · simp only [Function.uncurry, norm_mul, norm_ph, mul_one, one_mul, le_refl]
  have hL : ⟪∫ x, G x • w x, ∫ x, G x • w x⟫_ℂ = ∫ z : Vec3 × Vec3, ∫ k, (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1)) ∂τ ∂((volume : Measure Vec3).prod volume) := by
    rw [inner_integral_integral hint hint]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ⟪G z.1 • w z.1, G z.2 • w z.2⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, h, ← mul_assoc]
    exact (integral_const_mul _ _).symm
  have hR : ∀ k, (((‖∫ x, G x * ph (mink k x)‖ ^ 2 : ℝ)) : ℂ) = ∫ z : Vec3 × Vec3, (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1)) ∂((volume : Measure Vec3).prod volume) := by
    intro k
    have h1 : ∀ z : Vec3 × Vec3, (star (G z.1) * G z.2) * ph (mink k (z.2 - z.1)) = (starRingEnd ℂ) (G z.1 * ph (mink k z.1)) * (G z.2 * ph (mink k z.2)) := by
      intro z
      rw [mink_sub_right, ph_add, map_mul, ← star_ph]
      simp only [Complex.star_def]
      ring
    simp only [h1]
    rw [integral_prod_mul (fun x => (starRingEnd ℂ) (G x * ph (mink k x))) (fun x => G x * ph (mink k x)), integral_conj, Complex.conj_mul']
    push_cast; rfl
  have hfinal : ((‖∫ x, G x • w x‖ ^ 2 : ℝ) : ℂ) = ((∫ k, ‖∫ x, G x * ph (mink k x)‖ ^ 2 ∂τ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [hR]
    rw [integral_integral_swap hK, ← hL, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact Complex.ofReal_injective hfinal

end gram

/-! ### Smooth cutoffs with values in the unit interval -/

lemma exists_cutoff_le {Q O : Set Vec3} (hQ : IsCompact Q) (hO : IsOpen O) (hQO : Q ⊆ O) :
    ∃ χ : Vec3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ k, ‖χ k‖ ≤ 1) ∧ (∀ k ∉ O, χ k = 0) ∧ ∀ k ∈ Q, χ k = 1 := by
  obtain ⟨K, hK, hQK, hKO⟩ := exists_compact_between hQ hO hQO
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, Vec3)) (M := Vec3) (n := (⊤ : ℕ∞)) (s := (interior K)ᶜ) (t := Q) isOpen_interior.isClosed_compl hQ.isClosed
    (Set.disjoint_left.2 fun k hk hk' => hk (hQK hk'))
  have hs : tsupport (fun k => ((f k : ℝ) : ℂ)) ⊆ K := by
    refine closure_minimal (fun k hk => ?_) hK.isClosed
    by_contra h
    refine hk ?_
    have h1 : f k = 0 := hf0 fun h2 => h (interior_subset h2)
    simp [h1]
  refine ⟨fun k => ((f k : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp f.contMDiff.contDiff, IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hs, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (hf k).1]; exact (hf k).2
  · have h1 : f k = 0 := hf0 fun h2 => hk (hKO (interior_subset h2))
    simp [h1]
  · have h1 : f k = 1 := hf1 hk
    simp [h1]

/-- **Domination.** If a spectral measure is bounded on smooth functions by finitely many finite measures, it vanishes on their common null sets. -/
lemma null_of_domination {ι : Type} [Fintype ι] {ρ : Measure Vec3} [IsFiniteMeasure ρ] {τ : ι → Measure Vec3} [∀ i, IsFiniteMeasure (τ i)]
    (h : ∀ χ : Vec3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂ρ) ≤ ∑ i, Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂(τ i))) {A : Set Vec3} (hA : MeasurableSet A) (h0 : ∀ i, τ i A = 0) : ρ A = 0 := by
  have key : ∀ K ⊆ A, IsCompact K → ρ K = 0 := by
    intro K hKA hK
    have h1 : ∀ δ : ℝ, 0 < δ → Real.sqrt (ρ.real K) ≤ Fintype.card ι * Real.sqrt δ := by
      intro δ hδ
      have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
      choose O hKO hO hOδ using fun i => K.exists_isOpen_lt_add (μ := τ i) (measure_ne_top _ _) hδ'
      obtain ⟨χ, hχs, hχc, hχ1, hχ0, hχK⟩ := exists_cutoff_le hK (isOpen_iInter_of_finite hO) (Set.subset_iInter hKO)
      have hcont : Continuous fun k => ‖χ k‖ ^ 2 := (hχs.continuous.norm).pow 2
      have hbd : ∀ k, ‖‖χ k‖ ^ 2‖ ≤ 1 := fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) (hχ1 k)
      have hint : ∀ σ : Measure Vec3, IsFiniteMeasure σ → Integrable (fun k => ‖χ k‖ ^ 2) σ := fun σ _ => Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbd)
      have a1 : ρ.real K ≤ ∫ k, ‖χ k‖ ^ 2 ∂ρ := by
        have b1 : ∫ k, K.indicator (fun _ => (1 : ℝ)) k ∂ρ = ρ.real K := by rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_one]
        rw [← b1]
        refine integral_mono ((integrable_const _).indicator hK.measurableSet) (hint ρ inferInstance) fun k => ?_
        by_cases hk : k ∈ K
        · simp only [Set.indicator_of_mem hk]; rw [hχK k hk]; simp
        · simp only [Set.indicator_of_notMem hk]; positivity
      have a2 : ∀ i, ∫ k, ‖χ k‖ ^ 2 ∂(τ i) ≤ δ := fun i => by
        have b1 : ∫ k, (O i).indicator (fun _ => (1 : ℝ)) k ∂(τ i) = (τ i).real (O i) := by rw [integral_indicator_const _ (hO i).measurableSet, smul_eq_mul, mul_one]
        have b2 : ∫ k, ‖χ k‖ ^ 2 ∂(τ i) ≤ (τ i).real (O i) := by
          rw [← b1]
          refine integral_mono (hint (τ i) inferInstance) ((integrable_const _).indicator (hO i).measurableSet) fun k => ?_
          by_cases hk : k ∈ O i
          · simp only [Set.indicator_of_mem hk]; exact pow_le_one₀ (norm_nonneg _) (hχ1 k)
          · simp only [Set.indicator_of_notMem hk]
            rw [hχ0 k fun h => hk (Set.mem_iInter.1 h i)]; simp
        refine b2.trans ?_
        have b3 : τ i (O i) ≤ ENNReal.ofReal δ := by
          have := (hOδ i).le
          rwa [measure_mono_null hKA (h0 i), zero_add] at this
        exact ENNReal.toReal_le_of_le_ofReal hδ.le b3
      refine (Real.sqrt_le_sqrt a1).trans ((h χ hχs hχc).trans ?_)
      refine (Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt (a2 i)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : Real.sqrt (ρ.real K) ≤ 0 := by
      have h3 : Tendsto (fun δ : ℝ => (Fintype.card ι : ℝ) * Real.sqrt δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Fintype.card ι : ℝ) * Real.sqrt 0)) :=
        ((continuous_const.mul Real.continuous_sqrt).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.sqrt_zero, mul_zero] at h3
      exact ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun δ hδ => h1 δ hδ)
    have h3 : ρ.real K = 0 := le_antisymm (Real.sqrt_eq_zero'.1 (le_antisymm h2 (Real.sqrt_nonneg _))) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h3
  rw [hA.measure_eq_iSup_isCompact]
  exact le_antisymm (iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => (key K hKA hK).le) zero_le

/-! ### Product vectors -/

section theory
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The image of the product of the spectral measures under the sum. -/
noncomputable def sumSpec {n : ℕ} (y : Fin n → T.H) : Measure Vec3 := (Measure.pi fun i => T.spec (y i)).map fun k => ∑ i, k i

instance {n : ℕ} (y : Fin n → T.H) : IsFiniteMeasure (sumSpec y) := by unfold sumSpec; infer_instance

lemma mink_sum {n : ℕ} (k : Fin n → Vec3) (a : Vec3) : mink (∑ i, k i) a = ∑ i, mink (k i) a := by
  simp only [mink, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma ph_sum {n : ℕ} (r : Fin n → ℝ) : ph (∑ i, r i) = ∏ i, ph (r i) := by
  unfold ph
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

lemma inner_tp_orbit {n : ℕ} (y : Fin n → T.H) (a b : Vec3) :
    ⟪(HT.tp fun i => T.U a (y i) : HT fun _ : Fin n => T.H), HT.tp fun i => T.U b (y i)⟫_ℂ = ∫ k, ph (mink k (b - a)) ∂(sumSpec y) := by
  have hc : Continuous fun k : Vec3 => ph (mink k (b - a)) := continuous_ph.comp (continuous_mink.comp (continuous_id.prodMk continuous_const))
  have hs : Measurable fun k : Fin n → Vec3 => ∑ i, k i := by fun_prop
  rw [HT.inner_tp, sumSpec, integral_map hs.aemeasurable hc.aestronglyMeasurable]
  simp only [inner_orbit]
  rw [← integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (k : Vec3) => ph (mink k (b - a)))]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [mink_sum, ph_sum]

lemma continuous_tp_orbit {n : ℕ} (y : Fin n → T.H) : Continuous fun a : Vec3 => (HT.tp fun i => T.U a (y i) : HT fun _ : Fin n => T.H) :=
  HT.continuous_tp.comp (continuous_pi fun i => T.U_cont (y i))

lemma norm_tp_orbit {n : ℕ} (y : Fin n → T.H) (a : Vec3) : ‖(HT.tp fun i => T.U a (y i) : HT fun _ : Fin n => T.H)‖ ≤ ∏ i, ‖y i‖ := by
  rw [HT.norm_tp]; simp only [T.U_norm, le_refl]

variable {F : BosonFock T.particles} {l : Filter ℝ} {W : F.space →ₗᵢ[ℂ] T.H}

/-- Particle states are invariant under translations. -/
lemma U_particles (a : Vec3) {x : T.H} (hx : x ∈ T.particles) : T.U a x ∈ T.particles := by
  have h1 : T.particles ≤ T.particles.comap (T.U a).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) ((Submodule.isClosed_topologicalClosure _).preimage (T.U a).continuous)
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_))
    change T.U a u ∈ T.massSpace {μ}
    rw [mem_massSpace T (measurableSet_singleton μ), E_U T (measurable_shell μ), (mem_massSpace T (measurableSet_singleton μ) u).1 hu]
  exact h1 hx

/-- The spectral measure of a scattering state is bounded on smooth functions by product measures. -/
lemma scatter_domination (hW : ScalingLimit.IsScattering F l W) {n : ℕ} (x : Fin n → T.particles) (χ : Vec3 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂(T.spec (W (F.prod n x)))) ≤ ∑ π : Equiv.Perm (Fin n), Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂(sumSpec fun i => ((x (π i) : T.particles) : T.H))) := by
  obtain ⟨G, c, hc0, -, hG⟩ := exists_packet χ hχ hc
  have hGr : RD G := RD.of_schwartz G
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hsq : ∀ τ : Measure Vec3, Real.sqrt (∫ k, ‖∫ x, G x * ph (mink k x)‖ ^ 2 ∂τ) = ‖c‖ * Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂τ) := fun τ => by
    simp only [hG, norm_mul, mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcn.le]
  -- the translated families
  let z : Vec3 → Fin n → T.particles := fun a i => ⟨T.U a (x i), U_particles a (x i).2⟩
  have hUW : ∀ a, T.U a (W (F.prod n x)) = W (F.prod n (z a)) := fun a => hW.translation a n x (z a) fun i => rfl
  have hgram : ∀ a b, ⟪T.U a (W (F.prod n x)), T.U b (W (F.prod n x))⟫_ℂ = ⟪symL T.H n fun i => T.U a (x i), symL T.H n fun i => T.U b (x i)⟫_ℂ := fun a b => by
    rw [hUW, hUW, W.inner_map_map, F.inner_prod, inner_symL]
    rfl
  have hsymc : Continuous fun a : Vec3 => symL T.H n fun i => T.U a (x i) := by
    simp only [symL_apply]
    have h1 : Continuous fun a : Vec3 => ∑ π : Equiv.Perm (Fin n), (HT.tp fun i => T.U a (x (π i)) : HT fun _ : Fin n => T.H) :=
      continuous_finsetSum _ fun π _ => continuous_tp_orbit fun i => ((x (π i) : T.particles) : T.H)
    exact h1.const_smul (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ)
  have hsymb : ∀ a : Vec3, ‖symL T.H n fun i => T.U a (x i)‖ ≤ ‖symL T.H n fun i => ((x i : T.particles) : T.H)‖ := fun a => by
    have h1 : ‖symL T.H n fun i => T.U a (x i)‖ ^ 2 = ‖symL T.H n fun i => ((x i : T.particles) : T.H)‖ ^ 2 := by
      have h2 : ⟪symL T.H n fun i => T.U a (x i), symL T.H n fun i => T.U a (x i)⟫_ℂ = ⟪symL T.H n fun i => ((x i : T.particles) : T.H), symL T.H n fun i => ((x i : T.particles) : T.H)⟫_ℂ := by
        rw [inner_symL, inner_symL]; simp only [U_inner]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
      exact_mod_cast h2
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1).le
  have e1 := norm_smear_congr (integrable_orbit T hGr (W (F.prod n x))) (integrable_family hGr hsymc hsymb) hgram
  have e2 : ‖∫ a, G a • T.U a (W (F.prod n x))‖ = ‖c‖ * Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂(T.spec (W (F.prod n x)))) := by
    rw [← hsq, ← norm_sq_smear T hGr, Real.sqrt_sq (norm_nonneg _)]
  have hπi : ∀ π : Equiv.Perm (Fin n), Integrable fun a => G a • (HT.tp fun i => T.U a (x (π i)) : HT fun _ : Fin n => T.H) := fun π =>
    integrable_family hGr (continuous_tp_orbit fun i => ((x (π i) : T.particles) : T.H)) (norm_tp_orbit fun i => ((x (π i) : T.particles) : T.H))
  have e3 : ∀ π : Equiv.Perm (Fin n), ‖∫ a, G a • (HT.tp fun i => T.U a (x (π i)) : HT fun _ : Fin n => T.H)‖ = ‖c‖ * Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂(sumSpec fun i => ((x (π i) : T.particles) : T.H))) := fun π => by
    rw [← hsq, ← norm_sq_family (continuous_tp_orbit fun i => ((x (π i) : T.particles) : T.H)) (norm_tp_orbit fun i => ((x (π i) : T.particles) : T.H)) (inner_tp_orbit fun i => ((x (π i) : T.particles) : T.H)) hGr,
      Real.sqrt_sq (norm_nonneg _)]
  have e4 : ∫ a, G a • symL T.H n (fun i => T.U a (x i)) = (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin n), ∫ a, G a • (HT.tp fun i => T.U a (x (π i)) : HT fun _ : Fin n => T.H) := by
    rw [← integral_finset_sum _ fun π _ => hπi π, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [symL_apply]
    rw [smul_comm, Finset.smul_sum]
  have hfac : (Real.sqrt n.factorial)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast n.factorial_pos))
  have e5 : ‖∫ a, G a • symL T.H n (fun i => T.U a (x i))‖ ≤ ∑ π : Equiv.Perm (Fin n), ‖c‖ * Real.sqrt (∫ k, ‖χ k‖ ^ 2 ∂(sumSpec fun i => ((x (π i) : T.particles) : T.H))) := by
    rw [e4, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun π _ => e3 π
  rw [← e1, e2, ← Finset.mul_sum] at e5
  exact le_of_mul_le_mul_left e5 hcn

/-- **Two or more particles with fixed masses:** the mass avoids null sets. -/
lemma scatter_null_shells (hW : ScalingLimit.IsScattering F l W) {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (x : Fin n → T.particles) (hx : ∀ i, ((x i : T.particles) : T.H) ∈ T.massSpace {μ i})
    {N : Set ℝ} (hNm : MeasurableSet N) (hN : (volume : Measure ℝ) N = 0) : T.E {k | mass k ∈ N} (W (F.prod n x)) = 0 := by
  have hA : MeasurableSet {k | mass k ∈ N} := continuous_mass.measurable hNm
  refine E_eq_zero T hA (null_of_domination (fun χ hχ hc => scatter_domination hW x χ hχ hc) hA fun π => ?_)
  rw [sumSpec, Measure.map_apply (by fun_prop) hA]
  exact product_mass_null T hn (fun i => hμ (π i)) (fun i => (mem_massSpace T (measurableSet_singleton _) _).1 (hx (π i))) hNm hN

/-- The product is bounded, so it is continuous in every factor. -/
lemma norm_prod_le (F : BosonFock T.particles) (n : ℕ) (x : Fin n → T.particles) : ‖F.prod n x‖ ≤ n.factorial * ∏ i, ‖x i‖ := by
  have h1 : ‖F.prod n x‖ ^ 2 ≤ n.factorial * (∏ i, ‖x i‖) ^ 2 := by
    have h2 : ((‖F.prod n x‖ ^ 2 : ℝ) : ℂ) = ∑ π : Equiv.Perm (Fin n), ∏ i, ⟪x i, x (π i)⟫_ℂ := by
      rw [← F.inner_prod, inner_self_eq_norm_sq_to_K]; norm_cast
    have h3 := congrArg norm h2
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h3
    rw [h3]
    refine (norm_sum_le _ _).trans ?_
    have h4 : ∀ π : Equiv.Perm (Fin n), ‖∏ i, ⟪x i, x (π i)⟫_ℂ‖ ≤ (∏ i, ‖x i‖) ^ 2 := fun π => by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => norm_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib, Equiv.prod_comp π fun i => ‖x i‖, sq]
    refine (Finset.sum_le_sum fun π _ => h4 π).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have hp : 0 ≤ ∏ i, ‖x i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith

/-- **Two or more particles:** the mass avoids null sets. -/
lemma scatter_null (hW : ScalingLimit.IsScattering F l W) {n : ℕ} (hn : 2 ≤ n) (x : Fin n → T.particles) {N : Set ℝ} (hNm : MeasurableSet N) (hN : (volume : Measure ℝ) N = 0) :
    T.E {k | mass k ∈ N} (W (F.prod n x)) = 0 := by
  classical
  let Φ : MultilinearMap ℂ (fun _ : Fin n => T.particles) T.H := ((T.E {k | mass k ∈ N}).toLinearMap ∘ₗ W.toLinearMap).compMultilinearMap (F.prod n)
  -- replace the factors one by one
  have key : ∀ s : Finset (Fin n), ∀ x : Fin n → T.particles, (∀ i ∉ s, ∃ μ : ℝ, 0 < μ ∧ ((x i : T.particles) : T.H) ∈ T.massSpace {μ}) → Φ x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose μ hμ hxμ using fun i => hx i (Finset.notMem_empty i)
      exact scatter_null_shells hW hn hμ x hxμ hNm hN
    | insert i s hi ih =>
      intro x hx
      let L : T.particles →ₗ[ℂ] T.H := Φ.toLinearMap x i
      have hLc : Continuous L := by
        refine AddMonoidHomClass.continuous_of_bound L (‖T.E {k | mass k ∈ N}‖ * (n.factorial * ∏ j ∈ Finset.univ.erase i, ‖x j‖)) fun z => ?_
        change ‖T.E {k | mass k ∈ N} (W (F.prod n (Function.update x i z)))‖ ≤ _
        refine ((T.E {k | mass k ∈ N}).le_opNorm _).trans ?_
        rw [W.norm_map, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_prod_le F n _).trans (le_of_eq ?_)) (norm_nonneg _)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
        congr 1
        rw [mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      -- the vectors for which the claim holds are a closed subspace that contains all shells
      have h1 : T.particles ≤ (LinearMap.ker L).map T.particles.subtype := by
        have hcl : IsClosed (((LinearMap.ker L).map T.particles.subtype : Submodule ℂ T.H) : Set T.H) := by
          have h2 : IsClosed ((LinearMap.ker L : Submodule ℂ T.particles) : Set T.particles) := isClosed_singleton.preimage hLc
          have h3 : IsClosedMap (Subtype.val : T.particles → T.H) := (Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap
          exact h3 _ h2
        refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) hcl
        have hup : u ∈ T.particles := Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hu))
        refine ⟨⟨u, hup⟩, ?_, rfl⟩
        change Φ (Function.update x i ⟨u, hup⟩) = 0
        refine ih _ fun j hj => ?_
        by_cases hji : j = i
        · subst hji
          exact ⟨μ, hμ, by rw [Function.update_self]; exact hu⟩
        · rw [Function.update_of_ne hji]
          exact hx j fun h => (Finset.mem_insert.1 h).elim hji hj
      obtain ⟨z, hz, hzx⟩ := h1 (x i).2
      have hzx' : z = x i := Subtype.ext hzx
      have h2 : Φ (Function.update x i (x i)) = 0 := by rw [← hzx']; exact hz
      rwa [Function.update_eq_self] at h2
  exact key Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

/-- **Corollary 5.24: no singular continuous mass spectrum.** If a scattering map is onto, the mass has an absolutely continuous distribution in every vector that is orthogonal to all eigenvectors of the mass. -/
theorem mass_ac (hW : ScalingLimit.IsScattering F l W) (hs : Function.Surjective W) (ψ : T.H) (hψ : ∀ μ, ∀ φ ∈ T.massSpace {μ}, ⟪φ, ψ⟫_ℂ = 0) : (T.spec ψ).map mass ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hNm hN => ?_
  have hA : MeasurableSet {k | mass k ∈ N} := continuous_mass.measurable hNm
  rw [Measure.map_apply continuous_mass.measurable hNm]
  -- the closed span of all eigenvectors
  let Q : Submodule ℂ T.H := (⨆ μ : ℝ, T.massSpace {μ}).topologicalClosure
  have hQcl : IsClosed (Q : Set T.H) := Submodule.isClosed_topologicalClosure _
  have hshell : ∀ μ : ℝ, ∀ u ∈ T.massSpace {μ}, T.E {k | mass k ∈ N} u ∈ Q := fun μ u hu => by
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ ?_)
    rw [mem_massSpace T (measurableSet_singleton μ), E_comm T (measurable_shell μ) hA, (mem_massSpace T (measurableSet_singleton μ) u).1 hu]
  have hpart : ∀ u ∈ T.particles, T.E {k | mass k ∈ N} u ∈ Q := by
    have h1 : T.particles ≤ Q.comap (T.E {k | mass k ∈ N}).toLinearMap :=
      Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ _ u hu => hshell μ u hu) (hQcl.preimage (T.E {k | mass k ∈ N}).continuous)
    exact fun u hu => h1 hu
  have hvac : T.vac ∈ T.massSpace {(0 : ℝ)} := by
    rw [mem_massSpace T (measurableSet_singleton 0)]
    refine E_fix T (measurable_shell 0) ?_
    have h1 : T.spec T.vac = Measure.dirac 0 := measure_ext_mink fun a => by
      rw [← spec_ph, U_vac, vac_inner, integral_dirac]
      simp [mink, ph]
    rw [h1, Measure.dirac_apply' _ (measurable_shell 0).compl]
    have h2 : (0 : Vec3) ∈ {k | mass k ∈ ({(0 : ℝ)} : Set ℝ)} := mass_zero
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 h2) _
  have hall : ∀ f : F.space, T.E {k | mass k ∈ N} (W f) ∈ Q := by
    have h1 : (⊤ : Submodule ℂ F.space) ≤ Q.comap ((T.E {k | mass k ∈ N}).toLinearMap ∘ₗ W.toLinearMap) := by
      rw [← F.dense]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (hQcl.preimage ((T.E {k | mass k ∈ N}).continuous.comp W.continuous))
      rintro _ ⟨n, x, rfl⟩
      change T.E {k | mass k ∈ N} (W (F.prod n x)) ∈ Q
      match n, x with
      | 0, x => rw [hW.vacuum]; exact hshell 0 _ hvac
      | 1, x => rw [hW.one]; exact hpart _ (x 0).2
      | n + 2, x => rw [scatter_null hW (by omega) x hNm hN]; exact Q.zero_mem
    exact fun f => h1 (Submodule.mem_top (x := f))
  obtain ⟨f, rfl⟩ := hs ψ
  refine spec_eq_zero T hA ?_
  have h2 : Q ≤ (ℂ ∙ W f)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun μ u hu => ?_) (Submodule.isClosed_orthogonal _)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (hψ μ u hu)
  have h3 : ⟪T.E {k | mass k ∈ N} (W f), W f⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h2 (hall f))
  have h4 : ⟪T.E {k | mass k ∈ N} (W f), T.E {k | mass k ∈ N} (W f)⟫_ℂ = 0 := by
    rw [inner_E_E T hA, ← T.E_symm _ hA, h3]
  exact inner_self_eq_zero.1 h4

end theory

end IsingCompleteness.VelMain
