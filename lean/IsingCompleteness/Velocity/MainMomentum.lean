-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.HaagRuelle.Density
public import IsingCompleteness.Proofs.MassAC

/-!
# The momentum of a particle has an absolutely continuous distribution

1. The mean over all boosts of the momentum of a point on a mass shell is absolutely continuous, and the boosts are strongly continuous. So a vector of one mass shell gives the measure zero to the momenta in a null set of the plane.
2. So the mass of `n ≥ 2` independent particles is absolutely continuous, by `mass_absolutelyContinuous`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter HR

/-! ### Null sets on the line -/

/-- A function with a positive derivative pulls null sets back to null sets. -/
lemma preimage_null {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t, 0 < f' t) {N : Set ℝ} (hN : (volume : Measure ℝ) N = 0) : (volume : Measure ℝ) (f ⁻¹' N) = 0 := by
  obtain ⟨N', hNN, hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null (Set.preimage_mono hNN) ?_
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hinj : Function.Injective f := (strictMono_of_deriv_pos fun t => by rw [(hf t).deriv]; exact hpos t).injective
  have hS : MeasurableSet (f ⁻¹' N') := hcont.measurable hN'm
  have hf'm : Measurable f' := by
    have h : f' = deriv f := funext fun t => (hf t).deriv.symm
    rw [h]; exact measurable_deriv f
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hS (fun t _ => (hf t).hasDerivWithinAt) hinj.injOn (fun _ => 1)
  rw [setLIntegral_measure_zero _ _ (measure_mono_null (Set.image_preimage_subset f N') hN'0)] at h1
  simp only [mul_one] at h1
  have h2 := (lintegral_eq_zero_iff (by fun_prop : Measurable fun t => ENNReal.ofReal |f' t|)).1 h1.symm
  have h3 := (ae_restrict_iff' hS).1 h2
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h3] with t ht hmem
  have h4 : ENNReal.ofReal |f' t| = 0 := ht hmem
  exact absurd (ENNReal.ofReal_eq_zero.1 h4) (not_le.2 (abs_pos.2 (hpos t).ne'))

/-! ### Boosts of a point -/

lemma hyp_pos {a b : ℝ} (h : |a| < b) (s : ℝ) : 0 < Real.sinh s * a + Real.cosh s * b := by
  have h1 := (abs_lt.1 h).1
  have h2 := (abs_lt.1 h).2
  have e : Real.sinh s * a + Real.cosh s * b = (Real.exp s * (b + a) + Real.exp (-s) * (b - a)) / 2 := by
    rw [Real.sinh_eq, Real.cosh_eq]; ring
  rw [e]
  have h3 := Real.exp_pos s
  have h4 := Real.exp_pos (-s)
  have h5 : 0 < b + a := by linarith
  have h6 : 0 < b - a := by linarith
  positivity

lemma hyp_deriv (a b s : ℝ) : HasDerivAt (fun s => Real.cosh s * a + Real.sinh s * b) (Real.sinh s * a + Real.cosh s * b) s :=
  ((Real.hasDerivAt_cosh s).mul_const a).add ((Real.hasDerivAt_sinh s).mul_const b)

/-- The momentum of the point `k` after the boosts with the rapidities `s` in the second and `r` in the first direction. -/
noncomputable def bp (k : Vec3) (η : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh η.2 * k.1 + Real.sinh η.2 * (Real.sinh η.1 * k.2.1 + Real.cosh η.1 * k.2.2), Real.cosh η.1 * k.2.1 + Real.sinh η.1 * k.2.2)

lemma bp_eq (k : Vec3) (η : ℝ × ℝ) : ((boostMap 0 η.2 (boostMap 1 η.1 k)).1, (boostMap 0 η.2 (boostMap 1 η.1 k)).2.1) = bp k η := by
  simp [boostMap, bp]

lemma continuous_bp : Continuous fun z : Vec3 × (ℝ × ℝ) => bp z.1 z.2 := by unfold bp; fun_prop

/-- For a point with a positive mass almost all boosts avoid a null set of momenta. -/
lemma bp_null {k : Vec3} (hE : 0 < k.2.2) (hk : k.1 ^ 2 + k.2.1 ^ 2 < k.2.2 ^ 2) {N : Set (ℝ × ℝ)} (hNm : MeasurableSet N) (hN : (volume : Measure (ℝ × ℝ)) N = 0) :
    (volume : Measure (ℝ × ℝ)) {η | bp k η ∈ N} = 0 := by
  have hm : MeasurableSet {η : ℝ × ℝ | bp k η ∈ N} := (continuous_bp.comp (continuous_const.prodMk continuous_id)).measurable hNm
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  have h2E : |k.2.1| < k.2.2 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg k.1]) hE.le
  -- the sections of `N`
  have hNs : ∀ᵐ q : ℝ, (volume : Measure ℝ) {q₁ : ℝ | (q₁, q) ∈ N} = 0 := by
    have h1 : (volume : Measure ℝ).prod (volume : Measure ℝ) (Prod.swap ⁻¹' N) = 0 := by
      rw [Measure.measurePreserving_swap.measure_preimage hNm.nullMeasurableSet, ← Measure.volume_eq_prod, hN]
    exact Measure.measure_ae_null_of_prod_null h1
  have h2 := preimage_null (f := fun s => Real.cosh s * k.2.1 + Real.sinh s * k.2.2) (fun s => hyp_deriv _ _ s) (fun s => hyp_pos h2E s) hNs
  have h3 : ∀ᵐ s : ℝ, (volume : Measure ℝ) {q₁ : ℝ | (q₁, Real.cosh s * k.2.1 + Real.sinh s * k.2.2) ∈ N} = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with s hs
    exact not_not.1 hs
  filter_upwards [h3] with s hs
  have h4 : |k.1| < Real.sinh s * k.2.1 + Real.cosh s * k.2.2 := by
    refine abs_lt_of_sq_lt_sq ?_ (hyp_pos h2E s).le
    have h5 := Real.cosh_sq s
    have h6 : (Real.sinh s * k.2.1 + Real.cosh s * k.2.2) ^ 2 = (Real.cosh s * k.2.1 + Real.sinh s * k.2.2) ^ 2 + (k.2.2 ^ 2 - k.2.1 ^ 2) := by
      nlinarith
    nlinarith [sq_nonneg (Real.cosh s * k.2.1 + Real.sinh s * k.2.2)]
  exact preimage_null (f := fun r => Real.cosh r * k.1 + Real.sinh r * (Real.sinh s * k.2.1 + Real.cosh s * k.2.2)) (fun r => hyp_deriv _ _ r) (fun r => hyp_pos h4 r) hs

section theory
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma continuous_boosts (x : T.H) : Continuous fun η : ℝ × ℝ => T.boost 0 η.2 (T.boost 1 η.1 x) := by
  refine continuous_iff_continuousAt.2 fun η₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun η : ℝ × ℝ => ‖T.boost 1 η.1 x - T.boost 1 η₀.1 x‖ + ‖T.boost 0 η.2 (T.boost 1 η₀.1 x) - T.boost 0 η₀.2 (T.boost 1 η₀.1 x)‖) (nhds η₀) (nhds 0) := by
    have a1 : Continuous fun η : ℝ × ℝ => ‖T.boost 1 η.1 x - T.boost 1 η₀.1 x‖ + ‖T.boost 0 η.2 (T.boost 1 η₀.1 x) - T.boost 0 η₀.2 (T.boost 1 η₀.1 x)‖ :=
      ((((T.boost_cont 1 x).comp continuous_fst).sub continuous_const).norm).add ((((T.boost_cont 0 _).comp continuous_snd).sub continuous_const).norm)
    have a2 := a1.tendsto η₀
    simpa using a2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun η => ?_) h1
  have h2 : T.boost 0 η.2 (T.boost 1 η.1 x) - T.boost 0 η₀.2 (T.boost 1 η₀.1 x) =
      T.boost 0 η.2 (T.boost 1 η.1 x - T.boost 1 η₀.1 x) + (T.boost 0 η.2 (T.boost 1 η₀.1 x) - T.boost 0 η₀.2 (T.boost 1 η₀.1 x)) := by
    rw [map_sub]; abel
  rw [h2]
  exact (norm_add_le _ _).trans (by rw [T.boost_norm])

/-- **The momentum on one mass shell is absolutely continuous.** -/
theorem momentum_null {μ : ℝ} (hμ : 0 < μ) {x : T.H} (hx : T.E {k | mass k ∈ ({μ} : Set ℝ)} x = x) {N : Set (ℝ × ℝ)} (hNm : MeasurableSet N) (hN : (volume : Measure (ℝ × ℝ)) N = 0) :
    T.spec x {k | (k.1, k.2.1) ∈ N} = 0 := by
  have hpr : Measurable fun k : Vec3 => (k.1, k.2.1) := by fun_prop
  set A : Set Vec3 := {k | (k.1, k.2.1) ∈ N} with hA
  have hAm : MeasurableSet A := hpr hNm
  have hshell : ∀ᵐ k ∂(T.spec x), 0 < k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 < k.2.2 ^ 2 := by
    have h1 : T.spec x {k | mass k ∈ ({μ} : Set ℝ)}ᶜ = 0 := spec_null_of_fix T (measurable_shell μ) hx disjoint_compl_right
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 (T.spec_cone x)] with k a1 a2
    have a3 : mass k = μ := not_not.1 a1
    have a4 : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := not_not.1 a2
    have a5 : k.1 ^ 2 + k.2.1 ^ 2 < k.2.2 ^ 2 := by
      by_contra hle
      have : mass k = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith [not_lt.1 hle])
      exact hμ.ne' (a3.symm.trans this)
    refine ⟨a4.1.lt_of_ne fun h0 => ?_, a5⟩
    rw [← h0] at a5
    nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]
  have hZ : MeasurableSet {z : Vec3 × (ℝ × ℝ) | bp z.1 z.2 ∈ N} := continuous_bp.measurable hNm
  have h1 : (T.spec x).prod (volume : Measure (ℝ × ℝ)) {z : Vec3 × (ℝ × ℝ) | bp z.1 z.2 ∈ N} = 0 := by
    rw [Measure.measure_prod_null hZ]
    filter_upwards [hshell] with k hk
    exact bp_null hk.1 hk.2 hNm hN
  have h2 : (volume : Measure (ℝ × ℝ)).prod (T.spec x) (Prod.swap ⁻¹' {z : Vec3 × (ℝ × ℝ) | bp z.1 z.2 ∈ N}) = 0 := by
    rw [Measure.measurePreserving_swap.measure_preimage hZ.nullMeasurableSet, h1]
  have h3 : ∀ᵐ η : ℝ × ℝ, T.E A (T.boost 0 η.2 (T.boost 1 η.1 x)) = 0 := by
    filter_upwards [Measure.measure_ae_null_of_prod_null h2] with η hη
    refine E_eq_zero T hAm ?_
    have hA' : MeasurableSet {k | boostMap 0 η.2 k ∈ A} := (continuous_boostMap 0 η.2).measurable hAm
    rw [spec_boost_apply T 0 η.2 _ hAm, spec_boost_apply T 1 η.1 _ hA']
    refine Eq.trans (congrArg (T.spec x) ?_) hη
    ext k
    change ((boostMap 0 η.2 (boostMap 1 η.1 k)).1, (boostMap 0 η.2 (boostMap 1 η.1 k)).2.1) ∈ N ↔ bp k η ∈ N
    rw [bp_eq]
  have h4 : IsClosed {η : ℝ × ℝ | T.E A (T.boost 0 η.2 (T.boost 1 η.1 x)) = 0} := isClosed_eq ((T.E A).continuous.comp (continuous_boosts T x)) continuous_const
  have h5 : {η : ℝ × ℝ | T.E A (T.boost 0 η.2 (T.boost 1 η.1 x)) = 0} = Set.univ := by
    rw [← h4.closure_eq]
    exact (Measure.dense_of_ae h3).closure_eq
  have h6 : T.E A (T.boost 0 0 (T.boost 1 0 x)) = 0 := by
    have : ((0, 0) : ℝ × ℝ) ∈ {η : ℝ × ℝ | T.E A (T.boost 0 η.2 (T.boost 1 η.1 x)) = 0} := by rw [h5]; trivial
    exact this
  rw [T.boost_zero, T.boost_zero] at h6
  exact spec_eq_zero T hAm h6

end theory

/-! ### Products -/

/-- Products of absolutely continuous measures are absolutely continuous. -/
lemma pi_ac {X : Type} [MeasurableSpace X] : ∀ (n : ℕ) (σ ν : Fin n → Measure X) [∀ i, SigmaFinite (σ i)] [∀ i, SigmaFinite (ν i)], (∀ i, σ i ≪ ν i) → Measure.pi σ ≪ Measure.pi ν := by
  intro n
  induction n with
  | zero =>
    intro σ ν _ _ _
    rw [Measure.pi_of_empty σ, Measure.pi_of_empty ν]
  | succ n ih =>
    intro σ ν _ _ h
    have h1 := (measurePreserving_piFinSuccAbove σ 0).symm
    have h2 := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← h1.map_eq, ← h2.map_eq]
    exact ((h 0).prod (ih _ _ fun j => h _)).map (MeasurableEquiv.measurable _)

section theory
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **The mass of independent particles:** the energies and momenta of `n ≥ 2` vectors of mass shells give a sum whose mass avoids null sets. -/
theorem product_mass_null {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {y : Fin n → T.H} (hy : ∀ i, T.E {k | mass k ∈ ({μ i} : Set ℝ)} (y i) = y i)
    {N : Set ℝ} (hNm : MeasurableSet N) (hN : (volume : Measure ℝ) N = 0) : Measure.pi (fun i => T.spec (y i)) {k | mass (∑ i, k i) ∈ N} = 0 := by
  let pr : Vec3 → ℝ × ℝ := fun k => (k.1, k.2.1)
  have hpr : Measurable pr := by fun_prop
  let g : (Fin n → ℝ × ℝ) → ℝ := fun p => mass (∑ i, (p i).1, ∑ i, (p i).2, ∑ i, omega (μ i) (p i))
  have hg : Measurable g := by
    have h1 : Continuous g := by
      refine continuous_mass.comp ?_
      unfold omega
      fun_prop
    exact h1.measurable
  -- on the shells the energies are functions of the momenta
  have h1 : ∀ᵐ k ∂(Measure.pi fun i => T.spec (y i)), mass (∑ i, k i) = g fun i => pr (k i) := by
    have h2 : ∀ i, ∀ᵐ k ∂(T.spec (y i)), k.2.2 = omega (μ i) (pr k) := fun i => by
      have a0 : T.spec (y i) {k | mass k ∈ ({μ i} : Set ℝ)}ᶜ = 0 := spec_null_of_fix T (measurable_shell (μ i)) (hy i) disjoint_compl_right
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 a0, measure_eq_zero_iff_ae_notMem.1 (T.spec_cone (y i))] with k a1 a2
      have a3 : mass k = μ i := not_not.1 a1
      have a4 : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := not_not.1 a2
      have a5 : μ i ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by rw [← a3]; exact Real.sq_sqrt (by linarith [a4.2])
      unfold omega
      have a6 : μ i ^ 2 + (pr k).1 ^ 2 + (pr k).2 ^ 2 = k.2.2 ^ 2 := by rw [a5]; simp only [pr]; ring
      rw [a6, Real.sqrt_sq a4.1]
    have h3 : ∀ᵐ k ∂(Measure.pi fun i => T.spec (y i)), ∀ i, (k i).2.2 = omega (μ i) (pr (k i)) :=
      ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => T.spec (y i)) i).ae (h2 i)
    filter_upwards [h3] with k hk
    simp only [g]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum, Prod.fst_sum]
    · rw [Prod.snd_sum, Prod.snd_sum]
      exact Finset.sum_congr rfl fun i _ => hk i
  have h4 : Measure.pi (fun i => T.spec (y i)) ((fun k : Fin n → Vec3 => fun i => pr (k i)) ⁻¹' (g ⁻¹' N)) = 0 := by
    have hfin : ∀ i, IsFiniteMeasure ((T.spec (y i)).map pr) := fun i => inferInstance
    have hprm : Measurable fun (k : Fin n → Vec3) (i : Fin n) => pr (k i) := measurable_pi_iff.2 fun i => hpr.comp (measurable_pi_apply i)
    rw [← Measure.map_apply hprm (hg hNm), Measure.pi_map_pi (f := fun _ => pr) fun i => hpr.aemeasurable]
    have h5 : Measure.pi (fun i => (T.spec (y i)).map pr) ≪ Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ)) :=
      pi_ac n _ _ fun i => Measure.AbsolutelyContinuous.mk fun N' hN'm hN' => by
        rw [Measure.map_apply hpr hN'm]
        exact momentum_null T (hμ i) (hy i) hN'm hN'
    refine h5 ?_
    have h6 := mass_absolutelyContinuous n hn μ hμ hN
    rwa [Measure.map_apply hg hNm, volume_pi] at h6
  refine measure_mono_null_ae ?_ h4
  filter_upwards [h1] with k hk hmem
  change g (fun i => pr (k i)) ∈ N
  rw [← hk]
  exact hmem

end theory

end IsingCompleteness.VelMain
