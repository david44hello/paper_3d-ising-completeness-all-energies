-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Split
public import IsingCompleteness.Proofs.Readings.Moments

/-!
# The distance of the weighted densities to step functions
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter

theorem l1_le_l2 {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (g : Ω → ℝ) (hg : Integrable g ν)
    (hg2 : Integrable (fun y => g y ^ 2) ν) : ∫ y, |g y| ∂ν ≤ Real.sqrt (∫ y, g y ^ 2 ∂ν) := by
  refine Real.le_sqrt_of_sq_le ?_
  set m := ∫ y, |g y| ∂ν with hm
  have h1 : 0 ≤ ∫ y, (|g y| - m) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  have h2 : ∫ y, (|g y| - m) ^ 2 ∂ν = ∫ y, g y ^ 2 ∂ν - m ^ 2 := by
    have e : ∀ y, (|g y| - m) ^ 2 = g y ^ 2 - 2 * m * |g y| + m ^ 2 := fun y => by
      rw [sub_sq, sq_abs]; ring
    simp only [e]
    have i1 : Integrable (fun y => g y ^ 2 - 2 * m * |g y|) ν := hg2.sub (hg.abs.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub hg2 (hg.abs.const_mul _),
      integral_const_mul, integral_const, ← hm]
    simp only [probReal_univ, one_smul]
    ring
  rw [h2] at h1
  linarith

section
variable {Ω : Type} [MeasurableSpace Ω] {q : ℕ}

/-- The distance to the step functions on the level sets of `b`, in `L¹`. -/
noncomputable def binErr (ν : Measure Ω) (b : Ω → Fin q) (G : Ω → ℝ) : ℝ :=
  ∫ y, |G y - (∫ z in {z | b z = b y}, G z ∂ν) / ν.real {z | b z = b y}| ∂ν

theorem integrable_step (ν : Measure Ω) [IsProbabilityMeasure ν] (b : Ω → Fin q) (hb : Measurable b) (c : Fin q → ℝ) :
    Integrable (fun y => c (b y)) ν :=
  Integrable.of_bound ((measurable_of_finite c).comp hb).aestronglyMeasurable (∑ x, |c x|)
    (Eventually.of_forall fun y => Finset.single_le_sum (f := fun x => |c x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ (b y)))

theorem sum_indicator (b : Ω → Fin q) (c : Fin q → Ω → ℝ) (y : Ω) :
    ∑ x, Set.indicator {y | b y = x} (c x) y = c (b y) y := by
  classical
  rw [Finset.sum_eq_single (b y)]
  · exact Set.indicator_of_mem (by rfl) _
  · intro x _ hx
    have hx' : y ∉ {y | b y = x} := fun h => hx (Eq.symm h)
    exact Set.indicator_of_notMem hx' _
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The step functions are obtained by a contraction of `L¹`. -/
theorem step_contract (ν : Measure Ω) [IsProbabilityMeasure ν] (b : Ω → Fin q) (hb : Measurable b) (G : Ω → ℝ)
    (hG : Integrable G ν) :
    ∫ y, |(∫ z in {z | b z = b y}, G z ∂ν) / ν.real {z | b z = b y}| ∂ν ≤ ∫ y, |G y| ∂ν := by
  have hbs : ∀ x, MeasurableSet {y | b y = x} := fun x => hb (MeasurableSet.singleton x)
  let c : Fin q → ℝ := fun x => |(∫ z in {z | b z = x}, G z ∂ν) / ν.real {z | b z = x}|
  have e1 : ∀ y, |(∫ z in {z | b z = b y}, G z ∂ν) / ν.real {z | b z = b y}| =
      ∑ x, Set.indicator {y | b y = x} (fun _ => c x) y := fun y => (sum_indicator b (fun x _ => c x) y).symm
  have e2 : ∀ y, |G y| = ∑ x, Set.indicator {y | b y = x} (fun y => |G y|) y :=
    fun y => (sum_indicator b (fun _ y => |G y|) y).symm
  simp only [e1]
  rw [integral_congr_ae (Eventually.of_forall e2),
    integral_finset_sum _ fun x _ => (integrable_const _).indicator (hbs x),
    integral_finset_sum _ fun x _ => hG.abs.indicator (hbs x)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_indicator (hbs x), integral_indicator (hbs x), setIntegral_const, smul_eq_mul]
  refine le_trans ?_ (abs_integral_le_integral_abs (f := G))
  simp only [c, abs_div, abs_of_nonneg (measureReal_nonneg (μ := ν) (s := {z | b z = x}))]
  by_cases h0 : ν.real {z | b z = x} = 0
  · rw [h0, zero_mul]; exact abs_nonneg _
  · rw [mul_div_cancel₀ _ h0]

theorem binErr_le (ν : Measure Ω) [IsProbabilityMeasure ν] (b : Ω → Fin q) (hb : Measurable b) (G H : Ω → ℝ)
    (hG : Integrable G ν) (hH : Integrable H ν) : binErr ν b G ≤ binErr ν b H + 2 * ∫ y, |G y - H y| ∂ν := by
  let av : (Ω → ℝ) → Fin q → ℝ := fun G x => (∫ z in {z | b z = x}, G z ∂ν) / ν.real {z | b z = x}
  have hav : ∀ G, Integrable (fun y => av G (b y)) ν := fun G => integrable_step ν b hb (av G)
  have hsub : ∀ x, av (fun y => G y - H y) x = av G x - av H x := fun x => by
    simp only [av]
    rw [integral_sub hG.integrableOn hH.integrableOn, sub_div]
  have h1 := step_contract ν b hb (fun y => G y - H y) (hG.sub hH)
  change ∫ y, |av (fun y => G y - H y) (b y)| ∂ν ≤ _ at h1
  change ∫ y, |G y - av G (b y)| ∂ν ≤ ∫ y, |H y - av H (b y)| ∂ν + _
  have h2 : ∫ y, |G y - av G (b y)| ∂ν ≤ ∫ y, (|H y - av H (b y)| + (|G y - H y| + |av (fun y => G y - H y) (b y)|)) ∂ν := by
    refine integral_mono (hG.sub (hav G)).abs ((hH.sub (hav H)).abs.add ((hG.sub hH).abs.add (hav _).abs)) fun y => ?_
    change |G y - av G (b y)| ≤ |H y - av H (b y)| + (|G y - H y| + |av (fun y => G y - H y) (b y)|)
    rw [hsub]
    have e : G y - av G (b y) = (H y - av H (b y)) + ((G y - H y) - (av G (b y) - av H (b y))) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  refine h2.trans ?_
  have e3 := integral_add (hH.sub (hav H)).abs ((hG.sub hH).abs.add (hav fun y => G y - H y).abs)
  have e4 := integral_add (hG.sub hH).abs (hav fun y => G y - H y).abs
  refine e3.le.trans ?_
  refine add_le_add le_rfl (e4.le.trans ?_)
  rw [two_mul]
  exact add_le_add le_rfl h1

end

section
variable {V : Type} [Fintype V] [DecidableEq V] {N r q : ℕ}

theorem shiftD_mul (a b y : Fin N → ℝ) :
    shiftD a y * shiftD b y = Real.exp (∑ x, a x * b x) * shiftD (fun x => a x + b x) y := by
  rw [shiftD_eq, shiftD_eq, shiftD_eq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 : ∑ x, (a x + b x) * y x = (∑ x, a x * y x) + ∑ x, b x * y x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x, (a x + b x) ^ 2 = (∑ x, a x ^ 2) + 2 * (∑ x, a x * b x) + ∑ x, b x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

/-- A density of data with a general signal. -/
noncomputable def gdens (W : Row V → ℝ) (φ : Row V → Fin N → ℝ) (F : Row V → ℝ) (y : Fin N → ℝ) : ℝ :=
  meanW W fun σ => shiftD (φ σ) y * F σ

theorem integrable_gdens (W : Row V → ℝ) (φ : Row V → Fin N → ℝ) (F : Row V → ℝ) :
    Integrable (gdens W φ F) (stdN (Fin N)) := by
  unfold gdens meanW
  exact (integrable_finset_sum _ fun σ _ => ((integrable_shiftD _).mul_const _).const_mul _).div_const _

theorem integrable_gdens_mul (W : Row V → ℝ) (φ ψ : Row V → Fin N → ℝ) (F G : Row V → ℝ) :
    Integrable (fun y => gdens W φ F y * gdens W ψ G y) (stdN (Fin N)) := by
  have : (fun y => gdens W φ F y * gdens W ψ G y) = fun y => ∑ σ, ∑ τ, (W σ * F σ * (W τ * G τ) /
      ((∑ σ, W σ) * ∑ σ, W σ) * Real.exp (∑ x, φ σ x * ψ τ x)) * shiftD (fun x => φ σ x + ψ τ x) y := by
    funext y
    unfold gdens meanW
    rw [div_mul_div_comm, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have := shiftD_mul (φ σ) (ψ τ) y
    rw [mul_assoc _ (Real.exp _), ← this]
    ring
  rw [this]
  exact integrable_finset_sum _ fun σ _ => integrable_finset_sum _ fun τ _ => (integrable_shiftD _).const_mul _

/-- **The densities are close to step functions.** -/
theorem stepErr_le {W : Row V → ℝ} (hW : ∀ σ, 0 < W σ) (s : Fin N → V) (α : Fin N → ℝ) (U : Matrix (Fin r) (Fin N) ℝ)
    (hU : U * U.transpose = 1) (bin : (Fin r → ℝ) → Fin q) (hbin : Measurable bin) (K ε : ℝ)
    (hbins : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin r → ℝ), Measurable φ →
        (∃ M, ∀ ω i, |φ ω i| ≤ M) → ∫ ω, ∫ ω', Real.exp (2 * ∑ i, φ ω i * φ ω' i) ∂μ ∂μ ≤ K →
        ∀ f : Ω → ℝ, MemLp f 2 μ → ∫ ω, f ω ^ 2 ∂μ ≤ 1 →
          ∫ y, |dataDensity μ φ f y - (∫ z in bin ⁻¹' {bin y}, dataDensity μ φ f z ∂(noise r)) /
            (noise r).real (bin ⁻¹' {bin y})| ∂(noise r) ≤ ε)
    (hK : mean2 W (fun σ τ => Real.exp (2 * dot2 (fun σ => U.mulVec (sig s α σ)) σ τ)) ≤ K)
    (F : Row V → ℝ) (M : ℝ) (hM : 0 < M) (hF : ∀ σ, |F σ| ≤ M) :
    stepErr U bin (dens W s α F) ≤ M * ε + 2 * (M * Real.sqrt (Real.sqrt (mean2 W fun σ τ =>
      (Real.exp (dot2 (sig s α) σ τ) - Real.exp (dot2 (fun σ => U.mulVec (sig s α σ)) σ τ)) ^ 2))) := by
  have h0 : ∀ σ, 0 ≤ W σ := fun σ => (hW σ).le
  have hz : 0 < ∑ σ, W σ := by simpa only [pinW_empty] using pinW_sum_pos hW ∅ fun _ => true
  haveI := lawM_prob h0 hz
  haveI : IsFiniteMeasure (lawM W) := inferInstance
  set φ := sig s α with hφ
  let ψ : Row V → Fin r → ℝ := fun σ => U.mulVec (φ σ)
  let Pr : Matrix (Fin N) (Fin N) ℝ := U.transpose * U
  let φ' : Row V → Fin N → ℝ := fun σ => Pr.mulVec (φ σ)
  have hsymm : Pr.IsSymm := by
    unfold Matrix.IsSymm; simp only [Pr, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hidem : Pr * Pr = Pr := by
    simp only [Pr]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
  have hdot : ∀ u v : Fin N → ℝ, ∑ i, Pr.mulVec u i * v i = ∑ c, U.mulVec u c * U.mulVec v c := by
    intro u v
    change dotProduct (Pr.mulVec u) v = dotProduct (U.mulVec u) (U.mulVec v)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  have hdot2 : ∀ u v : Fin N → ℝ, ∑ i, Pr.mulVec u i * Pr.mulVec v i = ∑ c, U.mulVec u c * U.mulVec v c := by
    intro u v
    rw [hdot]
    have : U.mulVec (Pr.mulVec v) = U.mulVec v := by
      simp only [Pr, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [this]
  -- the density of the projected data is a function of the readings
  have hg : ∀ F y, gdens W φ' F y = gdens W ψ F (U.mulVec y) := by
    intro F y
    unfold gdens
    congr 1
    funext σ
    rw [shiftD_eq, shiftD_eq, hdot]
    simp only [sq, φ', hdot2, ψ]
  have hmem : ∀ G : Row V → ℝ, MemLp G 2 (lawM W) := fun G =>
    MemLp.of_bound (measurable_of_finite G).aestronglyMeasurable (∑ σ, |G σ|) (Eventually.of_forall fun σ =>
      Finset.single_le_sum (f := fun σ => |G σ|) (fun σ _ => abs_nonneg _) (Finset.mem_univ σ))
  have hbd : ∀ {k : ℕ} (χ : Row V → Fin k → ℝ), ∃ M, ∀ σ i, |χ σ i| ≤ M := fun χ =>
    ⟨∑ σ, ∑ i, |χ σ i|, fun σ i => (Finset.single_le_sum (f := fun i => |χ σ i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun σ => ∑ i, |χ σ i|)
        (fun σ _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ σ))⟩
  -- the step functions of the readings
  have hb : Measurable fun y : Fin N → ℝ => bin (U.mulVec y) := hbin.comp (measurable_mulVec U)
  have hmap : (stdN (Fin N)).map (fun y => U.mulVec y) = stdN (Fin r) := by
    rw [stdN_map_eq U (1 : Matrix (Fin r) (Fin r) ℝ) (by rw [hU, Matrix.transpose_one, Matrix.mul_one])]
    simp only [Matrix.one_mulVec, Measure.map_id']
  have hgr : ∀ F, Continuous (gdens W ψ F) := fun F => by
    unfold gdens meanW
    exact (continuous_finset_sum _ fun σ _ => continuous_const.mul ((continuous_shiftD _).mul continuous_const)).div_const _
  have h1 : binErr (stdN (Fin N)) (fun y => bin (U.mulVec y)) (gdens W φ' F) ≤ M * ε := by
    have e1 : binErr (stdN (Fin N)) (fun y => bin (U.mulVec y)) (gdens W φ' F) = binErr (stdN (Fin r)) bin (gdens W ψ F) := by
      unfold binErr
      conv_rhs => rw [← hmap]
      have hs : ∀ x, MeasurableSet {z | bin z = x} := fun x => hbin (MeasurableSet.singleton x)
      have e2 : ∀ x, ∫ z in {z | bin z = x}, gdens W ψ F z ∂((stdN (Fin N)).map fun y => U.mulVec y) =
          ∫ z in {z | bin (U.mulVec z) = x}, gdens W φ' F z ∂(stdN (Fin N)) := by
        intro x
        rw [setIntegral_map (hs x) (hgr F).aestronglyMeasurable (measurable_mulVec U).aemeasurable]
        simp only [hg]
        rfl
      have e3 : ∀ x, ((stdN (Fin N)).map fun y => U.mulVec y).real {z | bin z = x} =
          (stdN (Fin N)).real {z | bin (U.mulVec z) = x} := fun x =>
        map_measureReal_apply (measurable_mulVec U) (hs x)
      simp only [e2, e3]
      rw [integral_map (measurable_mulVec U).aemeasurable]
      · simp only [hg]
      · refine Measurable.aestronglyMeasurable ?_
        refine continuous_abs.measurable.comp ((hgr F).measurable.sub ?_)
        exact (measurable_of_finite fun x => (∫ z in {z | bin (U.mulVec z) = x}, gdens W φ' F z ∂(stdN (Fin N))) /
          (stdN (Fin N)).real {z | bin (U.mulVec z) = x}).comp hbin
    rw [e1]
    have h2 := hbins (Row V) (lawM W) ψ (measurable_of_finite ψ) (hbd ψ) (by
      simp only [integral_lawM h0]; exact hK) (fun σ => F σ / M) (hmem _) (by
        rw [integral_lawM h0]
        refine (meanW_mono h0 fun σ => ?_).trans_eq (meanW_const hz 1)
        rw [div_pow, div_le_one (by positivity), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF σ) 2)
    have e4 : ∀ y, dataDensity (lawM W) ψ (fun σ => F σ / M) y = M⁻¹ * gdens W ψ F y := by
      intro y
      rw [dataDensity_lawM h0]
      unfold gdens
      rw [← meanW_const_mul]
      congr 1
      funext σ
      ring
    simp only [e4, integral_const_mul] at h2
    have e5 : ∀ y, |M⁻¹ * gdens W ψ F y - M⁻¹ * (∫ z in bin ⁻¹' {bin y}, gdens W ψ F z ∂(noise r)) /
        (noise r).real (bin ⁻¹' {bin y})| = M⁻¹ * |gdens W ψ F y - (∫ z in bin ⁻¹' {bin y}, gdens W ψ F z ∂(noise r)) /
        (noise r).real (bin ⁻¹' {bin y})| := by
      intro y
      rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM)]
    simp only [e5, integral_const_mul] at h2
    have h3 : M⁻¹ * binErr (stdN (Fin r)) bin (gdens W ψ F) ≤ ε := h2
    rwa [inv_mul_le_iff₀ hM] at h3
  -- the distance of the two densities
  have h4 : ∫ y, |dens W s α F y - gdens W φ' F y| ∂(stdN (Fin N)) ≤ M * Real.sqrt (Real.sqrt (mean2 W fun σ τ =>
      (Real.exp (dot2 φ σ τ) - Real.exp (dot2 ψ σ τ)) ^ 2)) := by
    have hi2 : Integrable (fun y => (gdens W φ F y - gdens W φ' F y) ^ 2) (stdN (Fin N)) := by
      have e : (fun y => (gdens W φ F y - gdens W φ' F y) ^ 2) = fun y => gdens W φ F y * gdens W φ F y -
          2 * (gdens W φ F y * gdens W φ' F y) + gdens W φ' F y * gdens W φ' F y := by funext y; ring
      rw [e]
      exact ((integrable_gdens_mul W φ φ F F).sub ((integrable_gdens_mul W φ φ' F F).const_mul 2)).add
        (integrable_gdens_mul W φ' φ' F F)
    obtain ⟨M', hM'⟩ := hbd φ
    have h5 := dataDensity_projection (lawM W) φ (measurable_of_finite φ) M' hM' Pr hsymm hidem F (hmem F)
    simp only [dataDensity_lawM h0, integral_lawM h0] at h5
    refine (l1_le_l2 _ _ ((integrable_gdens W φ F).sub (integrable_gdens W φ' F)) hi2).trans ?_
    refine (Real.sqrt_le_sqrt (h5.trans (mul_le_mul_of_nonneg_right (?_ : _ ≤ M ^ 2) (Real.sqrt_nonneg _)))).trans_eq ?_
    · refine (meanW_mono h0 fun σ => ?_).trans_eq (meanW_const hz (M ^ 2))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF σ) 2
    · rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
      congr 3
      unfold mean2
      simp only [hdot2]
      rfl
  have h6 := binErr_le (stdN (Fin N)) _ hb (dens W s α F) (gdens W φ' F) (integrable_dens W s α F)
    (integrable_gdens W φ' F)
  change binErr (stdN (Fin N)) (fun y => bin (U.mulVec y)) (dens W s α F) ≤ _
  linarith

end

end ReadingsAux
end IsingCompleteness
